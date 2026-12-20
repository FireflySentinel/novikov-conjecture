module

public import Novikov.OperatorTimeIdeal
public import Novikov.OperatorParityExtension
public import Novikov.OperatorTestQuotient
public import Novikov.NormalWordOrder

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

theorem operator_normal_representative (hp : p*p=p) (a : OperatorAlgebra R τ α p) :
    ∃ z : AdmissibleSeries, (∀ m q, q∈z.1 m → NormalWord q.word) ∧
      ofSeries R τ α p z=a := by
  obtain ⟨q,rfl⟩ := ofSeries_surjective R τ α p a
  obtain ⟨z,hn,_,he⟩ := admissible_normal_form (G:=G) (A:=A) q
  exact ⟨z,fun m q hq=>(hn m q hq).normalWord,(ofSeries_eq_iff R τ α p z q).mpr (fun x y h=>(he R τ α p hp x y h).symm)⟩

theorem projectionOperator_normal_representative (hp : p*p=p) (f : ProjectionOperatorAlgebra R τ α p) :
    ∃ a : ParityIndex→AdmissibleSeries, (∀ g m q, q∈(a g).1 m → NormalWord q.word) ∧
      ∀ g, ofSeries R τ α p (a g)=(f.coeff g).2 := by
  choose a hn he using fun g=>operator_normal_representative hp (f.coeff g).2
  exact ⟨a,hn,he⟩

theorem projectionOperator_normal_test_value (hp : p*p=p) (f : ProjectionOperatorAlgebra R τ α p) :
    ∃ a : ParityIndex→AdmissibleSeries, (∀ g m q, q∈(a g).1 m → NormalWord q.word) ∧
      ∀ x y h, evaluateParityOperator f x y h =
        ∑ g : ParityIndex, let x' := rightParityInput g x
          rightParityOutput g y • (evaluateSeries (R.connection τ) α p (a g).1 x' y h +
            (f.coeff g).1 • (identityTestValue x' y h-
              evaluateSeries (R.connection τ) α p oneRaw x' y h)) := by
  obtain ⟨a,hn,he⟩ := projectionOperator_normal_representative hp f
  refine ⟨a,hn,fun x y h=>?_⟩
  unfold evaluateParityOperator
  apply Finset.sum_congr rfl
  intro g _
  have hval := congrArg (fun a : OperatorAlgebra R τ α p=>a.1 (rightParityInput g x) y h) (he g)
  dsimp only [ofSeries] at hval ⊢
  rw [hval]

theorem projectionOperatorIdeal_normal_representative (hc : TestMulCongruence R τ α p) (hp : p*p=p)
    {f : ProjectionOperatorAlgebra R τ α p}
    (hf : letI := projectionOperatorRing hc;
      f∈projectionIdeal (projectionOperatorIdeal hc {.x}) (projectionOperatorIdeal hc {.y})) :
    ∃ a : ParityIndex→AdmissibleSeries, (∀ g m q, q∈(a g).1 m → NormalWord q.word) ∧
      (∀ g s,HasSideSupport (a g).1 s 2) ∧
      ∀ x y h, evaluateParityOperator f x y h =
        ∑ g : ParityIndex, rightParityOutput g y •
          evaluateSeries (R.connection τ) α p (a g).1 (rightParityInput g x) y h := by
  have hf' := projectionOperatorIdeal_both hc hf
  obtain ⟨a,ha,hf⟩ := evaluateParityOperator_timeRepresentative hc hf'
  choose b hb hc' hd using fun g=>admissible_normal_form (G:=G) (A:=A) (a g)
  refine ⟨b,fun g m q hq=>(hb g m q hq).normalWord,fun g s=>hc' g s 2 (ha g s),?_⟩
  intro x y h
  rw [hf x y h]
  exact Finset.sum_congr rfl fun g _=>congrArg (rightParityOutput g y • ·)
    (hd g R τ α p hp (rightParityInput g x) y h)

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords SkewMonoidAlgebra
open scoped Classical

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance instRealFullCalculusStatement : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def paritySeriesValue (a : ParityIndex → AdmissibleSeries) (x y : ChartTestValue G) (h : G) : A :=
  ∑ g, rightParityOutput g y • evaluateSeries (R.connection τ) α p (a g).1 (rightParityInput g x) y h

omit [Countable G] in
private theorem projectionOperator_timeCoefficients (hm : TestMulCongruence R τ α p) (s : Side)
    (f : ProjectionOperatorAlgebra R τ α p) :
    letI := projectionOperatorRing hm
    f ∈ projectionOperatorIdeal hm {s} ↔ ∀ g : ParityIndex,
      (f.coeff g).1=0 ∧ ∃ a : AdmissibleSeries, HasSideSupport a.1 s 2 ∧ ofSeries R τ α p a=(f.coeff g).2 :=
  (mem_projectionOperatorIdeal hm {s} f).trans
    (forall_congr' fun g=>and_congr_right' (mem_timeIdeal_singleton hm s (f.coeff g).2))

theorem testedTimeIdeal_support_iff (hm : TestMulCongruence R τ α p) (hi : p*p=p)
    (J : CoefficientAdjoint α p) (s : Side) (b : TestedOperatorAlgebra hm hi) :
    letI := projectionOperatorRing hm
    letI := testedOperatorRing hm hi J
    b ∈ testedTimeIdeal hm hi J s ↔ ∃ a : ParityIndex → AdmissibleSeries,
      (∀ g,HasSideSupport (a g).1 s 2) ∧ ∀ x y h,
        testedOperatorValue hm hi J b x y h=paritySeriesValue (R:=R) (τ:=τ) (p:=p) a x y h := by
  let instR := projectionOperatorRing hm
  let instI := testedOperatorRing hm hi J
  constructor
  · intro hb
    obtain ⟨f,hf,rfl⟩ := (mem_testedTimeIdeal hm hi J s b).mp hb
    have H := (projectionOperator_timeCoefficients hm s f).mp hf
    choose a hs he using fun g => (H g).2
    refine ⟨a,hs,fun x y h=>?_⟩
    rw [testedOperatorValue_mk]
    unfold evaluateParityOperator paritySeriesValue
    refine Finset.sum_congr rfl fun g _=>?_
    dsimp only
    rw [(H g).1,zero_smul,add_zero,← he g]
    rfl
  · rintro ⟨a,hs,he⟩
    obtain ⟨b,rfl⟩ := testedOperator_surjective hm hi J b
    let f : ProjectionOperatorAlgebra R τ α p := ⟨Finsupp.equivFunOnFinite.symm fun g => (0,ofSeries R τ α p (a g))⟩
    have hf (g : ParityIndex) : f.coeff g=(0,ofSeries R τ α p (a g)) := by
      change Finsupp.equivFunOnFinite.symm (fun j=> (0,ofSeries R τ α p (a j))) g = _
      simp
    refine (mem_testedTimeIdeal hm hi J s _).mpr ⟨f,(projectionOperator_timeCoefficients hm s f).mpr ?_,?_⟩
    · intro g
      rw [hf]
      exact ⟨rfl,a g,hs g,rfl⟩
    apply (testedOperator_eq_iff hm hi J _ _).mpr
    intro x y h
    rw [← testedOperatorValue_mk hm hi J b,he x y h]
    unfold evaluateParityOperator paritySeriesValue
    refine Finset.sum_congr rfl fun g _=>?_
    dsimp only
    rw [hf,zero_smul,add_zero]
    rfl

structure FullCalculusStatement (hm : TestMulCongruence R τ α p) (hi : p*p=p)
    (J : CoefficientAdjoint α p) : Prop where
  algebra : letI := projectionOperatorRing hm
    letI := testedOperatorRing hm hi J
    Nonempty (Algebra ℝ (TestedOperatorAlgebra hm hi))
  involution : letI := projectionOperatorRing hm
    letI := testedOperatorRing hm hi J
    Nonempty (StarRing (TestedOperatorAlgebra hm hi))
  real_involution : letI := projectionOperatorRing hm
    letI := testedOperatorRing hm hi J
    letI := testedOperatorAlgebra hm hi J
    letI := testedOperatorStar hm hi J
    Nonempty (StarModule ℝ (TestedOperatorAlgebra hm hi))
  quotient_surjective : letI := projectionOperatorRing hm
    Function.Surjective (testedOperator hm hi J)
  quotient_eq : letI := projectionOperatorRing hm
    ∀ f g : ProjectionOperatorAlgebra R τ α p, testedOperator hm hi J f=testedOperator hm hi J g ↔
      ∀ x y h,evaluateParityOperator f x y h=evaluateParityOperator g x y h
  quotient_mul : letI := projectionOperatorRing hm
    letI := testedOperatorRing hm hi J
    ∀ f g : ProjectionOperatorAlgebra R τ α p,
      testedOperator hm hi J (f*g)=testedOperator hm hi J f * testedOperator hm hi J g
  quotient_star : letI := projectionOperatorRing hm
    letI := testedOperatorRing hm hi J
    letI := projectionOperatorStar hm (J.starCongruence R τ)
    letI := testedOperatorStar hm hi J
    ∀ f : ProjectionOperatorAlgebra R τ α p, star (testedOperator hm hi J f)=testedOperator hm hi J (star f)
  normal_representative : ∀ b : TestedOperatorAlgebra hm hi, ∃ a : ParityIndex→AdmissibleSeries,
    ∃ r : ParityIndex→ℝ, (∀ g m q, q∈(a g).1 m → NormalWord q.word) ∧
      ∀ x y h, testedOperatorValue hm hi J b x y h =
        ∑ g : ParityIndex, let x' := rightParityInput g x
          rightParityOutput g y • (evaluateSeries (R.connection τ) α p (a g).1 x' y h +
            r g • (identityTestValue x' y h - evaluateSeries (R.connection τ) α p oneRaw x' y h))
  time_ideal_membership : letI := projectionOperatorRing hm
    letI := testedOperatorRing hm hi J
    ∀ s b, b ∈ testedTimeIdeal hm hi J s ↔ ∃ a : ParityIndex→AdmissibleSeries,
      (∀ g, HasSideSupport (a g).1 s 2) ∧ ∀ x y h,
        testedOperatorValue hm hi J b x y h = paritySeriesValue (R:=R) (τ:=τ) (p:=p) a x y h
  time_ideals_twoSided : letI := projectionOperatorRing hm
    letI := testedOperatorRing hm hi J
    ∀ s, (testedTimeIdeal hm hi J s).IsTwoSided
  time_ideals_star : letI := projectionOperatorRing hm
    letI := testedOperatorRing hm hi J
    letI := testedOperatorStar hm hi J
    ∀ s b, b∈testedTimeIdeal hm hi J s → star b∈testedTimeIdeal hm hi J s.other
  time_product_normal_representative : letI := projectionOperatorRing hm
    letI := testedOperatorRing hm hi J
    ∀ b ∈ projectionIdeal (testedTimeIdeal hm hi J .x) (testedTimeIdeal hm hi J .y),
      ∃ a : ParityIndex→AdmissibleSeries, (∀ g m q, q∈(a g).1 m → NormalWord q.word) ∧
        (∀ g s,HasSideSupport (a g).1 s 2) ∧ ∀ x y h,
          testedOperatorValue hm hi J b x y h = paritySeriesValue (R:=R) (τ:=τ) (p:=p) a x y h

theorem fullCalculus (hm : TestMulCongruence R τ α p) (hi : p*p=p) (J : CoefficientAdjoint α p) :
    FullCalculusStatement hm hi J := by
  let instR := projectionOperatorRing hm
  let instI := testedOperatorRing hm hi J
  refine {
    algebra := ⟨testedOperatorAlgebra hm hi J⟩
    involution := ⟨testedOperatorStar hm hi J⟩
    real_involution := ⟨testedOperatorStarModule hm hi J⟩
    quotient_surjective := testedOperator_surjective hm hi J
    quotient_eq := testedOperator_eq_iff hm hi J
    quotient_mul := (testedOperator hm hi J).map_mul
    quotient_star := testedOperator_star_mk hm hi J
    normal_representative := ?_
    time_ideal_membership := testedTimeIdeal_support_iff hm hi J
    time_ideals_twoSided := testedTimeIdeal_twoSided hm hi J
    time_ideals_star := testedTimeIdeal_star hm hi J
    time_product_normal_representative := ?_ }
  · intro b
    obtain ⟨f,rfl⟩ := testedOperator_surjective hm hi J b
    obtain ⟨a,hn,he⟩ := projectionOperator_normal_test_value hi f
    exact ⟨a,fun g=>(f.coeff g).1,hn,fun x y h=>(testedOperatorValue_mk hm hi J f x y h).trans (he x y h)⟩
  · intro b hb
    obtain ⟨f,hf,rfl⟩ := testedTimeIdeal_product_rep hm hi J b hb
    obtain ⟨a,hn,hs,he⟩ := projectionOperatorIdeal_normal_representative hm hi hf
    exact ⟨a,hn,hs,fun x y h=>(testedOperatorValue_mk hm hi J f x y h).trans (he x y h)⟩

end Novikov.PathCalculus
