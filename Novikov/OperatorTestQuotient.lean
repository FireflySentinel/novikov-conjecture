module

public import Novikov.OperatorParityCovariance
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Set IntegratedWords
open scoped Classical

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {α : IsometricAction ℂ G A} {p : CrossedProduct α}
    {R : RegularPathConnection G} {τ : Icc (0:ℝ) 1}

local instance instRealOperatorTestQuotient : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def parityTestLinear : ProjectionOperatorAlgebra R τ α p →ₗ[ℝ]
    (ChartTestValue G → ChartTestValue G → G → A) where
  toFun := evaluateParityOperator
  map_add' f g := by
    funext x y h
    change evaluateParityOperator (f+g) x y h=evaluateParityOperator f x y h+evaluateParityOperator g x y h
    unfold evaluateParityOperator
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    simp only [SkewMonoidAlgebra.coeff_add,Finsupp.add_apply,Prod.fst_add,Prod.snd_add]
    change _ • ((f.coeff i).2.1 _ _ _ + (g.coeff i).2.1 _ _ _ +
      ((f.coeff i).1+(g.coeff i).1) • _) = _
    module
  map_smul' r f := funext fun x => funext fun y => funext fun h => evaluateParityOperator_smul f r x y h

theorem evaluateParityOperator_mul_zero (hc : TestMulCongruence R τ α p) (hp : p*p=p)
    (f g : ProjectionOperatorAlgebra R τ α p) (hg : parityTestLinear g=0) :
    letI := projectionOperatorRing hc
    parityTestLinear (f*g)=0 := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let instAction := projectionOperatorAction hc
  let instProj := projectionOperatorAlgebra hc
  have hcorner (a : OperatorAlgebra R τ α p) (b : ProjectionOperatorAlgebra R τ α p)
      (hb : parityTestLinear b=0) : parityTestLinear (parityCorner a*b)=0 := by
    exact funext fun x => funext fun y => funext fun h => evaluateParityOperator_corner_mul_zero R τ hc hp a b
      (fun x y h=>congrFun (congrFun (congrFun hb x) y) h) x y h
  have houter (i : ParityIndex) : parityTestLinear (outerParity i*g)=0 := by
    funext x y h
    change evaluateParityOperator (outerParity i*g) x y h=0
    rw [evaluateParityOperator_outer_left hc]
    change _ • parityTestLinear g _ _ _=0
    rw [hg]
    exact smul_zero _
  have hsingle (i : ParityIndex) (a : ℝ × OperatorAlgebra R τ α p) :
      parityTestLinear (SkewMonoidAlgebra.single i a*g)=0 := by
    have he : SkewMonoidAlgebra.single i a =
        (a.1 • ((1 : ProjectionOperatorAlgebra R τ α p)-parityCorner 1)+parityCorner a.2)*outerParity i := by
      rw [add_mul,smul_mul_assoc,sub_mul,one_mul,parityCorner_outerParity,parityCorner_outerParity,outerParity]
      rw [sub_eq_add_neg,← SkewMonoidAlgebra.single_neg,← SkewMonoidAlgebra.single_add,
        SkewMonoidAlgebra.smul_single,← SkewMonoidAlgebra.single_add]
      congr 1
      apply Prod.ext <;> simp
    rw [he,mul_assoc,add_mul,smul_mul_assoc,sub_mul,one_mul,map_add,map_smul,map_sub,houter i,
      hcorner 1 _ (houter i),hcorner a.2 _ (houter i),sub_zero,smul_zero,add_zero]
  rw [← SkewMonoidAlgebra.sum_coeff_single f]
  unfold Finsupp.sum
  rw [Finset.sum_mul,_root_.map_sum]
  exact Finset.sum_eq_zero fun i _ => hsingle i _

def parityTestIdeal (hc : TestMulCongruence R τ α p) (hp : p*p=p) :
    letI := projectionOperatorRing hc
    Ideal (ProjectionOperatorAlgebra R τ α p) := by
  letI := projectionOperatorRing hc
  exact {
    carrier := {f | parityTestLinear f=0}
    zero_mem' := map_zero _
    add_mem' := fun {a b} ha hb => by change parityTestLinear (a+b)=0; rw [map_add,ha,hb,add_zero]
    smul_mem' := fun f g hg => evaluateParityOperator_mul_zero hc hp f g hg }

private theorem parityTestIdeal_star_mem (hc : TestMulCongruence R τ α p) (hp : p*p=p)
    (J : CoefficientAdjoint α p) (a : ProjectionOperatorAlgebra R τ α p) :
    letI := projectionOperatorRing hc
    letI := projectionOperatorStar hc (J.starCongruence R τ)
    a ∈ parityTestIdeal hc hp → star a ∈ parityTestIdeal hc hp := by
  let instR := projectionOperatorRing hc
  let instS := projectionOperatorStar hc (J.starCongruence R τ)
  intro ha
  change parityTestLinear a=0 at ha
  change parityTestLinear (star a)=0
  funext x y h
  change evaluateParityOperator (star a) x y h = 0
  rw [evaluateParityOperator_star hc J]
  change J.atGroup h (parityTestLinear a _ _ _)=0
  rw [ha]
  exact map_zero _

theorem parityTestIdeal_twoSided (hc : TestMulCongruence R τ α p) (hp : p*p=p)
    (J : CoefficientAdjoint α p) : letI := projectionOperatorRing hc
    (parityTestIdeal hc hp).IsTwoSided := by
  let instR := projectionOperatorRing hc
  let instS := projectionOperatorStar hc (J.starCongruence R τ)
  refine ⟨?_⟩
  intro a b ha
  have hb := (parityTestIdeal hc hp).mul_mem_left (star b) (parityTestIdeal_star_mem hc hp J a ha)
  simpa only [star_mul,star_star] using parityTestIdeal_star_mem hc hp J _ hb

abbrev TestedOperatorAlgebra (hc : TestMulCongruence R τ α p) (hp : p*p=p) : Type _ :=
  letI := projectionOperatorRing hc
  ProjectionOperatorAlgebra R τ α p ⧸ parityTestIdeal hc hp

@[instance_reducible] def testedOperatorRing (hc : TestMulCongruence R τ α p) (hp : p*p=p)
    (J : CoefficientAdjoint α p) : Ring (TestedOperatorAlgebra hc hp) :=
  @Ideal.Quotient.ring _ (projectionOperatorRing hc) (parityTestIdeal hc hp) (parityTestIdeal_twoSided hc hp J)

def testedOperator (hc : TestMulCongruence R τ α p) (hp : p*p=p) (J : CoefficientAdjoint α p) :
    letI := projectionOperatorRing hc
    letI := testedOperatorRing hc hp J
    ProjectionOperatorAlgebra R τ α p →+* TestedOperatorAlgebra hc hp := by
  letI := projectionOperatorRing hc
  letI := parityTestIdeal_twoSided hc hp J
  exact Ideal.Quotient.mk _

theorem testedOperator_eq_iff (hc : TestMulCongruence R τ α p) (hp : p*p=p) (J : CoefficientAdjoint α p)
    (f g : ProjectionOperatorAlgebra R τ α p) :
    letI := projectionOperatorRing hc
    testedOperator hc hp J f=testedOperator hc hp J g ↔ ∀ x y h,
      evaluateParityOperator f x y h=evaluateParityOperator g x y h := by
  let instR := projectionOperatorRing hc
  let instI := parityTestIdeal_twoSided hc hp J
  rw [testedOperator,Ideal.Quotient.eq]
  change parityTestLinear (f-g)=0 ↔ _
  rw [map_sub,sub_eq_zero]
  exact ⟨fun he x y h=>congrFun (congrFun (congrFun he x) y) h,
    fun he=>funext fun x=>funext fun y=>funext (he x y)⟩

theorem testedOperator_surjective (hc : TestMulCongruence R τ α p) (hp : p*p=p) (J : CoefficientAdjoint α p) :
    letI := projectionOperatorRing hc
    Function.Surjective (testedOperator hc hp J) := by
  let instR := projectionOperatorRing hc
  let instI := parityTestIdeal_twoSided hc hp J
  exact Ideal.Quotient.mk_surjective

def testedOperatorValue (hc : TestMulCongruence R τ α p) (hp : p*p=p) (J : CoefficientAdjoint α p)
    (a : TestedOperatorAlgebra hc hp) : ChartTestValue G → ChartTestValue G → G → A := by
  letI := projectionOperatorRing hc
  letI := parityTestIdeal_twoSided hc hp J
  exact Quotient.liftOn' a evaluateParityOperator (by
    intro f g he
    have hfg : testedOperator hc hp J f=testedOperator hc hp J g := Quotient.sound' he
    exact funext fun x => funext fun y => funext ((testedOperator_eq_iff hc hp J f g).mp hfg x y))

theorem testedOperatorValue_mk (hc : TestMulCongruence R τ α p) (hp : p*p=p) (J : CoefficientAdjoint α p)
    (f : ProjectionOperatorAlgebra R τ α p) (x y : ChartTestValue G) (h : G) :
    letI := projectionOperatorRing hc
    testedOperatorValue hc hp J (testedOperator hc hp J f) x y h=evaluateParityOperator f x y h := rfl

@[instance_reducible] def testedOperatorAlgebra (hc : TestMulCongruence R τ α p) (hp : p*p=p) (J : CoefficientAdjoint α p) :
    letI := projectionOperatorRing hc
    letI := testedOperatorRing hc hp J
    Algebra ℝ (TestedOperatorAlgebra hc hp) := by
  letI := projectionOperatorRing hc
  letI := projectionOperatorAlgebra hc
  letI := parityTestIdeal_twoSided hc hp J
  exact Ideal.Quotient.algebra ℝ

@[instance_reducible] def testedOperatorStar (hc : TestMulCongruence R τ α p) (hp : p*p=p) (J : CoefficientAdjoint α p) :
    letI := projectionOperatorRing hc
    letI := testedOperatorRing hc hp J
    StarRing (TestedOperatorAlgebra hc hp) := by
  letI := projectionOperatorRing hc
  letI := projectionOperatorStar hc (J.starCongruence R τ)
  letI := parityTestIdeal_twoSided hc hp J
  letI := testedOperatorRing hc hp J
  let Q := testedOperator hc hp J
  let S (q : TestedOperatorAlgebra hc hp) := Quotient.liftOn' q (fun a=>Q (star a)) (by
    intro a b hab
    have h : a-b∈parityTestIdeal hc hp := (Submodule.quotientRel_def _).mp hab
    apply Ideal.Quotient.eq.mpr
    rw [← star_sub]
    exact parityTestIdeal_star_mem hc hp J _ h)
  exact {
    star := S
    star_involutive := fun a => by
      obtain ⟨x,rfl⟩ := testedOperator_surjective hc hp J a
      change Q (star (star x))=Q x
      rw [star_star]
    star_mul := fun a b => by
      obtain ⟨x,rfl⟩ := testedOperator_surjective hc hp J a
      obtain ⟨y,rfl⟩ := testedOperator_surjective hc hp J b
      change S (Q x*Q y)=_
      rw [← Q.map_mul]
      change Q (star (x*y))=Q (star y)*Q (star x)
      rw [star_mul,Q.map_mul]
    star_add := fun a b => by
      obtain ⟨x,rfl⟩ := testedOperator_surjective hc hp J a
      obtain ⟨y,rfl⟩ := testedOperator_surjective hc hp J b
      change S (Q x+Q y)=_
      rw [← Q.map_add]
      change Q (star (x+y))=Q (star x)+Q (star y)
      rw [star_add,Q.map_add] }

theorem testedOperator_star_mk (hc : TestMulCongruence R τ α p) (hp : p*p=p) (J : CoefficientAdjoint α p)
    (a : ProjectionOperatorAlgebra R τ α p) :
    letI := projectionOperatorRing hc
    letI := projectionOperatorStar hc (J.starCongruence R τ)
    letI := testedOperatorRing hc hp J
    letI := testedOperatorStar hc hp J
    star (testedOperator hc hp J a) = testedOperator hc hp J (star a) := rfl

theorem testedOperatorStarModule (hc : TestMulCongruence R τ α p) (hp : p*p=p)
    (J : CoefficientAdjoint α p) :
    letI := projectionOperatorRing hc
    letI := testedOperatorRing hc hp J
    letI := testedOperatorAlgebra hc hp J
    letI := testedOperatorStar hc hp J
    StarModule ℝ (TestedOperatorAlgebra hc hp) := by
  let instR := projectionOperatorRing hc
  let instB := projectionOperatorAlgebra hc
  let instS := projectionOperatorStar hc (J.starCongruence R τ)
  let instSM := projectionOperatorStarModule hc (J.starCongruence R τ)
  let instT := testedOperatorRing hc hp J
  let instA := testedOperatorAlgebra hc hp J
  let instQ := testedOperatorStar hc hp J
  refine @StarModule.mk ℝ (TestedOperatorAlgebra hc hp) _ _ instA.toSMul (fun r a => ?_)
  obtain ⟨b,rfl⟩ := testedOperator_surjective hc hp J a
  change testedOperator hc hp J (star (r • b)) = testedOperator hc hp J (star r • star b)
  rw [star_smul]

def testedTimeIdeal (hc : TestMulCongruence R τ α p) (hp : p*p=p) (J : CoefficientAdjoint α p)
    (s : Side) : letI := projectionOperatorRing hc
    letI := testedOperatorRing hc hp J
    Ideal (TestedOperatorAlgebra hc hp) := by
  letI := projectionOperatorRing hc
  letI := testedOperatorRing hc hp J
  exact Ideal.map (testedOperator hc hp J) (projectionOperatorIdeal hc {s})

theorem mem_testedTimeIdeal (hc : TestMulCongruence R τ α p) (hp : p*p=p) (J : CoefficientAdjoint α p)
    (s : Side) (a : TestedOperatorAlgebra hc hp) :
    letI := projectionOperatorRing hc
    letI := testedOperatorRing hc hp J
    a ∈ testedTimeIdeal hc hp J s ↔ ∃ f : ProjectionOperatorAlgebra R τ α p,
      f∈projectionOperatorIdeal hc {s} ∧ testedOperator hc hp J f=a :=
  by
    let instR := projectionOperatorRing hc
    let instT := testedOperatorRing hc hp J
    exact Ideal.mem_map_iff_of_surjective _ (testedOperator_surjective hc hp J)

theorem testedTimeIdeal_twoSided (hc : TestMulCongruence R τ α p) (hp : p*p=p)
    (J : CoefficientAdjoint α p) (s : Side) : letI := projectionOperatorRing hc
    letI := testedOperatorRing hc hp J
    (testedTimeIdeal hc hp J s).IsTwoSided := by
  let instR := projectionOperatorRing hc
  let instI := testedOperatorRing hc hp J
  let instT := projectionOperatorIdeal_isTwoSided hc {s}
  refine ⟨fun {a} b ha=>?_⟩
  obtain ⟨f,hf,rfl⟩ := (mem_testedTimeIdeal hc hp J s a).mp ha
  obtain ⟨g,rfl⟩ := testedOperator_surjective hc hp J b
  rw [← (testedOperator hc hp J).map_mul]
  exact (mem_testedTimeIdeal hc hp J s _).mpr ⟨f*g,Ideal.mul_mem_right g _ hf,rfl⟩

theorem testedTimeIdeal_star (hc : TestMulCongruence R τ α p) (hp : p*p=p)
    (J : CoefficientAdjoint α p) (s : Side) (a : TestedOperatorAlgebra hc hp) :
    letI := projectionOperatorRing hc
    letI := testedOperatorRing hc hp J
    letI := testedOperatorStar hc hp J
    a ∈ testedTimeIdeal hc hp J s → star a ∈ testedTimeIdeal hc hp J s.other := by
  let instR := projectionOperatorRing hc
  let instI := testedOperatorRing hc hp J
  let instS := projectionOperatorStar hc (J.starCongruence R τ)
  let instT := testedOperatorStar hc hp J
  intro ha
  obtain ⟨f,hf,rfl⟩ := (mem_testedTimeIdeal hc hp J s a).mp ha
  rw [testedOperator_star_mk hc hp J]
  exact (mem_testedTimeIdeal hc hp J s.other _).mpr ⟨star f,
    projectionOperatorIdeal_star_mem hc (J.starCongruence R τ) s hf,rfl⟩

private theorem ideal_map_mul_surjective {B C : Type*} [Ring B] [Ring C] (q : B →+* C)
    (hq : Function.Surjective q) (I K : Ideal B) :
    I.map q*K.map q=(I*K).map q := by
  refine le_antisymm (Ideal.mul_le.mpr ?_) (Ideal.map_le_iff_le_comap.mpr (Ideal.mul_le.mpr ?_))
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp ha
    obtain ⟨y,hy,rfl⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp hb
    rw [← map_mul]
    exact Ideal.mem_map_of_mem q (Ideal.mul_mem_mul hx hy)
  · intro x hx y hy
    change q (x*y) ∈ I.map q*K.map q
    rw [map_mul]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem q hx) (Ideal.mem_map_of_mem q hy)

theorem testedTimeIdeal_product_rep (hc : TestMulCongruence R τ α p) (hp : p*p=p)
    (J : CoefficientAdjoint α p) (a : TestedOperatorAlgebra hc hp) :
    letI := projectionOperatorRing hc
    letI := testedOperatorRing hc hp J
    a ∈ projectionIdeal (testedTimeIdeal hc hp J .x) (testedTimeIdeal hc hp J .y) →
      ∃ f : ProjectionOperatorAlgebra R τ α p,
        f ∈ projectionIdeal (projectionOperatorIdeal hc {.x}) (projectionOperatorIdeal hc {.y}) ∧
        testedOperator hc hp J f=a := by
  let instR := projectionOperatorRing hc
  let instI := testedOperatorRing hc hp J
  let q := testedOperator hc hp J
  have hq := testedOperator_surjective hc hp J
  intro ha
  change a ∈ (projectionOperatorIdeal hc {.x}).map q * (projectionOperatorIdeal hc {.y}).map q ⊔
    (projectionOperatorIdeal hc {.y}).map q * (projectionOperatorIdeal hc {.x}).map q at ha
  rw [ideal_map_mul_surjective _ hq,ideal_map_mul_surjective _ hq,← Ideal.map_sup] at ha
  exact (Ideal.mem_map_iff_of_surjective q hq).mp ha

end Novikov.PathCalculus
