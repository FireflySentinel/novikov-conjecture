module

public import Novikov.ProjectiveBinaryChernEvaluation
public import Novikov.IntegralRelativeCrossProduct
public import Novikov.IntegralRationalComparison
public import Novikov.CircleChernPowers
public import Novikov.SimplicialCohomologyNaturality

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical ChangeOfRings

namespace Novikov

theorem projectiveFactorHomologyTop_finrank (n q : ℕ) (hq : 2*n ≤ q) :
    Module.finrank ℚ (rationalHomology (TopCat.of (Fin n → ComplexProjectiveSpace 2)) q) =
      if q = 2*n then 1 else 0 := by
  induction n generalizing q with
  | zero =>
      cases q with
      | zero =>
          simpa using (projectiveFactorHomologyZeroEquiv 0).finrank_eq.trans (Module.finrank_self ℚ)
      | succ q =>
          let : Subsingleton (rationalHomology (TopCat.of (Fin 0 → ComplexProjectiveSpace 2)) (q+1)) :=
            projectiveFactorEmpty_homology_zero q
          simp [Module.finrank_zero_of_subsingleton]
  | succ n ih =>
      let X := complexProjectiveTop 1
      let Y := TopCat.of (Fin n → ComplexProjectiveSpace 2)
      let : ∀ d, FiniteDimensional ℚ (rationalHomology X d) := complexProjectiveLineHomology_finite
      let : ∀ d, FiniteDimensional ℚ (rationalHomology Y d) := projectiveFactorHomology_finite n
      let i₂ : Fin (q+1) := ⟨2,by omega⟩
      rw [(projectiveFactorSplitHomology n q).finrank_eq,singularProductHomology_finrank]
      rw [Finset.sum_eq_single i₂]
      · change Module.finrank ℚ (rationalHomology X 2) * Module.finrank ℚ (rationalHomology Y (q-2)) = _
        have h₂ := (complexProjectiveHomologyEvenEquiv 1 1 (by decide)).finrank_eq.trans (Module.finrank_self ℚ)
        rw [h₂,one_mul,ih (q-2) (by omega)]
        by_cases htop : q=2*(n+1)
        · have htop' : q-2=2*n := by omega
          rw [ite_eq_left htop',ite_eq_left htop]
        · have htop' : q-2≠2*n := by omega
          rw [ite_eq_right htop',ite_eq_right htop]
      · intro j _ hj
        by_cases h₀ : j.val = 0
        · have hy := ih (q-j.val) (by omega)
          rw [ite_eq_right (by omega)] at hy
          rw [hy,mul_zero]
        · have h₂ : j.val ≠ 2 := fun h => hj (Fin.ext h)
          let : Subsingleton (rationalHomology X j.val) := ModuleCat.isZero_iff_subsingleton.mp
            (complexProjectiveHomologyOffDegree 1 j.val (by omega))
          rw [Module.finrank_zero_of_subsingleton,zero_mul]
      · simp

def projectiveFactorPermute {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    TopCat.of (Fin n → ComplexProjectiveSpace 2) ⟶ TopCat.of (Fin n → ComplexProjectiveSpace 2) :=
  TopCat.ofHom ⟨fun p i => p (σ i),continuous_pi fun i => continuous_apply (σ i)⟩

theorem projectiveFactorPermute_firstChern {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rationalCohomologyMap (projectiveFactorPermute σ) 2 (projectiveFactorChernSum n) = projectiveFactorChernSum n := by
  let a (i : Fin n) := rationalCohomologyMap (projectiveFactorEvaluation i) 2 (complexProjectiveFirstChernClass 1)
  change rationalCohomologyMap (projectiveFactorPermute σ) 2 (∑ i,a i) = ∑ i,a i
  rw [map_sum]
  calc
    _ = ∑ i, a (σ i) := by
      apply Finset.sum_congr rfl
      intro i _
      change rationalCohomologyMap (projectiveFactorPermute σ) 2
        (rationalCohomologyMap (projectiveFactorEvaluation i) 2 (complexProjectiveFirstChernClass 1)) = _
      rw [rationalPullback_comp]
      rfl
    _ = _ := Equiv.sum_comp σ a

theorem projectiveFactorTopClass_permute (a : rationalHomology (complexProjectiveTop 1) 2)
    (ha : complexProjectiveFirstChernClass 1 a ≠ 0) {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    rationalHomologyMap (projectiveFactorPermute σ) (2*(n+1)) (projectiveFactorTopClass a n) = projectiveFactorTopClass a n := by
  let X := TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)
  let H := rationalHomology X (2*(n+1))
  let c := projectiveFactorChernSum (n+1)
  let F := rationalEvenPower X c (n+1)
  let z := projectiveFactorTopClass a n
  let : FiniteDimensional ℚ H := projectiveFactorHomology_finite (n+1) (2*(n+1))
  have hF : F z ≠ 0 := by
    change rationalEvenPower X (projectiveFactorChernSum (n+1)) (n+1) (projectiveFactorTopClass a n) ≠ 0
    rw [projectiveFactorChern_top_eval]
    exact mul_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero (n+1))) (pow_ne_zero _ ha)
  have hz : z ≠ 0 := fun h => hF (h ▸ map_zero F)
  have hr : Module.finrank ℚ H = 1 := by
    simpa using projectiveFactorHomologyTop_finrank (n+1) (2*(n+1)) le_rfl
  have hi : Function.Injective F := by
    intro x y hxy
    obtain ⟨b,rfl⟩ := (finrank_eq_one_iff_of_nonzero' z hz).mp hr x
    obtain ⟨d,rfl⟩ := (finrank_eq_one_iff_of_nonzero' z hz).mp hr y
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hxy
    exact congrArg (fun e : ℚ => e • z) (mul_right_cancel₀ hF hxy)
  apply hi
  change F (rationalHomologyMap (projectiveFactorPermute σ) (2*(n+1)) z) = F z
  rw [← rationalCohomologyMap_apply]
  change rationalCohomologyMap (projectiveFactorPermute σ) (2*(n+1)) (rationalEvenPower X c (n+1)) z = F z
  rw [rationalEvenPower_pullback,projectiveFactorPermute_firstChern]

def projectiveFactorIntegralTopClass (a : integralHomology (complexProjectiveTop 1) 2) :
    (n : ℕ) → integralHomology (TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)) (2*(n+1))
  | 0 => integralHomologyMap projectiveSingleFactor 2 a
  | n+1 =>
    integralHomologyMap (projectiveFactorTailCons (n+1)) (2*(n+1+1))
      (integralHomologyCrossProductAt (TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2))
        (complexProjectiveTop 1) (2*(n+1)+1) (2*n+1) 1 (by omega) (projectiveFactorIntegralTopClass a n) a)

theorem projectiveFactorIntegralTopClass_rationalize (a : integralHomology (complexProjectiveTop 1) 2)
    (n : ℕ) : integralToRationalHomology (TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)) (2*(n+1))
      (projectiveFactorIntegralTopClass a n) =
        projectiveFactorTopClass (integralToRationalHomology (complexProjectiveTop 1) 2 a) n := by
  induction n with
  | zero =>
    exact (ConcreteCategory.congr_hom (integralToRationalHomology_natural projectiveSingleFactor 2) a).symm
  | succ n ih =>
    let X := TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)
    let Y := complexProjectiveTop 1
    let c := integralHomologyCrossProductAt X Y (2*(n+1)+1) (2*n+1) 1 (by omega)
      (projectiveFactorIntegralTopClass a n) a
    let f := projectiveFactorTailCons (n+1)
    have h := ConcreteCategory.congr_hom (integralToRationalHomology_natural f (2*(n+1+1))) c
    change rationalHomologyMap f (2*(n+1+1)) (integralToRationalHomology (topologicalProduct X Y) (2*(n+1+1)) c) =
      integralToRationalHomology _ (2*(n+1+1)) (integralHomologyMap f (2*(n+1+1)) c) at h
    have hc := integralHomologyCrossProductAt_rationalize X Y (2*(n+1)+1) (2*n+1) 1 (by omega)
      (projectiveFactorIntegralTopClass a n) a
    exact h.symm.trans (congrArg (rationalHomologyMap f (2*(n+1+1)))
      (hc.trans (congrArg (fun z => rationalHomologyCrossProductAt X Y (2*n+1+1) (1+1) (2*(n+1)+1+1) (by omega) z
        (integralToRationalHomology Y (1+1) a)) ih)))

open HomologicalComplex
open scoped TensorProduct

theorem projectiveFactorTopClass_localIntegralImage (a : integralHomology (complexProjectiveTop 1) 2)
    (n : ℕ) (x : Fin (n+1) → ComplexProjectiveSpace 2) :
    let X := TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)
    let q := 2*(n+1)
    homologyMap (relativeSingularComplexProjection ({x}ᶜ : Set X)) q
      (homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom q
        (projectiveFactorTopClass (integralToRationalHomology (complexProjectiveTop 1) 2 a) n)) =
      (integralRationalLocalHomologyIso X x q).hom
        ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] (localIntegralHomologyMap X x q (projectiveFactorIntegralTopClass a n))) := by
  let X := TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)
  let q := 2*(n+1)
  let z := projectiveFactorIntegralTopClass a n
  have h : integralToRationalHomology X q z =
      (integralRationalHomologyIso X q).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] z) := by
    rw [integralToRationalHomology_unit]
    rfl
  rw [← projectiveFactorIntegralTopClass_rationalize a n,h]
  exact (rationalizedIntegralLocalClass_projection X x q z).symm

open scoped Simplicial DirectSum

theorem circleChernPowerCochain_integer (n : ℕ) (s : circleBarSet _⦋2*n⦌) :
    ∃ a : ℤ, (a : ℚ) = circleChernPowerCochain n s := by
  induction n with
  | zero => exact ⟨1,rfl⟩
  | succ n ih =>
    let u := simplexRestriction circleBarSet 0 (2*n) (2*(n+1)) (by omega) s
    let v := simplexRestriction circleBarSet (2*n) 2 (2*(n+1)) (by omega) s
    obtain ⟨a,ha⟩ := ih u
    let b := ∑ i : Fin 3, (-1:ℤ)^i.val * circleChernFaceInteger v i
    have hb : (b : ℚ) = firstChernCochain v := by simp [b,firstChernCochain]
    exact ⟨a*b,(Int.cast_mul a b).trans (congrArg₂ (·*·) ha hb)⟩

theorem simplicialFreeEval_integer {S : SSet.{0}} {n : ℕ} (c : simplicialCochains S n)
    (hc : ∀ s, ∃ a : ℤ, (a : ℚ) = c s) (z : S _⦋n⦌ →₀ ℤ) :
    ∃ a : ℤ, (a : ℚ) = simplicialFreeEval c (integerFreeChainToRational n z) := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [Int.cast_add,ha,hb,map_add,map_add]⟩
  | single s r =>
    obtain ⟨b,hb⟩ := hc s
    exact ⟨r*b,by rw [Int.cast_mul,hb,integerFreeChainToRational_single,simplicialFreeEval_single]⟩

theorem CircleAtlas.OpenCover.firstChern_free {X I κ : Type} [TopologicalSpace X]
    {A : CircleAtlas X I} (C : A.OpenCover κ) :
    (C.homologyIso 2).toLinearEquiv.dualMap C.firstChern =
      simplicialClassPullback C.classifying 2 (simplicialFreeCohomologyClass firstChernCochain) := by
  apply LinearMap.ext
  intro z
  let H := C.homologyIso 2
  let e := homologyMap (freeSimplicialComplexMap C.classifying) 2
  let t := homologyMap (simpChainFreeComplexIso circleBarSet).inv 2
  change firstChernSimplicialClass (t (e (H.inv (H.hom z)))) = _
  have hz : H.inv (H.hom z)=z := ConcreteCategory.congr_hom H.hom_inv_id z
  rw [hz,PontryaginDef.simplicialClassPullback_apply_homology]
  change firstChernSimplicialClass (t (e z)) = simplicialFreeCohomologyClass firstChernCochain (e z)
  obtain ⟨w,hw⟩ := chainClass_surjective (freeSimplicialComplex circleBarSet) 2 (e z)
  rw [←hw,firstChernSimplicialClass_eval_free,simplicialFreeCohomologyClass_eval _ firstChernCochain_cocycle]

private theorem CircleAtlas.OpenCover.restrict_evenClass {X I κ : Type} [TopologicalSpace X]
    {A : CircleAtlas X I} (C : A.OpenCover κ) (k : ℕ) (a : rationalCohomology (TopCat.of X) (2*k)) :
    simplicialEvenPullback C.small.ι (rationalEvenClass _ k a) =
      DirectSum.of (simplicialEvenCohomology (C.small : SSet.{0})) k ((C.homologyIso (2*k)).toLinearEquiv.dualMap a) := by
  unfold rationalEvenClass
  rw [simplicialEvenPullback_of]
  congr 1
  apply LinearMap.ext
  intro z
  rw [PontryaginDef.simplicialClassPullback_apply_homology]
  rfl

theorem CircleAtlas.OpenCover.firstChernPower_free {X I κ : Type} [TopologicalSpace X]
    {A : CircleAtlas X I} (C : A.OpenCover κ) (k : ℕ) :
    (C.homologyIso (2*k)).toLinearEquiv.dualMap (rationalEvenPower (TopCat.of X) C.firstChern k) =
      simplicialClassPullback C.classifying (2*k) (simplicialFreeCohomologyClass (circleChernPowerCochain k)) := by
  apply DirectSum.of_injective (β:=simplicialEvenCohomology (C.small : SSet.{0})) k
  have hfirst : simplicialEvenPullback C.small.ι (rationalEvenClass _ 1 C.firstChern) =
      simplicialEvenPullback C.classifying circleChernRingClass := by
    rw [C.restrict_evenClass,C.firstChern_free,circleChernRingClass,simplicialEvenPullback_of]
  rw [← C.restrict_evenClass,rationalEvenClass_power,map_pow,hfirst,← map_pow,circleChernRingClass_pow,
    simplicialEvenPullback_of]

theorem CircleAtlas.OpenCover.firstChernPower_integralHomology {X I κ : Type} [TopologicalSpace X]
    {A : CircleAtlas X I} (C : A.OpenCover κ) (k : ℕ) (a : integralHomology (TopCat.of X) (2*(k+1))) :
    ∃ m : ℤ, (m : ℚ) = rationalEvenPower (TopCat.of X) C.firstChern (k+1)
      (integralToRationalHomology (TopCat.of X) (2*(k+1)) a) := by
  let n := 2*k+1
  obtain ⟨z,hz,h⟩ := C.integralFreeCycleLift n a
  let w := integerFreeCycleToRational n z hz
  have he := congrArg (fun c : simplicialFreeCohomology (C.small : SSet.{0}) (2*(k+1)) =>
    c (chainClass _ (2*(k+1)) w)) (C.firstChernPower_free (k+1))
  change rationalEvenPower (TopCat.of X) C.firstChern (k+1) ((C.homologyIso (2*(k+1))).hom
      (chainClass _ (2*(k+1)) w)) = _ at he
  rw [PontryaginDef.simplicialClassPullback_apply_homology,chainClass_natural,
    simplicialFreeCohomologyClass_eval _ (circleChernPowerCochain_closed (k+1))] at he
  change _ = simplicialFreeEval (circleChernPowerCochain (k+1))
    (freeSimplicialMap C.classifying (2*(k+1)) (integerFreeChainToRational (2*(k+1)) z)) at he
  rw [← integerFreeChainToRational_map] at he
  have hi := simplicialFreeEval_integer (circleChernPowerCochain (k+1)) (circleChernPowerCochain_integer (k+1))
    (integerFreeChainMap C.classifying (2*(k+1)) z)
  exact hi.imp fun _ hm => hm.trans (he.symm.trans
    (congrArg (fun y => rationalEvenPower (TopCat.of X) C.firstChern (k+1) y) h).symm)

theorem complexProjectiveChernPower_integralHomology (n k : ℕ)
    (a : integralHomology (complexProjectiveTop n) (2*(k+1))) :
    ∃ m : ℤ, (m : ℚ) = rationalEvenPower (complexProjectiveTop n) (complexProjectiveFirstChernClass n) (k+1)
      (integralToRationalHomology (complexProjectiveTop n) (2*(k+1)) a) := by
  let : MetricSpace (ComplexProjectiveSpace (n+1)) := complexProjectiveMetric (n+1)
  let C := (complexProjectiveCircleAtlas (n+1)).metricCover
  exact C.toOpenCover.firstChernPower_integralHomology k a

theorem complexProjectiveTopChern_and_degree_normalized (n : ℕ) (m : ℤ)
    (a : integralHomology (complexProjectiveTop (n+1)) (2*(n+1)))
    (h : rationalHomologyMap (projectiveBinaryProductMap (n+1)) (2*(n+1))
        (projectiveFactorTopClass (orientedComplexProjectiveSpace 0).rationalFundamentalClass n) =
      (((n+1).factorial : ℚ) * (m:ℚ)) • integralToRationalHomology (complexProjectiveTop (n+1)) (2*(n+1)) a) :
    |rationalEvenPower (complexProjectiveTop (n+1)) (complexProjectiveFirstChernClass (n+1)) (n+1)
      (integralToRationalHomology (complexProjectiveTop (n+1)) (2*(n+1)) a)| = 1 ∧ |m| = 1 := by
  let X := complexProjectiveTop (n+1)
  let q := 2*(n+1)
  let z : rationalHomology X q := integralToRationalHomology X q a
  let F := rationalEvenPower X (complexProjectiveFirstChernClass (n+1)) (n+1)
  let N : ℚ := (n+1).factorial
  let b : rationalHomology (complexProjectiveTop 1) 2 := (orientedComplexProjectiveSpace 0).rationalFundamentalClass
  obtain ⟨j,hj⟩ := complexProjectiveChernPower_integralHomology (n+1) n a
  have hj' : (j:ℚ) = F z := hj
  have hf := projectiveBinaryProduct_topChern_eval_abs n
  change |F (rationalHomologyMap (projectiveBinaryProductMap (n+1)) q (projectiveFactorTopClass b n))| = N at hf
  have h' : rationalHomologyMap (projectiveBinaryProductMap (n+1)) q (projectiveFactorTopClass b n) =
      (N * (m:ℚ)) • z := h
  have hN : 0 < N := by
    change (0:ℚ) < ((n+1).factorial : ℚ)
    exact_mod_cast Nat.factorial_pos (n+1)
  rw [h',F.map_smul,smul_eq_mul,← hj',abs_mul,abs_mul,abs_of_pos hN,mul_assoc] at hf
  have hq : |(m:ℚ)| * |(j:ℚ)| = 1 := mul_left_cancel₀ (ne_of_gt hN) (hf.trans (mul_one N).symm)
  have hz : |m| * |j| = 1 := Int.cast_injective (α:=ℚ) (by simpa only [Int.cast_mul,Int.cast_abs,Int.cast_one] using hq)
  have hm0 : 1 ≤ |m| := by
    by_contra! hm
    rw [le_antisymm (by omega : |m| ≤ 0) (abs_nonneg m),zero_mul] at hz
    omega
  have hj0 : 1 ≤ |j| := by
    by_contra! hj
    rw [le_antisymm (by omega : |j| ≤ 0) (abs_nonneg j),mul_zero] at hz
    omega
  have hone : |m| = 1 ∧ |j| = 1 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hm0) (sub_nonneg.mpr hj0)
    constructor <;> nlinarith
  change |F z| = 1 ∧ |m| = 1
  rw [← hj',← Int.cast_abs,hone.2,Int.cast_one]
  exact ⟨rfl,hone.1⟩

end Novikov
