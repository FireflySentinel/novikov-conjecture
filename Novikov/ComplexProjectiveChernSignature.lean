module

public import Novikov.ComplexProjectivePositiveOrientation
public import Novikov.ComplexProjectiveChernPowers

@[expose] public section

noncomputable section

open CategoryTheory LinearMap
open scoped Classical

namespace Novikov

theorem complexProjectiveFirstChern_fundamentalClass_abs :
    |complexProjectiveFirstChernClass 1 (orientedComplexProjectiveSpace 0).rationalFundamentalClass| = 1 := by
  let X := complexProjectiveTop 1
  let E := (integralAbsoluteHomologyEquiv X 2).trans (oaiProjectiveGlobalOrientation ℤ 0)
  let k := E projectiveIntegralChernClass
  let z : integralHomology X 2 := projectiveIntegralFundamentalClass 0
  have hk : projectiveIntegralChernClass = k • z := by
    apply E.injective
    let eo := oaiProjectiveGlobalOrientation ℤ 0
    let ei := integralAbsoluteHomologyEquiv X 2
    have hz₀ : ei z = eo.symm 1 := ei.apply_symm_apply (eo.symm 1)
    have hz : E z = 1 := (congrArg eo hz₀).trans (eo.apply_symm_apply 1)
    exact Eq.symm (calc
      E (k • z) = k • E z := map_zsmul E k z
      _ = k := by rw [hz,smul_eq_mul,mul_one])
  let f := (integralToRationalHomology X 2).hom
  let c := complexProjectiveFirstChernClass 1
  obtain ⟨m,hm⟩ := projectiveLineCover.firstChern_integralHomology z
  have hm' : (m : ℚ) = c (f z) :=
    hm.trans (congrArg (fun g : rationalCohomology X 2 => g (f z)) projectiveLineCover_firstChern)
  have he : c (f projectiveIntegralChernClass) = -1 := projectiveIntegralChernClass_eval
  have hkm : (k*m : ℤ) = -1 := Int.cast_injective (α:=ℚ) (calc
    ((k*m : ℤ) : ℚ) = (k : ℚ) * c (f z) := by rw [Int.cast_mul,hm']
    _ = c ((k : ℚ) • (f z : rationalHomology X 2)) := (c.map_smul (k:ℚ) (f z)).symm
    _ = c (f (k • z)) := by
      have hz : (f (k • z) : rationalHomology X 2) = k • (f z : rationalHomology X 2) := map_zsmul f k z
      rw [← Int.cast_smul_eq_zsmul ℚ k (f z : rationalHomology X 2)] at hz
      exact congrArg c hz.symm
    _ = ((-1 : ℤ) : ℚ) := by rw [← hk,he]; norm_num)
  have habs : |k| * |m| = 1 := by rw [← abs_mul,hkm]; norm_num
  have hmabs : |m|=1 := by
    have hk0 : 0 < |k| := by
      by_contra! hh
      rw [le_antisymm hh (abs_nonneg k),zero_mul] at habs
      omega
    have hm0 : 0 < |m| := by
      by_contra! hh
      rw [le_antisymm hh (abs_nonneg m),mul_zero] at habs
      omega
    have hk1 : 0 ≤ |k|-1 := by omega
    have hm1 : 0 ≤ |m|-1 := by omega
    nlinarith [mul_nonneg hk1 hm1]
  change |c (f z)| = 1
  rw [← hm',← Int.cast_abs,hmabs,Int.cast_one]

theorem rationalEvenPower_cup (X : TopCat.{0}) (c : rationalCohomology X 2) (a b : ℕ) :
    rationalCupProduct X (2*a) (2*b) (2*(a+b)) (by omega)
      (rationalEvenPower X c a) (rationalEvenPower X c b) =
        rationalEvenPower X c (a+b) := by
  apply rationalEvenClass_injective X (a+b)
  rw [rationalEvenClass_mul X a b, rationalEvenClass_power, rationalEvenClass_power,
    rationalEvenClass_power, pow_add]

def complexProjectiveMiddleChern {k : ℕ} {M : ClosedOrientedManifold.{0} (4*k)}
    (e : M.space ≃ₜ complexProjectiveTop (2*k)) : rationalCohomology M.space (2*k) :=
  rationalCohomologyMap (TopCat.ofHom (e : ContinuousMap M.space (complexProjectiveTop (2*k)))) (2*k)
    (rationalEvenPower (complexProjectiveTop (2*k)) (complexProjectiveFirstChernClass (2*k)) k)

theorem complexProjectiveMiddleChern_nonzero {k : ℕ} (hk : 0 < k)
    {M : ClosedOrientedManifold.{0} (4*k)} (e : M.space ≃ₜ complexProjectiveTop (2*k)) :
    complexProjectiveMiddleChern e ≠ 0 := by
  intro h
  let X := complexProjectiveTop (2*k)
  let c := complexProjectiveFirstChernClass (2*k)
  have h' : rationalEvenPower X c k = 0 :=
    (rationalCohomologyEquivOfHomotopy e.toHomotopyEquiv (2*k)).injective
      (h.trans (map_zero _).symm)
  have h'' : rationalEvenPower X c (k+k) = 0 := by
    rw [← rationalEvenPower_cup X c k k, h']
    change rationalCupBilinear X (2*k) (2*k) (2*(k+k)) (by omega) 0 0 = 0
    rw [map_zero]
  have hz : rationalEvenPower X c (2*k) = 0 := by
    exact (congrArg (fun j => rationalEvenPower X c j = 0) (two_mul k)).mpr h''
  exact complexProjectiveChernPower_nonzero (2*k) (by omega) hz

theorem ordinarySignature_complexProjective_sign {k : ℕ} (hk : 0 < k)
    (M : ClosedOrientedManifold.{0} (4*k)) (e : M.space ≃ₜ complexProjectiveTop (2*k)) :
    ordinarySignature M =
      realSignInteger (rationalIntersectionForm M (2*k) (by omega)
        (complexProjectiveMiddleChern e) (complexProjectiveMiddleChern e) : ℝ) := by
  let := M.rationalCohomology_finiteDimensional (2*k)
  let B := rationalIntersectionForm M (2*k) (by omega)
  have hB := rationalIntersectionForm_nondegenerate M (2*k) (by omega)
  have hS := rationalIntersectionForm_symmetric M
  change rationalBilinSignature B hB hS = _
  exact rationalBilinSignature_rank_one B hB hS (complexProjectiveMiddleCohomology_finrank M e)
    (complexProjectiveMiddleChern e) (complexProjectiveMiddleChern_nonzero hk e)

theorem positivelyOrientedComplexProjective_middleChern_positive (k : ℕ) :
    0 < rationalIntersectionForm (positivelyOrientedComplexProjective k) (2*(k+1)) (by omega)
      (complexProjectiveMiddleChern (positivelyOrientedComplexProjectiveHomeomorph k))
      (complexProjectiveMiddleChern (positivelyOrientedComplexProjectiveHomeomorph k)) := by
  let M := positivelyOrientedComplexProjective k
  let e := positivelyOrientedComplexProjectiveHomeomorph k
  have h := ordinarySignature_complexProjective_sign (by omega : 0<k+1) M e
  rw [show ordinarySignature M=1 from ordinarySignature_positivelyOrientedComplexProjective k] at h
  by_contra! h'
  have hc : (rationalIntersectionForm M (2*(k+1)) (by omega)
    (complexProjectiveMiddleChern e) (complexProjectiveMiddleChern e) : ℝ) ≤ 0 := by exact_mod_cast h'
  unfold realSignInteger at h
  split_ifs at h with hp hn
  · exact (not_lt_of_ge hc hp).elim
  · omega

theorem positivelyOrientedComplexProjective_topChern_positive (k : ℕ) :
    let M := positivelyOrientedComplexProjective k
    let X := complexProjectiveTop (2*(k+1))
    let f : M.space ⟶ X := TopCat.ofHom (positivelyOrientedComplexProjectiveHomeomorph k : ContinuousMap M.space X)
    let d : 4*(k+1)=2*(2*(k+1)) := by omega
    0 < rationalEvenPower X (complexProjectiveFirstChernClass (2*(k+1))) (2*(k+1))
      (rationalHomologyMap f (2*(2*(k+1))) (d ▸ M.rationalFundamentalClass)) := by
  let M := positivelyOrientedComplexProjective k
  let X := complexProjectiveTop (2*(k+1))
  let f : M.space ⟶ X := TopCat.ofHom (positivelyOrientedComplexProjectiveHomeomorph k : ContinuousMap M.space X)
  let d : 4*(k+1)=2*(2*(k+1)) := by omega
  let c := complexProjectiveFirstChernClass (2*(k+1))
  let a := rationalCohomologyMap f 2 c
  let b := rationalEvenPower M.space a (k+1)
  have hm : complexProjectiveMiddleChern (positivelyOrientedComplexProjectiveHomeomorph k) = b :=
    rationalEvenPower_pullback f c (k+1)
  have h := positivelyOrientedComplexProjective_middleChern_positive k
  rw [hm] at h
  change 0 < rationalCupProduct M.space (2*(k+1)) (2*(k+1)) (4*(k+1)) (by omega) b b M.rationalFundamentalClass at h
  let v : rationalCohomology M.space (2*(2*(k+1))) :=
    rationalCupProduct M.space (2*(k+1)) (2*(k+1)) (2*(2*(k+1))) (by omega) b b
  have hc : Eq.rec (motive := fun j _ => rationalCohomology M.space j) v d.symm =
      rationalCupProduct M.space (2*(k+1)) (2*(k+1)) (4*(k+1)) (by omega) b b :=
    rationalCupProduct_cast M.space (by omega) (by omega) rfl rfl d.symm b b
  have he (A : TopCat.{0}) {p q : ℕ} (e : p=q) (v : rationalCohomology A q) (w : rationalHomology A p) :
      (Eq.rec (motive := fun j _ => rationalCohomology A j) v e.symm) w =
        v (Eq.rec (motive := fun j _ => rationalHomology A j) w e) := by cases e; rfl
  rw [← hc,he M.space d v M.rationalFundamentalClass] at h
  let w : rationalHomology M.space (2*(2*(k+1))) := d ▸ M.rationalFundamentalClass
  change 0 < rationalCupProduct M.space (2*(k+1)) (2*(k+1)) (2*(2*(k+1))) (by omega)
    b b w at h
  have hpow (j : ℕ) (hj : (k+1)+(k+1)=j) :
      rationalCupProduct M.space (2*(k+1)) (2*(k+1)) (2*j) (by omega) b b = rationalEvenPower M.space a j := by
    subst j
    exact rationalEvenPower_cup M.space a (k+1) (k+1)
  rw [hpow (2*(k+1)) (by omega)] at h
  have hf : rationalCohomologyMap f (2*(2*(k+1))) (rationalEvenPower X c (2*(k+1))) =
      rationalEvenPower M.space a (2*(k+1)) := rationalEvenPower_pullback f c (2*(k+1))
  rw [← hf,rationalCohomologyMap_apply] at h
  exact h

end Novikov
