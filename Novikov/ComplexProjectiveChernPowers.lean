module

public import Novikov.ComplexProjectiveHyperplaneChern
public import Novikov.ComplexProjectiveIntegralChern
public import Novikov.RationalEvenPower

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory Limits
open scoped Classical

lemma rationalEvenPower_one (X : TopCat.{0}) (a : rationalCohomology X 2) :
    rationalEvenPower X a 1=a := by
  unfold rationalEvenPower
  exact rationalCupProduct_unit_left X 2 a

def complexProjectiveChernPowerSize (m k : ℕ) : rationalCohomology (TopCat.of (ComplexProjectiveSpace m)) (2*k) :=
  rationalEvenPower (TopCat.of (ComplexProjectiveSpace m)) (complexProjectiveChernSize m) k

lemma complexProjectiveLineChern_sq_zero :
    rationalCupProduct (TopCat.of (ComplexProjectiveSpace 2)) 2 2 4 rfl (complexProjectiveChernSize 2) (complexProjectiveChernSize 2) = 0 := by
  let h := complexProjectiveHomologyOffDegree 1 4 (Or.inr (by omega))
  let : Subsingleton (rationalHomology (complexProjectiveTop 1) 4) := ModuleCat.isZero_iff_subsingleton.mp h
  apply LinearMap.ext
  intro z
  have hz : z=0 := Subsingleton.elim z 0
  rw [hz,map_zero,LinearMap.zero_apply]

lemma complexProjectiveChernSize_two_ne_zero : complexProjectiveChernSize 2≠0 :=
  projectiveLineFirstChern_ne_zero

lemma exists_rationalCohomology_eval_ne_zero {X : TopCat.{0}} {n : ℕ}
    (φ : rationalCohomology X n) (hφ : φ≠0) :
    ∃ a, φ a≠0 := by
  by_contra! h
  exact hφ (LinearMap.ext h)

set_option backward.isDefEq.respectTransparency false in
theorem complexProjectiveTensor_power_nonzero (m r : ℕ) (hr : 1≤r)
    (h : complexProjectiveChernPowerSize m r≠0) :
    complexProjectiveChernPowerSize (m*2) (r+1) ≠ 0 := by
  let X := TopCat.of (ComplexProjectiveSpace m)
  let Y := TopCat.of (ComplexProjectiveSpace 2)
  let Z := topologicalProduct X Y
  let u := topologicalProductFst X Y
  let v := topologicalProductSnd X Y
  let α := complexProjectiveChernSize m
  let β := complexProjectiveChernSize 2
  obtain ⟨a,ha⟩ := exists_rationalCohomology_eval_ne_zero (complexProjectiveChernPowerSize m r) h
  obtain ⟨b,hb⟩ := exists_rationalCohomology_eval_ne_zero β complexProjectiveChernSize_two_ne_zero
  let A := rationalCohomologyMap u 2 α
  let B := rationalCohomologyMap v 2 β
  have hB : rationalCupProduct Z 2 2 4 rfl B B=0 := by
    unfold B
    rw [←rationalCupProduct_pullback,complexProjectiveLineChern_sq_zero,map_zero]
  let z := rationalHomologyCrossProductAt X Y (2*r) 2 (2*(r+1)) (by omega) a b
  have hfirst : rationalEvenPower Z A (r+1) =
      rationalCrossProductAt X Y (2*(r+1)) 0 (2*(r+1)) (by omega) (complexProjectiveChernPowerSize m (r+1)) (rationalCohomologyUnit Y) := by
    unfold A rationalCrossProductAt complexProjectiveChernPowerSize
    rw [←rationalEvenPower_pullback,rationalCohomologyUnit_pullback,rationalCupProduct_unit_right]
  have hzero : rationalEvenPower Z A (r+1) z=0 := by
    rw [hfirst]
    exact rationalCrossProduct_pairingAt_off X Y (2*(r+1)) 0 (2*r) 2 (2*(r+1)) (by omega) (by omega) (by omega) _ _ a b
  have hcross : rationalCupProduct Z (2*r) 2 (2*(r+1)) (by omega) (rationalEvenPower Z A r) B =
      rationalCrossProductAt X Y (2*r) 2 (2*(r+1)) (by omega) (complexProjectiveChernPowerSize m r) β := by
    unfold A B rationalCrossProductAt complexProjectiveChernPowerSize
    rw [←rationalEvenPower_pullback]
  have hval : rationalCupProduct Z (2*r) 2 (2*(r+1)) (by omega) (rationalEvenPower Z A r) B z =
      complexProjectiveChernPowerSize m r a * β b := by
    rw [hcross]
    exact rationalCrossProduct_pairingAt X Y (2*r) 2 (2*(r+1)) (by omega) _ _ a b
  intro hz
  have hf := congrArg (rationalCohomologyMap (complexProjectiveTensorMap m 2) (2*(r+1))) hz
  change rationalCohomologyMap (complexProjectiveTensorMap m 2) (2*(r+1))
      (rationalEvenPower _ (complexProjectiveChernSize (m*2)) (r+1)) = 0 at hf
  rw [rationalEvenPower_pullback,complexProjectiveTensor_firstChern] at hf
  change rationalEvenPower Z (A+B) (r+1)=0 at hf
  rw [rationalEvenPower_add_succ_of_right_sq_zero Z A B hB] at hf
  have hval' := congrArg (fun φ : rationalCohomology Z (2*(r+1)) => φ z) hf
  rw [LinearMap.add_apply,LinearMap.smul_apply,hzero,hval,zero_add,LinearMap.zero_apply] at hval'
  have hr' : ((r+1:ℕ):ℚ)≠0 := by exact_mod_cast (show r+1≠0 by omega)
  exact mul_ne_zero hr' (mul_ne_zero ha hb) (by simpa [nsmul_eq_mul] using hval')

theorem complexProjectiveSegre_power_nonzero (r : ℕ) (hr : 1≤r) :
    complexProjectiveChernPowerSize (2^r) r ≠ 0 := by
  induction r, hr using Nat.le_induction with
  | base =>
    change complexProjectiveChernPowerSize 2 1 ≠ 0
    unfold complexProjectiveChernPowerSize
    rw [rationalEvenPower_one]
    exact complexProjectiveChernSize_two_ne_zero
  | succ r hr ih =>
    rw [pow_succ]
    exact complexProjectiveTensor_power_nonzero (2^r) r hr ih

lemma complexProjectiveHyperplane_power_pullback (n r : ℕ) :
    rationalCohomologyMap (complexProjectiveHyperplaneMap n) (2*r) (complexProjectiveChernPowerSize (n+1) r) =
      complexProjectiveChernPowerSize n r := by
  unfold complexProjectiveChernPowerSize
  rw [rationalEvenPower_pullback,complexProjectiveHyperplane_firstChern]

theorem complexProjectiveChernPower_restrict_nonzero (r n : ℕ) (hr : 1≤r) (hn : r≤n)
    (h : complexProjectiveChernPowerSize (n+1) r≠0) :
    complexProjectiveChernPowerSize (r+1) r≠0 := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    apply ih
    rw [←complexProjectiveHyperplane_power_pullback]
    intro hz
    apply h
    exact (complexProjectiveHyperplaneCohomology_injective n r hr hn) (hz.trans (map_zero _).symm)

theorem complexProjectiveChernPower_nonzero (r : ℕ) (hr : 1≤r) :
    rationalEvenPower (complexProjectiveTop r) (complexProjectiveFirstChernClass r) r ≠ 0 := by
  have hpow (s : ℕ) : s+1≤2^s := by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ,Nat.mul_two]; omega
  have h := hpow r
  let n := 2^r-1
  have hn : r≤n := by dsimp [n]; omega
  have hn' : n+1=2^r := by dsimp [n]; omega
  have hz : complexProjectiveChernPowerSize (n+1) r≠0 := by
    rw [hn']
    exact complexProjectiveSegre_power_nonzero r hr
  exact complexProjectiveChernPower_restrict_nonzero r n hr hn hz

end Novikov
