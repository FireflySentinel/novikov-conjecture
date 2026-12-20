module

public import Novikov.SimplicialEvenPullback
public import Novikov.SingularCrossProductAlgebra
public import Novikov.HirzebruchClass

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory HomologicalComplex
open scoped Classical Simplicial DirectSum

def rationalEvenClass (X : TopCat.{0}) (n : ℕ) (a : rationalCohomology X (2*n)) :
    simplicialEvenCohomologyRing (TopCat.toSSet.obj X) :=
  DirectSum.of _ n ((freeSingularHomologyIso X (2*n)).toLinearEquiv.dualMap a)

theorem rationalEvenClass_injective (X : TopCat.{0}) (n : ℕ) :
    Function.Injective (rationalEvenClass X n) :=
  (DirectSum.of_injective (β:=simplicialEvenCohomology (TopCat.toSSet.obj X)) n).comp (freeSingularHomologyIso X (2*n)).toLinearEquiv.dualMap.injective

@[simp] theorem rationalEvenClass_add (X : TopCat.{0}) (n : ℕ) (a b : rationalCohomology X (2*n)) :
    rationalEvenClass X n (a+b) = rationalEvenClass X n a+rationalEvenClass X n b := by
  unfold rationalEvenClass
  rw [map_add,map_add]

@[simp] theorem rationalEvenClass_zero (X : TopCat.{0}) (n : ℕ) :
    rationalEvenClass X n 0 = 0 := by
  unfold rationalEvenClass
  rw [map_zero,map_zero]

theorem rationalEvenClass_nsmul (X : TopCat.{0}) (n r : ℕ) (a : rationalCohomology X (2*n)) :
    rationalEvenClass X n (r • a) = r • rationalEvenClass X n a := by
  unfold rationalEvenClass
  rw [map_nsmul,map_nsmul]

set_option backward.isDefEq.respectTransparency false in
theorem rationalEvenClass_mul (X : TopCat.{0}) (p q : ℕ) (a : rationalCohomology X (2*p)) (b : rationalCohomology X (2*q)) :
    rationalEvenClass X (p+q) (rationalCupProduct X (2*p) (2*q) (2*(p+q)) (by omega) a b) =
      rationalEvenClass X p a * rationalEvenClass X q b := by
  obtain ⟨φ,rfl⟩ := rationalCohomologyClass_surjective X (2*p) a
  obtain ⟨ψ,rfl⟩ := rationalCohomologyClass_surjective X (2*q) b
  let S := TopCat.toSSet.obj X
  let α := simplicialCochainValues S (2*p) φ.1
  let β := simplicialCochainValues S (2*q) ψ.1
  unfold rationalEvenClass
  rw [rationalCupProduct_classes,DirectSum.of_mul_of]
  simp only [←simplicialFreeCohomologyClass_of_rationalCocycle]
  congr 1
  change simplicialFreeCohomologyClass (simplicialCochainValues S (2*(p+q)) (rationalCupCocyclesAt X (2*p) (2*q) (2*(p+q)) (by omega) φ ψ).1) =
    simplicialClassCupAt (show 2*p+2*q=2*(p+q) from by omega) (simplicialFreeCohomologyClass α) (simplicialFreeCohomologyClass β)
  rw [simplicialClassCupAt_classes _ _ _ (rationalCocycle_values_closed X _ φ) (rationalCocycle_values_closed X _ ψ)]
  congr 1
  change simplicialCochainValues S (2*(p+q)) (simplicialCochainOfValues S (2*(p+q)) _) = _
  rw [simplicialCochainValues_ofValues]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem rationalEvenClass_one (X : TopCat.{0}) : rationalEvenClass X 0 (rationalCohomologyUnit X) = 1 := by
  unfold rationalEvenClass rationalCohomologyUnit
  rw [←simplicialFreeCohomologyClass_of_rationalCocycle]
  change DirectSum.of (simplicialEvenCohomology (TopCat.toSSet.obj X)) 0 (simplicialFreeCohomologyClass
    (simplicialCochainValues (TopCat.toSSet.obj X) 0 (simplicialCochainOfValues _ 0 (fun _ => 1)))) = 1
  rw [simplicialCochainValues_ofValues]
  rfl

def rationalEvenPower (X : TopCat.{0}) (a : rationalCohomology X 2) (n : ℕ) :
    rationalCohomology X (2*n) :=
  match n with
  | .zero => rationalCohomologyUnit X
  | .succ n => rationalCupProduct X (2*n) 2 (2*(n+1)) (by omega) (rationalEvenPower X a n) a

theorem rationalEvenPower_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (a : rationalCohomology Y 2) (n : ℕ) :
    rationalCohomologyMap f (2*n) (rationalEvenPower Y a n) = rationalEvenPower X (rationalCohomologyMap f 2 a) n := by
  induction n with
  | zero => exact rationalCohomologyUnit_pullback f
  | succ n ih =>
    rw [rationalEvenPower,rationalEvenPower,rationalCupProduct_pullback,ih]

theorem rationalEvenClass_power (X : TopCat.{0}) (a : rationalCohomology X 2) (n : ℕ) :
    rationalEvenClass X n (rationalEvenPower X a n) = rationalEvenClass X 1 a ^ n := by
  induction n with
  | zero => rw [pow_zero,rationalEvenPower,rationalEvenClass_one]
  | succ n ih =>
    rw [rationalEvenPower,rationalEvenClass_mul X n 1,ih,pow_succ]

lemma add_pow_succ_of_right_sq_zero {R : Type*} [CommSemiring R] (a b : R) (hb : b*b=0) (n : ℕ) :
    (a+b)^(n+1)=a^(n+1)+(n+1:ℕ) • (a^n*b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a+b),ih,pow_succ a]
    simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    calc
      _ = (a^(n+1)*a) + ((n:R)+1+1) * (a^(n+1)*b) +
        ((n:R)+1)*a^n*(b*b) := by rw [pow_succ a n]; ring
      _ = _ := by rw [hb,mul_zero,add_zero]; ring

theorem sum_sq_zero_power_top {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, f i * f i = 0) :
    (∑ i ∈ s, f i)^(s.card+1)=0 ∧ (∑ i ∈ s, f i)^s.card=(s.card.factorial : R) * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let a := ∑ j ∈ s, f j
    have he : ∑ j ∈ insert i s, f j = a + f i := by
      exact (Finset.sum_insert hi).trans (add_comm _ _)
    have ht : a^(s.card+1)=0 ∧ a^s.card=(s.card.factorial : R) * ∏ j ∈ s, f j :=
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hz := h i (Finset.mem_insert_self i s)
    rw [he,Finset.card_insert_of_notMem hi,Finset.prod_insert hi]
    constructor
    · rw [add_pow_succ_of_right_sq_zero a (f i) hz (s.card+1),pow_succ a (s.card+1),ht.1]
      simp
    · rw [add_pow_succ_of_right_sq_zero a (f i) hz s.card,ht.1,ht.2,zero_add,Nat.factorial_succ]
      simp [nsmul_eq_mul,mul_assoc,mul_comm]

theorem rationalEvenPower_add_succ_of_right_sq_zero (X : TopCat.{0}) (a b : rationalCohomology X 2)
    (hb : rationalCupProduct X 2 2 4 rfl b b=0) (n : ℕ) :
    rationalEvenPower X (a+b) (n+1) =
      rationalEvenPower X a (n+1) + (n+1:ℕ) •
        rationalCupProduct X (2*n) 2 (2*(n+1)) (by omega) (rationalEvenPower X a n) b := by
  apply rationalEvenClass_injective X (n+1)
  rw [rationalEvenClass_power,rationalEvenClass_add,rationalEvenClass_add,rationalEvenClass_nsmul,
    rationalEvenClass_power,rationalEvenClass_mul X n 1,rationalEvenClass_power]
  apply add_pow_succ_of_right_sq_zero
  rw [←rationalEvenClass_mul X 1 1,hb,rationalEvenClass_zero]

end Novikov
