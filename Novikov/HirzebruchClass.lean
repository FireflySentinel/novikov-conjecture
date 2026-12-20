module

public import Novikov.CupNaturality
public import Novikov.HirzebruchLPolynomial

@[expose] public section

noncomputable section

open CategoryTheory
open scoped BigOperators

namespace Novikov

universe u

set_option backward.isDefEq.respectTransparency false in
lemma rationalCohomologyUnit_pullback {X Y : TopCat.{u}} (f : X ⟶ Y) :
    rationalCohomologyMap f 0 (rationalCohomologyUnit Y) = rationalCohomologyUnit X := by
  unfold rationalCohomologyUnit
  rw [←rationalCohomologyClass_pullback]
  congr 1
  apply Subtype.ext
  apply simplicialCochainValues_injective (TopCat.toSSet.obj X) 0
  change simplicialCochainValues _ 0 ((rationalCochainPullback f).f 0 (rationalCohomologyUnitCocycle Y).1) =
    simplicialCochainValues _ 0 (rationalCohomologyUnitCocycle X).1
  rw [simplicialCochainValues_pullback]
  change (fun x => simplicialCochainValues _ 0 (simplicialCochainOfValues _ 0 (fun _ => 1)) ((TopCat.toSSet.map f).app _ x)) =
    simplicialCochainValues _ 0 (simplicialCochainOfValues _ 0 (fun _ => 1))
  simp only [simplicialCochainValues_ofValues]

lemma rationalCohomologyMap_cast {X Y : TopCat.{u}} (f : X ⟶ Y) {d e : ℕ} (h : d=e) (a : rationalCohomology Y d) :
    rationalCohomologyMap f e (h ▸ a) = h ▸ rationalCohomologyMap f d a := by subst e; rfl

theorem rationalCohomologyPower_pullback {X Y : TopCat.{u}} (f : X ⟶ Y) (d k : ℕ) (a : rationalCohomology Y d) :
    rationalCohomologyMap f (k*d) (rationalCohomologyPower Y d a k) =
      rationalCohomologyPower X d (rationalCohomologyMap f d a) k := by
  induction k with
  | zero =>
    rw [rationalCohomologyPower,rationalCohomologyPower,rationalCohomologyMap_cast,rationalCohomologyUnit_pullback]
  | succ k ih =>
    rw [rationalCohomologyPower,rationalCupProduct_pullback,ih]
    rfl

theorem characteristicMonomialDegree_finRange (n : ℕ) (d : Fin n →₀ ℕ) :
    characteristicMonomialDegree d (List.finRange n) = 4 * Finsupp.weight (fun i : Fin n => i.val+1) d := by
  classical
  unfold characteristicMonomialDegree
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,Finsupp.weight_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [smul_eq_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
theorem characteristicCupMonomial_pullback {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (p : ∀ i : Fin n, rationalCohomology Y (4*(i.val+1))) (d : Fin n →₀ ℕ) (l : List (Fin n)) :
    rationalCohomologyMap f (characteristicMonomialDegree d l) (characteristicCupMonomial Y p d l) =
      characteristicCupMonomial X (fun i => rationalCohomologyMap f _ (p i)) d l := by
  induction l with
  | nil => exact rationalCohomologyUnit_pullback f
  | cons i l ih =>
    rw [characteristicCupMonomial,rationalCupProduct_pullback,rationalCohomologyPower_pullback,ih]
    rfl


theorem hirzebruchClassFromPontryagin_pullback {X Y : TopCat.{u}} (f : X ⟶ Y) (n k : ℕ)
    (p : ∀ i : Fin n, rationalCohomology Y (4*(i.val+1))) :
    rationalCohomologyMap f (4*k) (hirzebruchClassFromPontryagin Y n k p) =
      hirzebruchClassFromPontryagin X n k (fun i => rationalCohomologyMap f _ (p i)) := by
  unfold hirzebruchClassFromPontryagin characteristicClassOfPolynomial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [map_smul,rationalCohomologyMap_cast,characteristicCupMonomial_pullback]

lemma rationalCupProduct_cast (X : TopCat.{u}) {p q r p' q' r' : ℕ}
    (h : p+q=r) (h' : p'+q'=r') (hp : p=p') (hq : q=q') (hr : r=r')
    (a : rationalCohomology X p) (b : rationalCohomology X q) :
    hr ▸ rationalCupProduct X p q r h a b = rationalCupProduct X p' q' r' h' (hp ▸ a) (hq ▸ b) := by
  subst p'; subst q'; subst r'; rfl

lemma characteristicMonomialDegree_zero {n : ℕ} (l : List (Fin n)) :
    characteristicMonomialDegree (0 : Fin n →₀ ℕ) l = 0 := by
  induction l <;> simp_all [characteristicMonomialDegree]

lemma transport_symm_cancel {α : Type*} {B : α → Type*} {a b : α} (h : a=b) (x : B b) :
    (h ▸ h.symm ▸ x : B b) = x := by cases h; rfl

lemma rationalCohomologyPower_zero (X : TopCat.{u}) (d : ℕ) (a : rationalCohomology X d) :
    (Nat.zero_mul d) ▸ rationalCohomologyPower X d a 0 = rationalCohomologyUnit X := by
  rw [rationalCohomologyPower]
  exact transport_symm_cancel (B := rationalCohomology X) (Nat.zero_mul d) (rationalCohomologyUnit X)

set_option backward.isDefEq.respectTransparency false in
lemma characteristicCupMonomial_zero (X : TopCat.{u}) {n : ℕ}
    (p : ∀ i : Fin n, rationalCohomology X (4*(i.val+1))) (l : List (Fin n)) :
    (characteristicMonomialDegree_zero l) ▸ characteristicCupMonomial X p 0 l = rationalCohomologyUnit X := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (characteristicMonomialDegree_zero (i::l)) ▸
      rationalCupProduct X (0*(4*(i.val+1))) (characteristicMonomialDegree 0 l) (characteristicMonomialDegree 0 (i::l))
        (by simp [characteristicMonomialDegree]) (rationalCohomologyPower X _ (p i) 0) (characteristicCupMonomial X p 0 l) = _
    rw [rationalCupProduct_cast X _ (by norm_num : 0+0=0) (Nat.zero_mul _) (characteristicMonomialDegree_zero l)
      (characteristicMonomialDegree_zero (i::l)),rationalCohomologyPower_zero,ih,rationalCupProduct_unit_right]

theorem characteristicClassOfPolynomial_one (X : TopCat.{u}) (n : ℕ)
    (p : ∀ i : Fin n, rationalCohomology X (4*(i.val+1))) :
    characteristicClassOfPolynomial X n 0 1 (MvPolynomial.isWeightedHomogeneous_one ℚ _) p = rationalCohomologyUnit X := by
  unfold characteristicClassOfPolynomial
  let d : ((1 : MvPolynomial (Fin n) ℚ).support : Finset _) := ⟨0,by simp⟩
  have hu : (Finset.univ : Finset {i // i ∈ (1 : MvPolynomial (Fin n) ℚ).support}) = {d} := by
    ext i
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    apply Subtype.ext
    have h := i.2
    simpa [d] using h
  rw [hu,Finset.sum_singleton]
  rw [show (1 : MvPolynomial (Fin n) ℚ).coeff d.1 = 1 from by simp [d],one_smul]
  exact characteristicCupMonomial_zero X p (List.finRange n)

lemma characteristicClassOfPolynomial_congr (X : TopCat.{u}) (n k : ℕ)
    {P Q : MvPolynomial (Fin n) ℚ} (hP : P.IsWeightedHomogeneous (fun i => i.val+1) k)
    (hQ : Q.IsWeightedHomogeneous (fun i => i.val+1) k) (h : P=Q)
    (p : ∀ i : Fin n, rationalCohomology X (4*(i.val+1))) :
    characteristicClassOfPolynomial X n k P hP p = characteristicClassOfPolynomial X n k Q hQ p := by
  subst Q
  rfl

theorem hirzebruchClassFromPontryagin_zero (X : TopCat.{u}) (n : ℕ)
    (p : ∀ i : Fin n, rationalCohomology X (4*(i.val+1))) :
    hirzebruchClassFromPontryagin X n 0 p = rationalCohomologyUnit X := by
  calc
    _ = characteristicClassOfPolynomial X n 0 1 (MvPolynomial.isWeightedHomogeneous_one ℚ _) p :=
      characteristicClassOfPolynomial_congr X n 0 _ _ (hirzebruchLPolynomial_zero n) p
    _ = _ := characteristicClassOfPolynomial_one X n p

end Novikov
