module

public import Novikov.HirzebruchNewtonCoefficient
public import Novikov.HirzebruchClass

@[expose] public section

noncomputable section

open CategoryTheory
open scoped BigOperators Classical

namespace Novikov

universe u

lemma rationalCohomologyPower_one (X : TopCat.{u}) (d : ℕ) (a : rationalCohomology X d) :
    (Nat.one_mul d) ▸ rationalCohomologyPower X d a 1 = a := by
  rw [rationalCohomologyPower]
  rw [rationalCupProduct_cast X _ (Nat.zero_add d) (Nat.zero_mul d) rfl (Nat.one_mul d),
    rationalCohomologyPower_zero,rationalCupProduct_unit_left]

lemma rationalCohomologyPower_cast_zero (X : TopCat.{u}) (d k : ℕ) (a : rationalCohomology X d)
    (h : k=0) (e : k*d=0) :
    e ▸ rationalCohomologyPower X d a k = rationalCohomologyUnit X := by
  subst k
  exact rationalCohomologyPower_zero X d a

lemma rationalCohomologyPower_cast_one (X : TopCat.{u}) (d k : ℕ) (a : rationalCohomology X d)
    (h : k=1) (e : k*d=d) :
    e ▸ rationalCohomologyPower X d a k = a := by
  subst k
  exact rationalCohomologyPower_one X d a

lemma rationalCohomologyPower_zero_exp_eq (X : TopCat.{u}) (d k : ℕ) (a b : rationalCohomology X d)
    (h : k=0) : rationalCohomologyPower X d a k = rationalCohomologyPower X d b k := by
  subst k
  rfl

lemma characteristicMonomialDegree_zero_of_list {n : ℕ} (d : Fin n →₀ ℕ) (l : List (Fin n))
    (h : ∀ i ∈ l, d i = 0) : characteristicMonomialDegree d l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi := h i (List.mem_cons_self)
    have hl := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    change d i * (4*(i.val+1)) + characteristicMonomialDegree d l = 0
    rw [hi,hl,zero_mul,zero_add]

set_option backward.isDefEq.respectTransparency false in
lemma characteristicCupMonomial_zero_of_list (X : TopCat.{u}) {n : ℕ}
    (p : ∀ i : Fin n, rationalCohomology X (4*(i.val+1))) (d : Fin n →₀ ℕ) (l : List (Fin n))
    (h : ∀ i ∈ l, d i = 0) :
    (characteristicMonomialDegree_zero_of_list d l h) ▸ characteristicCupMonomial X p d l =
      rationalCohomologyUnit X := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi := h i List.mem_cons_self
    have hl (j : Fin n) (hj : j ∈ l) := h j (List.mem_cons_of_mem _ hj)
    have hi0 : d i * (4*(i.val+1)) = 0 := by rw [hi,zero_mul]
    change (characteristicMonomialDegree_zero_of_list d (i::l) h) ▸
      rationalCupProduct X (d i*(4*(i.val+1))) (characteristicMonomialDegree d l) (characteristicMonomialDegree d (i::l))
        rfl (rationalCohomologyPower X _ (p i) (d i)) (characteristicCupMonomial X p d l) = _
    rw [rationalCupProduct_cast X _ (by norm_num : 0+0=0) hi0 (characteristicMonomialDegree_zero_of_list d l hl)
      (characteristicMonomialDegree_zero_of_list d (i::l) h),ih hl]
    have he : hi0 ▸ rationalCohomologyPower X _ (p i) (d i) = rationalCohomologyUnit X := by
      exact rationalCohomologyPower_cast_zero X _ _ _ hi hi0
    rw [he,rationalCupProduct_unit_right]

lemma characteristicMonomialDegree_single {n : ℕ} (i : Fin n) (l : List (Fin n))
    (hl : l.Nodup) (hi : i ∈ l) :
    characteristicMonomialDegree (Finsupp.single i 1) l = 4*(i.val+1) := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    by_cases hj : j=i
    · subst j
      have h0 : ∀ j ∈ l, (Finsupp.single i 1 : Fin n →₀ ℕ) j = 0 := by
        intro j hj
        rw [Finsupp.single_eq_of_ne]
        exact fun h => (List.nodup_cons.mp hl).1 (h ▸ hj)
      change (Finsupp.single i 1 : Fin n →₀ ℕ) i * (4*(i.val+1)) +
        characteristicMonomialDegree (Finsupp.single i 1) l = 4*(i.val+1)
      rw [Finsupp.single_eq_same,one_mul,characteristicMonomialDegree_zero_of_list _ _ h0,add_zero]
    · have hil : i ∈ l := (List.mem_cons.mp hi).resolve_left (Ne.symm hj)
      change (Finsupp.single i 1 : Fin n →₀ ℕ) j * (4*(j.val+1)) +
        characteristicMonomialDegree (Finsupp.single i 1) l = 4*(i.val+1)
      rw [Finsupp.single_eq_of_ne hj,zero_mul,zero_add,ih (List.nodup_cons.mp hl).2 hil]

set_option backward.isDefEq.respectTransparency false in
lemma characteristicCupMonomial_single (X : TopCat.{u}) {n : ℕ}
    (p : ∀ i : Fin n, rationalCohomology X (4*(i.val+1))) (i : Fin n) (l : List (Fin n))
    (hl : l.Nodup) (hi : i ∈ l) :
    (characteristicMonomialDegree_single i l hl hi) ▸
      characteristicCupMonomial X p (Finsupp.single i 1) l = p i := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    let d : Fin n →₀ ℕ := Finsupp.single i 1
    change (characteristicMonomialDegree_single i (j::l) hl hi) ▸
      rationalCupProduct X (d j*(4*(j.val+1))) (characteristicMonomialDegree d l) (characteristicMonomialDegree d (j::l))
        rfl (rationalCohomologyPower X _ (p j) (d j)) (characteristicCupMonomial X p d l) = _
    by_cases hj : j=i
    · subst j
      have h0 : ∀ j ∈ l, d j = 0 := by
        intro j hj
        change (Finsupp.single i 1 : Fin n →₀ ℕ) j = 0
        rw [Finsupp.single_eq_of_ne]
        exact fun he => (List.nodup_cons.mp hl).1 (he ▸ hj)
      have h1 : d i = 1 := Finsupp.single_eq_same
      have hp : d i * (4*(i.val+1)) = 4*(i.val+1) := by rw [h1,one_mul]
      rw [rationalCupProduct_cast X _ (Nat.add_zero _) hp (characteristicMonomialDegree_zero_of_list d l h0)
        (characteristicMonomialDegree_single i (i::l) hl hi),characteristicCupMonomial_zero_of_list X p d l h0]
      have hh : hp ▸ rationalCohomologyPower X _ (p i) (d i) = p i := by
        exact rationalCohomologyPower_cast_one X _ _ _ h1 hp
      rw [hh,rationalCupProduct_unit_right]
    · have hil : i ∈ l := (List.mem_cons.mp hi).resolve_left (Ne.symm hj)
      have hl' := (List.nodup_cons.mp hl).2
      have h0 : d j = 0 := Finsupp.single_eq_of_ne hj
      have hp : d j * (4*(j.val+1)) = 0 := by rw [h0,zero_mul]
      rw [rationalCupProduct_cast X _ (Nat.zero_add _) hp (characteristicMonomialDegree_single i l hl' hil)
        (characteristicMonomialDegree_single i (j::l) hl hi),ih hl' hil]
      have hh : hp ▸ rationalCohomologyPower X _ (p j) (d j) = rationalCohomologyUnit X := by
        exact rationalCohomologyPower_cast_zero X _ _ _ h0 hp
      rw [hh,rationalCupProduct_unit_left]

lemma characteristicCupMonomial_congr_on_support (X : TopCat.{u}) {n : ℕ}
    (p q : ∀ i : Fin n, rationalCohomology X (4*(i.val+1))) (d : Fin n →₀ ℕ)
    (l : List (Fin n)) (h : ∀ i ∈ d.support, p i=q i) :
    characteristicCupMonomial X p d l = characteristicCupMonomial X q d l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [characteristicCupMonomial,characteristicCupMonomial,ih]
    by_cases hi : d i = 0
    · rw [rationalCohomologyPower_zero_exp_eq X _ _ _ (q i) hi]
    · rw [h i (Finsupp.mem_support_iff.mpr hi)]

set_option backward.isDefEq.respectTransparency false in
theorem hirzebruchClasses_determinePontryagin (X : TopCat.{u}) (n : ℕ)
    (p q : ∀ i : Fin n, rationalCohomology X (4*(i.val+1)))
    (h : ∀ i : Fin n, hirzebruchClassFromPontryagin X n (i.val+1) p =
      hirzebruchClassFromPontryagin X n (i.val+1) q) : ∀ i, p i=q i := by
  have H (k : ℕ) : ∀ (i : Fin n), i.val=k → p i=q i := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      let P := hirzebruchLPolynomial n (i.val+1)
      let hP := hirzebruchLPolynomial_weightedHomogeneous n (i.val+1)
      let d0 : P.support := ⟨Finsupp.single i 1,
        MvPolynomial.mem_support_iff.mpr (hirzebruchLPolynomial_linearCoeff_ne_zero n i)⟩
      let term (r : ∀ i : Fin n, rationalCohomology X (4*(i.val+1))) (d : P.support) :
          rationalCohomology X (4*(i.val+1)) :=
        P.coeff d.1 • (((characteristicMonomialDegree_finRange n d.1).trans
          (congrArg (4*·) (hP (MvPolynomial.mem_support_iff.mp d.2)))) ▸
          characteristicCupMonomial X r d.1 (List.finRange n))
      have hSum : ∑ d : P.support, term p d = ∑ d : P.support, term q d := h i
      have hterm (d : P.support) (hd : d ≠ d0) : term p d = term q d := by
        have hlow := hirzebruchLPolynomial_support_linear_or_lower n i d.1 d.2
        have hlow' : ∀ j ∈ d.1.support, j.val < i.val := hlow.resolve_left (fun he => hd (Subtype.ext he))
        have he (j : Fin n) (hj : j ∈ d.1.support) : p j=q j :=
          ih j.val (hi ▸ hlow' j hj) j rfl
        unfold term
        rw [characteristicCupMonomial_congr_on_support X p q d.1 (List.finRange n) he]
      have hother : ∑ d ∈ (Finset.univ : Finset P.support).erase d0, term p d =
          ∑ d ∈ (Finset.univ : Finset P.support).erase d0, term q d := by
        apply Finset.sum_congr rfl
        intro d hd
        exact hterm d (Finset.mem_erase.mp hd).1
      rw [←Finset.sum_erase_add _ _ (Finset.mem_univ d0),
        ←Finset.sum_erase_add _ _ (Finset.mem_univ d0),hother] at hSum
      have h0 := add_left_cancel hSum
      have hterm0 (r : ∀ i : Fin n, rationalCohomology X (4*(i.val+1))) :
          term r d0 = P.coeff (Finsupp.single i 1) • r i := by
        change P.coeff (Finsupp.single i 1) •
          ((characteristicMonomialDegree_single i (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)) ▸
            characteristicCupMonomial X r (Finsupp.single i 1) (List.finRange n)) = _
        rw [characteristicCupMonomial_single X r i (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)]
      rw [hterm0,hterm0] at h0
      have hne : P.coeff (Finsupp.single i 1) ≠ 0 := hirzebruchLPolynomial_linearCoeff_ne_zero n i
      have he := congrArg (fun c => (P.coeff (Finsupp.single i 1))⁻¹ • c) h0
      simpa [smul_smul,inv_mul_cancel₀ hne] using he
  exact fun i => H i.val i rfl

end Novikov
