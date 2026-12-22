module

public import Novikov.WallSurgery.Tori.Basic
public import Novikov.WallSurgery.LGroup.Functor
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall
open Matrix MonoidAlgebra
open scoped Matrix

instance orientedGroupRingCommRing {π : Type*} [CommGroup π] (w : π →* ℤˣ) :
    CommRing (OrientedGroupRing w) :=
  { (inferInstance : Ring (OrientedGroupRing w)) with
    mul_comm := fun x y => mul_comm (G := MonoidAlgebra ℤ π) x y }

abbrev LaurentCoeff (n : ℕ) := OrientedGroupRing (1 : FreeAbelian n →* ℤˣ)

instance laurentCoeffNontrivial (n : ℕ) : Nontrivial (LaurentCoeff n) :=
  inferInstanceAs (Nontrivial (MonoidAlgebra ℤ (FreeAbelian n)))

def freeIncl (n : ℕ) : FreeAbelian n →* FreeAbelian (n + 1) where
  toFun v := .ofAdd (Fin.snoc (α := fun _ => ℤ) v.toAdd 0)
  map_one' := by
    refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
    induction i using Fin.lastCases <;> simp
  map_mul' u v := by
    refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
    induction i using Fin.lastCases <;> simp

def freeInit (n : ℕ) : FreeAbelian (n + 1) →* FreeAbelian n where
  toFun v := .ofAdd (Fin.init (α := fun _ => ℤ) v.toAdd)
  map_one' := rfl
  map_mul' _ _ := rfl

def freeLast (n : ℕ) : FreeAbelian (n + 1) →* Multiplicative ℤ where
  toFun v := .ofAdd (v.toAdd (Fin.last n))
  map_one' := rfl
  map_mul' _ _ := rfl

def freeVar (n : ℕ) : Multiplicative ℤ →* FreeAbelian (n + 1) where
  toFun t := .ofAdd (Pi.single (Fin.last n) t.toAdd)
  map_one' := congrArg Multiplicative.ofAdd (Pi.single_zero _)
  map_mul' s t := congrArg Multiplicative.ofAdd
    (Pi.single_add (f := fun _ : Fin (n + 1) => ℤ) (Fin.last n) s.toAdd t.toAdd)

def freeStabilize {n m : ℕ} (f : FreeAbelian n →* FreeAbelian m) :
    FreeAbelian (n + 1) →* FreeAbelian (m + 1) :=
  (freeIncl m).comp (f.comp (freeInit n)) * (freeVar m).comp (freeLast n)

def untwisted {π π' : Type*} [Group π] [Group π'] (f : π →* π') :
    OrientedHom (1 : π →* ℤˣ) (1 : π' →* ℤˣ) :=
  ⟨f, MonoidHom.one_comp f⟩

def incl (n : ℕ) : LaurentCoeff n →+* LaurentCoeff (n + 1) := (untwisted (freeIncl n)).ringHom

def aug (n : ℕ) : LaurentCoeff (n + 1) →+* LaurentCoeff n := (untwisted (freeInit n)).ringHom

def monomial {n : ℕ} (g : FreeAbelian n) (c : ℤ) : LaurentCoeff n :=
  OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g c)

def zMon (n : ℕ) (j : ℤ) : LaurentCoeff (n + 1) :=
  monomial (freeVar n (.ofAdd j)) 1

theorem snocHom_injective (n : ℕ) (j : ℤ) : Function.Injective fun g : FreeAbelian n =>
    (Multiplicative.ofAdd (Fin.snoc (α := fun _ => ℤ) g.toAdd j) : FreeAbelian (n + 1)) :=
  fun _ _ h => Multiplicative.toAdd.injective
    (Fin.snoc_injective2 (Multiplicative.ofAdd.injective h)).1

def coef (n : ℕ) (j : ℤ) : LaurentCoeff (n + 1) →+ LaurentCoeff n :=
  MonoidAlgebra.comapDomainAddMonoidHom (R := ℤ) _ (snocHom_injective n j)

def HasDegreeGE {n : ℕ} {ι : Type*} (N : ℤ) (v : ι → LaurentCoeff (n + 1)) : Prop :=
  ∀ i, ∀ j < N, coef n j (v i) = 0

def HasDegreeLT {n : ℕ} {ι : Type*} (N : ℤ) (v : ι → LaurentCoeff (n + 1)) : Prop :=
  ∀ i j, N ≤ j → coef n j (v i) = 0

theorem freeLast_freeIncl (n : ℕ) (g : FreeAbelian n) : freeLast n (freeIncl n g) = 1 :=
  congrArg Multiplicative.ofAdd (Fin.snoc_last (α := fun _ => ℤ) 0 g.toAdd)

theorem freeInit_freeIncl (n : ℕ) (g : FreeAbelian n) : freeInit n (freeIncl n g) = g :=
  congrArg Multiplicative.ofAdd (Fin.init_snoc (α := fun _ => ℤ) 0 g.toAdd)

theorem freeLast_freeVar (n : ℕ) (t : Multiplicative ℤ) : freeLast n (freeVar n t) = t :=
  congrArg Multiplicative.ofAdd (Pi.single_eq_same (M := fun _ : Fin (n + 1) => ℤ) _ t.toAdd)

theorem freeInit_freeVar (n : ℕ) (t : Multiplicative ℤ) : freeInit n (freeVar n t) = 1 :=
  congrArg Multiplicative.ofAdd (funext fun i =>
    Pi.single_eq_of_ne (M := fun _ : Fin (n + 1) => ℤ) (Fin.castSucc_lt_last i).ne t.toAdd)

theorem freeStabilize_freeIncl {n m : ℕ} (f : FreeAbelian n →* FreeAbelian m)
    (g : FreeAbelian n) : freeStabilize f (freeIncl n g) = freeIncl m (f g) := by
  change freeIncl m (f (freeInit n (freeIncl n g))) *
    freeVar m (freeLast n (freeIncl n g)) = _
  rw [freeInit_freeIncl, freeLast_freeIncl, map_one, mul_one]

theorem freeStabilize_freeVar {n m : ℕ} (f : FreeAbelian n →* FreeAbelian m)
    (t : Multiplicative ℤ) : freeStabilize f (freeVar n t) = freeVar m t := by
  change freeIncl m (f (freeInit n (freeVar n t))) * freeVar m (freeLast n (freeVar n t)) = _
  rw [freeInit_freeVar, freeLast_freeVar, map_one, map_one, one_mul]

section Monomial

variable {n : ℕ}

@[elab_as_elim]
theorem laurent_induction {p : LaurentCoeff n → Prop} (x : LaurentCoeff n) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (single : ∀ g c, p (monomial g c)) : p x := by
  change MonoidAlgebra ℤ (FreeAbelian n) at x
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single g c => exact single g c

theorem monomial_mul_monomial (g h : FreeAbelian n) (c d : ℤ) :
    monomial g c * monomial h d = monomial (g * h) (c * d) :=
  MonoidAlgebra.single_mul_single g h c d

theorem monomial_one : monomial (1 : FreeAbelian n) 1 = 1 := rfl

theorem star_monomial (g : FreeAbelian n) (c : ℤ) : star (monomial g c) = monomial g⁻¹ c := by
  change OrientedGroupRing.toGroupRing.symm
    (OrientedGroupRing.bar 1 (MonoidAlgebra.single g c)).unop = _
  rw [OrientedGroupRing.bar_single, MulOpposite.unop_op, MonoidHom.one_apply, Units.val_one,
    one_mul]
  rfl

theorem ringHom_monomial {m : ℕ} (f : FreeAbelian n →* FreeAbelian m) (g : FreeAbelian n)
    (c : ℤ) : (untwisted f).ringHom (monomial g c) = monomial (f g) c := by
  change OrientedGroupRing.toGroupRing.symm
    (MonoidAlgebra.mapDomainRingHom ℤ f (MonoidAlgebra.single g c)) = _
  rw [show MonoidAlgebra.mapDomainRingHom ℤ f (MonoidAlgebra.single g c) =
    MonoidAlgebra.single (f g) c from MonoidAlgebra.mapDomain_single]
  rfl

theorem incl_monomial (g : FreeAbelian n) (c : ℤ) :
    incl n (monomial g c) = monomial (freeIncl n g) c :=
  ringHom_monomial _ _ _

theorem aug_monomial (g : FreeAbelian (n + 1)) (c : ℤ) :
    aug n (monomial g c) = monomial (freeInit n g) c :=
  ringHom_monomial _ _ _

theorem aug_incl (a : LaurentCoeff n) : aug n (incl n a) = a := by
  induction a using laurent_induction with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g c => rw [incl_monomial, aug_monomial, freeInit_freeIncl]

theorem incl_injective : Function.Injective (incl n) :=
  Function.LeftInverse.injective (g := aug n) aug_incl

theorem incl_star (a : LaurentCoeff n) : incl n (star a) = star (incl n a) :=
  (untwisted (freeIncl n)).ringHom_star a

theorem zMon_zero : zMon n 0 = 1 := by
  rw [zMon, ofAdd_zero, map_one, monomial_one]

theorem zMon_add (i j : ℤ) : zMon n (i + j) = zMon n i * zMon n j := by
  rw [zMon, zMon, zMon, monomial_mul_monomial, one_mul, ofAdd_add, map_mul]

theorem star_zMon (j : ℤ) : star (zMon n j) = zMon n (-j) := by
  rw [zMon, zMon, star_monomial, ofAdd_neg, map_inv]

theorem zMon_mul_neg (j : ℤ) : zMon n j * zMon n (-j) = 1 := by
  rw [← zMon_add, add_neg_cancel, zMon_zero]

theorem aug_zMon (j : ℤ) : aug n (zMon n j) = 1 := by
  rw [zMon, aug_monomial, freeInit_freeVar, monomial_one]

theorem coeff_coef (j : ℤ) (x : LaurentCoeff (n + 1)) (h : FreeAbelian n) :
    (OrientedGroupRing.toGroupRing (coef n j x)).coeff h =
      (OrientedGroupRing.toGroupRing x).coeff
        (.ofAdd (Fin.snoc (α := fun _ => ℤ) h.toAdd j)) := rfl

theorem coef_monomial (j : ℤ) (g : FreeAbelian (n + 1)) (c : ℤ) :
    coef n j (monomial g c) =
      if g.toAdd (Fin.last n) = j then monomial (freeInit n g) c else 0 := by
  refine OrientedGroupRing.toGroupRing.injective (MonoidAlgebra.ext ?_)
  refine Finsupp.ext fun h => ?_
  rw [coeff_coef]
  change (Finsupp.single g c) _ = _
  split_ifs with hj
  · change _ = (Finsupp.single (freeInit n g) c) h
    have e : (g = .ofAdd (Fin.snoc (α := fun _ => ℤ) h.toAdd j)) ↔ freeInit n g = h := by
      constructor
      · rintro rfl
        exact congrArg Multiplicative.ofAdd (Fin.init_snoc (α := fun _ => ℤ) j h.toAdd)
      · rintro rfl
        subst hj
        exact (congrArg Multiplicative.ofAdd
          (Fin.snoc_init_self (α := fun _ => ℤ) g.toAdd)).symm
    classical
    rw [Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr e rfl rfl
  · refine Finsupp.single_eq_of_ne fun e => hj ?_
    rw [← e]
    exact Fin.snoc_last (α := fun _ => ℤ) j h.toAdd

theorem coef_incl_mul (j : ℤ) (a : LaurentCoeff n) (x : LaurentCoeff (n + 1)) :
    coef n j (incl n a * x) = a * coef n j x := by
  induction a using laurent_induction with
  | zero => rw [map_zero, zero_mul, zero_mul, map_zero]
  | add a b ha hb => rw [map_add, add_mul, add_mul, map_add, ha, hb]
  | single g c =>
    induction x using laurent_induction with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
    | single h d =>
      have hl : (freeIncl n g * h).toAdd (Fin.last n) = h.toAdd (Fin.last n) := by
        change (Fin.snoc (α := fun _ => ℤ) g.toAdd 0 : Fin (n + 1) → ℤ) (Fin.last n) +
          h.toAdd (Fin.last n) = _
        rw [Fin.snoc_last, zero_add]
      rw [incl_monomial, monomial_mul_monomial, coef_monomial, coef_monomial, hl]
      split_ifs
      · rw [monomial_mul_monomial, map_mul, freeInit_freeIncl]
      · rw [mul_zero]

theorem coef_mul_incl (j : ℤ) (a : LaurentCoeff n) (x : LaurentCoeff (n + 1)) :
    coef n j (x * incl n a) = coef n j x * a := by
  rw [mul_comm, coef_incl_mul, mul_comm]

theorem coef_incl (j : ℤ) (a : LaurentCoeff n) :
    coef n j (incl n a) = if j = 0 then a else 0 := by
  induction a using laurent_induction with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    split_ifs
    · rfl
    · rw [add_zero]
  | single g c =>
    have h : (freeIncl n g).toAdd (Fin.last n) = 0 := Fin.snoc_last (α := fun _ => ℤ) 0 g.toAdd
    rw [incl_monomial, coef_monomial, h, freeInit_freeIncl]
    exact if_congr eq_comm rfl rfl

theorem coef_zMon_mul (j m : ℤ) (x : LaurentCoeff (n + 1)) :
    coef n j (zMon n m * x) = coef n (j - m) x := by
  induction x using laurent_induction with
  | zero => rw [mul_zero, map_zero, map_zero]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]
  | single g c =>
    have hl : (freeVar n (.ofAdd m) * g).toAdd (Fin.last n) = m + g.toAdd (Fin.last n) := by
      change (Pi.single (Fin.last n) m : Fin (n + 1) → ℤ) (Fin.last n) +
        g.toAdd (Fin.last n) = _
      rw [Pi.single_eq_same]
    have hi : freeInit n (freeVar n (.ofAdd m) * g) = freeInit n g := by
      rw [map_mul, freeInit_freeVar, one_mul]
    rw [zMon, monomial_mul_monomial, one_mul, coef_monomial, coef_monomial, hl, hi]
    exact if_congr (by omega) rfl rfl

theorem coef_star (j : ℤ) (x : LaurentCoeff (n + 1)) :
    coef n j (star x) = star (coef n (-j) x) := by
  induction x using laurent_induction with
  | zero => rw [star_zero, map_zero, map_zero, star_zero]
  | add x y hx hy => rw [star_add, map_add, map_add, star_add, hx, hy]
  | single g c =>
    have hl : g⁻¹.toAdd (Fin.last n) = -g.toAdd (Fin.last n) := rfl
    rw [star_monomial, coef_monomial, coef_monomial, hl]
    by_cases h : g.toAdd (Fin.last n) = -j
    · rw [ite_eq_left h, ite_eq_left (by omega), star_monomial, map_inv]
    · rw [ite_eq_right h, ite_eq_right (by omega), star_zero]

def zSupport (x : LaurentCoeff (n + 1)) : Finset ℤ :=
  (OrientedGroupRing.toGroupRing x).coeff.support.image fun g => g.toAdd (Fin.last n)

theorem mem_zSupport_of_coef_ne_zero {x : LaurentCoeff (n + 1)} {j : ℤ} (h : coef n j x ≠ 0) :
    j ∈ zSupport x := by
  have h' : OrientedGroupRing.toGroupRing (coef n j x) ≠ 0 := fun e =>
    h (OrientedGroupRing.toGroupRing.injective (e.trans (map_zero _).symm))
  obtain ⟨g, hg⟩ := Finsupp.ne_iff.1 fun e => h' (MonoidAlgebra.coeff_eq_zero.1 e)
  rw [coeff_coef] at hg
  exact Finset.mem_image.2 ⟨_, Finsupp.mem_support_iff.2 hg,
    Fin.snoc_last (α := fun _ => ℤ) j g.toAdd⟩

theorem coef_eq_zero_of_notMem {x : LaurentCoeff (n + 1)} {j : ℤ} (h : j ∉ zSupport x) :
    coef n j x = 0 :=
  not_not.1 fun e => h (mem_zSupport_of_coef_ne_zero e)

theorem laurent_ext {x y : LaurentCoeff (n + 1)} (h : ∀ j, coef n j x = coef n j y) : x = y := by
  refine OrientedGroupRing.toGroupRing.injective (MonoidAlgebra.ext (Finsupp.ext fun g => ?_))
  have e := congrArg (fun z => (OrientedGroupRing.toGroupRing z).coeff (freeInit n g))
    (h (g.toAdd (Fin.last n)))
  simp only [coeff_coef] at e
  have hg : (Multiplicative.ofAdd (Fin.snoc (α := fun _ => ℤ) (freeInit n g).toAdd
      (g.toAdd (Fin.last n))) : FreeAbelian (n + 1)) = g :=
    congrArg Multiplicative.ofAdd (Fin.snoc_init_self (α := fun _ => ℤ) g.toAdd)
  rwa [hg] at e

theorem coef_sum_zMon_mul_incl (S : Finset ℤ) (a : ℤ → LaurentCoeff n) (j : ℤ) :
    coef n j (∑ i ∈ S, zMon n i * incl n (a i)) = if j ∈ S then a j else 0 := by
  have h (i : ℤ) : coef n j (zMon n i * incl n (a i)) = if j = i then a i else 0 := by
    rw [coef_zMon_mul, coef_incl]
    exact if_congr sub_eq_zero rfl rfl
  rw [map_sum, Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_eq]

theorem sum_zMon_mul_incl_coef (x : LaurentCoeff (n + 1)) {S : Finset ℤ} (hS : zSupport x ⊆ S) :
    ∑ j ∈ S, zMon n j * incl n (coef n j x) = x := by
  refine laurent_ext fun j => ?_
  rw [coef_sum_zMon_mul_incl]
  split_ifs with h
  · rfl
  · exact (coef_eq_zero_of_notMem fun e => h (hS e)).symm

theorem coef_mul (m : ℤ) (x y : LaurentCoeff (n + 1)) {S : Finset ℤ} (hS : zSupport y ⊆ S) :
    coef n m (x * y) = ∑ j ∈ S, coef n (m - j) x * coef n j y := by
  conv_lhs => rw [← sum_zMon_mul_incl_coef y hS]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, coef_zMon_mul, coef_mul_incl]

def truncGE (n : ℕ) (N : ℤ) : LaurentCoeff (n + 1) →+ LaurentCoeff (n + 1) where
  toFun x := ∑ j ∈ (zSupport x).filter (N ≤ ·), zMon n j * incl n (coef n j x)
  map_zero' := Finset.sum_eq_zero fun j _ => by rw [map_zero, map_zero, mul_zero]
  map_add' x y := by
    refine laurent_ext fun j => ?_
    have h (z : LaurentCoeff (n + 1)) :
        coef n j (∑ i ∈ (zSupport z).filter (N ≤ ·), zMon n i * incl n (coef n i z)) =
          if N ≤ j then coef n j z else 0 := by
      rw [coef_sum_zMon_mul_incl]
      by_cases hj : N ≤ j
      · rw [ite_eq_left hj]
        split_ifs with hm
        · rfl
        · exact (coef_eq_zero_of_notMem fun e => hm (Finset.mem_filter.2 ⟨e, hj⟩)).symm
      · rw [ite_eq_right hj, ite_eq_right fun e => hj (Finset.mem_filter.1 e).2]
    rw [map_add, h, h, h, map_add]
    split_ifs
    · rfl
    · rw [add_zero]

theorem coef_truncGE (N j : ℤ) (x : LaurentCoeff (n + 1)) :
    coef n j (truncGE n N x) = if N ≤ j then coef n j x else 0 := by
  change coef n j (∑ i ∈ (zSupport x).filter (N ≤ ·), zMon n i * incl n (coef n i x)) = _
  rw [coef_sum_zMon_mul_incl]
  by_cases hj : N ≤ j
  · rw [ite_eq_left hj]
    split_ifs with hm
    · rfl
    · exact (coef_eq_zero_of_notMem fun e => hm (Finset.mem_filter.2 ⟨e, hj⟩)).symm
  · rw [ite_eq_right hj, ite_eq_right fun e => hj (Finset.mem_filter.1 e).2]

end Monomial

section Stabilize

variable {n m : ℕ} (f : FreeAbelian n →* FreeAbelian m)

theorem ringHom_incl (a : LaurentCoeff n) :
    (untwisted (freeStabilize f)).ringHom (incl n a) = incl m ((untwisted f).ringHom a) := by
  induction a using laurent_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g c =>
    rw [incl_monomial, ringHom_monomial, ringHom_monomial, incl_monomial,
      freeStabilize_freeIncl]

theorem ringHom_zMon (j : ℤ) : (untwisted (freeStabilize f)).ringHom (zMon n j) = zMon m j := by
  rw [zMon, ringHom_monomial, freeStabilize_freeVar, zMon]

theorem coef_ringHom (j : ℤ) (x : LaurentCoeff (n + 1)) :
    coef m j ((untwisted (freeStabilize f)).ringHom x) = (untwisted f).ringHom (coef n j x) := by
  have h : (untwisted (freeStabilize f)).ringHom x =
      ∑ i ∈ zSupport x, zMon m i * incl m ((untwisted f).ringHom (coef n i x)) := by
    conv_lhs => rw [← sum_zMon_mul_incl_coef x subset_rfl]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ringHom_zMon, ringHom_incl]
  rw [h, coef_sum_zMon_mul_incl]
  split_ifs with hj
  · rfl
  · rw [coef_eq_zero_of_notMem hj, map_zero]

end Stabilize

end Novikov.WallSurgery.Tori
