module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section

open AddSubgroup Module

namespace Novikov.HomotopySphere.OddSurgery

variable {H H' : Type*} [AddCommGroup H] [AddCommGroup H']

theorem finite_and_card_of_quotient_equiv [Finite H] {x : H} {y : H'}
    (e : H ⧸ zmultiples x ≃+ H' ⧸ zmultiples y) (hy : 0 < addOrderOf y) :
    Finite H' ∧ Nat.card H' = Nat.card (H ⧸ zmultiples x) * addOrderOf y := by
  have : Finite (H' ⧸ zmultiples y) := Finite.of_equiv _ e.toEquiv
  have : Finite (zmultiples y) := finite_zmultiples.2 (addOrderOf_pos_iff.1 hy)
  refine ⟨Finite.of_equiv ((H' ⧸ zmultiples y) × zmultiples y)
    addGroupEquivQuotientProdAddSubgroup.symm, ?_⟩
  rw [card_eq_card_quotient_mul_card_addSubgroup (zmultiples y), Nat.card_zmultiples,
    Nat.card_congr e.toEquiv]

theorem card_eq_card_quotient_mul_addOrderOf (x : H) :
    Nat.card H = Nat.card (H ⧸ zmultiples x) * addOrderOf x := by
  rw [← Nat.card_zmultiples]
  exact card_eq_card_quotient_mul_card_addSubgroup _

theorem card_torsion_lt_of_quotient_equiv [Finite H] {x : H} (hx : x ≠ 0) {y : H'}
    (hy : addOrderOf y = 0) (e : H ⧸ zmultiples x ≃+ H' ⧸ zmultiples y) :
    Nat.card (AddCommGroup.torsion H') < Nat.card H := by
  have : Finite (H' ⧸ zmultiples y) := Finite.of_equiv _ e.toEquiv
  have hinj : Function.Injective
      ((QuotientAddGroup.mk' (zmultiples y)).comp (AddCommGroup.torsion H').subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun t ht => Subtype.ext ?_
    obtain ⟨m, hm⟩ := mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 ht)
    obtain ⟨d, hd, hdt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 t.2
    have h0 : ((d : ℤ) * m) • y = 0 := by
      rw [mul_smul, hm, natCast_zsmul]
      exact hdt
    have hm0 : m = 0 := by
      by_contra hne
      exact addOrderOf_eq_zero_iff.1 hy (isOfFinAddOrder_iff_zsmul_eq_zero.2
        ⟨_, mul_ne_zero (by exact_mod_cast hd.ne') hne, h0⟩)
    exact hm.symm.trans (hm0 ▸ zero_smul ℤ y)
  have h1 := Nat.card_le_card_of_injective _ hinj
  rw [← Nat.card_congr e.toEquiv] at h1
  have h2 : 1 < addOrderOf x := by
    have := addOrderOf_pos x
    have : addOrderOf x ≠ 1 := fun h => hx (AddMonoid.addOrderOf_eq_one_iff.1 h)
    omega
  rw [card_eq_card_quotient_mul_addOrderOf x]
  exact h1.trans_lt (lt_mul_of_one_lt_right Nat.card_pos h2)

theorem finite_and_card_lt_of_quotient_equiv [Finite H] {x : H} {y : H'}
    (e : H ⧸ zmultiples x ≃+ H' ⧸ zmultiples y) (h0 : 0 < addOrderOf y)
    (h : addOrderOf y < addOrderOf x) : Finite H' ∧ Nat.card H' < Nat.card H := by
  obtain ⟨hfin, hcard⟩ := finite_and_card_of_quotient_equiv e h0
  refine ⟨hfin, ?_⟩
  rw [hcard, card_eq_card_quotient_mul_addOrderOf x]
  exact Nat.mul_lt_mul_of_pos_left h Nat.card_pos

theorem card_torsion_eq_card [Finite H] : Nat.card (AddCommGroup.torsion H) = Nat.card H := by
  have h : AddCommGroup.torsion H = ⊤ := by
    rw [eq_top_iff]
    exact fun x _ => isOfFinAddOrder_of_finite x
  rw [h]
  exact Nat.card_congr AddSubgroup.topEquiv.toEquiv

theorem exists_even_abs_lt {l l' : ℤ} (hl : 0 < l) (h : ¬l ∣ l') :
    ∃ j : ℤ, Even j ∧ l' - l * j ≠ 0 ∧ |l' - l * j| < l := by
  have h1 := Int.emod_add_mul_ediv l' (2 * l)
  have hr0 : 0 ≤ l' % (2 * l) := Int.emod_nonneg _ (by omega)
  have hr1 : l' % (2 * l) < 2 * l := Int.emod_lt_of_pos _ (by omega)
  generalize l' / (2 * l) = q at h1
  generalize l' % (2 * l) = r at h1 hr0 hr1
  have hrl : r ≠ l := fun e => h ⟨2 * q + 1, by linear_combination -h1 + e⟩
  have hr : r ≠ 0 := fun e => h ⟨2 * q, by linear_combination -h1 + e⟩
  rcases lt_or_gt_of_ne hrl with hlt | hgt
  · refine ⟨2 * q, even_two_mul q, ?_⟩
    have e : l' - l * (2 * q) = r := by linear_combination -h1
    rw [e, abs_of_nonneg hr0]
    exact ⟨hr, hlt⟩
  · refine ⟨2 * q + 2, ⟨q + 1, by ring⟩, ?_⟩
    have e : l' - l * (2 * q + 2) = r - 2 * l := by linear_combination -h1
    rw [e, abs_of_neg (by omega)]
    omega

theorem exists_even_sub_two_mul {l' : ℤ} (h : 2 ∣ l') :
    ∃ j : ℤ, Even j ∧ (l' - 2 * j = 0 ∨ l' - 2 * j = 2) :=
  ⟨2 * (l' / 4), even_two_mul _, by omega⟩

theorem two_nsmul_eq_zero_of_linking (L : H →+ H →+ AddCircle (1 : ℚ))
    (hsymm : ∀ x y, L x y = L y x) (hnd : ∀ x, (∀ y, L x y = 0) → x = 0)
    (h : ∀ x, L x x = 0) (x : H) : 2 • x = 0 := by
  refine hnd _ fun y => ?_
  have h2 := h (x + y)
  simp only [map_add, AddMonoidHom.add_apply, h x, h y, zero_add, add_zero] at h2
  rw [hsymm y x] at h2
  rw [map_nsmul, AddMonoidHom.nsmul_apply, two_nsmul]
  exact h2

theorem exists_apply_eq_one [AddGroup.FG H] (h : ¬Finite H) :
    ∃ (x : H) (φ : H →+ ℤ), φ x = 1 := by
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod H
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) := by
    classical
    exact Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  match n, f with
  | 0, f => exact (h (Finite.of_equiv _ f.symm.toEquiv)).elim
  | m + 1, f =>
    refine ⟨f.symm (Finsupp.single 0 1, 0),
      (Finsupp.applyAddHom 0).comp ((AddMonoidHom.fst _ _).comp f.toAddMonoidHom), ?_⟩
    simp

section Primitive

variable (φ : H →+ ℤ) (x : H) (hx : φ x = 1)

def kernelProjection : H →+ φ.ker where
  toFun a := ⟨a - φ a • x, by simp [AddMonoidHom.mem_ker, hx]⟩
  map_zero' := by simp
  map_add' a b := by
    ext
    simp only [map_add, add_smul, AddSubgroup.coe_add]
    abel

theorem ker_kernelProjection : (kernelProjection φ x hx).ker = zmultiples x := by
  ext a
  rw [AddMonoidHom.mem_ker, mem_zmultiples_iff, ← ZeroMemClass.coe_eq_zero]
  change a - φ a • x = 0 ↔ _
  rw [sub_eq_zero]
  refine ⟨fun h => ⟨φ a, h.symm⟩, ?_⟩
  rintro ⟨k, rfl⟩
  simp [hx]

def quotientEquivKernel : H ⧸ zmultiples x ≃+ φ.ker :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_kernelProjection φ x hx).symm).trans
    (QuotientAddGroup.quotientKerEquivOfRightInverse (kernelProjection φ x hx) Subtype.val
      fun a => by
        ext
        change (a : H) - φ a • x = a
        rw [show φ a = 0 from a.2, zero_smul, sub_zero])

include hx

theorem card_torsion_quotient_zmultiples :
    Nat.card (AddCommGroup.torsion (H ⧸ zmultiples x)) = Nat.card (AddCommGroup.torsion H) := by
  have hker : ∀ a : AddCommGroup.torsion H, (a : H) ∈ φ.ker := fun a => by
    have h := φ.isOfFinAddOrder a.2
    obtain ⟨d, hd, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
    rw [nsmul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left (by exact_mod_cast hd.ne')
  have e₁ : Nat.card (AddCommGroup.torsion (H ⧸ zmultiples x)) =
      Nat.card (AddCommGroup.torsion φ.ker) := by
    refine Nat.card_congr (Equiv.subtypeEquiv (quotientEquivKernel φ x hx).toEquiv fun a => ?_)
    change IsOfFinAddOrder a ↔ IsOfFinAddOrder (quotientEquivKernel φ x hx a)
    rw [← addOrderOf_pos_iff, ← addOrderOf_pos_iff]
    exact iff_of_eq (congrArg (0 < ·) (addOrderOf_injective
      (quotientEquivKernel φ x hx).toAddMonoidHom (quotientEquivKernel φ x hx).injective a).symm)
  have e₂ : Nat.card (AddCommGroup.torsion φ.ker) = Nat.card (AddCommGroup.torsion H) := by
    refine Nat.card_congr
      { toFun := fun a => ⟨(a.1 : H), φ.ker.subtype.isOfFinAddOrder a.2⟩
        invFun := fun a => ⟨⟨a.1, hker a⟩,
          (AddSubmonoid.isOfFinAddOrder_coe (x := (⟨a.1, hker a⟩ : φ.ker))).1 a.2⟩
        left_inv := fun a => rfl
        right_inv := fun a => rfl }
  exact e₁.trans e₂

theorem finrank_quotient_zmultiples_lt [AddGroup.FG H] :
    finrank ℤ (H ⧸ zmultiples x) < finrank ℤ H := by
  have : Module.Finite ℤ H := Module.Finite.iff_addGroup_fg.2 ‹_›
  have hinj : Function.Injective (LinearMap.toSpanSingleton ℤ H x) := by
    intro a b hab
    have h := congrArg φ hab
    simpa [hx] using h
  have h1 : finrank ℤ (Submodule.span ℤ {x}) = 1 := by
    rw [← LinearMap.range_toSpanSingleton, LinearMap.finrank_range_of_inj hinj, finrank_self]
  have h2 := Submodule.finrank_quotient_add_finrank (Submodule.span ℤ {x})
  have e : (H ⧸ Submodule.span ℤ {x}) ≃+ (H ⧸ zmultiples x) :=
    QuotientAddGroup.quotientAddEquivOfEq (Submodule.span_int_eq_addSubgroupClosure {x} |>.trans
      (zmultiples_eq_closure x).symm)
  have h3 := e.toIntLinearEquiv.finrank_eq
  omega

end Primitive

end Novikov.HomotopySphere.OddSurgery
