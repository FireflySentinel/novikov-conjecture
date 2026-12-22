module

public import Novikov.HomotopySphere.EvenSurgery.Arf
public import Novikov.HomotopySphere.EvenSurgery.Forms
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

namespace Novikov.HomotopySphere.EvenSurgery

open Submodule Module

universe u

variable {H : Type u} [AddCommGroup H]

structure IntegralRefinement (B : LinearMap.BilinForm ℤ H) where
  toFun : H → ZMod 2
  isAlt : B.IsAlt
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y + (B x y : ZMod 2)

variable {B : LinearMap.BilinForm ℤ H}

namespace IntegralRefinement

variable (ψ : IntegralRefinement B)

theorem map_zero : ψ.toFun 0 = 0 := by
  have h := ψ.map_add 0 0
  simpa [CharTwo.add_self_eq_zero] using h

theorem map_add_double (x y : H) : ψ.toFun (x + (y + y)) = ψ.toFun x := by
  have h : ψ.toFun (y + y) = 0 := by
    rw [ψ.map_add, ψ.isAlt y, CharTwo.add_self_eq_zero, Int.cast_zero, add_zero]
  rw [ψ.map_add, h, add_zero, _root_.map_add, Int.cast_add, CharTwo.add_self_eq_zero, add_zero]

theorem map_neg (x : H) : ψ.toFun (-x) = ψ.toFun x := by
  rw [← ψ.map_add_double (-x) x, neg_add_cancel_left]

end IntegralRefinement

namespace SymplecticBasis

variable {ι : Type*} [DecidableEq ι] (b : SymplecticBasis B ι)

def arf [Fintype ι] (ψ : IntegralRefinement B) : ZMod 2 :=
  ∑ i, ψ.toFun (b.lam i) * ψ.toFun (b.mu i)

theorem linearIndependent [Fintype ι] : LinearIndependent ℤ (Sum.elim b.lam b.mu) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr] at hc
  have h₁ : ∀ j, c (.inr j) = 0 := by
    intro j
    have h := congrArg (B (b.lam j)) hc
    simpa [map_sum, b.lam_lam, b.lam_mu] using h
  have h₂ : ∀ j, c (.inl j) = 0 := by
    intro j
    have h := congrArg (fun x => B x (b.mu j)) hc
    simpa [map_sum, b.mu_mu, b.lam_mu, h₁] using h
  rintro (j | j)
  exacts [h₂ j, h₁ j]

noncomputable def basis [Fintype ι] : Basis (ι ⊕ ι) ℤ H :=
  Basis.mk b.linearIndependent (by rw [Set.Sum.elim_range, b.span_eq_top])

theorem basis_inl [Fintype ι] (i : ι) : b.basis (.inl i) = b.lam i := by
  rw [basis, Basis.mk_apply, Sum.elim_inl]

theorem basis_inr [Fintype ι] (i : ι) : b.basis (.inr i) = b.mu i := by
  rw [basis, Basis.mk_apply, Sum.elim_inr]

theorem pairing_mu_lam (b : SymplecticBasis B ι) (hB : B.IsAlt) (i j : ι) :
    B (b.mu i) (b.lam j) = -if j = i then 1 else 0 := by
  rw [← hB.neg_eq, b.lam_mu]

end SymplecticBasis

section Reduction

variable {r : ℕ}

def reducedForm (r : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin r ⊕ Fin r → ZMod 2) :=
  ∑ i : Fin r,
    ((LinearMap.mul (ZMod 2) (ZMod 2)).compl₁₂ (LinearMap.proj (.inl i)) (LinearMap.proj (.inr i)) +
      (LinearMap.mul (ZMod 2) (ZMod 2)).compl₁₂ (LinearMap.proj (.inr i))
        (LinearMap.proj (.inl i)))

theorem reducedForm_apply (x y : Fin r ⊕ Fin r → ZMod 2) :
    reducedForm r x y = ∑ i : Fin r, (x (.inl i) * y (.inr i) + x (.inr i) * y (.inl i)) := by
  simp [reducedForm, LinearMap.sum_apply]

theorem isAlt_reducedForm : (reducedForm r).IsAlt := by
  intro x
  rw [reducedForm_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [mul_comm, CharTwo.add_self_eq_zero]

variable (b : SymplecticBasis B (Fin r))

noncomputable def reduce : H →ₗ[ℤ] (Fin r ⊕ Fin r → ZMod 2) :=
  (LinearMap.pi fun k => (Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ b.basis.coord k)

theorem reduce_apply (x : H) (k : Fin r ⊕ Fin r) : reduce b x k = (b.basis.repr x k : ZMod 2) := rfl

noncomputable def liftReduced (v : Fin r ⊕ Fin r → ZMod 2) : H :=
  ∑ k, ((v k).val : ℤ) • b.basis k

theorem pairing_eq (hB : B.IsAlt) (x y : H) : (B x y : ZMod 2) = reducedForm r (reduce b x) (reduce b y) := by
  have key : B x y = ∑ i, (b.basis.repr x (.inl i) * b.basis.repr y (.inr i) -
      b.basis.repr x (.inr i) * b.basis.repr y (.inl i)) := by
    have hl : ∀ j (z : H), B (b.lam j) z = b.basis.repr z (.inr j) := by
      intro j z
      conv_lhs => rw [← b.basis.sum_repr z]
      simp only [Fintype.sum_sum_type, map_add, map_sum, map_smul, b.basis_inl, b.basis_inr,
        b.lam_lam, b.lam_mu, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add, mul_ite,
        mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hm : ∀ j (z : H), B (b.mu j) z = -b.basis.repr z (.inl j) := by
      intro j z
      conv_lhs => rw [← b.basis.sum_repr z]
      simp only [Fintype.sum_sum_type, map_add, map_sum, map_smul, b.basis_inl, b.basis_inr,
        b.pairing_mu_lam hB, b.mu_mu, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero,
        mul_neg, mul_ite, mul_one, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    conv_lhs => rw [← b.basis.sum_repr x]
    simp only [Fintype.sum_sum_type, b.basis_inl, b.basis_inr, map_add, map_sum, map_smul,
      LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hl, hm,
      mul_neg, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    rw [← sub_eq_add_neg]
  rw [key, reducedForm_apply, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, CharTwo.sub_eq_add, reduce_apply, reduce_apply,
      reduce_apply, reduce_apply]

theorem toFun_liftReduced (ψ : IntegralRefinement B) (x : H) :
    ψ.toFun (liftReduced b (reduce b x)) = ψ.toFun x := by
  have h : x = liftReduced b (reduce b x) +
      ((∑ k, (b.basis.repr x k / 2) • b.basis k) +
        (∑ k, (b.basis.repr x k / 2) • b.basis k)) := by
    conv_lhs => rw [← b.basis.sum_repr x]
    rw [liftReduced, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul, ← add_smul, reduce_apply]
    congr 1
    have hv : (((b.basis.repr x k : ZMod 2)).val : ℤ) = b.basis.repr x k % 2 :=
      ZMod.val_intCast _
    omega
  conv_rhs => rw [h]
  rw [ψ.map_add_double]

theorem reduce_surjective : Function.Surjective (reduce b) := by
  intro v
  refine ⟨liftReduced b v, funext fun k => ?_⟩
  rw [reduce_apply, liftReduced, b.basis.repr_sum_self]
  simp

noncomputable def reducedRefinement (ψ : IntegralRefinement B) :
    QuadraticRefinement (reducedForm r) where
  toFun v := ψ.toFun (liftReduced b v)
  isAlt := isAlt_reducedForm
  map_add u v := by
    obtain ⟨x, rfl⟩ := reduce_surjective b u
    obtain ⟨y, rfl⟩ := reduce_surjective b v
    rw [← _root_.map_add, toFun_liftReduced, toFun_liftReduced, toFun_liftReduced, ψ.map_add,
      pairing_eq b ψ.isAlt]

noncomputable def reducedFrame (c : SymplecticBasis B (Fin r)) :
    List ((Fin r ⊕ Fin r → ZMod 2) × (Fin r ⊕ Fin r → ZMod 2)) :=
  List.ofFn fun i => (reduce b (c.lam i), reduce b (c.mu i))

theorem isFrame_reducedFrame (hB : B.IsAlt) (c : SymplecticBasis B (Fin r)) :
    IsFrame (reducedForm r) (reducedFrame b c) := by
  refine ⟨fun p hp => ?_, List.pairwise_ofFn.mpr fun i j hij => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    rw [← pairing_eq b hB, c.lam_mu, ite_eq_left rfl, Int.cast_one]
  · have hml : B (c.mu i) (c.lam j) = 0 := by
      rw [c.pairing_mu_lam hB, ite_eq_right hij.ne', neg_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← pairing_eq b hB]
    · rw [c.lam_lam, Int.cast_zero]
    · rw [c.lam_mu, ite_eq_right hij.ne, Int.cast_zero]
    · rw [hml, Int.cast_zero]
    · rw [c.mu_mu, Int.cast_zero]

theorem frameSpan_reducedFrame (c : SymplecticBasis B (Fin r)) :
    frameSpan (reducedFrame b c) = ⊤ := by
  refine eq_top_iff'.mpr fun v => ?_
  obtain ⟨x, rfl⟩ := reduce_surjective b v
  have hx : x ∈ span ℤ (Set.range c.lam ∪ Set.range c.mu) := by
    rw [c.span_eq_top]
    trivial
  have mem : ∀ i, planeSpan (reduce b (c.lam i), reduce b (c.mu i)) ≤
      frameSpan (reducedFrame b c) := fun i =>
    planeSpan_le_frameSpan (List.mem_ofFn.mpr ⟨i, rfl⟩)
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hy
    · exact mem i (fst_mem_planeSpan (reduce b (c.lam i), reduce b (c.mu i)))
    · exact mem i (snd_mem_planeSpan (reduce b (c.lam i), reduce b (c.mu i)))
  | zero => rw [_root_.map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [_root_.map_add]; exact add_mem hy hz
  | smul a y _ hy => rw [_root_.map_smul]; exact zsmul_mem hy a

theorem arfSum_reducedFrame (ψ : IntegralRefinement B) (c : SymplecticBasis B (Fin r)) :
    arfSum (reducedRefinement b ψ) (reducedFrame b c) = c.arf ψ := by
  rw [arfSum, reducedFrame, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => by
    change ψ.toFun (liftReduced b (reduce b (c.lam i))) *
      ψ.toFun (liftReduced b (reduce b (c.mu i))) = _
    rw [toFun_liftReduced, toFun_liftReduced]

theorem arf_eq_arf (ψ : IntegralRefinement B) (c : SymplecticBasis B (Fin r)) :
    b.arf ψ = c.arf ψ := by
  rw [← arfSum_reducedFrame b ψ b, ← arfSum_reducedFrame b ψ c]
  exact arfSum_eq_of_frameSpan_eq _ (isFrame_reducedFrame b ψ.isAlt b) (isFrame_reducedFrame b ψ.isAlt c)
    (by rw [frameSpan_reducedFrame, frameSpan_reducedFrame])

end Reduction

namespace SymplecticBasis

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

def reindex (b : SymplecticBasis B ι) (e : κ ≃ ι) : SymplecticBasis B κ where
  lam i := b.lam (e i)
  mu i := b.mu (e i)
  lam_lam i j := b.lam_lam _ _
  lam_mu i j := by simp [b.lam_mu, e.injective.eq_iff]
  span_eq_top := by
    have h₁ : Set.range (fun i => b.lam (e i)) = Set.range b.lam := e.surjective.range_comp b.lam
    have h₂ : Set.range (fun i => b.mu (e i)) = Set.range b.mu := e.surjective.range_comp b.mu
    rw [h₁, h₂, b.span_eq_top]
  mu_mu i j := b.mu_mu _ _

theorem arf_reindex [Fintype ι] [Fintype κ] (b : SymplecticBasis B ι) (e : κ ≃ ι)
    (ψ : IntegralRefinement B) : (b.reindex e).arf ψ = b.arf ψ :=
  e.sum_comp fun i => ψ.toFun (b.lam i) * ψ.toFun (b.mu i)

theorem arf_eq [Fintype ι] [Fintype κ] (b : SymplecticBasis B ι) (c : SymplecticBasis B κ)
    (ψ : IntegralRefinement B) : b.arf ψ = c.arf ψ := by
  have h : Fintype.card (ι ⊕ ι) = Fintype.card (κ ⊕ κ) := by
    rw [← finrank_eq_card_basis b.basis, ← finrank_eq_card_basis c.basis]
  rw [Fintype.card_sum, Fintype.card_sum] at h
  let e := Fintype.equivFin ι
  let f := (Fintype.equivFinOfCardEq (show Fintype.card κ = Fintype.card ι by omega))
  rw [← b.arf_reindex e.symm ψ, ← c.arf_reindex f.symm ψ]
  exact arf_eq_arf _ ψ _

def swap (b : SymplecticBasis B ι) (hB : B.IsAlt) (P : ι → Prop) [DecidablePred P] :
    SymplecticBasis B ι where
  lam i := if P i then b.mu i else b.lam i
  mu i := if P i then -b.lam i else b.mu i
  lam_lam i j := by
    by_cases hi : P i <;> by_cases hj : P j <;>
      simp only [hi, hj, ite_true, ite_false, b.lam_lam, b.mu_mu,
        b.pairing_mu_lam hB, b.lam_mu]
    · exact neg_eq_zero.mpr (ite_eq_right fun h : j = i => hj (h ▸ hi))
    · exact ite_eq_right fun h : i = j => hi (h ▸ hj)
  lam_mu i j := by
    by_cases hi : P i <;> by_cases hj : P j <;>
      simp only [hi, hj, ite_true, ite_false, map_neg, b.lam_lam, b.mu_mu,
        b.pairing_mu_lam hB, b.lam_mu, neg_neg, neg_zero]
    · exact if_congr eq_comm rfl rfl
    · exact (ite_eq_right fun h : i = j => hj (h ▸ hi)).symm
    · exact (ite_eq_right fun h : i = j => hi (h ▸ hj)).symm
  mu_mu i j := by
    by_cases hi : P i <;> by_cases hj : P j <;>
      simp only [hi, hj, ite_true, ite_false, map_neg, LinearMap.neg_apply,
        b.lam_lam, b.mu_mu, b.pairing_mu_lam hB, b.lam_mu, neg_neg, neg_zero]
    · exact neg_eq_zero.mpr (ite_eq_right fun h : i = j => hj (h ▸ hi))
    · exact ite_eq_right fun h : j = i => hi (h ▸ hj)
  span_eq_top := by
    refine eq_top_iff.mpr (b.span_eq_top.symm.le.trans (span_le.mpr ?_))
    set S := span ℤ (Set.range (fun i => if P i then b.mu i else b.lam i) ∪
      Set.range fun i => if P i then -b.lam i else b.mu i) with hS
    have h₁ : ∀ i, (if P i then b.mu i else b.lam i) ∈ S := fun i => subset_span (Or.inl ⟨i, rfl⟩)
    have h₂ : ∀ i, (if P i then -b.lam i else b.mu i) ∈ S := fun i => subset_span (Or.inr ⟨i, rfl⟩)
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> have u := h₁ i <;> have v := h₂ i <;>
      by_cases hi : P i <;> simp only [hi, ite_true, ite_false] at u v
    · exact neg_mem_iff.mp v
    · exact u
    · exact u
    · exact v

end SymplecticBasis

section Lemma84

variable {κ ρ : Type*} [DecidableEq κ] [DecidableEq ρ]

def pairChange (b : SymplecticBasis B ((κ ⊕ κ) ⊕ ρ)) (hB : B.IsAlt) :
    SymplecticBasis B ((κ ⊕ κ) ⊕ ρ) where
  lam
    | .inl (.inl i) => b.lam (.inl (.inl i)) + b.lam (.inl (.inr i))
    | .inl (.inr i) => b.mu (.inl (.inl i)) - b.mu (.inl (.inr i))
    | .inr i => b.lam (.inr i)
  mu
    | .inl (.inl i) => b.mu (.inl (.inl i))
    | .inl (.inr i) => b.lam (.inl (.inr i))
    | .inr i => b.mu (.inr i)
  lam_lam := by
    rintro ((i | i) | i) ((j | j) | j) <;>
      simp [b.lam_lam, b.mu_mu, b.lam_mu, b.pairing_mu_lam hB, eq_comm]
  lam_mu := by
    rintro ((i | i) | i) ((j | j) | j) <;>
      simp [b.lam_lam, b.mu_mu, b.lam_mu, b.pairing_mu_lam hB, eq_comm]
  mu_mu := by
    rintro ((i | i) | i) ((j | j) | j) <;>
      simp [b.lam_lam, b.mu_mu, b.lam_mu, b.pairing_mu_lam hB]
  span_eq_top := by
    refine eq_top_iff.mpr (b.span_eq_top.symm.le.trans (span_le.mpr ?_))
    set l : (κ ⊕ κ) ⊕ ρ → H := fun
      | .inl (.inl i) => b.lam (.inl (.inl i)) + b.lam (.inl (.inr i))
      | .inl (.inr i) => b.mu (.inl (.inl i)) - b.mu (.inl (.inr i))
      | .inr i => b.lam (.inr i) with hl
    set m : (κ ⊕ κ) ⊕ ρ → H := fun
      | .inl (.inl i) => b.mu (.inl (.inl i))
      | .inl (.inr i) => b.lam (.inl (.inr i))
      | .inr i => b.mu (.inr i) with hm
    set S := span ℤ (Set.range l ∪ Set.range m)
    have h₁ : ∀ i, l i ∈ S := fun i => subset_span (Or.inl ⟨i, rfl⟩)
    have h₂ : ∀ i, m i ∈ S := fun i => subset_span (Or.inr ⟨i, rfl⟩)
    rintro _ (⟨(i | i) | i, rfl⟩ | ⟨(i | i) | i, rfl⟩)
    · have h := sub_mem (h₁ (.inl (.inl i))) (h₂ (.inl (.inr i)))
      change b.lam (.inl (.inl i)) + b.lam (.inl (.inr i)) - b.lam (.inl (.inr i)) ∈ S at h
      rwa [add_sub_cancel_right] at h
    · exact h₂ (.inl (.inr i))
    · exact h₁ (.inr i)
    · exact h₂ (.inl (.inl i))
    · have h := sub_mem (h₂ (.inl (.inl i))) (h₁ (.inl (.inr i)))
      change b.mu (.inl (.inl i)) - (b.mu (.inl (.inl i)) - b.mu (.inl (.inr i))) ∈ S at h
      rwa [sub_sub_cancel] at h
    · exact h₂ (.inr i)

theorem exists_symplecticBasis_of_arf_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : SymplecticBasis B ι) (ψ : IntegralRefinement B) (h : b.arf ψ = 0) :
    ∃ c : SymplecticBasis B ι, ∀ i, ψ.toFun (c.lam i) = 0 := by
  have hB := ψ.isAlt
  have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  let P : ι → Prop := fun i => ψ.toFun (b.lam i) = 1 ∧ ψ.toFun (b.mu i) = 0
  let b₁ := b.swap hB P
  have hl : ∀ i, b₁.lam i = if P i then b.mu i else b.lam i := fun _ => rfl
  have hm : ∀ i, b₁.mu i = if P i then -b.lam i else b.mu i := fun _ => rfl
  have hprod : b₁.arf ψ = b.arf ψ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : P i
    · rw [hl, hm, ite_eq_left hi, ite_eq_left hi, ψ.map_neg, mul_comm]
    · rw [hl, hm, ite_eq_right hi, ite_eq_right hi]
  have hone : ∀ i, ψ.toFun (b₁.lam i) = 1 → ψ.toFun (b₁.mu i) = 1 := by
    intro i hi
    rw [hl] at hi
    rw [hm]
    by_cases hP : P i
    · rw [ite_eq_left hP] at hi
      exact absurd (hi.symm.trans hP.2) one_ne_zero
    · rw [ite_eq_right hP] at hi ⊢
      exact (two _).resolve_left fun h0 => hP ⟨hi, h0⟩
  let S : Finset ι := Finset.univ.filter fun i => ψ.toFun (b₁.lam i) = 1
  have hcard : (S.card : ZMod 2) = 0 := by
    rw [← h, ← hprod, SymplecticBasis.arf, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : ψ.toFun (b₁.lam i) = 1
    · rw [ite_eq_left hi, hi, hone i hi, one_mul]
    · rw [ite_eq_right hi, (two _).resolve_right hi, zero_mul]
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff_even.mp hcard)
  let e₁ : Fin t ⊕ Fin t ≃ {i // ψ.toFun (b₁.lam i) = 1} :=
    finSumFinEquiv.trans (ht ▸ (S.equivFin.symm.trans
      (Equiv.subtypeEquivRight fun i => by simp [S])))
  let e : (Fin t ⊕ Fin t) ⊕ {i // ¬ψ.toFun (b₁.lam i) = 1} ≃ ι :=
    (e₁.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)
  let b₂ := b₁.reindex e
  refine ⟨(pairChange b₂ hB).reindex e.symm, fun i => ?_⟩
  change ψ.toFun ((pairChange b₂ hB).lam (e.symm i)) = 0
  have hS : ∀ j : Fin t ⊕ Fin t, ψ.toFun (b₂.lam (.inl j)) = 1 ∧ ψ.toFun (b₂.mu (.inl j)) = 1 := by
    intro j
    exact ⟨(e₁ j).2, hone _ (e₁ j).2⟩
  obtain (j | j) | j := e.symm i
  · change ψ.toFun (b₂.lam (.inl (.inl j)) + b₂.lam (.inl (.inr j))) = 0
    rw [ψ.map_add, (hS _).1, (hS _).1, b₂.lam_lam, Int.cast_zero, add_zero,
      CharTwo.add_self_eq_zero]
  · change ψ.toFun (b₂.mu (.inl (.inl j)) - b₂.mu (.inl (.inr j))) = 0
    rw [sub_eq_add_neg, ψ.map_add, ψ.map_neg, (hS _).2, (hS _).2, map_neg, b₂.mu_mu, neg_zero,
      Int.cast_zero, add_zero, CharTwo.add_self_eq_zero]
  · change ψ.toFun (b₁.lam j.1) = 0
    exact (two _).resolve_right j.2

end Lemma84

section Sum

variable {H' : Type*} [AddCommGroup H'] {B' : LinearMap.BilinForm ℤ H'}
  {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

def sumForm (B : LinearMap.BilinForm ℤ H) (B' : LinearMap.BilinForm ℤ H') :
    LinearMap.BilinForm ℤ (H × H') :=
  B.compl₁₂ (LinearMap.fst ℤ H H') (LinearMap.fst ℤ H H') +
    B'.compl₁₂ (LinearMap.snd ℤ H H') (LinearMap.snd ℤ H H')

theorem sumForm_apply (x y : H × H') : sumForm B B' x y = B x.1 y.1 + B' x.2 y.2 := rfl

def IntegralRefinement.sum (ψ : IntegralRefinement B) (ψ' : IntegralRefinement B') :
    IntegralRefinement (sumForm B B') where
  toFun x := ψ.toFun x.1 + ψ'.toFun x.2
  isAlt x := by rw [sumForm_apply, ψ.isAlt, ψ'.isAlt, add_zero]
  map_add x y := by
    rw [Prod.fst_add, Prod.snd_add, ψ.map_add, ψ'.map_add, sumForm_apply, Int.cast_add]
    abel

def SymplecticBasis.sum (b : SymplecticBasis B ι) (b' : SymplecticBasis B' κ) :
    SymplecticBasis (sumForm B B') (ι ⊕ κ) where
  lam := Sum.elim (fun i => (b.lam i, 0)) fun j => (0, b'.lam j)
  mu := Sum.elim (fun i => (b.mu i, 0)) fun j => (0, b'.mu j)
  lam_lam := by
    rintro (i | i) (j | j) <;> simp [sumForm_apply, b.lam_lam, b'.lam_lam]
  lam_mu := by
    rintro (i | i) (j | j) <;> simp [sumForm_apply, b.lam_mu, b'.lam_mu]
  mu_mu := by
    rintro (i | i) (j | j) <;> simp [sumForm_apply, b.mu_mu, b'.mu_mu]
  span_eq_top := by
    set S := span ℤ (Set.range (Sum.elim (fun i => (b.lam i, (0 : H'))) fun j => (0, b'.lam j)) ∪
      Set.range (Sum.elim (fun i => (b.mu i, (0 : H'))) fun j => (0, b'.mu j))) with hS
    have h₁ : (span ℤ (Set.range b.lam ∪ Set.range b.mu)).map (LinearMap.inl ℤ H H') ≤ S := by
      rw [map_span, span_le]
      rintro _ ⟨y, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
      exacts [subset_span (Or.inl ⟨.inl i, rfl⟩), subset_span (Or.inr ⟨.inl i, rfl⟩)]
    have h₂ : (span ℤ (Set.range b'.lam ∪ Set.range b'.mu)).map (LinearMap.inr ℤ H H') ≤ S := by
      rw [map_span, span_le]
      rintro _ ⟨y, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
      exacts [subset_span (Or.inl ⟨.inr i, rfl⟩), subset_span (Or.inr ⟨.inr i, rfl⟩)]
    rw [b.span_eq_top] at h₁
    rw [b'.span_eq_top] at h₂
    refine eq_top_iff.mpr fun x _ => ?_
    have e : x = LinearMap.inl ℤ H H' x.1 + LinearMap.inr ℤ H H' x.2 := by simp
    rw [e]
    exact add_mem (h₁ ⟨x.1, trivial, rfl⟩) (h₂ ⟨x.2, trivial, rfl⟩)

theorem SymplecticBasis.arf_sum [Fintype ι] [Fintype κ] (b : SymplecticBasis B ι)
    (b' : SymplecticBasis B' κ) (ψ : IntegralRefinement B) (ψ' : IntegralRefinement B') :
    (b.sum b').arf (ψ.sum ψ') = b.arf ψ + b'.arf ψ' := by
  rw [SymplecticBasis.arf, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => by
      simp [SymplecticBasis.sum, IntegralRefinement.sum, ψ'.map_zero])
    (Finset.sum_congr rfl fun i _ => by
      simp [SymplecticBasis.sum, IntegralRefinement.sum, ψ.map_zero])

end Sum

end Novikov.HomotopySphere.EvenSurgery
