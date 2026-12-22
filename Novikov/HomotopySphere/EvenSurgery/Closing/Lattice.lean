module

public import Novikov.HomotopySphere.EvenSurgery.Assembly
public import Novikov.TensorSignature

@[expose] public section

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open Submodule Module Function QuadraticMap

universe u v

variable {H : Type u} [AddCommGroup H] [Module.Free ℤ H] [Module.Finite ℤ H]
  {V : Type v} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

omit [Module.Free ℤ H] [Module.Finite ℤ H] in
theorem card_le_finrank_of_orthogonal (B : LinearMap.BilinForm ℤ H) {ι : Type*} [Fintype ι]
    (h : ι → H) (hli : LinearIndependent ℤ h) (ho : ∀ i j, i ≠ j → B (h i) (h j) = 0)
    (s : ℤ) (hs : ∀ i, 0 < s * B (h i) (h i)) :
    ∃ P : Submodule ℤ H, finrank ℤ P = Fintype.card ι ∧
      ∀ x ∈ P, x ≠ 0 → 0 < s * B x x := by
  refine ⟨span ℤ (Set.range h), finrank_span_eq_card hli, fun x hx hx0 => ?_⟩
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hx
  have e : B (∑ i, c i • h i) (∑ i, c i • h i) = ∑ i, c i ^ 2 * B (h i) (h i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
    · rw [map_zsmul, map_zsmul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, pow_two, mul_assoc]
    · intro j _ hj
      rw [map_zsmul, map_zsmul, LinearMap.smul_apply, ho j i hj, smul_zero, smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx0 (Finset.sum_eq_zero fun i _ => by rw [hc i, zero_smul])
  rw [e, Finset.mul_sum]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rw [mul_left_comm]
    exact mul_nonneg (sq_nonneg _) (hs j).le
  · rw [mul_left_comm]
    exact mul_pos (pow_two_pos_of_ne_zero hi) (hs i)

theorem signature_eq_rationalBilinSignature (B : LinearMap.BilinForm ℤ H)
    (C : LinearMap.BilinForm ℚ V) (hC : C.Nondegenerate) (hS : C.IsSymm) (f : H →+ V)
    (hf : ∀ x y, C (f x) (f y) = (B x y : ℚ)) (hrank : finrank ℚ V = finrank ℤ H)
    (hspan : ∀ v, ∃ N : ℕ, 0 < N ∧ ∃ x, f x = N • v) :
    signature B = rationalBilinSignature C hC hS := by
  classical
  let b := Module.finBasis ℤ H
  have htop : ⊤ ≤ span ℚ (Set.range (f ∘ b)) := by
    rintro v -
    obtain ⟨N, hN, x, hx⟩ := hspan v
    have hm : f x ∈ span ℚ (Set.range (f ∘ b)) := by
      have e := congrArg f (b.sum_repr x)
      rw [map_sum] at e
      rw [← e]
      refine sum_mem fun i _ => ?_
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
    have hv : v = (N : ℚ)⁻¹ • f x := by
      rw [hx, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 hN.ne')]
    rw [hv]
    exact smul_mem _ _ hm
  have hli : LinearIndependent ℚ (f ∘ b) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop (by rw [hrank, Fintype.card_fin])
  have hinj : Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
    have h0 : ∑ i, (b.repr x i : ℚ) • (f ∘ b) i = 0 := by
      rw [← hx]
      conv_rhs => rw [← b.sum_repr x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, Int.cast_smul_eq_zsmul, Function.comp_apply]
    have hz := Fintype.linearIndependent_iff.1 hli _ h0
    refine b.repr.injective (Finsupp.ext fun i => ?_)
    rw [map_zero, Finsupp.zero_apply]
    exact_mod_cast hz i
  have hB : B.IsSymm := ⟨fun x y => by
    have h := hS.eq (f x) (f y)
    rw [hf, hf] at h
    exact_mod_cast h⟩
  have hnd : ∀ x, (∀ y, B x y = 0) → x = 0 := by
    intro x hx
    refine hinj ?_
    rw [map_zero]
    refine hC.1 _ fun v => ?_
    obtain ⟨N, hN, y, hy⟩ := hspan v
    have h := hf x y
    rw [hx y, Int.cast_zero, hy, map_nsmul, nsmul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hN.ne')
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨w, hw⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := C) ⟨fun x y => hS.eq x y⟩
  have hw0 : ∀ i, C (w i) (w i) ≠ 0 := fun i =>
    LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate hw hC i
  choose N hN h hh using fun i => hspan (w i)
  have hNq : ∀ i, (0 : ℚ) < N i := fun i => Nat.cast_pos.2 (hN i)
  have hval : ∀ i j, (B (h i) (h j) : ℚ) = (N i : ℚ) * (N j : ℚ) * C (w i) (w j) := by
    intro i j
    rw [← hf, hh, hh, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, map_smul,
      map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have ho : ∀ i j, i ≠ j → B (h i) (h j) = 0 := by
    intro i j hij
    have h0 : C (w i) (w j) = 0 := hw hij
    have h := hval i j
    rw [h0, mul_zero] at h
    exact_mod_cast h
  have hhli : LinearIndependent ℤ h := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have h0 : ∑ j, ((c j : ℚ) * N j) • w j = 0 := by
      have := congrArg f hc
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, hh, mul_smul, Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]
    have := Fintype.linearIndependent_iff.1 w.linearIndependent _ h0 i
    exact_mod_cast (mul_eq_zero.1 this).resolve_right (hNq i).ne'
  have side : ∀ (s : ℤ) (p : Fin (finrank ℚ V) → Prop) [DecidablePred p],
      (∀ i, p i → (0 : ℚ) < s * C (w i) (w i)) →
      ∃ P : Submodule ℤ H, finrank ℤ P = Fintype.card {i // p i} ∧
        ∀ x ∈ P, x ≠ 0 → 0 < s * B x x := by
    intro s p _ hp
    refine card_le_finrank_of_orthogonal B (fun i : {i // p i} => h i.1)
      (hhli.comp _ Subtype.val_injective)
      (fun i j hij => ho _ _ (Subtype.val_injective.ne hij)) s fun i => ?_
    have hpos : (0 : ℚ) < (s : ℚ) * B (h i.1) (h i.1) := by
      rw [hval, mul_left_comm]
      exact mul_pos (mul_pos (hNq _) (hNq _)) (hp _ i.2)
    exact_mod_cast hpos
  obtain ⟨P, hP, hPpos⟩ := side 1 (fun i => 0 < C (w i) (w i)) fun i hi => by
    rwa [Int.cast_one, one_mul]
  obtain ⟨M, hM, hMneg⟩ := side (-1) (fun i => ¬0 < C (w i) (w i)) fun i hi => by
    rw [Int.cast_neg, Int.cast_one, neg_one_mul, neg_pos]
    exact lt_of_le_of_ne (not_lt.1 hi) (hw0 i)
  have le₁ : finrank ℤ P ≤ sigPos B.toQuadraticMap := by
    refine le_sigPos_of_posDef _ (V := P) fun y hy => ?_
    have h := hPpos y y.2 fun h => hy (Subtype.ext h)
    rw [one_mul] at h
    exact h
  have le₂ : finrank ℤ M ≤ sigNeg B.toQuadraticMap := by
    refine le_sigNeg_of_negDef _ (V := M) fun y hy => ?_
    have h := hMneg y y.2 fun h => hy (Subtype.ext h)
    rw [neg_one_mul] at h
    exact h
  have total := sigPos_add_sigNeg_eq_finrank B hB hnd
  have count := Fintype.card_subtype_compl (fun i => 0 < C (w i) (w i))
  have bound := Fintype.card_subtype_le (fun i => 0 < C (w i) (w i))
  rw [Fintype.card_fin] at count bound
  have e₁ : sigPos B.toQuadraticMap = Fintype.card {i // 0 < C (w i) (w i)} := by omega
  have e₂ : sigNeg B.toQuadraticMap = Fintype.card {i // ¬0 < C (w i) (w i)} := by omega
  rw [signature, rationalBilinSignature_orthogonal C hC hS w hw, e₁, e₂,
    Fintype.card_subtype, Fintype.card_subtype, Finset.natCast_card_filter,
    Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_or_gt_of_ne (hw0 i) with hi | hi
  · have hr : (C (w i) (w i) : ℝ) < 0 := by exact_mod_cast hi
    simp only [realSignInteger, not_lt.2 hi.le, not_lt.2 hr.le, hr, ite_true, ite_false,
      not_false_eq_true, zero_sub]
  · have hr : (0 : ℝ) < C (w i) (w i) := by exact_mod_cast hi
    simp only [realSignInteger, hi, hr, ite_true, not_true_eq_false, ite_false, sub_zero]

end Novikov.HomotopySphere.EvenSurgery.Closing
