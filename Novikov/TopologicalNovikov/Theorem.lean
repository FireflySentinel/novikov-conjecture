module

public import Novikov.TopologicalNovikov.Smooth
public import Novikov.TopologicalNovikov.Filling
public import Novikov.TopologicalNovikov.Comparison
public import Novikov.SymmetricSignatureNaturality
public import Novikov.ClassifyingSupport

@[expose] public section

noncomputable section

open CategoryTheory

namespace Novikov

open PontryaginDef

theorem isRationalPontryagin_of_reverseClosedOrientation {d : ℕ}
    (N : ClosedOrientedManifold.{0} d) (i : ℕ) (a : rationalCohomology N.space (4*(i+1)))
    (h : IsRationalPontryagin (reverseClosedOrientation N) i a) : IsRationalPontryagin N i a := by
  obtain ⟨c, hc, hn, b, hb, C, correction, h⟩ := h
  exact ⟨c, hc, hn, b, hb, ⟨C.U, C.open_U, C.covers, C.charts, C.chart_contains⟩, correction,
    fun s g hg ht => h s g hg ht⟩

theorem isHirzebruchLClass_of_reverseClosedOrientation {d : ℕ}
    (N : ClosedOrientedManifold.{0} d) (i : ℕ) (a : rationalCohomology N.space (4*i))
    (h : IsHirzebruchLClass (reverseClosedOrientation N) i a) : IsHirzebruchLClass N i a := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, fun j => isRationalPontryagin_of_reverseClosedOrientation N j.val _ (hp j), e⟩

theorem cupCharacteristicNumber_eq_of_countable (G : Type) [Group G] [Countable G] (d : ℕ)
    (M M' : ClosedOrientedManifold.{0} d)
    (ψ : ContinuousMap.HomotopyEquiv M'.space M.space)
    (hψ : OrientationPreserving M M' ψ)
    (f : M.space ⟶ classifyingSpace G)
    (i : ℕ) (hi : 4 * i ≤ d) (hi0 : 0 < i)
    (x : rationalCohomology (classifyingSpace G) (d - 4 * i))
    (L : rationalCohomology M.space (4*i)) (L' : rationalCohomology M'.space (4*i))
    (hL : IsHirzebruchLClass M i L) (hL' : IsHirzebruchLClass M' i L') :
    cupCharacteristicNumber M' (TopCat.ofHom ψ.toFun ≫ f) (d - 4 * i) (4 * i)
        (Nat.sub_add_cancel hi) x L' =
      cupCharacteristicNumber M f (d - 4 * i) (4 * i) (Nat.sub_add_cancel hi) x L := by
  have bordant (M : ClosedOrientedManifold.{0} d) (f : M.space ⟶ classifyingSpace G)
      (L : rationalCohomology M.space (4*i)) (hL : IsHirzebruchLClass M i L) :
      ∃ (k : ℕ) (_ : 0 < k) (N : ClosedOrientedManifold.{0} d) (_ : IsSmoothAtlas N)
        (g : N.space ⟶ classifyingSpace G) (LN : rationalCohomology N.space (4*i)),
        IsSmoothHirzebruchLClass N i LN ∧
        complexSymmetricSignature N g = -((k : ℤ) • complexSymmetricSignature M f) ∧
        cupCharacteristicNumber N g (d - 4 * i) (4 * i) (Nat.sub_add_cancel hi) x LN =
          -((k : ℚ) * cupCharacteristicNumber M f (d - 4 * i) (4 * i)
            (Nat.sub_add_cancel hi) x L) := by
    obtain ⟨k, hk, N, hN, g, ⟨W⟩⟩ :=
      exists_smooth_bordant_multiple G d (by omega) M f
    obtain ⟨LN, hLN, -⟩ := isHirzebruchLClass_existsUnique (reverseClosedOrientation N) i
    have hrev : IsSmoothAtlas (reverseClosedOrientation N) := hN
    refine ⟨k, hk, reverseClosedOrientation N, hrev, g, LN,
      isSmoothHirzebruchLClass_of_isHirzebruchLClass _ hrev i LN hLN, ?_, ?_⟩
    · exact eq_neg_of_add_eq_zero_right
        (nsmul_complexSymmetricSignature_add_eq_zero_of_filling M N f g W)
    · have hLN' := isHirzebruchLClass_of_reverseClosedOrientation N i LN hLN
      have h := W.sum_cupCharacteristicNumber_eq_zero i hi x
        (fun j => match j with
          | Sum.inl _ => L
          | Sum.inr _ => LN)
        (fun j => match j with
          | Sum.inl _ => hL
          | Sum.inr _ => hLN')
      rw [Fintype.sum_sum_type] at h
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_unit, one_smul, Int.cast_one, one_mul, Int.cast_neg, neg_mul,
        nsmul_eq_mul] at h
      have hr : cupCharacteristicNumber (reverseClosedOrientation N) g (d - 4 * i) (4 * i)
          (Nat.sub_add_cancel hi) x LN =
          -cupCharacteristicNumber N g (d - 4 * i) (4 * i) (Nat.sub_add_cancel hi) x LN := by
        unfold cupCharacteristicNumber
        rw [reverseClosedOrientation_rationalFundamentalClass]
        exact map_neg _ _
      rw [hr]
      exact congrArg Neg.neg (eq_of_add_neg_eq_zero h).symm
  obtain ⟨k, hk, N, hN, g, LN, hLN, hσ, hc⟩ := bordant M f L hL
  obtain ⟨k', hk', N', hN', g', LN', hLN', hσ', hc'⟩ :=
    bordant M' (TopCat.ofHom ψ.toFun ≫ f) L' hL'
  have hsig : (k' : ℤ) • complexSymmetricSignatureStableClass N g =
      (k : ℤ) • complexSymmetricSignatureStableClass N' g' := by
    have h : (k' : ℤ) • complexSymmetricSignature N g =
        (k : ℤ) • complexSymmetricSignature N' g' := by
      rw [hσ, hσ', complexSymmetricSignature_natural ψ hψ, smul_neg, smul_neg, smul_comm]
    rw [complexSymmetricSignatureStableClass_eq_hurewicz,
      complexSymmetricSignatureStableClass_eq_hurewicz, ← map_zsmul, ← map_zsmul,
      ← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, h]
  have key := cupCharacteristicNumber_eq_of_stableClass_smul_eq G N N' hN hN' g g' k' k hsig i hi
    hi0 x LN LN' hLN hLN'
  rw [hc, hc'] at key
  have hk0 : (k : ℚ) * (k' : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (Nat.cast_ne_zero.mpr hk'.ne')
  refine mul_left_cancel₀ hk0 ?_
  push_cast at key
  linear_combination key

attribute [-instance] CategoryTheory.catToReflQuiver in
theorem novikov (G : Type) [Group G] (d : ℕ)
    (M M' : ClosedOrientedManifold.{0} d)
    (ψ : ContinuousMap.HomotopyEquiv M'.space M.space)
    (hψ : OrientationPreserving M M' ψ)
    (f : M.space ⟶ classifyingSpace G)
    (i : ℕ) (hi : 4 * i ≤ d)
    (x : rationalCohomology (classifyingSpace G) (d - 4 * i)) :
    (∃! L, IsHirzebruchLClass M i L) ∧
    (∃! L', IsHirzebruchLClass M' i L') ∧
    ∀ L L', IsHirzebruchLClass M i L →
      IsHirzebruchLClass M' i L' →
      cupCharacteristicNumber M' (TopCat.ofHom ψ.toFun ≫ f) (d - 4 * i) (4 * i)
        (Nat.sub_add_cancel hi) x L' =
      cupCharacteristicNumber M f (d - 4 * i) (4 * i)
        (Nat.sub_add_cancel hi) x L := by
  refine ⟨isHirzebruchLClass_existsUnique M i, isHirzebruchLClass_existsUnique M' i,
    fun L L' hL hL' => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · obtain ⟨p, _, e⟩ := hL
    obtain ⟨p', _, e'⟩ := hL'
    exact (novikov_zero_degree G d M M' ψ hψ f x).2.2 L L' ⟨p, fun j => j.elim0, e⟩
      ⟨p', fun j => j.elim0, e'⟩
  have := M.compact
  obtain ⟨H, _, hc, g, hg⟩ := classifyingSpace_map_factors_finitely_generated M.space f
  have : Countable H := hc
  rw [← hg, ← Category.assoc, cupCharacteristicNumber_factor, cupCharacteristicNumber_factor]
  exact cupCharacteristicNumber_eq_of_countable H d M M' ψ hψ g i hi hi0 _ L L' hL hL'

end Novikov
