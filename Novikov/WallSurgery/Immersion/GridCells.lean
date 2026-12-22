module

public import Novikov.WallSurgery.Immersion.CubeCell

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open scoped ContDiff

namespace Novikov.WallSurgery

variable {q p n : ℕ} {s c : ℝ}

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

structure GridFace (q : ℕ) where
  corner : Fin q → ℤ
  free : Finset (Fin q)

def GridFace.dim (σ : GridFace q) : ℕ := σ.free.card

def GridFace.set (s : ℝ) (σ : GridFace q) : Set (𝔼 q) :=
  {y | ∀ j, (j ∈ σ.free → y j ∈ Icc (s * σ.corner j) (s * σ.corner j + s)) ∧
    (j ∉ σ.free → y j = s * σ.corner j)}

def GridFace.inner (s : ℝ) (σ : GridFace q) : Set (𝔼 q) :=
  {y | ∀ j, (j ∈ σ.free → y j ∈ Ioo (s * σ.corner j) (s * σ.corner j + s)) ∧
    (j ∉ σ.free → y j = s * σ.corner j)}

theorem GridFace.inner_subset (σ : GridFace q) : σ.inner s ⊆ σ.set s := fun _ hy j =>
  ⟨fun h => Ioo_subset_Icc_self ((hy j).1 h), (hy j).2⟩

def GridFace.center (s : ℝ) (σ : GridFace q) : 𝔼 q :=
  WithLp.toLp 2 fun j => s * σ.corner j + if j ∈ σ.free then s / 2 else 0

theorem GridFace.center_mem (hs : 0 ≤ s) (σ : GridFace q) : σ.center s ∈ σ.inner s ∨ s = 0 := by
  rcases hs.lt_or_eq with h | h
  · refine Or.inl fun j => ⟨fun hj => ?_, fun hj => ?_⟩
    · change s * σ.corner j + (if j ∈ σ.free then s / 2 else 0) ∈ Ioo _ _
      rw [ite_eq_left hj]
      exact ⟨by linarith, by linarith⟩
    · change s * σ.corner j + (if j ∈ σ.free then s / 2 else 0) = _
      rw [ite_eq_right hj, add_zero]
  · exact Or.inr h.symm

theorem GridFace.isCompact_set (σ : GridFace q) : IsCompact (σ.set s) := by
  have hc : IsClosed (σ.set s) := by
    have h : σ.set s = ⋂ j, {y : 𝔼 q | (j ∈ σ.free → y j ∈ Icc (s * σ.corner j)
        (s * σ.corner j + s)) ∧ (j ∉ σ.free → y j = s * σ.corner j)} := by
      ext y
      simp only [mem_iInter]
      rfl
    rw [h]
    refine isClosed_iInter fun j => ?_
    have hj : Continuous fun y : 𝔼 q => y j := PiLp.continuous_apply 2 _ j
    by_cases hm : j ∈ σ.free
    · simp only [hm, true_implies, not_true_eq_false, false_implies, and_true]
      exact isClosed_Icc.preimage hj
    · simp only [hm, false_implies, true_and, not_false_eq_true, true_implies]
      exact isClosed_eq hj continuous_const
  have hb : Bornology.IsBounded (σ.set s) := by
    refine (isBounded_closedBall (x := (0 : 𝔼 q))
      (r := ∑ j, (|s * σ.corner j| + |s|))).subset fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    have h1 : ∀ j, |y j| ≤ |s * σ.corner j| + |s| := by
      intro j
      by_cases hm : j ∈ σ.free
      · have h2 := (hy j).1 hm
        have h3 := le_abs_self (s * σ.corner j)
        have h4 := neg_abs_le (s * σ.corner j)
        have h5 := le_abs_self s
        have h6 := abs_nonneg s
        exact abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · rw [(hy j).2 hm]
        linarith [abs_nonneg s]
    calc ‖y‖ = ‖∑ j, y j • EuclideanSpace.single j (1 : ℝ)‖ := by
          congr 1
          conv_lhs => rw [← (EuclideanSpace.basisFun (Fin q) ℝ).sum_repr y]
          simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
      _ ≤ ∑ j, ‖y j • EuclideanSpace.single j (1 : ℝ)‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
          exact h1 j
  exact Metric.isCompact_of_isClosed_isBounded hc hb

theorem GridFace.subset_of_mem_inner (hs : 0 < s) {σ τ : GridFace q} {y : 𝔼 q}
    (hσ : y ∈ σ.inner s) (hτ : y ∈ τ.set s) : σ.set s ⊆ τ.set s := by
  intro z hz j
  by_cases hj : j ∈ σ.free
  · have h1 := (hσ j).1 hj
    have h2 : j ∈ τ.free := by
      by_contra h
      have h3 := (hτ j).2 h
      rw [h3] at h1
      have h4 : (σ.corner j : ℝ) < τ.corner j := lt_of_mul_lt_mul_left h1.1 hs.le
      have h5 : (τ.corner j : ℝ) < σ.corner j + 1 :=
        lt_of_mul_lt_mul_left (by rw [mul_add, mul_one]; exact h1.2) hs.le
      have h6 : σ.corner j < τ.corner j := by exact_mod_cast h4
      have h7 : τ.corner j < σ.corner j + 1 := by exact_mod_cast h5
      omega
    have h3 := (hτ j).1 h2
    have h4 : (σ.corner j : ℝ) < τ.corner j + 1 :=
      lt_of_mul_lt_mul_left (by rw [mul_add, mul_one]; exact lt_of_lt_of_le h1.1 h3.2) hs.le
    have h5 : (τ.corner j : ℝ) < σ.corner j + 1 :=
      lt_of_mul_lt_mul_left (by rw [mul_add, mul_one]; exact lt_of_le_of_lt h3.1 h1.2) hs.le
    have h6 : σ.corner j < τ.corner j + 1 := by exact_mod_cast h4
    have h7 : τ.corner j < σ.corner j + 1 := by exact_mod_cast h5
    have h8 : σ.corner j = τ.corner j := by omega
    refine ⟨fun _ => ?_, fun h => absurd h2 h⟩
    rw [← h8]
    exact (hz j).1 hj
  · have h1 := (hσ j).2 hj
    have h2 := (hz j).2 hj
    rw [h2, ← h1]
    exact hτ j

theorem GridFace.dim_le_of_subset (hs : 0 < s) {σ τ : GridFace q} (h : σ.set s ⊆ τ.set s) :
    σ.free ⊆ τ.free := by
  intro j hj
  by_contra hjτ
  have h1 : (WithLp.toLp 2 fun k => s * σ.corner k : 𝔼 q) ∈ σ.set s := fun k =>
    ⟨fun _ => ⟨le_rfl, le_add_of_nonneg_right hs.le⟩, fun _ => rfl⟩
  have h2 : (WithLp.toLp 2 fun k => s * σ.corner k + if k = j then s else 0 : 𝔼 q) ∈ σ.set s := by
    intro k
    refine ⟨fun _ => ?_, fun hk => ?_⟩
    · change s * σ.corner k + (if k = j then s else 0) ∈ Icc _ _
      split_ifs
      · exact ⟨le_add_of_nonneg_right hs.le, le_rfl⟩
      · rw [add_zero]
        exact ⟨le_rfl, le_add_of_nonneg_right hs.le⟩
    · change s * σ.corner k + (if k = j then s else 0) = _
      rw [ite_eq_right (show k ≠ j from fun e => hk (e ▸ hj)), add_zero]
  have h3 : s * σ.corner j = s * τ.corner j := (h h1 j).2 hjτ
  have h4 : s * σ.corner j + (if j = j then s else 0) = s * τ.corner j := (h h2 j).2 hjτ
  rw [ite_eq_left rfl] at h4
  linarith

theorem GridFace.eq_of_subset (hs : 0 < s) {σ τ : GridFace q} (h : σ.set s ⊆ τ.set s)
    (hf : σ.free = τ.free) : σ = τ := by
  obtain ⟨w, S⟩ := σ
  obtain ⟨w', S'⟩ := τ
  obtain rfl : S = S' := hf
  congr
  funext j
  have h1 : (WithLp.toLp 2 fun k => s * w k : 𝔼 q) ∈ (GridFace.mk w S).set s := fun k =>
    ⟨fun _ => ⟨le_rfl, le_add_of_nonneg_right hs.le⟩, fun _ => rfl⟩
  have h2 : (WithLp.toLp 2 fun k => s * w k + if k ∈ S then s else 0 : 𝔼 q) ∈
      (GridFace.mk w S).set s := by
    intro k
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · change s * w k + (if k ∈ S then s else 0) ∈ Icc (s * w k) (s * w k + s)
      rw [ite_eq_left (show k ∈ S from hk)]
      exact ⟨le_add_of_nonneg_right hs.le, le_rfl⟩
    · change s * w k + (if k ∈ S then s else 0) = s * w k
      rw [ite_eq_right (show k ∉ S from hk), add_zero]
  by_cases hj : j ∈ S
  · have h3 : s * w j ∈ Icc (s * w' j) (s * w' j + s) := (h h1 j).1 hj
    have h4 : s * w j + (if j ∈ S then s else 0) ∈ Icc (s * w' j) (s * w' j + s) := (h h2 j).1 hj
    rw [ite_eq_left hj] at h4
    have h5 : s * w j = s * w' j := le_antisymm (by linarith [h4.2]) h3.1
    exact_mod_cast mul_left_cancel₀ hs.ne' h5
  · have h3 : s * w j = s * w' j := (h h1 j).2 hj
    exact_mod_cast mul_left_cancel₀ hs.ne' h3

theorem GridFace.exists_boundary_face (hs : 0 < s) {σ : GridFace q} {y : 𝔼 q} (hy : y ∈ σ.set s)
    (hn : y ∉ σ.inner s) : ∃ τ : GridFace q, y ∈ τ.set s ∧ τ.set s ⊆ σ.set s ∧
      τ.dim < σ.dim := by
  obtain ⟨j, hj, he⟩ : ∃ j ∈ σ.free, y j = s * σ.corner j ∨ y j = s * σ.corner j + s := by
    by_contra h
    push Not at h
    refine hn fun j => ⟨fun hj => ?_, (hy j).2⟩
    have h1 := (hy j).1 hj
    exact ⟨lt_of_le_of_ne h1.1 (h j hj).1.symm, lt_of_le_of_ne h1.2 (h j hj).2⟩
  obtain ⟨d, hd, hyd⟩ : ∃ d : ℤ, (d = 0 ∨ d = 1) ∧ y j = s * (σ.corner j + d : ℤ) := by
    rcases he with he | he
    · exact ⟨0, Or.inl rfl, by rw [he, add_zero]⟩
    · exact ⟨1, Or.inr rfl, by rw [he]; push_cast; ring⟩
  set τ : GridFace q := ⟨update σ.corner j (σ.corner j + d), σ.free.erase j⟩ with hτ
  have hτj : τ.corner j = σ.corner j + d := update_self _ _ _
  have hτk : ∀ k, k ≠ j → τ.corner k = σ.corner k := fun k hk => update_of_ne hk _ _
  have hτm : ∀ k, k ∈ τ.free ↔ k ≠ j ∧ k ∈ σ.free := fun k => Finset.mem_erase
  refine ⟨τ, fun k => ?_, fun z hz k => ?_, Finset.card_erase_lt_of_mem hj⟩
  · rcases eq_or_ne k j with rfl | hk
    · refine ⟨fun h => absurd rfl ((hτm _).1 h).1, fun _ => ?_⟩
      rw [hτj]
      exact hyd
    · rw [hτm, hτk k hk]
      exact ⟨fun h => (hy k).1 h.2, fun h => (hy k).2 fun h' => h ⟨hk, h'⟩⟩
  · rcases eq_or_ne k j with rfl | hk
    · refine ⟨fun _ => ?_, fun h => absurd hj h⟩
      have h1 := (hz k).2 fun h => ((hτm _).1 h).1 rfl
      rw [hτj] at h1
      rw [h1]
      push_cast
      rcases hd with rfl | rfl
      · push_cast
        exact ⟨by linarith, by linarith⟩
      · push_cast
        exact ⟨by linarith, by linarith⟩
    · have h1 := hz k
      rw [hτm, hτk k hk] at h1
      exact ⟨fun h => h1.1 ⟨hk, h⟩, fun h => h1.2 fun h' => h h'.2⟩

theorem finite_gridFace (hs : 0 < s) (R : ℝ) :
    {σ : GridFace q | σ.set s ⊆ closedBall 0 R}.Finite := by
  set N : ℤ := ⌈R / s⌉ with hN
  have h : {σ : GridFace q | σ.set s ⊆ closedBall 0 R} ⊆
      (fun w : (Fin q → ℤ) × Finset (Fin q) => GridFace.mk w.1 w.2) ''
        ((Set.univ.pi fun _ => Icc (-N) N) ×ˢ univ) := by
    intro σ hσ
    refine ⟨(σ.corner, σ.free), ⟨fun j _ => ?_, mem_univ _⟩, rfl⟩
    have h1 : (WithLp.toLp 2 fun k => s * σ.corner k : 𝔼 q) ∈ σ.set s := fun k =>
      ⟨fun _ => ⟨le_rfl, le_add_of_nonneg_right hs.le⟩, fun _ => rfl⟩
    have h2 := mem_closedBall_zero_iff.1 (hσ h1)
    have h3 : |s * σ.corner j| ≤ R := by
      refine le_trans ?_ h2
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (WithLp.toLp 2 fun k => s * σ.corner k : 𝔼 q) j
    rw [abs_mul, abs_of_pos hs] at h3
    have h4 : |(σ.corner j : ℝ)| ≤ R / s := by
      rw [le_div_iff₀ hs, mul_comm]
      exact h3
    have h5 := abs_le.1 (h4.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩
  exact (((Set.Finite.pi fun _ => finite_Icc _ _).prod finite_univ).image _).subset h

theorem exists_faceEquiv (hqp : q + p = n) (S : Finset (Fin q)) :
    ∃ r : Fin q ⊕ Fin p ≃ Fin n, (∀ j, (r (Sum.inl j) : ℕ) < S.card ↔ j ∈ S) ∧
      ∀ k, ¬(r (Sum.inr k) : ℕ) < S.card := by
  classical
  have hS : S.card ≤ q := (Finset.card_le_univ S).trans_eq (Fintype.card_fin q)
  have h1 : Fintype.card {j // j ∈ S} = S.card := Fintype.card_coe S
  have h2 : Fintype.card ({j // j ∉ S} ⊕ Fin p) = n - S.card := by
    rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin, h1]
    omega
  set r : Fin q ⊕ Fin p ≃ Fin n :=
    ((Equiv.sumCompl (· ∈ S)).symm.sumCongr (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans
        (((Fintype.equivFinOfCardEq h1).sumCongr (Fintype.equivFinOfCardEq h2)).trans
          (finSumFinEquiv.trans (finCongr (by omega))))) with hr
  have hl : ∀ j, (h : j ∈ S) → (r (Sum.inl j) : ℕ) < S.card := by
    intro j h
    have e : (Equiv.sumCompl (· ∈ S)).symm j = Sum.inl ⟨j, h⟩ := Equiv.sumCompl_symm_apply_of_pos h
    simp only [hr, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, e,
      Equiv.sumAssoc_apply_inl_inl, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd]
    exact Fin.isLt _
  have hn : ∀ j, j ∉ S → ¬(r (Sum.inl j) : ℕ) < S.card := by
    intro j h
    have e : (Equiv.sumCompl (· ∈ S)).symm j = Sum.inr ⟨j, h⟩ := Equiv.sumCompl_symm_apply_of_neg h
    simp only [hr, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, e,
      Equiv.sumAssoc_apply_inl_inr, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd]
    omega
  refine ⟨r, fun j => ⟨fun h => by_contra fun hj => hn j hj h, hl j⟩, fun k => ?_⟩
  simp only [hr, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
    Equiv.sumAssoc_apply_inr, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
    Fin.val_natAdd]
  omega

structure FaceChart (s c : ℝ) (m : ℕ) (σ : GridFace q) (p n : ℕ) (hin : σ.dim ≤ n) where
  toFun : 𝔼 n → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)
  inv : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p) → 𝔼 n
  contDiff : ContDiff ℝ ∞ toFun
  contDiff_inv : ContDiff ℝ ∞ inv
  left_inv : LeftInverse inv toFun
  right_inv : RightInverse inv toFun
  core : ∀ x ∈ toFun '' roundCore σ.dim n, x.2 = 0 ∧ x.1 ∈ σ.inner s
  onPlane : ∀ y ∈ σ.set s, ∃ u : 𝔼 σ.dim, toFun (coordinateInclusion σ.dim n u) = (y, 0) ∧
    (1 < ‖u‖ → y ∈ σ.set s) ∧ (1 < ‖u‖ ∨ coordinateInclusion σ.dim n u ∈ roundCore σ.dim n)
  boundary : ∀ x, x ∈ toFun '' roundRim σ.dim n ∨
    (x.2 = 0 ∧ x.1 ∈ σ.set s ∧ x ∉ toFun '' roundCore σ.dim n) →
    ∃ z : 𝔼 q, z ∈ σ.set s ∧ z ∉ σ.inner s ∧ dist x (z, 0) ≤ s / 2 * (1 - c / (1 + (1 - c)))

theorem exists_faceChart (hqp : q + p = n) {s c : ℝ} (hs : 0 < s) (hc : 1 / 2 ≤ c) (hc1 : c < 1)
    {B : ℝ} (hB : ∀ t, 0 ≤ t → cubeStep t + t * deriv cubeStep t ≤ B) (hcB : (1 - c) * B < 1)
    (σ : GridFace q) (hin : σ.dim ≤ n) {m : ℕ}
    (hm : (σ.dim : ℝ) ≤ (1 + (1 - c)) ^ (2 * (m + 1))) :
    Nonempty (FaceChart s c m σ p n hin) := by
  classical
  have hc0 : 0 < c := by linarith
  set i := σ.dim with hi
  obtain ⟨r, hrl, hrr⟩ := exists_faceEquiv hqp σ.free
  set J₀ : 𝔼 n ≃ₗ[ℝ] 𝔽 :=
    { toFun := fun u => (WithLp.toLp 2 fun j => u (r (Sum.inl j)),
        WithLp.toLp 2 fun k => u (r (Sum.inr k)))
      invFun := fun x => WithLp.toLp 2 fun a => Sum.elim x.1 x.2 (r.symm a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun u => PiLp.ext fun a => by
        change Sum.elim (fun j => u (r (Sum.inl j))) (fun k => u (r (Sum.inr k))) (r.symm a) = u a
        conv_rhs => rw [← r.apply_symm_apply a]
        rcases r.symm a with j | k <;> rfl
      right_inv := fun x => Prod.ext (PiLp.ext fun j => by
          change Sum.elim x.1 x.2 (r.symm (r (Sum.inl j))) = x.1 j
          rw [r.symm_apply_apply, Sum.elim_inl]) (PiLp.ext fun k => by
          change Sum.elim x.1 x.2 (r.symm (r (Sum.inr k))) = x.2 k
          rw [r.symm_apply_apply, Sum.elim_inr]) } with hJ₀
  set J : 𝔼 n ≃L[ℝ] 𝔽 := J₀.toContinuousLinearEquiv with hJ
  obtain ⟨g, hg, hgf, hfg⟩ := exists_contDiff_inverse (contDiff_cubeMap (i := i) (m := m) (c := c))
    ⟨injective_cubeMap hc0 hc1.le hB hcB, surjective_cubeMap hc0⟩
    (injective_fderiv_cubeMap hc0 hc1.le hB hcB)
  set π := prCoords hin with hπ
  set ι := coordinateInclusion i n with hι
  set N := cellNormal i n hin with hN
  have hπι : ∀ y, π (ι y) = y := prCoords_coordinateInclusion hin
  have hNι : ∀ y, N (ι y) = 0 := cellNormal_coordinateInclusion hin
  have hsplit : ∀ x, ι (π x) + N x = x := add_cellNormal hin
  have hπN : ∀ x, π (N x) = 0 := by
    intro x
    have h := congrArg π (hsplit x)
    rw [map_add, hπι] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hNN : ∀ x, N (N x) = N x := by
    intro x
    have h := hsplit (N x)
    rwa [hπN, map_zero, zero_add] at h
  set G : 𝔼 n → 𝔼 n := fun u => ι (cubeMap m c (π u)) + N u with hG
  set Gi : 𝔼 n → 𝔼 n := fun v => ι (g (π v)) + N v with hGi
  have hGc : ContDiff ℝ ∞ G :=
    (ι.contDiff.comp (contDiff_cubeMap.comp π.contDiff)).add N.contDiff
  have hGic : ContDiff ℝ ∞ Gi := (ι.contDiff.comp (hg.comp π.contDiff)).add N.contDiff
  have hGl : LeftInverse Gi G := by
    intro u
    have h1 : π (G u) = cubeMap m c (π u) := by
      change π (ι _ + N u) = _
      rw [map_add, hπι, hπN, add_zero]
    have h2 : N (G u) = N u := by
      change N (ι _ + N u) = _
      rw [map_add, hNι, hNN, zero_add]
    change ι (g (π (G u))) + N (G u) = u
    rw [h1, h2, hgf, hsplit]
  have hGr : RightInverse Gi G := by
    intro v
    have h1 : π (Gi v) = g (π v) := by
      change π (ι _ + N v) = _
      rw [map_add, hπι, hπN, add_zero]
    have h2 : N (Gi v) = N v := by
      change N (ι _ + N v) = _
      rw [map_add, hNι, hNN, zero_add]
    change ι (cubeMap m c (π (Gi v))) + N (Gi v) = v
    rw [h1, h2, hfg, hsplit]
  set cent : 𝔽 := (σ.center s, 0) with hcent
  set Θ : 𝔼 n → 𝔽 := fun u => cent + (s / 2) • J (G u) with hΘ
  set Θi : 𝔽 → 𝔼 n := fun x => Gi (J.symm ((2 / s) • (x - cent))) with hΘi
  have h2s : (2 / s) * (s / 2) = 1 := by field_simp
  have hΘl : LeftInverse Θi Θ := by
    intro u
    change Gi (J.symm ((2 / s) • (cent + (s / 2) • J (G u) - cent))) = u
    rw [add_sub_cancel_left, smul_smul, h2s, one_smul, J.symm_apply_apply, hGl]
  have hΘr : RightInverse Θi Θ := by
    intro x
    change cent + (s / 2) • J (G (Gi (J.symm ((2 / s) • (x - cent))))) = x
    rw [hGr, J.apply_symm_apply, smul_smul, mul_comm, h2s, one_smul, add_sub_cancel]
  have hJι1 : ∀ (z : 𝔼 i) (j : Fin q), (J (ι z)).1 j =
      if h : (r (Sum.inl j) : ℕ) < i then z ⟨r (Sum.inl j), h⟩ else 0 := fun _ _ => rfl
  have hJι2 : ∀ (z : 𝔼 i), (J (ι z)).2 = 0 := by
    intro z
    refine PiLp.ext fun k => ?_
    change (if h : (r (Sum.inr k) : ℕ) < i then z ⟨r (Sum.inr k), h⟩ else 0) = 0
    exact dite_eq_right (hrr k)
  have hΘι : ∀ y : 𝔼 i, Θ (ι y) = cent + (s / 2) • J (ι (cubeMap m c y)) := by
    intro y
    change cent + (s / 2) • J (ι (cubeMap m c (π (ι y))) + N (ι y)) = _
    rw [hπι, hNι, add_zero]
  set pt : 𝔼 i → 𝔼 q := fun z => (cent + (s / 2) • J (ι z)).1 with hpt
  have hpt2 : ∀ z : 𝔼 i, (cent + (s / 2) • J (ι z)).2 = 0 := by
    intro z
    change (0 : EuclideanSpace ℝ (Fin p)) + (s / 2) • (J (ι z)).2 = 0
    rw [hJι2, smul_zero, add_zero]
  have hptc : ∀ (z : 𝔼 i) (j : Fin q), pt z j = (s * σ.corner j + if j ∈ σ.free then s / 2 else 0)
      + s / 2 * (J (ι z)).1 j := fun _ _ => rfl
  have hptm : ∀ (z : 𝔼 i) (j : Fin q) (h : j ∈ σ.free), pt z j =
      s * σ.corner j + s / 2 + s / 2 * z ⟨r (Sum.inl j), (hrl j).2 h⟩ := by
    intro z j h
    rw [hptc, ite_eq_left h, hJι1, dite_eq_left (show (r (Sum.inl j) : ℕ) < i from (hrl j).2 h)]
  have hptn : ∀ (z : 𝔼 i) (j : Fin q), j ∉ σ.free → pt z j = s * σ.corner j := by
    intro z j h
    rw [hptc, ite_eq_right h, hJι1,
      dite_eq_right (show ¬(r (Sum.inl j) : ℕ) < i from fun h' => h ((hrl j).1 h')), mul_zero, add_zero,
      add_zero]
  have hbd : ∀ z : 𝔼 i, (∀ k, |z k| ≤ 1) → pt z ∈ σ.set s := by
    intro z hz j
    refine ⟨fun h => ?_, hptn z j⟩
    rw [hptm z j h]
    have h1 := abs_le.1 (hz ⟨r (Sum.inl j), (hrl j).2 h⟩)
    exact ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩
  have hin' : ∀ z : 𝔼 i, (∀ k, |z k| < 1) → pt z ∈ σ.inner s := by
    intro z hz j
    refine ⟨fun h => ?_, hptn z j⟩
    rw [hptm z j h]
    have h1 := abs_lt.1 (hz ⟨r (Sum.inl j), (hrl j).2 h⟩)
    exact ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩
  have hsurj : ∀ y ∈ σ.set s, ∃ z : 𝔼 i, (∀ k, |z k| ≤ 1) ∧ pt z = y := by
    intro y hy
    have hk : ∀ k : Fin i, ∃ j ∈ σ.free, (r (Sum.inl j) : ℕ) = k := by
      intro k
      have h1 : (k : ℕ) < n := lt_of_lt_of_le k.2 hin
      rcases h : r.symm ⟨k, h1⟩ with j | l
      · have h2 : r (Sum.inl j) = ⟨k, h1⟩ := by rw [← h, r.apply_symm_apply]
        refine ⟨j, (hrl j).1 ?_, by rw [h2]⟩
        rw [h2]
        exact k.2
      · have h2 : r (Sum.inr l) = ⟨k, h1⟩ := by rw [← h, r.apply_symm_apply]
        refine absurd ?_ (hrr l)
        rw [h2]
        exact k.2
    choose j hj hjk using hk
    set z : 𝔼 i := WithLp.toLp 2 fun k => (2 / s) * (y (j k) - s * σ.corner (j k) - s / 2) with hz
    refine ⟨z, fun k => ?_, PiLp.ext fun a => ?_⟩
    · have h1 := (hy (j k)).1 (hj k)
      change |(2 / s) * (y (j k) - s * σ.corner (j k) - s / 2)| ≤ 1
      rw [abs_mul, abs_of_pos (div_pos two_pos hs), div_mul_eq_mul_div, div_le_one hs]
      have h2 : |y (j k) - s * σ.corner (j k) - s / 2| ≤ s / 2 :=
        abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
      linarith
    by_cases ha : a ∈ σ.free
    · rw [hptm z a ha]
      have h1 : j ⟨r (Sum.inl a), (hrl a).2 ha⟩ = a := by
        have h2 := hjk ⟨r (Sum.inl a), (hrl a).2 ha⟩
        exact Sum.inl_injective (r.injective (Fin.ext h2))
      change s * σ.corner a + s / 2 + s / 2 * ((2 / s) * (y (j _) - s * σ.corner (j _) - s / 2)) = _
      rw [h1]
      field_simp
      ring
    · rw [hptn z a ha, (hy a).2 ha]
  have hcube : ∀ y : 𝔼 i, ‖y‖ ≤ 1 → powerNorm m (cubeMap m c y) ≤ c := fun y hy =>
    powerNorm_cubeMap_le hc hc1.le hy
  have hcore : roundCore i n ⊆ (fun u => u) '' roundCore i n := by rw [image_id']
  have hcim : ∀ x ∈ Θ '' roundCore i n, ∃ y : 𝔼 i, ‖y‖ ≤ 1 ∧
      x = cent + (s / 2) • J (ι (cubeMap m c y)) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, mem_closedBall_zero_iff.1 hy, hΘι y⟩
  have hcoord : ∀ y : 𝔼 i, ‖y‖ ≤ 1 → ∀ k, |cubeMap m c y k| < 1 := fun y hy k =>
    lt_of_le_of_lt ((abs_le_powerNorm (m := m) _ k).trans (hcube y hy)) hc1
  set r' : ℝ := 1 + (1 - c) with hr'
  have hr'0 : 0 < r' := by linarith
  have hnear : ∀ z : 𝔼 i, (∀ k, |z k| ≤ 1) → c ≤ powerNorm m z →
      ∃ w : 𝔼 q, w ∈ σ.set s ∧ w ∉ σ.inner s ∧
        dist (cent + (s / 2) • J (ι z)) (w, 0) ≤ s / 2 * (1 - c / r') := by
    intro z hz hzc
    obtain ⟨k, hk⟩ := exists_coord_ge hc0 hr'0 hm hzc
    obtain ⟨e, he, hez⟩ : ∃ e : ℝ, |e| = 1 ∧ |e - z k| ≤ 1 - c / r' := by
      have h1 := abs_le.1 (hz k)
      rcases le_total 0 (z k) with h | h
      · rw [abs_of_nonneg h] at hk
        exact ⟨1, abs_one, by rw [abs_of_nonneg (by linarith [h1.2])]; linarith⟩
      · rw [abs_of_nonpos h] at hk
        refine ⟨-1, by rw [abs_neg, abs_one], ?_⟩
        rw [abs_of_nonpos (by linarith [h1.1])]
        linarith
    set z' : 𝔼 i := z + (e - z k) • EuclideanSpace.single k (1 : ℝ) with hz'
    have hz'k : z' k = e := by
      change z k + (e - z k) * (EuclideanSpace.single k (1 : ℝ) : 𝔼 i) k = e
      rw [PiLp.single_apply, ite_eq_left rfl]
      ring
    have hz'o : ∀ l, l ≠ k → z' l = z l := by
      intro l hl
      change z l + (e - z k) * (EuclideanSpace.single k (1 : ℝ) : 𝔼 i) l = z l
      rw [PiLp.single_apply, ite_eq_right hl, mul_zero, add_zero]
    have hz'1 : ∀ l, |z' l| ≤ 1 := by
      intro l
      rcases eq_or_ne l k with rfl | h
      · rw [hz'k, he]
      · rw [hz'o l h]
        exact hz l
    obtain ⟨a, ha, hak⟩ : ∃ a ∈ σ.free, (r (Sum.inl a) : ℕ) = k := by
      have h1 : (k : ℕ) < n := lt_of_lt_of_le k.2 hin
      rcases h : r.symm ⟨k, h1⟩ with a | l
      · have h2 : r (Sum.inl a) = ⟨k, h1⟩ := by rw [← h, r.apply_symm_apply]
        refine ⟨a, (hrl a).1 ?_, by rw [h2]⟩
        rw [h2]
        exact k.2
      · have h2 : r (Sum.inr l) = ⟨k, h1⟩ := by rw [← h, r.apply_symm_apply]
        refine absurd ?_ (hrr l)
        rw [h2]
        exact k.2
    refine ⟨pt z', hbd z' hz'1, fun hin'' => ?_, ?_⟩
    · have h1 := (hin'' a).1 ha
      rw [hptm z' a ha] at h1
      have h2 : (⟨r (Sum.inl a), (hrl a).2 ha⟩ : Fin i) = k := Fin.ext hak
      rw [h2, hz'k] at h1
      rcases (abs_eq zero_le_one).1 he with h | h
      · rw [h] at h1
        exact lt_irrefl _ (lt_of_eq_of_lt (by ring) h1.2)
      · rw [h] at h1
        exact lt_irrefl _ (lt_of_lt_of_eq h1.1 (by ring))
    · have h1 : (pt z', (0 : EuclideanSpace ℝ (Fin p))) = cent + (s / 2) • J (ι z') :=
        Prod.ext rfl (hpt2 z').symm
      rw [h1, dist_add_left, dist_smul₀, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ s / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have h2 : z' = z + (e - z k) • EuclideanSpace.single k (1 : ℝ) := rfl
      have h3 : J (ι (EuclideanSpace.single k (1 : ℝ))) =
          (EuclideanSpace.single a 1, 0) := by
        refine Prod.ext (PiLp.ext fun j => ?_) (hJι2 _)
        rw [hJι1, PiLp.single_apply]
        by_cases h : (r (Sum.inl j) : ℕ) < i
        · rw [dite_eq_left h, PiLp.single_apply]
          refine ite_congr (propext ⟨fun h4 => ?_, fun h4 => ?_⟩) (fun _ => rfl) fun _ => rfl
          · have h5 := Fin.val_eq_of_eq h4
            exact Sum.inl_injective (r.injective (Fin.ext (h5.trans hak.symm)))
          · exact Fin.ext ((congrArg (fun x => (r (Sum.inl x) : ℕ)) h4).trans hak)
        · rw [dite_eq_right h, ite_eq_right]
          intro h4
          rw [h4] at h
          exact h (hak ▸ k.2)
      rw [dist_comm, dist_eq_norm, h2, map_add, map_add, add_sub_cancel_left, map_smul, map_smul,
        h3, norm_smul, Real.norm_eq_abs]
      refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) hez
      rw [Prod.norm_def, norm_zero, PiLp.norm_single, norm_one]
      exact max_le le_rfl zero_le_one
  refine ⟨⟨Θ, Θi, contDiff_const.add ((J.contDiff.comp hGc).const_smul _),
    hGic.comp (J.symm.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)),
    hΘl, hΘr, fun x hx => ?_, fun y hy => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨y, hy, rfl⟩ := hcim x hx
    exact ⟨hpt2 _, hin' _ (hcoord y hy)⟩
  · obtain ⟨z, hz, hzy⟩ := hsurj y hy
    obtain ⟨u, hu⟩ := (surjective_cubeMap (i := i) (m := m) hc0) z
    refine ⟨u, ?_, fun _ => hy, ?_⟩
    · rw [hΘι, hu]
      exact Prod.ext hzy (hpt2 z)
    · rcases lt_or_ge 1 ‖u‖ with h | h
      · exact Or.inl h
      · exact Or.inr ⟨u, mem_closedBall_zero_iff.2 h, rfl⟩
  · rcases hx with ⟨_, ⟨y, hy, rfl⟩, rfl⟩ | ⟨hx2, hx1, hxn⟩
    · have hy1 := mem_sphere_zero_iff_norm.1 hy
      rw [hΘι]
      exact hnear _ (fun k => (hcoord y hy1.le k).le) (powerNorm_cubeMap_sphere hc hy1).ge
    · obtain ⟨z, hz, hzy⟩ := hsurj x.1 hx1
      have hxz : x = cent + (s / 2) • J (ι z) := Prod.ext hzy.symm (hx2.trans (hpt2 z).symm)
      rw [hxz]
      refine hnear z hz (le_of_not_gt fun h => hxn ?_)
      obtain ⟨u, hu⟩ := (surjective_cubeMap (i := i) (m := m) hc0) z
      have hu1 : ‖u‖ ≤ 1 := le_of_not_gt fun h1 => by
        have h2 := powerNorm_cubeMap_of_one_le (m := m) hc0 h1.le
        rw [hu] at h2
        have h3 : c * 1 < c * ‖u‖ := mul_lt_mul_of_pos_left h1 hc0
        linarith
      refine ⟨ι u, ⟨u, mem_closedBall_zero_iff.2 hu1, rfl⟩, ?_⟩
      rw [hΘι, hu, hxz]

end Novikov.WallSurgery
