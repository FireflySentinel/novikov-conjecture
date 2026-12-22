module

public import Novikov.WallSurgery.Tori.CobordismUnfold

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold closedModel)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal
  (ProjectionBundle StableFraming appendStab liftTo contMDiffAt_liftTo ModelEmbedding Recharted
    toRecharted ofRecharted injective_mfderiv_of_eventually contMDiffAt_interval)

variable {k n : ℕ} (y : StructureRep k n)

def snocVec (h : EuclideanSpace ℝ (Fin k)) (z : ℝ) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => h i) z)

@[simp] theorem snocVec_last (h : EuclideanSpace ℝ (Fin k)) (z : ℝ) :
    snocVec h z (Fin.last k) = z := by
  simp [snocVec]

theorem discX_snocVec (h : EuclideanSpace ℝ (Fin k)) (z : ℝ) : discX (snocVec h z) = h := by
  ext i
  simp [snocVec, discX]

theorem snocVec_discX (w : EuclideanSpace ℝ (Fin (k + 1))) :
    snocVec (discX w) (w (Fin.last k)) = w := by
  refine disc_ext ?_ (snocVec_last _ _)
  rw [discX_snocVec]

theorem norm_sq_snocVec (h : EuclideanSpace ℝ (Fin k)) (z : ℝ) :
    ‖snocVec h z‖ ^ 2 = ‖h‖ ^ 2 + z ^ 2 := by
  rw [norm_sq_discX, discX_snocVec, snocVec_last]

theorem continuous_snocVec {Y : Type*} [TopologicalSpace Y]
    {h : Y → EuclideanSpace ℝ (Fin k)} {z : Y → ℝ} (hh : Continuous h) (hz : Continuous z) :
    Continuous fun w => snocVec (h w) (z w) :=
  (PiLp.continuous_toLp 2 _).comp (Continuous.finSnoc (A := fun _ => ℝ)
    (continuous_pi fun i => (PiLp.continuous_apply 2 _ i).comp hh) hz)

theorem continuousOn_snocVec {Y : Type*} [TopologicalSpace Y]
    {h : Y → EuclideanSpace ℝ (Fin k)} {z : Y → ℝ} {s : Set Y} (hh : ContinuousOn h s)
    (hz : ContinuousOn z s) : ContinuousOn (fun w => snocVec (h w) (z w)) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hh hz ⊢
  exact continuous_snocVec hh hz

def faceCap : ℝ := Real.sin (Real.pi / 8)

theorem faceCap_pos : 0 < faceCap :=
  Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by norm_num))
    (by linarith [Real.pi_pos])

theorem faceCap_lt_one : faceCap < 1 := by
  have h := Real.pi_pos
  have h1 : faceCap < Real.sin (Real.pi / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
  rwa [Real.sin_pi_div_two] at h1

def faceSector (k : ℕ) : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
  {w | 1 / 2 < ‖w‖ ∧ |w (Fin.last k)| < faceCap * ‖w‖}

theorem isOpen_faceSector : IsOpen (faceSector k) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ (Fin.last k)).abs
      (continuous_const.mul continuous_norm))

def facePushScale (w : EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  3 / 2 / max (max (2 - ‖w‖) (3 * |w (Fin.last k) / ‖w‖| / (2 * faceCap))) 1

def facePush (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  snocVec (((2 - (2 - ‖w‖) * facePushScale w) *
      Real.sqrt (1 - (w (Fin.last k) / ‖w‖ * facePushScale w) ^ 2) / ‖discX w‖) • discX w)
    ((2 - (2 - ‖w‖) * facePushScale w) * (w (Fin.last k) / ‖w‖ * facePushScale w))

theorem norm_discX_pos_of_le {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : 0 < ‖w‖)
    (h : |w (Fin.last k)| ≤ faceCap * ‖w‖) : 0 < ‖discX w‖ := by
  refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
  have h1 := norm_sq_discX w
  rw [← h0, zero_pow two_ne_zero, zero_add, ← sq_abs (w (Fin.last k))] at h1
  have h2 : |w (Fin.last k)| < ‖w‖ :=
    lt_of_le_of_lt h (mul_lt_of_lt_one_left hw faceCap_lt_one)
  exact (pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero).ne' h1

theorem facePush_of_scale {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : 0 < ‖w‖)
    (h : |w (Fin.last k)| ≤ faceCap * ‖w‖) (ht : facePushScale w = 1) : facePush w = w := by
  have hd := norm_discX_pos_of_le hw h
  have h1 : ‖w‖ * Real.sqrt (1 - (w (Fin.last k) / ‖w‖) ^ 2) = ‖discX w‖ := by
    have e : 1 - (w (Fin.last k) / ‖w‖) ^ 2 = (‖discX w‖ / ‖w‖) ^ 2 := by
      have h2 := norm_sq_discX w
      field_simp
      linarith
    rw [e, Real.sqrt_sq (div_nonneg (norm_nonneg _) hw.le), mul_div_cancel₀ _ hw.ne']
  rw [facePush, ht, mul_one, mul_one, show 2 - (2 - ‖w‖) = ‖w‖ by ring, h1,
    div_self hd.ne', one_smul, mul_div_cancel₀ _ hw.ne', snocVec_discX]

theorem facePushScale_frontier {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : 1 / 2 ≤ ‖w‖)
    (h : |w (Fin.last k)| ≤ faceCap * ‖w‖)
    (he : ‖w‖ = 1 / 2 ∨ |w (Fin.last k)| = faceCap * ‖w‖) : facePushScale w = 1 := by
  have hc := faceCap_pos
  have hn : 0 < ‖w‖ := lt_of_lt_of_le (by norm_num) hw
  have hq : 3 * |w (Fin.last k) / ‖w‖| / (2 * faceCap) ≤ 3 / 2 := by
    rw [abs_div, abs_norm, div_le_iff₀ (mul_pos two_pos hc)]
    have h1 : |w (Fin.last k)| / ‖w‖ ≤ faceCap := (div_le_iff₀ hn).2 h
    linarith
  have hm : max (max (2 - ‖w‖) (3 * |w (Fin.last k) / ‖w‖| / (2 * faceCap))) 1 = 3 / 2 := by
    refine le_antisymm (max_le (max_le (by linarith) hq) (by norm_num)) ?_
    refine le_trans ?_ (le_max_left _ _)
    rcases he with he | he
    · exact le_trans (by rw [he]; norm_num) (le_max_left _ _)
    · refine le_trans (le_of_eq ?_) (le_max_right _ _)
      rw [abs_div, abs_norm, he, mul_div_cancel_right₀ _ hn.ne']
      field_simp
  rw [facePushScale, hm, div_self (by norm_num)]

theorem facePush_mem {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : w ∈ faceSector k)
    (h1 : ‖w‖ ≤ 1) : ‖facePush w‖ ≤ 1 ∧ facePush w ∉ faceSector k := by
  obtain ⟨h2, h3⟩ := hw
  have hc := faceCap_pos
  have hc1 := faceCap_lt_one
  have hn : 0 < ‖w‖ := lt_trans (by norm_num) h2
  set q := w (Fin.last k) / ‖w‖ with hq
  have hqc : |q| < faceCap := by
    rw [hq, abs_div, abs_norm, div_lt_iff₀ hn]
    exact h3
  set M := max (max (2 - ‖w‖) (3 * |q| / (2 * faceCap))) 1 with hM
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM2 : 2 - ‖w‖ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM3 : 3 * |q| / (2 * faceCap) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hMu : M ≤ 3 / 2 := by
    refine max_le (max_le (by linarith) ?_) (by norm_num)
    rw [div_le_iff₀ (mul_pos two_pos hc)]
    linarith
  set t := facePushScale w with ht
  have htM : t = 3 / 2 / M := rfl
  have ht1 : 1 ≤ t := by
    rw [htM, one_le_div hM0]
    exact hMu
  set ρ := 2 - (2 - ‖w‖) * t with hρ
  have hρ1 : ρ ≤ ‖w‖ := by
    have h4 := le_mul_of_one_le_right (show 0 ≤ 2 - ‖w‖ by linarith) ht1
    linarith
  have hρ2 : 1 / 2 ≤ ρ := by
    have h4 : (2 - ‖w‖) * t ≤ 3 / 2 := by
      rw [htM, ← mul_div_assoc, div_le_iff₀ hM0, mul_comm]
      exact mul_le_mul_of_nonneg_left hM2 (by norm_num)
    linarith
  have hq' : |q * t| ≤ faceCap := by
    rw [abs_mul, abs_of_nonneg (le_trans zero_le_one ht1), htM, ← mul_div_assoc,
      div_le_iff₀ hM0]
    have h4 := (div_le_iff₀ (mul_pos two_pos hc)).1 hM3
    linarith
  have hq1 : (q * t) ^ 2 ≤ 1 := by
    have h4 := abs_le.1 (hq'.trans hc1.le)
    have h5 : (q * t) ^ 2 ≤ 1 ^ 2 := sq_le_sq' h4.1 h4.2
    simpa using h5
  have hd := norm_discX_pos_of_le hn h3.le
  have hρ0 : 0 ≤ ρ := le_trans (by norm_num) hρ2
  have hnorm : ‖facePush w‖ = ρ := by
    have h4 : ‖facePush w‖ ^ 2 = ρ ^ 2 := by
      change ‖snocVec ((ρ * Real.sqrt (1 - (q * t) ^ 2) / ‖discX w‖) • discX w)
        (ρ * (q * t))‖ ^ 2 = ρ ^ 2
      rw [norm_sq_snocVec, norm_smul, Real.norm_of_nonneg
        (div_nonneg (mul_nonneg hρ0 (Real.sqrt_nonneg _)) hd.le),
        div_mul_cancel₀ _ hd.ne', mul_pow, Real.sq_sqrt (by linarith)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) hρ0).1 h4
  refine ⟨hnorm ▸ hρ1.trans h1, fun ⟨h4, h5⟩ => ?_⟩
  rw [hnorm] at h4 h5
  change |snocVec _ (ρ * (q * t)) (Fin.last k)| < faceCap * ρ at h5
  rw [snocVec_last, abs_mul, abs_of_nonneg hρ0, mul_comm faceCap] at h5
  have h6 : |q * t| < faceCap := lt_of_mul_lt_mul_left h5 hρ0
  have h7 : M = 2 - ‖w‖ := by
    have h8 : 3 * |q| / (2 * faceCap) < M := by
      rw [abs_mul, abs_of_nonneg (le_trans zero_le_one ht1), htM, ← mul_div_assoc,
        div_lt_iff₀ hM0] at h6
      rw [div_lt_iff₀ (mul_pos two_pos hc)]
      linarith
    have h9 : 1 ≤ 2 - ‖w‖ := by linarith
    refine le_antisymm (le_of_not_gt fun h10 => ?_) hM2
    have h11 : M ≤ max (2 - ‖w‖) (3 * |q| / (2 * faceCap)) := le_of_eq (by
      rw [hM, max_eq_left (h9.trans (le_max_left _ _))])
    rcases le_max_iff.1 h11 with h12 | h12
    · exact absurd h12 (not_le.2 h10)
    · exact absurd h12 (not_le.2 h8)
  have h8 : ρ = 1 / 2 := by
    rw [hρ, htM, h7, mul_div_cancel₀ _ (show 2 - ‖w‖ ≠ 0 by linarith)]
    norm_num
  linarith

def faceBall (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  (max 1 ‖w‖)⁻¹ • w

theorem norm_faceBall (w : EuclideanSpace ℝ (Fin (k + 1))) : ‖faceBall w‖ ≤ 1 := by
  have h : (0 : ℝ) < max 1 ‖w‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [faceBall, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
  exact le_max_right _ _

theorem faceBall_of_le {w : EuclideanSpace ℝ (Fin (k + 1))} (h : ‖w‖ ≤ 1) : faceBall w = w := by
  rw [faceBall, max_eq_left h, inv_one, one_smul]

theorem continuous_faceBall : Continuous (faceBall (k := k)) :=
  ((continuous_const.max continuous_norm).inv₀ fun _ =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id

open scoped Classical in
def faceRetract (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  if faceBall w ∈ faceSector k then facePush (faceBall w) else faceBall w

theorem norm_faceRetract (w : EuclideanSpace ℝ (Fin (k + 1))) : ‖faceRetract w‖ ≤ 1 := by
  unfold faceRetract
  split_ifs with h
  · exact (facePush_mem h (norm_faceBall w)).1
  · exact norm_faceBall w

theorem faceRetract_notMem (w : EuclideanSpace ℝ (Fin (k + 1))) :
    faceRetract w ∉ faceSector k := by
  unfold faceRetract
  split_ifs with h
  · exact (facePush_mem h (norm_faceBall w)).2
  · exact h

theorem faceRetract_of_notMem {w : EuclideanSpace ℝ (Fin (k + 1))} (h : ‖w‖ ≤ 1)
    (hs : w ∉ faceSector k) : faceRetract w = w := by
  rw [faceRetract, faceBall_of_le h, ite_eq_right hs]

theorem continuous_faceRetract : Continuous (faceRetract (k := k)) := by
  classical
  have key : Continuous fun w : EuclideanSpace ℝ (Fin (k + 1)) =>
      if w ∈ faceSector k then facePush w else w := by
    have hcl : closure (faceSector k) ⊆
        {w | 1 / 2 ≤ ‖w‖ ∧ |w (Fin.last k)| ≤ faceCap * ‖w‖} :=
      closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le (PiLp.continuous_apply 2 _ (Fin.last k)).abs
            (continuous_const.mul continuous_norm)))
    refine continuous_if (fun w hw => ?_) ?_ continuousOn_id
    · change w ∈ frontier (faceSector k) at hw
      have h1 := hcl (frontier_subset_closure hw)
      have h2 : w ∉ faceSector k := by
        rw [isOpen_faceSector.frontier_eq] at hw
        exact hw.2
      have h3 : ‖w‖ = 1 / 2 ∨ |w (Fin.last k)| = faceCap * ‖w‖ := by
        rcases h1.1.lt_or_eq with h4 | h4
        · rcases h1.2.lt_or_eq with h5 | h5
          · exact absurd ⟨h4, h5⟩ h2
          · exact Or.inr h5
        · exact Or.inl h4.symm
      exact facePush_of_scale (lt_of_lt_of_le (by norm_num) h1.1) h1.2
        (facePushScale_frontier h1.1 h1.2 h3)
    · refine ContinuousOn.mono (s := {w : EuclideanSpace ℝ (Fin (k + 1)) |
        1 / 2 ≤ ‖w‖ ∧ |w (Fin.last k)| ≤ faceCap * ‖w‖}) (f := facePush) ?_ hcl
      have hn : ∀ w ∈ {w : EuclideanSpace ℝ (Fin (k + 1)) |
          1 / 2 ≤ ‖w‖ ∧ |w (Fin.last k)| ≤ faceCap * ‖w‖}, ‖w‖ ≠ 0 := fun w hw =>
        (lt_of_lt_of_le (by norm_num) hw.1).ne'
      have hd : ∀ w ∈ {w : EuclideanSpace ℝ (Fin (k + 1)) |
          1 / 2 ≤ ‖w‖ ∧ |w (Fin.last k)| ≤ faceCap * ‖w‖}, ‖discX w‖ ≠ 0 := fun w hw =>
        (norm_discX_pos_of_le (lt_of_lt_of_le (by norm_num) hw.1) hw.2).ne'
      set A := {w : EuclideanSpace ℝ (Fin (k + 1)) |
          1 / 2 ≤ ‖w‖ ∧ |w (Fin.last k)| ≤ faceCap * ‖w‖} with hA
      have hq : ContinuousOn (fun w : EuclideanSpace ℝ (Fin (k + 1)) =>
          w (Fin.last k) / ‖w‖) A :=
        (PiLp.continuous_apply 2 _ (Fin.last k)).continuousOn.div continuous_norm.continuousOn hn
      have ht : ContinuousOn (facePushScale (k := k)) A := by
        have hm : ContinuousOn (fun w : EuclideanSpace ℝ (Fin (k + 1)) =>
            max (max (2 - ‖w‖) (3 * |w (Fin.last k) / ‖w‖| / (2 * faceCap))) 1) A := by
          have h1 := continuousOn_iff_continuous_domRestrict.1 hq
          refine continuousOn_iff_continuous_domRestrict.2 ?_
          exact ((continuous_const.sub (continuous_norm.comp continuous_subtype_val)).max
            ((continuous_const.mul h1.abs).div_const _)).max continuous_const
        exact continuousOn_const.div hm fun w _ =>
          (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
      have hρ : ContinuousOn (fun w : EuclideanSpace ℝ (Fin (k + 1)) =>
          2 - (2 - ‖w‖) * facePushScale w) A :=
        continuousOn_const.sub ((continuousOn_const.sub continuous_norm.continuousOn).mul ht)
      refine continuousOn_snocVec (((hρ.mul (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub ((hq.mul ht).pow 2)))).div
          (continuous_norm.comp continuous_discX).continuousOn hd).smul
            continuous_discX.continuousOn) (hρ.mul (hq.mul ht))
  exact key.comp continuous_faceBall

end Novikov.WallSurgery.Tori
