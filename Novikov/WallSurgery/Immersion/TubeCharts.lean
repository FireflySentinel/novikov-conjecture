module

public import Novikov.WallSurgery.Immersion.DiscDefs
public import Novikov.WallSurgery.Immersion.Extend
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.WallSurgery

variable {d m : ℕ}

local notation "𝕍" => HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (m + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))

instance factFinrankEuclidean (d : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

def lastFlip (d : ℕ) : 𝔼 (d + 1) →L[ℝ] 𝔼 (d + 1) :=
  ContinuousLinearMap.id ℝ _ - (2 : ℝ) • (lastCoord d).smulRight (pole d)

theorem lastFlip_apply (x : 𝔼 (d + 1)) : lastFlip d x = x - (2 * lastCoord d x) • pole d := by
  simp only [lastFlip, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_smul]

theorem lastCoord_lastFlip (x : 𝔼 (d + 1)) : lastCoord d (lastFlip d x) = -lastCoord d x := by
  rw [lastFlip_apply, map_sub, map_smul, lastCoord_single, smul_eq_mul, mul_one]
  ring

theorem lastFlip_lastFlip (x : 𝔼 (d + 1)) : lastFlip d (lastFlip d x) = x := by
  rw [lastFlip_apply (lastFlip d x), lastCoord_lastFlip, lastFlip_apply]
  module

theorem initCoords_lastFlip (x : 𝔼 (d + 1)) : initCoords d (lastFlip d x) = initCoords d x := by
  rw [lastFlip_apply, map_sub, map_smul, initCoords_single, smul_zero, sub_zero]

theorem norm_lastFlip (x : 𝔼 (d + 1)) : ‖lastFlip d x‖ = ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_init_last, norm_sq_init_last x, initCoords_lastFlip, lastCoord_lastFlip, neg_sq]

def capSign (d : ℕ) (b : Bool) : 𝔼 (d + 1) →L[ℝ] 𝔼 (d + 1) :=
  bif b then lastFlip d else ContinuousLinearMap.id ℝ _

theorem capSign_capSign (b : Bool) (x : 𝔼 (d + 1)) : capSign d b (capSign d b x) = x := by
  cases b
  · rfl
  · exact lastFlip_lastFlip x

theorem norm_capSign (b : Bool) (x : 𝔼 (d + 1)) : ‖capSign d b x‖ = ‖x‖ := by
  cases b
  · rfl
  · exact norm_lastFlip x

theorem lastCoord_capSign_false (x : 𝔼 (d + 1)) :
    lastCoord d (capSign d false x) = lastCoord d x := rfl

theorem lastCoord_capSign_true (x : 𝔼 (d + 1)) :
    lastCoord d (capSign d true x) = -lastCoord d x :=
  lastCoord_lastFlip x

def capSphere' (b : Bool) (y : 𝔼 d) : HandleSphere (d + 1) :=
  ⟨capSign d b (stereo d 1 y), mem_sphere_zero_iff_norm.2
    ((norm_capSign b _).trans (norm_stereo d 1 y))⟩

def capPar (b : Bool) (w : 𝔽) : 𝕍 := (capSphere' b w.1, w.2)

def capCoord (b : Bool) (p : 𝕍) : 𝔽 := (unstereo d 1 (capSign d b p.1.1), p.2)

def capDomain (b : Bool) : Set 𝕍 := {p | lastCoord d (capSign d b p.1.1) < 1}

def capHeight (p : 𝕍) : ℝ := lastCoord d p.1.1

theorem isOpen_capDomain (b : Bool) : IsOpen (capDomain (d := d) (m := m) b) :=
  isOpen_lt ((lastCoord d).continuous.comp ((capSign d b).continuous.comp
    (continuous_subtype_val.comp continuous_fst))) continuous_const

theorem capPar_mem_capDomain (b : Bool) (w : 𝔽) : capPar b w ∈ capDomain (m := m) b := by
  change lastCoord d (capSign d b (capSign d b (stereo d 1 w.1))) < 1
  rw [capSign_capSign]
  exact lastCoord_stereo_lt_one d 1 w.1

theorem capCoord_capPar (b : Bool) (w : 𝔽) : capCoord b (capPar b w) = w := by
  refine Prod.ext ?_ rfl
  change unstereo d 1 (capSign d b (capSign d b (stereo d 1 w.1))) = w.1
  rw [capSign_capSign]
  exact unstereo_stereo d one_ne_zero w.1

theorem capPar_capCoord {b : Bool} {p : 𝕍} (hp : p ∈ capDomain b) :
    capPar b (capCoord b p) = p := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change capSign d b (stereo d 1 (unstereo d 1 (capSign d b p.1.1))) = p.1.1
  rw [stereo_unstereo d one_ne_zero
    ((norm_capSign b _).trans (mem_sphere_zero_iff_norm.1 p.1.2)) hp, capSign_capSign]

theorem contMDiff_capSphere' (b : Bool) :
    ContMDiff 𝓘(ℝ, 𝔼 d) (𝓡 d) ∞ (fun y : 𝔼 d => (capSphere' b y : sphere (0 : 𝔼 (d + 1)) 1)) := by
  have h : ContMDiff 𝓘(ℝ, 𝔼 d) 𝓘(ℝ, 𝔼 (d + 1)) ∞ fun y : 𝔼 d => capSign d b (stereo d 1 y) :=
    ((capSign d b).contDiff.comp (contDiff_stereo d 1)).contMDiff
  exact h.codRestrict_sphere fun y => mem_sphere_zero_iff_norm.2
    ((norm_capSign b _).trans (norm_stereo d 1 y))

theorem contMDiff_capPar (b : Bool) :
    ContMDiff 𝓘(ℝ, 𝔽) (tubeModel (d + 1) m) ∞ (capPar (d := d) (m := m) b) := by
  have h1 : ContMDiff 𝓘(ℝ, 𝔽) 𝓘(ℝ, 𝔼 d) ∞ (Prod.fst : 𝔽 → 𝔼 d) := contDiff_fst.contMDiff
  have h2 : ContMDiff 𝓘(ℝ, 𝔽) (𝓡 (m + 1)) ∞ (Prod.snd : 𝔽 → 𝔼 (m + 1)) := contDiff_snd.contMDiff
  exact ((contMDiff_capSphere' (d := d) b).comp h1).prodMk h2

theorem contMDiffOn_capCoord (b : Bool) :
    ContMDiffOn (tubeModel (d + 1) m) 𝓘(ℝ, 𝔽) ∞ (capCoord (d := d) (m := m) b) (capDomain b) := by
  intro p hp
  refine ContMDiffAt.contMDiffWithinAt ?_
  have h0 : ContMDiff (𝓡 d) 𝓘(ℝ, 𝔼 (d + 1)) ∞
      (fun s : sphere (0 : 𝔼 (d + 1)) 1 => (s : 𝔼 (d + 1))) :=
    contMDiff_coe_sphere.of_le le_top
  have h1 : ContMDiffAt (tubeModel (d + 1) m) 𝓘(ℝ, 𝔼 (d + 1)) ∞
      (fun p : 𝕍 => capSign d b (p.1 : 𝔼 (d + 1))) p :=
    (capSign d b).contMDiff.contMDiffAt.comp p
      (h0.contMDiffAt.comp p (contMDiffAt_fst (I := 𝓡 d) (J := 𝓡 (m + 1))))
  have h4 : ContMDiffAt 𝓘(ℝ, 𝔼 (d + 1)) 𝓘(ℝ, 𝔼 d) ∞ (unstereo d 1)
      (capSign d b (p.1 : 𝔼 (d + 1))) := (contDiffAt_unstereo d one_ne_zero hp).contMDiffAt
  have h2 := h4.comp p h1
  have h3 : ContMDiffAt (tubeModel (d + 1) m) 𝓘(ℝ, 𝔼 (m + 1)) ∞ (fun p : 𝕍 => p.2) p :=
    contMDiffAt_snd (I := 𝓡 d) (J := 𝓡 (m + 1))
  exact h2.prodMk_space h3

def capTransition (w : 𝔽) : 𝔽 := ((‖w.1‖ ^ 2)⁻¹ • w.1, w.2)

theorem contDiffAt_capTransition {w : 𝔽} (hw : w.1 ≠ 0) :
    ContDiffAt ℝ ∞ (capTransition (d := d) (m := m)) w := by
  have h : ContDiffAt ℝ ∞ (fun w : 𝔽 => (‖w.1‖ ^ 2)⁻¹) w :=
    (contDiffAt_fst.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hw))
  exact (h.smul contDiffAt_fst).prodMk contDiffAt_snd

theorem norm_capTransition_fst (w : 𝔽) : ‖(capTransition w).1‖ = ‖w.1‖⁻¹ := by
  change ‖(‖w.1‖ ^ 2)⁻¹ • w.1‖ = ‖w.1‖⁻¹
  by_cases h : w.1 = 0
  · rw [h]
    simp
  have h0 : ‖w.1‖ ≠ 0 := norm_ne_zero_iff.2 h
  rw [norm_smul, norm_inv, norm_pow, norm_norm]
  field_simp

theorem capTransition_capTransition (w : 𝔽) : capTransition (capTransition w) = w := by
  refine Prod.ext ?_ rfl
  change (‖(capTransition w).1‖ ^ 2)⁻¹ • ((‖w.1‖ ^ 2)⁻¹ • w.1) = w.1
  rw [norm_capTransition_fst, inv_pow, inv_inv, smul_smul]
  by_cases h : w.1 = 0
  · rw [h, smul_zero]
  have h0 : ‖w.1‖ ≠ 0 := norm_ne_zero_iff.2 h
  rw [mul_inv_cancel₀ (pow_ne_zero 2 h0), one_smul]

theorem capTransition_fst_ne_zero {w : 𝔽} (hw : w.1 ≠ 0) : (capTransition w).1 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_capTransition_fst]
  exact inv_ne_zero (norm_ne_zero_iff.2 hw)

theorem capPar_capTransition (b : Bool) {w : 𝔽} (hw : w.1 ≠ 0) :
    capPar (!b) (capTransition w) = capPar (d := d) (m := m) b w := by
  refine Prod.ext (Subtype.ext ?_) rfl
  have h0 : ‖w.1‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have key : stereo d 1 ((‖w.1‖ ^ 2)⁻¹ • w.1) = lastFlip d (stereo d 1 w.1) := by
    have h1 : ‖(‖w.1‖ ^ 2)⁻¹ • w.1‖ = ‖w.1‖⁻¹ := norm_capTransition_fst w
    rw [lastFlip_apply, lastCoord_stereo]
    simp only [stereo, h1, one_pow, one_mul, mul_one, map_smul]
    match_scalars <;> field_simp <;> ring
  change capSign d (!b) (stereo d 1 ((‖w.1‖ ^ 2)⁻¹ • w.1)) = capSign d b (stereo d 1 w.1)
  rw [key]
  cases b
  · exact lastFlip_lastFlip _
  · rfl

def capTube (ε : ℝ) : Set 𝕍 := {p | ‖p.2‖ < ε}

theorem isOpen_capTube (ε : ℝ) : IsOpen (capTube (d := d) (m := m) ε) :=
  isOpen_lt (continuous_norm.comp continuous_snd) continuous_const

theorem exists_capRadius {W B : Set 𝔽} (hW : IsOpen W)
    (hcW : discCore d (m + 1) ⊆ W) (hB : IsOpen B) (hrB : discRim d (m + 1) ⊆ B) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 10 ∧
      (∀ w : 𝔽, ‖w.1‖ < 1 + ε → ‖w.2‖ < ε → w ∈ W) ∧
      ∀ w : 𝔽, 1 - ε < ‖w.1‖ → ‖w.1‖ < 1 + ε → ‖w.2‖ < ε → w ∈ B := by
  have hc : IsCompact (discCore d (m + 1)) := (isCompact_closedBall _ _).prod isCompact_singleton
  have hr : IsCompact (discRim d (m + 1)) := (isCompact_sphere _ _).prod isCompact_singleton
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open hW hcW
  obtain ⟨δ', hδ', hsub'⟩ := hr.exists_cthickening_subset_open hB hrB
  refine ⟨min (min δ δ') (1 / 10), lt_min (lt_min hδ hδ') (by norm_num), min_le_right _ _,
    fun w h1 h2 => hsub ?_, fun w h1 h2 h3 => hsub' ?_⟩
  · have hε : min (min δ δ') (1 / 10) ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    set u : 𝔼 d := (max 1 ‖w.1‖)⁻¹ • w.1 with hu
    have hmx : 0 < max 1 ‖w.1‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg hmx.le, inv_mul_le_iff₀ hmx, mul_one]
      exact le_max_right _ _
    refine mem_cthickening_of_dist_le w (u, 0) δ _
      ⟨mem_closedBall_zero_iff.2 hu1, rfl⟩ ?_
    rw [Prod.dist_eq, dist_eq_norm, dist_zero_right]
    refine max_le ?_ (h2.le.trans hε)
    rcases le_or_gt ‖w.1‖ 1 with h | h
    · have h4 : u = w.1 := by rw [hu, max_eq_left h, inv_one, one_smul]
      rw [h4, sub_self, norm_zero]
      exact hδ.le
    have h4 : w.1 - u = (‖w.1‖ - 1) • u := by
      rw [sub_smul, one_smul, hu, max_eq_right h.le, smul_inv_smul₀ (lt_trans one_pos h).ne']
    rw [h4, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_right (by linarith) hu1).trans (by linarith)
  · have hε : min (min δ δ') (1 / 10) ≤ δ' := (min_le_left _ _).trans (min_le_right _ _)
    have hε4 : min (min δ δ') (1 / 10) ≤ 1 / 10 := min_le_right _ _
    have h0 : w.1 ≠ 0 := norm_pos_iff.1 (lt_trans (by linarith) h1)
    refine mem_cthickening_of_dist_le w (‖w.1‖⁻¹ • w.1, 0) δ' _
      ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) h0), rfl⟩ ?_
    rw [Prod.dist_eq, dist_eq_norm, dist_zero_right]
    refine max_le ?_ (h3.le.trans hε)
    have hn : 0 < ‖w.1‖ := norm_pos_iff.2 h0
    have h4 : w.1 - ‖w.1‖⁻¹ • w.1 = (‖w.1‖ - 1) • (‖w.1‖⁻¹ • w.1) := by
      rw [sub_smul, one_smul, smul_inv_smul₀ hn.ne']
    rw [h4, norm_smul, norm_smul ‖w.1‖⁻¹, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne', mul_one,
      Real.norm_eq_abs]
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans hε

end Novikov.WallSurgery
