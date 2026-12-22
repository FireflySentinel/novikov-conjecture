module

public import Novikov.WallSurgery.Odd.FingerExist

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open Novikov.SmoothCobordism (HandleSphere closedModel)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open scoped Manifold ContDiff RealInnerProductSpace NNReal

namespace Novikov.WallSurgery.Odd

universe u v

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z}

theorem exists_offset (hk : 2 ≤ k) {Θ : FingerSpace k → P.manifold}
    (hΘo : IsOpenEmbedding Θ)
    (hΘs : ∀ w, IsLocalDiffeomorphAt 𝓘(ℝ, FingerSpace k) (manifoldModel (2 * k + 1)) ∞ Θ w)
    {c : HandleSphere (k + 1) → P.manifold}
    (hc : ContMDiff (𝓡 k) (manifoldModel (2 * k + 1)) ∞ c) {η : ℝ} (hη : 0 < η) :
    ∃ x1 z1 : EuclideanSpace ℝ (Fin k), ‖x1‖ < η ∧ ‖z1‖ < η ∧ ∀ s T, T ≠ 0 → T ≠ 3 →
      c s ≠ Θ ((1 - T / 3) • x1, T, (T / 3) • z1) := by
  have : Nonempty (FingerSpace k) := ⟨0⟩
  set e := hΘo.toOpenPartialHomeomorph Θ with he
  have hinv : ∀ w, ContMDiffAt (manifoldModel (2 * k + 1)) 𝓘(ℝ, FingerSpace k) ∞ e.symm (Θ w) := by
    intro w
    have h := (hΘs w).contMDiffAt_localInverse
    refine h.congr_of_eventuallyEq ?_
    have h1 := (hΘs w).localInverse_eventuallyEq_right
    have h2 : ∀ᶠ y in 𝓝 (Θ w), y ∈ range Θ :=
      hΘo.isOpen_range.mem_nhds (mem_range_self w)
    filter_upwards [h1, h2] with y hy hy'
    obtain ⟨v, rfl⟩ := hy'
    have h3 : (hΘs w).localInverse (Θ v) = v := hΘo.injective hy
    rw [h3]
    exact hΘo.toOpenPartialHomeomorph_left_inv Θ
  set D : Set (HandleSphere (k + 1)) := c ⁻¹' (range Θ) ∩
    {s | (e.symm (c s)).2.1 ≠ 0 ∧ (e.symm (c s)).2.1 ≠ 3} with hD
  have hsym : ContinuousOn (fun s => e.symm (c s)) (c ⁻¹' range Θ) := by
    rintro s ⟨w, hw⟩
    have h1 : ContinuousAt e.symm (c s) := hw ▸ (hinv w).continuousAt
    exact (h1.comp hc.continuous.continuousAt).continuousWithinAt
  have hDo : IsOpen D := by
    have h1 := hsym.isOpen_inter_preimage (hΘo.isOpen_range.preimage hc.continuous)
      (t := {w : FingerSpace k | w.2.1 ≠ 0 ∧ w.2.1 ≠ 3})
      (((isOpen_ne (x := (0 : ℝ))).inter (isOpen_ne (x := (3 : ℝ)))).preimage
        (continuous_fst.comp continuous_snd))
    exact h1
  set g : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) := fun s =>
    ((1 - (e.symm (c s)).2.1 / 3)⁻¹ • (e.symm (c s)).1,
      (3 / (e.symm (c s)).2.1) • (e.symm (c s)).2.2) with hg
  have hgs : ContMDiffOn (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ∞ g D := by
    rintro s ⟨⟨w, hw⟩, h0, h3⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt (𝓡 k) 𝓘(ℝ, FingerSpace k) ∞ (fun s => e.symm (c s)) s := by
      have h2 := hinv w
      rw [hw] at h2
      exact h2.comp s hc.contMDiffAt
    have h4 : ContDiffAt ℝ ∞ (fun v : FingerSpace k =>
        ((1 - v.2.1 / 3)⁻¹ • v.1, (3 / v.2.1) • v.2.2)) (e.symm (c s)) := by
      have ht : ContDiffAt ℝ ∞ (fun v : FingerSpace k => v.2.1) (e.symm (c s)) :=
        (contDiff_fst.comp contDiff_snd).contDiffAt
      have h5 : (1 : ℝ) - (e.symm (c s)).2.1 / 3 ≠ 0 := fun h => h3 (by linarith)
      exact ((((contDiffAt_const.sub (ht.div_const 3)).inv h5).smul contDiffAt_fst).prodMk
        ((contDiffAt_const.div ht h0).smul
          (contDiff_snd.comp contDiff_snd).contDiffAt))
    exact h4.contMDiffAt.comp s h1
  have hdense : Dense (g '' D)ᶜ := by
    refine dense_compl_of_dimH_lt_finrank
      ((Novikov.SmoothCobordism.HandleSlide.dimH_image_le_of_contMDiffOn hDo hgs).trans_lt ?_)
    rw [finrank_prod, finrank_euclideanSpace_fin]
    exact_mod_cast (show k < k + k by omega)
  obtain ⟨q, hq, hqb⟩ := hdense.exists_mem_open (isOpen_ball (x := 0) (ε := η)) ⟨0, mem_ball_self hη⟩
  rw [mem_ball_zero_iff] at hqb
  refine ⟨q.1, q.2, (norm_fst_le q).trans_lt hqb, (norm_snd_le q).trans_lt hqb,
    fun s T h0 h3 h => hq ⟨s, ?_, ?_⟩⟩
  all_goals
    have hs : e.symm (c s) = ((1 - T / 3) • q.1, T, (T / 3) • q.2) := by
      rw [h]
      exact hΘo.toOpenPartialHomeomorph_left_inv Θ
  · refine ⟨⟨_, h.symm⟩, ?_, ?_⟩ <;> rw [hs] <;> assumption
  · have h5 : (1 : ℝ) - T / 3 ≠ 0 := fun hh => h3 (by linarith)
    have h6 : (3 / T) * (T / 3) = 1 := by field_simp
    refine Prod.ext ?_ ?_
    · change (1 - (e.symm (c s)).2.1 / 3)⁻¹ • (e.symm (c s)).1 = q.1
      rw [hs]
      exact inv_smul_smul₀ h5 _
    · change (3 / (e.symm (c s)).2.1) • (e.symm (c s)).2.2 = q.2
      rw [hs]
      change (3 / T) • (T / 3) • q.2 = q.2
      rw [smul_smul, h6, one_smul]

end Novikov.WallSurgery.Odd
