module

public import Novikov.WallSurgery.Immersion.DiscImmersionCharts

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.WallSurgery

variable {q p n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

variable [IsManifold (closedModel n) ∞ M]

theorem exists_faceChart_near (hqp : q + p = n) (hp : 0 < p) {s : ℝ} (hs : 0 < s)
    {Kf : Finset (GridFace q)} (hKfm : ∀ σ, σ ∈ Kf ↔ σ.set s ⊆ closedBall 0 1) {σ : GridFace q}
    (hσK : σ ∈ Kf) {Ac : Set 𝔽} (hAco : IsOpen Ac)
    (hfaces : ∀ ρ ∈ Kf, ρ.set s ⊆ σ.set s → ρ.dim < σ.dim → ∀ y ∈ ρ.set s, ((y, 0) : 𝔽) ∈ Ac) :
    ∃ (c : ℝ) (m : ℕ) (hin : σ.dim < n) (Θ : FaceChart s c m σ p n hin.le),
      ∀ x, x ∈ Θ.toFun '' roundRim σ.dim n ∨ (x.2 = 0 ∧ x.1 ∈ σ.set s ∧
        x ∉ Θ.toFun '' roundCore σ.dim n) → x ∈ Ac := by
  classical
  have hdim : σ.dim ≤ q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
  obtain ⟨Bfaces, hBf⟩ : ∃ Bfaces : Finset (GridFace q),
      ∀ ρ, ρ ∈ Bfaces ↔ ρ ∈ Kf ∧ ρ.set s ⊆ σ.set s ∧ ρ.dim < σ.dim :=
    ⟨Kf.filter fun ρ => ρ.set s ⊆ σ.set s ∧ ρ.dim < σ.dim, fun _ => Finset.mem_filter⟩
  have hBdc : IsCompact (((⋃ ρ ∈ Bfaces, ρ.set s) ×ˢ {0}) : Set 𝔽) :=
    (Bfaces.isCompact_biUnion fun ρ _ => ρ.isCompact_set).prod isCompact_singleton
  have hBdA : (((⋃ ρ ∈ Bfaces, ρ.set s) ×ˢ {0}) : Set 𝔽) ⊆ Ac := by
    rintro ⟨y, y'⟩ ⟨hy, hy'⟩
    obtain rfl : y' = 0 := hy'
    obtain ⟨ρ, hρ, hyρ⟩ := mem_iUnion₂.1 hy
    obtain ⟨hρK, hρσ, hρd⟩ := (hBf ρ).1 hρ
    exact hfaces ρ hρK hρσ hρd y hyρ
  obtain ⟨η, hη, hηA⟩ := hBdc.exists_cthickening_subset_open hAco hBdA
  obtain ⟨B, hB0, hB⟩ := exists_cubeStep_bound
  obtain ⟨γ, hγ, hγη, hγB, hγ4⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ η / s ∧ γ ≤ 1 / (2 * B) ∧ γ ≤ 1 / 4 :=
    ⟨min (min (η / s) (1 / (2 * B))) (1 / 4),
      lt_min (lt_min (div_pos hη hs) (by positivity)) (by norm_num),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (σ.dim : ℝ) (show (1 : ℝ) < 1 + γ by linarith)
  have hdn' : σ.dim < n := by omega
  have hcc : 1 - (1 - γ) = γ := by ring
  obtain ⟨Θ⟩ := exists_faceChart hqp (s := s) (c := 1 - γ) hs (by linarith) (by linarith) hB
    (by
      rw [hcc]
      have h1 := mul_le_mul_of_nonneg_right hγB hB0.le
      have h2 : 1 / (2 * B) * B = 1 / 2 := by field_simp
      linarith) σ hdn'.le (m := m) (by
      rw [hcc]
      exact hm.le.trans (pow_le_pow_right₀ (by linarith) (by omega)))
  refine ⟨1 - γ, m, hdn', Θ, fun x hx => ?_⟩
  obtain ⟨w, hw, hwn, hd⟩ := Θ.boundary x hx
  refine hηA (mem_cthickening_of_dist_le _ ((w, 0) : 𝔽) _ _ ⟨?_, rfl⟩ (hd.trans ?_))
  · obtain ⟨ρ, hwρ, hρσ, hρd⟩ := GridFace.exists_boundary_face hs hw hwn
    exact mem_iUnion₂.2 ⟨ρ, (hBf ρ).2 ⟨(hKfm ρ).2 (hρσ.trans ((hKfm σ).1 hσK)), hρσ, hρd⟩, hwρ⟩
  · rw [hcc]
    have h1 : s * γ ≤ η := by
      have := mul_le_mul_of_nonneg_left hγη hs.le
      rwa [mul_div_cancel₀ _ hs.ne'] at this
    have h2 : (1 - γ) / (1 + γ) = 1 - 2 * γ / (1 + γ) := by
      have : (1 + γ) ≠ 0 := by linarith
      field_simp
      ring
    have h3 : 2 * γ / (1 + γ) ≤ 2 * γ := div_le_self (by linarith) (by linarith)
    rw [h2, sub_sub_cancel]
    calc s / 2 * (2 * γ / (1 + γ)) ≤ s / 2 * (2 * γ) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = s * γ := by ring
      _ ≤ η := h1

end Novikov.WallSurgery
