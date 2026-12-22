module

public import Novikov.WallSurgery.Immersion.CellStep
public import Novikov.WallSurgery.Immersion.GridCells

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.WallSurgery

variable {q p n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

def euclideanChart (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    (z y : M) : 𝔼 n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (extChartAt (closedModel n) z y)

def chartInverse (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    (z : M) (w : 𝔼 n) : M :=
  (extChartAt (closedModel n) z).symm (EuclideanSpace.equiv (Fin n) ℝ w)

def chartSource (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    (z : M) : Set M :=
  (extChartAt (closedModel n) z).source

def chartTarget (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    (z : M) : Set (𝔼 n) :=
  EuclideanSpace.equiv (Fin n) ℝ ⁻¹' (extChartAt (closedModel n) z).target

theorem isOpen_chartSource (z : M) : IsOpen (chartSource n z) := isOpen_extChartAt_source z

theorem isOpen_chartTarget (z : M) : IsOpen (chartTarget n z) :=
  (isOpen_extChartAt_target z).preimage (EuclideanSpace.equiv (Fin n) ℝ).continuous

theorem continuousOn_euclideanChart (z : M) :
    ContinuousOn (euclideanChart n z) (chartSource n z) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_continuousOn (continuousOn_extChartAt z)

theorem continuousOn_chartInverse (z : M) :
    ContinuousOn (chartInverse n z) (chartTarget n z) :=
  (continuousOn_extChartAt_symm z).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous.continuousOn
    fun _ h => h

theorem chartInverse_euclideanChart {z y : M} (h : y ∈ chartSource n z) :
    chartInverse n z (euclideanChart n z y) = y := by
  rw [chartInverse, euclideanChart, ContinuousLinearEquiv.apply_symm_apply]
  exact (extChartAt (closedModel n) z).left_inv h

theorem euclideanChart_mem_target {z y : M} (h : y ∈ chartSource n z) :
    euclideanChart n z y ∈ chartTarget n z := by
  change EuclideanSpace.equiv (Fin n) ℝ (euclideanChart n z y) ∈
    (extChartAt (closedModel n) z).target
  rw [euclideanChart, ContinuousLinearEquiv.apply_symm_apply]
  exact (extChartAt (closedModel n) z).map_source h

def chartBall (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    (z : M) (w : 𝔼 n) (R : ℝ) : Set M :=
  chartSource n z ∩ euclideanChart n z ⁻¹' ball w R

variable [IsManifold (closedModel n) ∞ M]

theorem exists_transition [T2Space M] (z z' : M) {Q : Set M} (hQ : IsCompact Q)
    (h : Q ⊆ chartSource n z ∩ chartSource n z') :
    ∃ K r : ℝ, 1 ≤ K ∧ 0 < r ∧ ∀ y ∈ Q, ∀ y' ∈ chartSource n z,
      dist (euclideanChart n z y') (euclideanChart n z y) < r → y' ∈ chartSource n z' ∧
        dist (euclideanChart n z' y') (euclideanChart n z' y) ≤
          K * dist (euclideanChart n z y') (euclideanChart n z y) := by
  set Ω : Set (𝔼 n) := chartTarget n z ∩ chartInverse n z ⁻¹' chartSource n z' with hΩ
  set T : 𝔼 n → 𝔼 n := fun w => euclideanChart n z' (chartInverse n z w) with hT
  have hΩo : IsOpen Ω := (continuousOn_chartInverse z).isOpen_inter_preimage (isOpen_chartTarget z)
    (isOpen_chartSource z')
  have hTs : ContDiffOn ℝ ∞ T Ω := by
    have h1 : ContMDiffOn 𝓘(ℝ, 𝔼 n) (closedModel n) ∞ (chartInverse n z) Ω :=
      (contMDiffOn_extChartAt_symm z).comp
        (EuclideanSpace.equiv (Fin n) ℝ).contDiff.contMDiff.contMDiffOn fun w hw => hw.1
    have h2 : ContMDiffOn (closedModel n) 𝓘(ℝ, 𝔼 n) ∞ (euclideanChart n z') (chartSource n z') := by
      refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contMDiff.comp_contMDiffOn
        ((contMDiffOn_extChartAt (x := z')).mono fun y hy => ?_)
      rw [← extChartAt_source (closedModel n)]
      exact hy
    exact contMDiffOn_iff_contDiffOn.1 (h2.comp h1 fun w hw => hw.2)
  set C : Set (𝔼 n) := euclideanChart n z '' Q with hC
  have hCc : IsCompact C :=
    hQ.image_of_continuousOn ((continuousOn_euclideanChart z).mono fun y hy => (h hy).1)
  have hCΩ : C ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨euclideanChart_mem_target (h hy).1, ?_⟩
    change chartInverse n z (euclideanChart n z y) ∈ chartSource n z'
    rw [chartInverse_euclideanChart (h hy).1]
    exact (h hy).2
  obtain ⟨r, hr, hsub⟩ := hCc.exists_cthickening_subset_open hΩo hCΩ
  obtain ⟨K, hK⟩ := (hCc.cthickening (r := r)).exists_bound_of_continuousOn
    ((hTs.continuousOn_fderiv_of_isOpen hΩo (by simp)).mono hsub)
  refine ⟨max K 1, r, le_max_right _ _, hr, fun y hy y' hy' hd => ?_⟩
  have hyC : euclideanChart n z y ∈ C := mem_image_of_mem _ hy
  have hball : ball (euclideanChart n z y) r ⊆ cthickening r C := fun w hw =>
    mem_cthickening_of_dist_le _ _ _ _ hyC (le_of_lt hw)
  have hy'b : euclideanChart n z y' ∈ ball (euclideanChart n z y) r := hd
  have hy'Ω : euclideanChart n z y' ∈ Ω := hsub (hball hy'b)
  have e1 : chartInverse n z (euclideanChart n z y') = y' := chartInverse_euclideanChart hy'
  refine ⟨e1 ▸ hy'Ω.2, ?_⟩
  have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := T) (C := max K 1)
    (s := ball (euclideanChart n z y) r)
    (fun w hw => (hTs.contDiffAt (hΩo.mem_nhds (hsub (hball hw)))).differentiableAt (by simp))
    (fun w hw => (hK w (hball hw)).trans (le_max_left _ _)) (convex_ball _ _) (mem_ball_self hr)
    hy'b
  have e2 : T (euclideanChart n z y') = euclideanChart n z' y' := by
    change euclideanChart n z' (chartInverse n z (euclideanChart n z y')) = _
    rw [e1]
  have e3 : T (euclideanChart n z y) = euclideanChart n z' y := by
    change euclideanChart n z' (chartInverse n z (euclideanChart n z y)) = _
    rw [chartInverse_euclideanChart (h hy).1]
  rw [e2, e3] at h1
  rwa [dist_eq_norm, dist_eq_norm]

theorem GridFace.dist_le {s : ℝ} (hs : 0 ≤ s) {σ : GridFace q} {y z : 𝔼 q} (hy : y ∈ σ.set s)
    (hz : z ∈ σ.set s) : dist y z ≤ s * (q + 1) := by
  have h1 : ∀ j, |y j - z j| ≤ s := by
    intro j
    by_cases hj : j ∈ σ.free
    · have h2 := (hy j).1 hj
      have h3 := (hz j).1 hj
      exact abs_le.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
    · rw [(hy j).2 hj, (hz j).2 hj, sub_self, abs_zero]
      exact hs
  have h2 : y - z = ∑ j, (y - z) j • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin q) ℝ).sum_repr (y - z)]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rw [dist_eq_norm, h2]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ s fun j _ => ?_) ?_
  · rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
    exact h1 j
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith

end Novikov.WallSurgery
