module

public import Novikov.Curvature.ScoreCurvatureEstimate
public import Novikov.Curvature.ConnectionBeta

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {G A : Type*} [Group G] [Fintype A] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]

theorem scoreConnection_curvatureBetaBound_fixed (P : Group.Generators G A) (c L : ℝ) (hL : 1≤L)
    (η : ℝ) (hη0 : 0<η) (hη1 : η≤1/1000)
    (hrow : letI := P.normedGroup; ∀ (S : Finset G) (j : S),∑ i : S,scoreKernel (L^2) i j≤Real.exp (c*(L^2))) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℝ, ∀ hn : 0<n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J≤1/32,
    (1/64:ℝ)≤dyadicRadius L n J →
    let := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL hn η hη0 hη1 J hJ
    ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v → ∀ (τ : Set.Icc (0:ℝ) 1) (i : Fin d),
    (∀ s : ℝ, |-(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (fun q=>cutCoordinates v q-s))) {(i.val:ℤ)}|≤C*n^(9/8:ℝ)) ∧
    ∀ a b' : ℝ, a≤b' →
    |∫ s in a..b', -(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (fun q=>cutCoordinates v q-s))) {(i.val:ℤ)}| ≤ C*n^(9/8:ℝ)*(b'-a) := by
  let := P.normedGroup
  let N := (scoreWordBall P ⌈4*L^2⌉₊).card
  obtain ⟨hCG,h⟩ := chartCurvatureBetaBound_fixed c scorePositionRadius scorePositionRadius_pos
  obtain ⟨C,hC,hB⟩ := h η hη0 hη1 (L^2) (one_le_pow₀ hL) N
  refine ⟨C,hC,?_⟩
  intro n hn J hJ hJ0
  let p := CurvatureParameters.ofScore P c L n hL hn η hη0 hη1 J hJ
  dsimp only
  intro d b v hv τ i
  let S := p.siteSet b
  have hrow' (j : S) : ∑ i : S,scoreMatrix (L^2) i j≤Real.exp (c*L^2) := hrow S j
  have hball (g : S) : (Finset.univ.filter fun h : S=>dist g h<4*L^2).card≤N := scoreWordMetric_ballCard P _ S g
  obtain ⟨hη,hlam,hβ⟩ := hB S hrow' hball hL hn J hJ0 hJ
  have hτ : |(τ:ℝ)|≤1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
  let β (s : ℝ) := -(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (fun q=>cutCoordinates v q-s))) {(i.val:ℤ)}
  have hB' (s : ℝ) : |β s|≤C*n^(9/8:ℝ) := by
    unfold β
    rw [p.connection_curvature_beta]
    have he : (fun k : Fin d=>cutCoordinates v (k.val:ℤ)-s) = fun k=>v k-s := by funext k; rw [cutCoordinates_axis]
    rw [he]
    exact hβ (p.siteLabels b) (fun k=>v k-s) (fun i j hij=>sub_le_sub_right (hv hij) _) 0 τ hτ i
  exact ⟨hB',fun a b' hab=>betaIntegratedBound β _ hB' a b' hab⟩

end
end Novikov
