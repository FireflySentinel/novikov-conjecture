module

public import Novikov.HomotopySphere.Framed.Parallelizable.TubeEmbedding
public import Novikov.HomotopySphere.Framed.Parallelizable.Orient
public import Novikov.HomotopySphere.Framed.Cobordant.Embedding

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel IsSmoothOpenEmbedding)

variable {n k : ℕ}

theorem nonempty_framedEmbedding (hn : 1 ≤ n) (M : OrientedHomotopySphere.{u} n)
    (h : IsSParallelizable M.toCompactManifold) (hk : n + 1 < k) :
    Nonempty (FramedEmbedding M k) := by
  obtain ⟨Φ, hΦ, hΦl⟩ := h
  obtain ⟨j₀, hj₀, hj₀inj, hj₀d, -⟩ :=
    Framed.exists_cube_embedding (n := n) (M := M.space) (n + k) (by omega)
  set T : EuclideanSpace ℝ (Fin (n + k)) ≃L[ℝ] (Fin (n + k) → ℝ) :=
    EuclideanSpace.equiv (Fin (n + k)) ℝ with hT
  set j : M.space → EuclideanSpace ℝ (Fin (n + k)) := T.symm ∘ j₀ with hj
  have hjs : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) ∞ j :=
    T.symm.contDiff.contMDiff.comp hj₀
  have hjinj : Injective j := T.symm.injective.comp hj₀inj
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hjd : ∀ x (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x),
      mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) j x v = 0 → v = 0 := by
    intro x v hv
    have hTd : MDifferentiableAt 𝓘(ℝ, Fin (n + k) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)))
        T.symm (j₀ x) := T.symm.differentiableAt.mdifferentiableAt
    rw [hj, mfderiv_comp x hTd ((hj₀ x).mdifferentiableAt h1), mfderiv_eq_fderiv,
      T.symm.fderiv] at hv
    exact hj₀d x v (T.symm.injective (hv.trans (map_zero T.symm).symm))
  obtain ⟨B, hB⟩ := Framed.hasFrame_normalProjection (closedModel n) hjs hjd (k := k)
    (by rw [finrank_fin_fun]; omega) (by rw [finrank_euclideanSpace_fin, finrank_fin_fun]) Φ hΦ hΦl
  obtain ⟨τ, hτo, hτd⟩ := Framed.exists_tubeMap hjs hjinj hjd (finrank_euclideanSpace_fin) B hB
  obtain ⟨G, -, -⟩ := exists_framedEmbedding_of_isSmoothOpenEmbedding M hn (by omega) (T ∘ τ)
    ⟨T.toHomeomorph.isOpenEmbedding.comp hτo, fun p => IsLocalDiffeomorphAt.comp (hf := hτd p)
      (hg := T.toDiffeomorph.isLocalDiffeomorph (τ p))⟩
  exact ⟨G⟩

end Novikov.HomotopySphere
