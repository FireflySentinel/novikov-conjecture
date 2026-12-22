module

public import Novikov.WallSurgery.Immersion.DiscImmersionFace
public import Novikov.WallSurgery.Immersion.DiscImmersionField
public import Novikov.WallSurgery.Immersion.DiscImmersionStage

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.WallSurgery

variable {q p n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

variable [IsManifold (closedModel n) ∞ M]

open scoped Classical in
theorem DiscGridStage.insert_face [T2Space M] (hqp : q + p = n) (hp : 0 < p) {U : Set 𝔽}
    (hU : IsOpen U) (hKU : discCore q p ⊆ U) {Φ : FrameFieldOn n (M := M) U} {s δ : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) {Kf : Finset (GridFace q)}
    (hKfm : ∀ σ, σ ∈ Kf ↔ σ.set s ⊆ closedBall 0 1) {outer : GridFace q → Prop}
    [DecidablePred outer] (houter : ∀ σ τ : GridFace q, σ.set s ⊆ τ.set s → outer τ → outer σ)
    (hKinb : ∀ σ ∈ Kf.filter (fun σ => ¬outer σ), σ.set s ⊆ closedBall 0 (1 - δ))
    {V : GridFace q → Set M} {Pm : GridFace q → Parametrisation n M}
    (hPm : ∀ σ ∈ Kf, range (Pm σ).toFun = V σ)
    (hnest : ∀ σ ∈ Kf, ∀ τ ∈ Kf, σ.set s ⊆ τ.set s → σ ≠ τ → V σ ⊆ V τ)
    {σ : GridFace q} {S : Finset (GridFace q)} (hσS : σ ∉ S) (hmax : ∀ τ ∈ S, τ.dim ≤ σ.dim)
    (ih : S ⊆ Kf.filter (fun σ => ¬outer σ) →
      (∀ τ ∈ S, ∀ ρ ∈ Kf.filter (fun σ => ¬outer σ), ρ.set s ⊆ τ.set s → ρ ∈ S) →
      DiscGridStage Φ s δ Kf outer V S)
    (hsub : insert σ S ⊆ Kf.filter (fun σ => ¬outer σ))
    (hclos : ∀ τ ∈ insert σ S, ∀ ρ ∈ Kf.filter (fun σ => ¬outer σ), ρ.set s ⊆ τ.set s →
      ρ ∈ insert σ S) :
    DiscGridStage Φ s δ Kf outer V (insert σ S) := by
  classical
  have hcore : ∀ σ ∈ Kf, ∀ y ∈ σ.set s, ((y, 0) : 𝔽) ∈ discCore q p := fun σ hσ y hy =>
    ⟨(hKfm σ).1 hσ hy, rfl⟩
  have hσ : σ ∈ Kf.filter (fun σ => ¬outer σ) := hsub (Finset.mem_insert_self _ _)
  have hσK : σ ∈ Kf := (Finset.mem_filter.1 hσ).1
  have hSK : S ⊆ Kf.filter (fun σ => ¬outer σ) := (Finset.subset_insert _ _).trans hsub
  have hnot : ∀ τ ∈ S, ¬σ.set s ⊆ τ.set s := by
    intro τ hτ h
    have h1 := GridFace.dim_le_of_subset hs h
    have h2 : σ.free = τ.free := Finset.eq_of_subset_of_card_le h1 (hmax τ hτ)
    exact hσS (GridFace.eq_of_subset hs h h2 ▸ hτ)
  have hclosS : ∀ τ ∈ S, ∀ ρ ∈ Kf.filter (fun σ => ¬outer σ), ρ.set s ⊆ τ.set s → ρ ∈ S := by
    intro τ hτ ρ hρ h
    rcases Finset.mem_insert.1 (hclos τ (Finset.mem_insert_of_mem hτ) ρ hρ h) with rfl | h'
    · exact absurd h (hnot τ hτ)
    · exact h'
  obtain ⟨F, Ac, Kc, hAco, hAcU, hhF, hdn, hKcc, hKcd, ⟨D⟩, hval⟩ := ih hSK hclosS
  have hfaces : ∀ ρ ∈ Kf, ρ.set s ⊆ σ.set s → ρ.dim < σ.dim → ∀ y ∈ ρ.set s,
      ((y, 0) : 𝔽) ∈ Ac := by
    intro ρ hρK hρσ hρd y hyρ
    refine hdn y ?_
    by_cases ho : outer ρ
    · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨ρ, Finset.mem_filter.2 ⟨hρK, ho⟩, hyρ⟩))
    · refine Or.inr (mem_iUnion₂.2 ⟨ρ, ?_, hyρ⟩)
      have h1 : ρ ∈ Kf.filter (fun σ => ¬outer σ) := Finset.mem_filter.2 ⟨hρK, ho⟩
      rcases Finset.mem_insert.1 (hclos σ (Finset.mem_insert_self _ _) ρ h1 hρσ) with rfl | h'
      · exact absurd hρd (lt_irrefl _)
      · exact h'
  obtain ⟨c, m, hin, Θ, hnearA⟩ := exists_faceChart_near hqp hp hs hKfm hσK hAco hfaces
  have hE₀c : IsClosed (discGridFixed p s δ Kf σ) := by
    refine (IsClosed.union ?_ ?_).prod isClosed_singleton
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · exact Kf.finite_toSet.isClosed_biUnion fun τ _ =>
        isClosed_iUnion_of_finite fun _ => τ.isCompact_set.isClosed
  have hE : ∀ y ∈ σ.inner s, ((y, 0) : 𝔽) ∉ discGridFixed p s δ Kf σ := by
    intro y hyi hyE
    rcases hyE.1 with h1 | h1
    · have h2 := mem_closedBall_zero_iff.1 (hKinb σ hσ (σ.inner_subset hyi))
      have h3 : 1 - δ / 2 ≤ ‖y‖ := h1.1
      linarith
    · obtain ⟨τ, -, hyτ⟩ := mem_iUnion₂.1 h1
      obtain ⟨h, hyτ⟩ := mem_iUnion.1 hyτ
      exact h (GridFace.subset_of_mem_inner hs hyi hyτ)
  obtain ⟨F', Ac', K, hAco', hAcU', hhF', hKc, hKd, D', hkeepA, hnew, hsame, hbase⟩ :=
    exists_fieldStep_of_faceChart (hin := hin) hU hAco hAcU hhF Θ hnearA (Pm σ)
      (fun y hy => hKU (hcore σ hσK y hy))
      (fun y hy => by
        rw [hPm σ hσK]
        exact hval σ hσ hσS y hy) hE₀c hE
  refine DiscGridStage.of_fieldStep hKU hδ hKfm houter hnest hσK (Finset.mem_filter.1 hσ).2 hnot
    (fun τ hτ => (Finset.mem_filter.1 (hSK hτ)).1) hdn hKcc hKcd ⟨D⟩ hval hAco' hAcU' hhF' hKc
    hKd D' hkeepA hnew hsame fun x hx => ?_
  rw [← hPm σ hσK]
  exact hbase x hx

end Novikov.WallSurgery
