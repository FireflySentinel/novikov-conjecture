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

def discGridDone (s δ : ℝ) (Kf : Finset (GridFace q)) (outer : GridFace q → Prop)
    [DecidablePred outer] (S : Finset (GridFace q)) : Set (𝔼 q) :=
  {y | 1 - δ / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1} ∪ (⋃ σ ∈ Kf.filter outer, σ.set s) ∪ ⋃ σ ∈ S, σ.set s

def DiscGridStage {U : Set 𝔽} (Φ : FrameFieldOn n (M := M) U) (s δ : ℝ) (Kf : Finset (GridFace q))
    (outer : GridFace q → Prop) [DecidablePred outer] (V : GridFace q → Set M)
    (S : Finset (GridFace q)) : Prop :=
  ∃ (F : FrameFieldOn n (M := M) U) (Ac Kc : Set 𝔽), IsOpen Ac ∧ Ac ⊆ U ∧ Holonomic F Ac ∧
    (∀ y ∈ discGridDone s δ Kf outer S, ((y, 0) : 𝔽) ∈ Ac) ∧ IsCompact Kc ∧
    Disjoint Kc (discRim q p) ∧ Nonempty (FieldDeformation Φ F Kc) ∧
    ∀ τ ∈ Kf.filter (fun τ => ¬outer τ), τ ∉ S → ∀ y ∈ τ.set s, fieldBase F (y, 0) ∈ V τ

def discGridFixed (p : ℕ) (s δ : ℝ) (Kf : Finset (GridFace q)) (σ : GridFace q) :
    Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) :=
  ({y : 𝔼 q | 1 - δ / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1} ∪
    ⋃ τ ∈ Kf, ⋃ _ : ¬σ.set s ⊆ τ.set s, τ.set s) ×ˢ {0}

open scoped Classical in
theorem DiscGridStage.of_fieldStep {U : Set 𝔽} (hKU : discCore q p ⊆ U)
    {Φ : FrameFieldOn n (M := M) U} {s δ : ℝ} (hδ : 0 < δ) {Kf : Finset (GridFace q)}
    (hKfm : ∀ σ, σ ∈ Kf ↔ σ.set s ⊆ closedBall 0 1) {outer : GridFace q → Prop}
    [DecidablePred outer] (houter : ∀ σ τ : GridFace q, σ.set s ⊆ τ.set s → outer τ → outer σ)
    {V : GridFace q → Set M}
    (hnest : ∀ σ ∈ Kf, ∀ τ ∈ Kf, σ.set s ⊆ τ.set s → σ ≠ τ → V σ ⊆ V τ)
    {σ : GridFace q} {S : Finset (GridFace q)} (hσK : σ ∈ Kf) (hσo : ¬outer σ)
    (hnot : ∀ τ ∈ S, ¬σ.set s ⊆ τ.set s) (hSK : ∀ τ ∈ S, τ ∈ Kf)
    {F F' : FrameFieldOn n (M := M) U} {Ac Ac' Kc K : Set 𝔽}
    (hdn : ∀ y ∈ discGridDone s δ Kf outer S, ((y, 0) : 𝔽) ∈ Ac) (hKcc : IsCompact Kc)
    (hKcd : Disjoint Kc (discRim q p)) (D : Nonempty (FieldDeformation Φ F Kc))
    (hval : ∀ τ ∈ Kf.filter (fun τ => ¬outer τ), τ ∉ S → ∀ y ∈ τ.set s,
      fieldBase F (y, 0) ∈ V τ)
    (hAco' : IsOpen Ac') (hAcU' : Ac' ⊆ U) (hhF' : Holonomic F' Ac') (hKc : IsCompact K)
    (hKd : Disjoint K (discGridFixed p s δ Kf σ)) (D' : Nonempty (FieldDeformation F F' K))
    (hkeepA : ∀ y, ((y, 0) : 𝔽) ∈ Ac → ((y, 0) : 𝔽) ∈ discGridFixed p s δ Kf σ →
      ((y, 0) : 𝔽) ∈ Ac')
    (hnew : ∀ y ∈ σ.set s, ((y, 0) : 𝔽) ∈ Ac')
    (hsame : ∀ y, ((y, 0) : 𝔽) ∈ discGridFixed p s δ Kf σ →
      fieldBase F' (y, 0) = fieldBase F (y, 0))
    (hbase : ∀ x ∈ U, fieldBase F' x = fieldBase F x ∨ fieldBase F' x ∈ V σ) :
    DiscGridStage Φ s δ Kf outer V (insert σ S) := by
  have hfix : ∀ y : 𝔼 q, 1 - δ / 2 ≤ ‖y‖ → ‖y‖ ≤ 1 → ((y, 0) : 𝔽) ∈ discGridFixed p s δ Kf σ :=
    fun _ h1 h2 => ⟨Or.inl ⟨h1, h2⟩, rfl⟩
  have hfix' : ∀ τ ∈ Kf, ¬σ.set s ⊆ τ.set s → ∀ y ∈ τ.set s,
      ((y, 0) : 𝔽) ∈ discGridFixed p s δ Kf σ := fun τ hτ h y hy =>
    ⟨Or.inr (mem_iUnion₂.2 ⟨τ, hτ, mem_iUnion.2 ⟨h, hy⟩⟩), rfl⟩
  obtain ⟨D⟩ := D
  obtain ⟨D'⟩ := D'
  refine ⟨F', Ac', Kc ∪ K, hAco', hAcU', hhF', fun y hy => ?_, hKcc.union hKc, ?_,
    nonempty_fieldDeformation_trans D D', fun τ hτ hτn y hy => ?_⟩
  · have hold : y ∈ discGridDone s δ Kf outer S → ((y, 0) : 𝔽) ∈ discGridFixed p s δ Kf σ →
        ((y, 0) : 𝔽) ∈ Ac' := fun h1 h2 => hkeepA y (hdn y h1) h2
    rcases hy with (hy | hy) | hy
    · exact hold (Or.inl (Or.inl hy)) (hfix y hy.1 hy.2)
    · obtain ⟨τ, hτ, hyτ⟩ := mem_iUnion₂.1 hy
      obtain ⟨hτK, hτo⟩ := Finset.mem_filter.1 hτ
      exact hold (Or.inl (Or.inr hy)) (hfix' τ hτK (fun h => hσo (houter σ τ h hτo)) y hyτ)
    · obtain ⟨τ, hτ, hyτ⟩ := mem_iUnion₂.1 hy
      rcases Finset.mem_insert.1 hτ with rfl | hτ'
      · exact hnew y hyτ
      · exact hold (Or.inr (mem_iUnion₂.2 ⟨τ, hτ', hyτ⟩)) (hfix' τ (hSK τ hτ') (hnot τ hτ') y hyτ)
  · refine disjoint_union_left.2 ⟨hKcd, Set.disjoint_left.2 fun x hx hxr => ?_⟩
    have h1 := mem_sphere_zero_iff_norm.1 hxr.1
    have h2 := hfix x.1 (by linarith) h1.le
    have e : x = (x.1, 0) := Prod.ext rfl hxr.2
    exact hKd.le_bot ⟨hx, e ▸ h2⟩
  · have hτK : τ ∈ Kf := (Finset.mem_filter.1 hτ).1
    rw [Finset.mem_insert, not_or] at hτn
    by_cases hστ : σ.set s ⊆ τ.set s
    · have hyU : ((y, 0) : 𝔽) ∈ U := hKU ⟨(hKfm τ).1 hτK hy, rfl⟩
      rcases hbase _ hyU with h1 | h1
      · rw [h1]
        exact hval τ hτ hτn.2 y hy
      · exact hnest σ hσK τ hτK hστ (Ne.symm hτn.1) h1
    · rw [hsame y (hfix' τ hτK hστ y hy)]
      exact hval τ hτ hτn.2 y hy

end Novikov.WallSurgery
