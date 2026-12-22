module

public import Novikov.HomotopySphere.Framed.Parallelizable.TubeEmbedding
public import Novikov.HomotopySphere.Framed.Parallelizable.NullHomotopic
public import Novikov.HomotopySphere.Framed.Parallelizable.Orient
public import Novikov.HomotopySphere.Framed.Cobordant.Embedding
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff unitInterval Topology.Homotopy RealInnerProductSpace

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization IsSmoothOpenEmbedding)

namespace Framed

theorem exists_open_injOn_relative {n N k : ℕ}
    (M : OrientedHomotopySphere.{u} n) (V : CompactManifold.{u} (manifoldModel (n + 1)))
    (β : BoundaryParametrization M.toCompactManifold V) {c : M.space × EuclideanHalfSpace 1 → V}
    (hc : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) c)
    (hc0 : ∀ x, c (x, halfLine 0 le_rfl) = β x) {δ' : ℝ} (hδ'0 : 0 < δ')
    {Ψ₀ : M.space × (Fin k → ℝ) → (Fin N → ℝ)} {Ψ : V × (Fin k → ℝ) → (Fin N → ℝ) × ℝ}
    (hΨcol : ∀ x (s : EuclideanHalfSpace 1) (v : Fin k → ℝ), s.1 0 ≤ 2 * δ' →
      Ψ (c (x, s), v) = (Ψ₀ (x, v), s.1 0))
    (hzero₀ : ∀ x, ∃ Φ₀ : PartialDiffeomorph ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
      𝓘(ℝ, Fin N → ℝ) (M.space × (Fin k → ℝ)) (Fin N → ℝ) ∞,
        (x, 0) ∈ Φ₀.source ∧ EqOn Ψ₀ Φ₀ Φ₀.source)
    (hint : ∀ w ∈ (manifoldModel (n + 1)).interior V,
      ∃ O : Set (V × (Fin k → ℝ)), IsOpen O ∧ (w, 0) ∈ O ∧ InjOn Ψ O ∧
        ∀ U ⊆ O, IsOpen U → IsOpen (Ψ '' U)) :
    ∀ w : V, ∃ O : Set (V × (Fin k → ℝ)), IsOpen O ∧ (w, 0) ∈ O ∧ InjOn Ψ O ∧
      ∀ p ∈ O, ∀ U ∈ 𝓝 p, Ψ '' U ∈ 𝓝[{q : (Fin N → ℝ) × ℝ | 0 ≤ q.2}] (Ψ p) := by
  set H : Set ((Fin N → ℝ) × ℝ) := {q | 0 ≤ q.2} with hH
  set Good : V × (Fin k → ℝ) → Prop := fun p => ∀ U ∈ 𝓝 p, Ψ '' U ∈ 𝓝[H] (Ψ p) with hGood
  have hlocal : ∀ w : V, ∃ O : Set (V × (Fin k → ℝ)), IsOpen O ∧ (w, 0) ∈ O ∧ InjOn Ψ O ∧
      ∀ p ∈ O, Good p := by
    intro w
    rcases (manifoldModel (n + 1)).isInteriorPoint_or_isBoundaryPoint w with hw | hw
    · obtain ⟨O, hO, hwO, hinj, hopen⟩ := hint w hw
      refine ⟨O, hO, hwO, hinj, fun p hp U hU => ?_⟩
      obtain ⟨U', hU'U, hU'o, hpU'⟩ := _root_.mem_nhds_iff.1 (inter_mem hU (hO.mem_nhds hp))
      refine mem_nhdsWithin_of_mem_nhds (mem_of_superset
        ((hopen U' (hU'U.trans inter_subset_right) hU'o).mem_nhds (mem_image_of_mem _ hpU')) ?_)
      exact image_mono (hU'U.trans inter_subset_left)
    · have hwb : w ∈ range β := by
        rw [β.range_eq]
        exact hw
      obtain ⟨x, rfl⟩ := hwb
      obtain ⟨Φ₀, hx, hΦ₀⟩ := hzero₀ x
      set cm : (M.space × EuclideanHalfSpace 1) × (Fin k → ℝ) → V × (Fin k → ℝ) :=
        Prod.map c id with hcm
      have hcmo : IsOpenEmbedding cm := hc.isOpenEmbedding.prodMap IsOpenEmbedding.id
      set O₀ : Set ((M.space × EuclideanHalfSpace 1) × (Fin k → ℝ)) :=
        {q | q.1.2.1 0 < 2 * δ' ∧ (q.1.1, q.2) ∈ Φ₀.source} with hO₀
      have hO₀o : IsOpen O₀ := by
        refine (isOpen_lt (continuous_height.comp (continuous_snd.comp continuous_fst))
          continuous_const).inter (Φ₀.open_source.preimage ?_)
        exact (continuous_fst.comp continuous_fst).prodMk continuous_snd
      refine ⟨cm '' O₀, hcmo.isOpenMap _ hO₀o, ?_, ?_, ?_⟩
      · refine ⟨((x, halfLine 0 le_rfl), 0), ⟨?_, hx⟩, Prod.ext (hc0 x) rfl⟩
        change (0 : ℝ) < 2 * δ'
        positivity
      · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ he
        have e1 := hΨcol q.1.1 q.1.2 q.2 hq.1.le
        have e2 := hΨcol q'.1.1 q'.1.2 q'.2 hq'.1.le
        change Ψ (c q.1, q.2) = Ψ (c q'.1, q'.2) at he
        rw [show c q.1 = c (q.1.1, q.1.2) from rfl, show c q'.1 = c (q'.1.1, q'.1.2) from rfl,
          e1, e2] at he
        obtain ⟨h2, h3⟩ := Prod.mk.inj he
        rw [hΦ₀ hq.2, hΦ₀ hq'.2] at h2
        obtain ⟨h4, h5⟩ := Prod.mk.inj (Φ₀.toPartialEquiv.injOn hq.2 hq'.2 h2)
        have h6 : q.1.2 = q'.1.2 := by
          rw [← halfLine_coordinate q.1.2, ← halfLine_coordinate q'.1.2]
          exact Subtype.ext (congrArg timeCoordinate h3)
        have h7 : q = q' := Prod.ext (Prod.ext h4 h6) h5
        rw [h7]
      · rintro _ ⟨q, hq, rfl⟩ U hU
        have hU' : cm ⁻¹' U ∩ O₀ ∈ 𝓝 q :=
          inter_mem (hcmo.continuous.continuousAt.preimage_mem_nhds hU) (hO₀o.mem_nhds hq)
        set τ : (M.space × (Fin k → ℝ)) × ℝ → (M.space × EuclideanHalfSpace 1) × (Fin k → ℝ) :=
          fun r => ((r.1.1, halfLine (max r.2 0) (le_max_right _ _)), r.1.2) with hτ
        have hτc : Continuous τ :=
          ((continuous_fst.comp continuous_fst).prodMk
            (continuous_halfLine_max.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_fst)
        have hτq : τ ((q.1.1, q.2), q.1.2.1 0) = q :=
          Prod.ext (Prod.ext rfl (halfLine_max_coordinate q.1.2)) rfl
        have hW : τ ⁻¹' (cm ⁻¹' U ∩ O₀) ∈ 𝓝 ((q.1.1, q.2), q.1.2.1 0) := by
          refine hτc.continuousAt.preimage_mem_nhds ?_
          rw [hτq]
          exact hU'
        rw [nhds_prod_eq] at hW
        obtain ⟨W₁, hW₁, W₂, hW₂, hsub⟩ := mem_prod_iff.1 hW
        have hΨq : Ψ (cm q) = (Ψ₀ (q.1.1, q.2), q.1.2.1 0) := hΨcol q.1.1 q.1.2 q.2 hq.1.le
        have himg : Ψ₀ '' (W₁ ∩ Φ₀.source) ∈ 𝓝 (Ψ₀ (q.1.1, q.2)) := by
          have h2 := Φ₀.toOpenPartialHomeomorph.image_mem_nhds (s := W₁ ∩ Φ₀.source) hq.2
            (inter_mem hW₁ (Φ₀.open_source.mem_nhds hq.2))
          have e : Φ₀.toOpenPartialHomeomorph '' (W₁ ∩ Φ₀.source) = Ψ₀ '' (W₁ ∩ Φ₀.source) :=
            image_congr fun r hr => (hΦ₀ hr.2).symm
          have e2 : Φ₀.toOpenPartialHomeomorph (q.1.1, q.2) = Ψ₀ (q.1.1, q.2) := (hΦ₀ hq.2).symm
          rwa [e, e2] at h2
        rw [hΨq]
        have hprod : (Ψ₀ '' (W₁ ∩ Φ₀.source)) ×ˢ W₂ ∈ 𝓝 (Ψ₀ (q.1.1, q.2), q.1.2.1 0) :=
          prod_mem_nhds himg hW₂
        refine mem_of_superset (inter_mem_nhdsWithin H hprod) ?_
        rintro ⟨y, t⟩ ⟨ht, ⟨r, hr, hry⟩, htW⟩
        have hτr : τ (r, t) ∈ cm ⁻¹' U ∩ O₀ := hsub (mk_mem_prod hr.1 htW)
        refine ⟨cm (τ (r, t)), hτr.1, ?_⟩
        have e : max t 0 = t := max_eq_left ht
        have h3 := hΨcol r.1 (halfLine (max t 0) (le_max_right _ _)) r.2 hτr.2.1.le
        change Ψ (c (r.1, halfLine (max t 0) (le_max_right _ _)), r.2) = (y, t)
        rw [h3]
        exact Prod.ext hry e
  exact hlocal

end Framed

end Novikov.HomotopySphere
