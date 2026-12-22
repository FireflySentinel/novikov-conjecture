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

theorem exists_radius_injOn {n N k : ℕ}
    (M : OrientedHomotopySphere.{u} n) (V : CompactManifold.{u} (manifoldModel (n + 1)))
    {c : M.space × EuclideanHalfSpace 1 → V}
    (hc : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) c)
    {β : M.space → V} (hc0 : ∀ x, c (x, halfLine 0 le_rfl) = β x) {j₀ : M.space → Fin N → ℝ}
    (hj : ContMDiff (closedModel n) 𝓘(ℝ, Fin N → ℝ) ∞ j₀) (hjc : ∀ x, j₀ x ∈ cubeInterior N)
    {f : V → (Fin N → ℝ) × ℝ}
    (hfs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ f) (hfinj : Injective f)
    (hfI : ∀ w, (f w).2 ∈ Icc (0 : ℝ) 1) (hf0 : ∀ w, (f w).2 = 0 → w ∈ range β)
    {δ' : ℝ} (hδ'0 : 0 < δ') {A₀ : M.space → (Fin k → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hA₀s : ContMDiff (closedModel n) 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin N → ℝ)) ∞ A₀)
    {A : V → (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ}
    (hAs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ) ∞ A)
    (hcol : ∀ x (s : EuclideanHalfSpace 1) (v : Fin k → ℝ), s.1 0 ≤ 2 * δ' →
      f (c (x, s)) + A (c (x, s)) v = (j₀ x + A₀ x v, s.1 0))
    (hzero₀ : ∀ x, ∃ Φ₀ : PartialDiffeomorph ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
      𝓘(ℝ, Fin N → ℝ) (M.space × (Fin k → ℝ)) (Fin N → ℝ) ∞,
        (x, 0) ∈ Φ₀.source ∧ EqOn (fun p => j₀ p.1 + A₀ p.1 p.2) Φ₀ Φ₀.source)
    (hlocal : ∀ w : V, ∃ O : Set (V × (Fin k → ℝ)), IsOpen O ∧ (w, 0) ∈ O ∧
      InjOn (fun p => f p.1 + A p.1 p.2) O ∧
      ∀ p ∈ O, ∀ U ∈ 𝓝 p, (fun p => f p.1 + A p.1 p.2) '' U ∈
        𝓝[{q : (Fin N → ℝ) × ℝ | 0 ≤ q.2}] (f p.1 + A p.1 p.2)) :
    ∃ ρ > (0 : ℝ),
      InjOn (fun p => f p.1 + A p.1 p.2) (univ ×ˢ ball (0 : Fin k → ℝ) ρ) ∧
      (∀ p ∈ (univ : Set V) ×ˢ ball (0 : Fin k → ℝ) ρ, ∀ U ∈ 𝓝 p,
        (fun p => f p.1 + A p.1 p.2) '' U ∈
          𝓝[{q : (Fin N → ℝ) × ℝ | 0 ≤ q.2}] (f p.1 + A p.1 p.2)) ∧
      (∀ p ∈ (univ : Set V) ×ˢ ball (0 : Fin k → ℝ) ρ, 0 ≤ (f p.1 + A p.1 p.2).2) ∧
      ∀ x (v : Fin k → ℝ), ‖v‖ < ρ →
        (∃ Φ₀ : PartialDiffeomorph ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
          𝓘(ℝ, Fin N → ℝ) (M.space × (Fin k → ℝ)) (Fin N → ℝ) ∞,
            (x, v) ∈ Φ₀.source ∧ EqOn (fun p => j₀ p.1 + A₀ p.1 p.2) Φ₀ Φ₀.source) ∧
          j₀ x + A₀ x v ∈ cubeInterior N := by
  set Ψ₀ : M.space × (Fin k → ℝ) → (Fin N → ℝ) := fun p => j₀ p.1 + A₀ p.1 p.2 with hΨ₀
  have hΨ₀s : ContMDiff ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin N → ℝ) ∞ Ψ₀ :=
    (hj.comp contMDiff_fst).add ((hA₀s.comp contMDiff_fst).clm_apply contMDiff_snd)
  set Ψ : V × (Fin k → ℝ) → (Fin N → ℝ) × ℝ := fun p => f p.1 + A p.1 p.2 with hΨ
  have hΨs : ContMDiff ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin k → ℝ))
      𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ Ψ :=
    (hfs.comp contMDiff_fst).add ((hAs.comp contMDiff_fst).clm_apply contMDiff_snd)
  have hΨcol : ∀ x (s : EuclideanHalfSpace 1) (v : Fin k → ℝ), s.1 0 ≤ 2 * δ' →
      Ψ (c (x, s), v) = (Ψ₀ (x, v), s.1 0) := hcol
  set H : Set ((Fin N → ℝ) × ℝ) := {q | 0 ≤ q.2} with hH
  set Good : V × (Fin k → ℝ) → Prop := fun p => ∀ U ∈ 𝓝 p, Ψ '' U ∈ 𝓝[H] (Ψ p) with hGood
  have hlocal' : ∀ w : V, ∃ O : Set (V × (Fin k → ℝ)), IsOpen O ∧ (w, 0) ∈ O ∧ InjOn Ψ O ∧
      ∀ p ∈ O, Good p := hlocal
  have hfinj' : InjOn Ψ (range fun w : V => (w, (0 : Fin k → ℝ))) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    simp only [hΨ, map_zero, add_zero] at h
    rw [hfinj h]
  have hZc : IsCompact (range fun w : V => (w, (0 : Fin k → ℝ))) :=
    isCompact_range (continuous_id.prodMk continuous_const)
  obtain ⟨t, ht, htinj⟩ := hfinj'.exists_mem_nhdsSet hZc
    (fun p _ => hΨs.continuous.continuousAt) (by
      rintro _ ⟨w, rfl⟩
      obtain ⟨O, hO, hwO, hinj, -⟩ := hlocal' w
      exact ⟨O, hO.mem_nhds hwO, hinj⟩)
  choose O hOo hwO _ hOg using hlocal'
  set G₁ : Set (V × (Fin k → ℝ)) := interior t ∩ ⋃ w, O w with hG₁
  have hG₁o : IsOpen G₁ := isOpen_interior.inter (isOpen_iUnion hOo)
  have hG₁Z : (univ : Set V) ×ˢ ({0} : Set (Fin k → ℝ)) ⊆ G₁ := by
    rintro ⟨w, v⟩ ⟨-, rfl⟩
    exact ⟨subset_interior_iff_mem_nhdsSet.mpr ht ⟨w, rfl⟩, mem_iUnion.2 ⟨w, hwO w⟩⟩
  set G₂ : Set (M.space × (Fin k → ℝ)) := {q | (∃ Φ₀ : PartialDiffeomorph
      ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin N → ℝ) (M.space × (Fin k → ℝ))
      (Fin N → ℝ) ∞, q ∈ Φ₀.source ∧ EqOn Ψ₀ Φ₀ Φ₀.source) ∧ Ψ₀ q ∈ cubeInterior N} with hG₂
  have hG₂o : IsOpen G₂ := by
    refine IsOpen.inter (isOpen_iff_mem_nhds.2 fun q hq => ?_)
      (isOpen_cubeInterior.preimage hΨ₀s.continuous)
    obtain ⟨Φ₀, hqΦ, heq⟩ := hq
    exact mem_of_superset (Φ₀.open_source.mem_nhds hqΦ) fun r hr => ⟨Φ₀, hr, heq⟩
  have hG₂Z : (univ : Set M.space) ×ˢ ({0} : Set (Fin k → ℝ)) ⊆ G₂ := by
    rintro ⟨x, v⟩ ⟨-, rfl⟩
    refine ⟨hzero₀ x, ?_⟩
    change j₀ x + A₀ x 0 ∈ cubeInterior N
    rw [map_zero, add_zero]
    exact hjc x
  set far : Set V := (c '' (univ ×ˢ {s | s.1 0 < δ'}))ᶜ with hfar
  have hfarc : IsCompact far :=
    (hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod
      (isOpen_lt continuous_height continuous_const))).isClosed_compl.isCompact
  obtain ⟨m, hm, hmle⟩ : ∃ m > (0 : ℝ), ∀ w ∈ far, m ≤ (f w).2 := by
    rcases far.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun w hw => absurd hw (he ▸ notMem_empty w)⟩
    · obtain ⟨w, hw, hmin⟩ := hfarc.exists_isMinOn hne
        (continuous_snd.comp hfs.continuous).continuousOn
      refine ⟨(f w).2, lt_of_le_of_ne (hfI w).1 fun h0 => hw ?_, fun y hy => hmin hy⟩
      obtain ⟨x, hx⟩ := hf0 w h0.symm
      refine ⟨(x, halfLine 0 le_rfl), ⟨mem_univ _, ?_⟩, (hc0 x).trans hx⟩
      change (0 : ℝ) < δ'
      exact hδ'0
  set G₃ : Set (V × (Fin k → ℝ)) := G₁ ∩ {p | p.1 ∈ far → ‖(A p.1 p.2).2‖ < m} with hG₃
  have hG₃o : IsOpen (G₁ ∩ {p : V × (Fin k → ℝ) | ‖(A p.1 p.2).2‖ < m}) :=
    hG₁o.inter (isOpen_lt (continuous_norm.comp (continuous_snd.comp
      ((hAs.continuous.comp continuous_fst).clm_apply continuous_snd))) continuous_const)
  have hG₃Z : (univ : Set V) ×ˢ ({0} : Set (Fin k → ℝ)) ⊆
      G₁ ∩ {p : V × (Fin k → ℝ) | ‖(A p.1 p.2).2‖ < m} := by
    rintro ⟨w, v⟩ h
    refine ⟨hG₁Z h, ?_⟩
    obtain ⟨-, rfl⟩ := h
    change ‖(A w 0).2‖ < m
    rw [map_zero, Prod.snd_zero, norm_zero]
    exact hm
  obtain ⟨u₁, v₁, -, hv₁, hu₁, h0v₁, huv₁⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hG₃o hG₃Z
  obtain ⟨u₂, v₂, -, hv₂, hu₂, h0v₂, huv₂⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hG₂o hG₂Z
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (hv₁.inter hv₂) 0 ⟨h0v₁ rfl, h0v₂ rfl⟩
  have hsub₁ : ∀ w : V, ∀ v : Fin k → ℝ, ‖v‖ < ρ →
      (w, v) ∈ G₁ ∩ {p : V × (Fin k → ℝ) | ‖(A p.1 p.2).2‖ < m} := fun w v hv =>
    huv₁ ⟨hu₁ (mem_univ w), (hball (mem_ball_zero_iff.mpr hv)).1⟩
  have hsub₂ : ∀ x : M.space, ∀ v : Fin k → ℝ, ‖v‖ < ρ → (x, v) ∈ G₂ := fun x v hv =>
    huv₂ ⟨hu₂ (mem_univ x), (hball (mem_ball_zero_iff.mpr hv)).2⟩
  set S : Set (V × (Fin k → ℝ)) := univ ×ˢ ball 0 ρ with hS
  have hSinj : InjOn Ψ S := by
    refine htinj.mono fun p hp => ?_
    exact interior_subset (hsub₁ p.1 p.2 (mem_ball_zero_iff.1 hp.2)).1.1
  have hSgood : ∀ p ∈ S, Good p := by
    intro p hp
    have h := (hsub₁ p.1 p.2 (mem_ball_zero_iff.1 hp.2)).1.2
    obtain ⟨w, hw⟩ := mem_iUnion.1 h
    exact hOg w _ hw
  have hSH : ∀ p ∈ S, Ψ p ∈ H := by
    rintro ⟨w, v⟩ hp
    have h := (hsub₁ w v (mem_ball_zero_iff.1 hp.2)).2
    change 0 ≤ (f w).2 + (A w v).2
    by_cases hw : w ∈ far
    · have h1' := hmle w hw
      have h2 : ‖(A w v).2‖ < m := h
      rw [Real.norm_eq_abs, abs_lt] at h2
      linarith [h2.1]
    · rw [hfar, mem_compl_iff, not_not] at hw
      obtain ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ := hw
      have hs' : s.1 0 ≤ 2 * δ' := by
        change s.1 0 < δ' at hs
        linarith
      have h3 := congrArg Prod.snd (hΨcol x s v hs')
      change (f (c (x, s))).2 + (A (c (x, s)) v).2 = s.1 0 at h3
      rw [h3]
      exact s.2
  exact ⟨ρ, hρ, hSinj, hSgood, hSH, hsub₂⟩

end Framed

end Novikov.HomotopySphere
