module

public import Novikov.Transversality.Step1
public import Novikov.Transversality.Step4

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Module

namespace Novikov.Transversality

variable {m n : ℕ}

theorem pos_of_chart_pos {M : Type} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace m) M]
    (e e' : OpenPartialHomeomorph M (ManifoldHalfSpace m)) {x : M} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) (h : ∀ i : Fin m, i.val = 0 → 0 < (e x).val i) :
    ∀ i : Fin m, i.val = 0 → 0 < (e' x).val i := by
  intro i hi
  let φ := (halfSpaceChart m).trans e.symm
  let s : Set (Fin m → ℝ) := (φ.trans e').source
  have hs : IsOpen s := (φ.trans e').open_source
  let H (u : Fin m → ℝ) : (Fin m → ℝ) × (Fin 0 → ℝ) := (((φ.trans e') u).val, 0)
  have hHc : ContinuousOn H s :=
    (continuous_subtype_val.comp_continuousOn (φ.trans e').continuousOn).prodMk
      continuousOn_const
  have hHi : InjOn H s := fun a ha b hb hab =>
    (φ.trans e').injOn ha hb (Subtype.ext (congrArg Prod.fst hab))
  have hpos := pos_of_mapsTo_halfSpace hs (Nat.add_zero m) H hHc hHi
    fun u _ i hi => ((φ.trans e') u).2 i hi
  have hex : e x ∈ (halfSpaceChart m).target := h
  let u := (halfSpaceChart m).symm (e x)
  have hu : halfSpaceChart m u = e x := (halfSpaceChart m).right_inv hex
  have hφu : φ u = x := by
    change e.symm (halfSpaceChart m u) = x
    rw [hu, e.left_inv hx]
  have hus : u ∈ s := by
    refine ⟨⟨(halfSpaceChart m).map_target hex, ?_⟩, ?_⟩
    · change halfSpaceChart m u ∈ e.target
      rw [hu]
      exact e.map_source hx
    · change φ u ∈ e'.source
      rw [hφu]
      exact hx'
  have h₁ := hpos u hus i hi
  change 0 < (e' (φ u)).val i at h₁
  rwa [hφu] at h₁

theorem mem_boundary_iff_chart {M : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace m) M] (e : OpenPartialHomeomorph M (ManifoldHalfSpace m))
    {x : M} (hx : x ∈ e.source) :
    x ∉ manifoldBoundary m M ↔ ∀ i : Fin m, i.val = 0 → 0 < (e x).val i := by
  let c := chartAt (ManifoldHalfSpace m) x
  have hxc : x ∈ c.source := mem_chart_source _ x
  have h₁ : x ∉ manifoldBoundary m M ↔ ∀ i : Fin m, i.val = 0 → 0 < (c x).val i := by
    constructor
    · intro h i hi
      exact lt_of_le_of_ne ((c x).2 i hi) fun h0 => h ⟨i, hi, h0.symm⟩
    · rintro h ⟨i, hi, h0⟩
      exact (h i hi).ne' h0
  rw [h₁]
  exact ⟨fun h => pos_of_chart_pos c e hxc hx h, fun h => pos_of_chart_pos e c hx hxc h⟩

theorem isOpen_interiorSet (M : Type) [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace m) M] :
    IsOpen (manifoldBoundary m M)ᶜ := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  let c := chartAt (ManifoldHalfSpace m) x
  have hxc : x ∈ c.source := mem_chart_source _ x
  have hpos := (mem_boundary_iff_chart c hxc).mp hx
  have ho : IsOpen {w : ManifoldHalfSpace m | ∀ i : Fin m, i.val = 0 → 0 < w.val i} :=
    (halfSpaceChart m).open_target
  filter_upwards [c.open_source.mem_nhds hxc, (c.continuousAt hxc).preimage_mem_nhds
    (ho.mem_nhds hpos)] with y hy hyp
  exact (mem_boundary_iff_chart c hy).mpr hyp

theorem step_five_of_boundary_subset (h1 : StepOne m n) {M Y : Type} [TopologicalSpace M]
    [MetrizableSpace M] [ChartedSpace (ManifoldHalfSpace m) M] [TopologicalSpace Y] {X : Set Y}
    (hX : IsClosed X) (ξ : NormalMicrobundle X n) (f : C(M, Y)) {C D U V : Set M}
    (hC : IsClosed C) (hD : IsClosed D) (hV : IsOpen V) (hCU : C ⊆ U) (hDV : D ⊆ V)
    (ν₀ : NormalMicrobundle (U ∩ f ⁻¹' X) n) (h₀ : IsMicrobundleTransverse m f ξ U ν₀)
    (hbd : manifoldBoundary m M ⊆ C) :
    ∃ (g : C(M, Y)) (F : f.Homotopy g), IsTransversalityHomotopy m F ξ C D U V ν₀ := by
  classical
  let := metrizableSpaceMetric M
  obtain ⟨N, hN, hCN, hNU⟩ := normal_exists_closure_subset hC h₀.isOpen hCU
  let I : Opens M := ⟨(manifoldBoundary m M)ᶜ, isOpen_interiorSet M⟩
  let ι : C(I, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := I.isOpen.isOpenEmbedding_subtypeVal
  have hchart (x : I) : ∃ e : OpenPartialHomeomorph I (Fin m → ℝ), x ∈ e.source := by
    let c := chartAt (ManifoldHalfSpace m) x.1
    have hxc : x.1 ∈ c.source := mem_chart_source _ x.1
    have : Nonempty I := ⟨x⟩
    let j := hι.toOpenPartialHomeomorph ι
    refine ⟨j.trans (c.trans (halfSpaceChart m).symm), ⟨by simp [j], hxc, ?_⟩⟩
    exact (mem_boundary_iff_chart c hxc).mp x.2
  choose ch hch using hchart
  let : ChartedSpace (Fin m → ℝ) I :=
    { atlas := range ch, chartAt := ch, mem_chart_source := hch
      chart_mem_atlas := fun x => mem_range_self x }
  let d₀ := NormalData.ofMicrobundle ν₀
  have h₀' : IsMicrobundleTransverse m f ξ U d₀.toMicrobundle := by
    rw [NormalData.toMicrobundle_ofMicrobundle]
    exact h₀
  obtain ⟨d₁, hd₁, hd₁t, hd₁r⟩ := transverse_comap h₀' ι hι
  obtain ⟨g₁, F₁, ⟨W₁, hW₁, hCW₁, hfix⟩, W, hCDW, ν, htr, G, hG, hCG, hGν, hGν₀, hGr⟩ :=
    step_four h1 hX ξ (f.comp ι) (C := ι ⁻¹' closure N) (D := ι ⁻¹' D) (U := ι ⁻¹' U)
      (V := ι ⁻¹' V) (isClosed_closure.preimage ι.continuous) (hD.preimage ι.continuous)
      (hV.preimage ι.continuous) (preimage_mono hNU) (preimage_mono hDV) d₁.toMicrobundle hd₁
  let FF (p : unitInterval × M) : Y :=
    if h : p.2 ∈ (I : Set M) then F₁ (p.1, ⟨p.2, h⟩) else f p.2
  have hFFin (t : unitInterval) (x : I) : FF (t, x.1) = F₁ (t, x) := dite_eq_left x.2
  have hFFN (t : unitInterval) (x : M) (hx : x ∈ N) : FF (t, x) = f x := by
    by_cases h : x ∈ (I : Set M)
    · rw [hFFin t ⟨x, h⟩]
      exact hfix t ⟨x, h⟩ (hCW₁ (Or.inl (subset_closure hx)))
    · exact dite_eq_right h
  have hFFc : Continuous FF := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p.2 ∈ (I : Set M)
    · have hk : IsOpenEmbedding (Prod.map (id : unitInterval → unitInterval) ι) :=
        IsOpenEmbedding.id.prodMap hι
      have hpw : p = Prod.map id ι (p.1, ⟨p.2, hp⟩) := rfl
      rw [hpw, ← hk.continuousAt_iff]
      have e : FF ∘ Prod.map id ι = F₁ := funext fun q => hFFin q.1 q.2
      rw [e]
      exact F₁.continuous.continuousAt
    · have hpN : p.2 ∈ N := hCN (hbd (not_not.mp hp))
      have h₂ : ∀ᶠ q : unitInterval × M in 𝓝 p, q.2 ∈ N :=
        continuous_snd.continuousAt.preimage_mem_nhds (hN.mem_nhds hpN)
      refine (f.continuous.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [h₂] with q hq
      exact (hFFN q.1 q.2 hq).symm
  have hF0 (x : M) : FF (0, x) = f x := by
    by_cases h : x ∈ (I : Set M)
    · rw [hFFin 0 ⟨x, h⟩]
      exact F₁.apply_zero _
    · exact dite_eq_right h
  let g : C(M, Y) := ⟨fun x => FF (1, x), hFFc.comp (continuous_const.prodMk continuous_id)⟩
  let F : f.Homotopy g :=
    { toFun := FF
      continuous_toFun := hFFc
      map_zero_left := hF0
      map_one_left := fun _ => rfl }
  have hgι : g.comp ι = g₁ := ContinuousMap.ext fun x =>
    (hFFin 1 x).trans (F₁.apply_one x)
  have hdE : IsMicrobundleTransverse m g₁ ξ W (NormalData.ofMicrobundle ν).toMicrobundle := by
    rw [NormalData.toMicrobundle_ofMicrobundle]
    exact htr
  have hpush : ∃ d' : NormalData n ((ι '' W) ∩ g ⁻¹' X),
      IsMicrobundleTransverse m g ξ (ι '' W) d'.toMicrobundle ∧ d'.total = ι '' ν.total ∧
        ∀ z (hz : z ∈ ν.total), d'.retr (ι z) = ι (ν.bundle.projection ⟨z, hz⟩).val := by
    have key (φ : C(I, Y)) (hφ : g.comp ι = φ) (dd : NormalData n (W ∩ φ ⁻¹' X))
        (ht : IsMicrobundleTransverse m φ ξ W dd.toMicrobundle) :
        ∃ d' : NormalData n ((ι '' W) ∩ g ⁻¹' X),
          IsMicrobundleTransverse m g ξ (ι '' W) d'.toMicrobundle ∧ d'.total = ι '' dd.total ∧
            ∀ z ∈ dd.total, d'.retr (ι z) = ι (dd.retr z) := by
      subst hφ
      exact transverse_map ι hι ht
    obtain ⟨d', h₂, h₃, h₄⟩ := key g₁ hgι (NormalData.ofMicrobundle ν) hdE
    refine ⟨d', h₂, h₃, fun z hz => ?_⟩
    rw [h₄ z hz, NormalData.ofMicrobundle_retr ν hz]
  obtain ⟨d₂, hd₂, hd₂t, hd₂r⟩ := hpush
  have hgN (x : M) (hx : x ∈ N) : g x = f x := hFFN 1 x hx
  have hbN : U ∩ f ⁻¹' X ∩ N = N ∩ f ⁻¹' X := by
    ext x
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hNU (subset_closure h.1), h.2⟩, h.1⟩⟩
  let dN := d₀.restrict N hN hbN.symm
  have hdN : IsMicrobundleTransverse m f ξ N dN.toMicrobundle :=
    transverse_mono h₀' hN dN (fun z hz => hz.1.2) (fun z hz => hz.1.1) rfl
  have hbN' : N ∩ g ⁻¹' X = N ∩ f ⁻¹' X := by
    ext x
    exact ⟨fun h => ⟨h.1, show f x ∈ X from hgN x h.1 ▸ h.2⟩,
      fun h => ⟨h.1, show g x ∈ X from (hgN x h.1).symm ▸ h.2⟩⟩
  have hdN' : IsMicrobundleTransverse m g ξ N (dN.congr hbN'.symm).toMicrobundle :=
    transverse_congr hdN (fun x hx => (hgN x hx).symm) _ rfl rfl
  let G₂ : Set M := ι '' G
  have hG₂ : IsOpen G₂ := hι.isOpenMap _ hG
  have hG₂r : ∀ z ∈ G₂, z ∈ d₀.total ∧ z ∈ d₂.total ∧ d₂.retr z = d₀.retr z := by
    rintro _ ⟨x, hx, rfl⟩
    have h₂ := (hd₁t x).mp (hGν₀ hx)
    have h₃ := hd₂r x (hGν hx)
    have h₄ := hd₁r x (hGν₀ hx)
    exact ⟨h₂.1, hd₂t ▸ mem_image_of_mem ι (hGν hx),
      h₃.trans ((congrArg ι (hGr ⟨x, hx⟩)).trans h₄)⟩
  have hov : (N ∩ g ⁻¹' X) ∩ ((ι '' W) ∩ g ⁻¹' X) ⊆ G₂ := by
    rintro z ⟨⟨hzN, hzX⟩, ⟨x, hx, rfl⟩, -⟩
    refine mem_image_of_mem ι (hCG ⟨subset_closure hzN, ?_⟩)
    rw [← hgι]
    exact hzX
  obtain ⟨d, htrd, -, O, hO, hLO, hfirst⟩ := transverse_union hX hdN' hd₂ hG₂ hov
    (fun z hz _ _ => (hG₂r z hz).2.2.symm)
  have hWfix : ∃ Wf : Set M, IsOpen Wf ∧ C ∪ Vᶜ ⊆ Wf ∧
      ∀ t : unitInterval, ∀ x ∈ Wf, F (t, x) = f x := by
    have hfixn : ∀ x ∈ C ∪ Vᶜ, ∀ᶠ y in 𝓝 x, ∀ t : unitInterval, FF (t, y) = f y := by
      intro x hx
      by_cases hxI : x ∈ (I : Set M)
      · have h₁ : (⟨x, hxI⟩ : I) ∈ W₁ :=
          hCW₁ (hx.imp (fun h => subset_closure (hCN h)) id)
        filter_upwards [(hι.isOpenMap _ hW₁).mem_nhds ⟨_, h₁, rfl⟩] with y hy t
        obtain ⟨w, hw, rfl⟩ := hy
        exact (hFFin t w).trans (hfix t w hw)
      · have h₁ : x ∈ N := hCN (hbd (not_not.mp hxI))
        filter_upwards [hN.mem_nhds h₁] with y hy t
        exact hFFN t y hy
    exact ⟨interior {y | ∀ t : unitInterval, FF (t, y) = f y}, isOpen_interior,
      fun x hx => mem_interior_iff_mem_nhds.mpr (hfixn x hx),
      fun t x hx => interior_subset (s := {y | ∀ t : unitInterval, FF (t, y) = f y}) hx t⟩
  refine ⟨g, F, hWfix, N ∪ ι '' W, ?_, d.toMicrobundle, htrd, ?_⟩
  · rintro x (hx | hx)
    · exact Or.inl (hCN hx)
    · by_cases hxI : x ∈ (I : Set M)
      · exact Or.inr ⟨⟨x, hxI⟩, hCDW (Or.inr hx), rfl⟩
      · exact Or.inl (hCN (hbd (not_not.mp hxI)))
  · have hsub (x : M) (hx : x ∈ C ∩ g ⁻¹' X) : x ∈ N ∩ g ⁻¹' X := ⟨hCN hx.1, hx.2⟩
    refine ⟨O ∩ d.total ∩ dN.total, (hO.inter d.isOpen_total).inter dN.isOpen_total,
      fun x hx => ⟨⟨hLO (hsub x hx), d.subset_total ⟨Or.inl (hCN hx.1), hx.2⟩⟩,
        dN.subset_total (hbN' ▸ hsub x hx)⟩, fun z hz => hz.1.2, fun z hz => hz.2.1.1, fun z => ?_⟩
    change d.retr z.1 = (ν₀.bundle.projection ⟨z.1, z.2.2.1.1⟩).val
    rw [hfirst z.1 z.2.1.1 z.2.1.2 z.2.2]
    exact NormalData.ofMicrobundle_retr ν₀ z.2.2.1.1

end Novikov.Transversality
