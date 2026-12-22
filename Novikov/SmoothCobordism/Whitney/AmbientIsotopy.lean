module

public import Novikov.SmoothStructure.Smooth
public import Novikov.SmoothStructure.Product.Structure
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.DiffStructure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]

theorem eq_of_forall_mem_common (σ σ' : DiffStructure I M)
    (h : ∀ x : M, ∃ c ∈ σ.atlas, c ∈ σ'.atlas ∧ x ∈ c.source) : σ = σ' := by
  have key : ∀ τ τ' : DiffStructure I M,
      (∀ x : M, ∃ c ∈ τ.atlas, c ∈ τ'.atlas ∧ x ∈ c.source) → τ.atlas ⊆ τ'.atlas := by
    intro τ τ' hc e he
    refine τ'.maximal e fun e' he' => ?_
    refine (contDiffGroupoid ∞ I).locality fun x hx => ?_
    obtain ⟨c, hc1, hc2, hxc⟩ := hc (e.symm x)
    set s : Set H := e.target ∩ e.symm ⁻¹' c.source with hs
    have hso : IsOpen s := e.isOpen_inter_preimage_symm c.open_source
    have hxs : x ∈ s := ⟨hx.1, hxc⟩
    refine ⟨s, hso, hxs, ?_⟩
    have h1 : e.symm.trans c ∈ contDiffGroupoid ∞ I := τ.compatible e he c hc1
    have h2 : c.symm.trans e' ∈ contDiffGroupoid ∞ I := τ'.compatible c hc2 e' he'
    refine (contDiffGroupoid ∞ I).mem_of_eqOnSource
      (closedUnderRestriction' ((contDiffGroupoid ∞ I).trans h1 h2) hso) ⟨?_, fun y hy => ?_⟩
    · ext y
      rw [OpenPartialHomeomorph.restr_source' _ _ hso, OpenPartialHomeomorph.restr_source' _ _ hso]
      constructor
      · rintro ⟨⟨hy1, hy2⟩, hys⟩
        change e.symm y ∈ e'.source at hy2
        refine ⟨⟨⟨hys.1, hys.2⟩, ⟨c.map_source hys.2, ?_⟩⟩, hys⟩
        change c.symm (c (e.symm y)) ∈ e'.source
        rw [c.left_inv hys.2]
        exact hy2
      · rintro ⟨⟨-, ⟨-, hy2⟩⟩, hys⟩
        change c.symm (c (e.symm y)) ∈ e'.source at hy2
        rw [c.left_inv hys.2] at hy2
        exact ⟨⟨hys.1, hy2⟩, hys⟩
    · rw [OpenPartialHomeomorph.restr_source' _ _ hso] at hy
      change e' (e.symm y) = e' (c.symm (c (e.symm y)))
      rw [c.left_inv hy.2.2]
  exact DiffStructure.ext (Subset.antisymm (key σ σ' h)
    (key σ' σ fun x => (h x).imp fun c hc => ⟨hc.2.1, hc.1, hc.2.2⟩))

theorem mem_contDiffGroupoid_of_contMDiffOn {e : OpenPartialHomeomorph H H}
    (h : ContMDiffOn I I ∞ e e.source) (h' : ContMDiffOn I I ∞ e.symm e.target) :
    e ∈ contDiffGroupoid ∞ I := by
  have key : ∀ (f : H → H) (s : Set H), ContMDiffOn I I ∞ f s →
      ContDiffOn ℝ ∞ (I ∘ f ∘ I.symm) (I.symm ⁻¹' s ∩ range I) := by
    intro f s hf
    have h2 := (contMDiffOn_iff.mp hf).2 (I.symm 0) (I.symm 0)
    refine h2.mono fun _ hw => ?_
    simpa [and_comm] using hw
  exact ⟨key _ _ h, key _ _ h'⟩

theorem mem_maximalAtlas_of_contMDiffOn [ChartedSpace H M] [IsManifold I ∞ M]
    {e : OpenPartialHomeomorph M H} (he : ContMDiffOn I I ∞ e e.source)
    (he' : ContMDiffOn I I ∞ e.symm e.target) : e ∈ IsManifold.maximalAtlas I ∞ M := by
  refine (mem_maximalAtlas_iff (G := contDiffGroupoid ∞ I)).mpr fun e' h => ?_
  have m : e' ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.subset_maximalAtlas h
  have a : ContMDiffOn I I ∞ e' e'.source := contMDiffOn_of_mem_maximalAtlas m
  have b : ContMDiffOn I I ∞ e'.symm e'.target := contMDiffOn_symm_of_mem_maximalAtlas m
  have mem : ∀ u v : OpenPartialHomeomorph M H, ContMDiffOn I I ∞ u u.source →
      ContMDiffOn I I ∞ u.symm u.target → ContMDiffOn I I ∞ v v.source →
      ContMDiffOn I I ∞ v.symm v.target → u.symm.trans v ∈ contDiffGroupoid ∞ I := by
    intro u v hu hu' hv hv'
    refine mem_contDiffGroupoid_of_contMDiffOn
      (hv.comp (hu'.mono fun _ hz => hz.1) fun _ hz => hz.2) ?_
    exact hu.comp (hv'.mono fun _ hz => hz.1) fun _ hz => hz.2
  exact ⟨mem e e' he he' a b, mem e' e a b he he'⟩

theorem isImbedding_of_contMDiff [ChartedSpace H M] [IsManifold I ∞ M] (F : M ≃ₜ M)
    (h : ContMDiff I I ∞ F) (h' : ContMDiff I I ∞ F.symm) :
    (ofChartedSpace I M).IsImbedding (ofChartedSpace I M) F := by
  refine ⟨F.isOpenEmbedding, eq_of_forall_mem_common _ _ fun x => ?_⟩
  have : Nonempty M := ⟨x⟩
  set g := F.isOpenEmbedding.toOpenPartialHomeomorph F with hg
  set c := g.trans (chartAt H (F x)) with hc
  have hmem : chartAt H (F x) ∈ (ofChartedSpace I M).atlas :=
    IsManifold.chart_mem_maximalAtlas (F x)
  refine ⟨c, (ofChartedSpace I M).mem_atlas_comap F.isOpenEmbedding hmem, ?_, ?_⟩
  swap
  · exact ⟨mem_univ x, mem_chart_source H (F x)⟩
  change c ∈ IsManifold.maximalAtlas I ∞ M
  have hsrc : c.source = F ⁻¹' (chartAt H (F x)).source := by
    ext y
    exact ⟨fun hy => hy.2, fun hy => ⟨mem_univ y, hy⟩⟩
  have htgt : ∀ z ∈ c.target, c.symm z = F.symm ((chartAt H (F x)).symm z) := by
    intro z hz
    have h1 : F (c.symm z) = (chartAt H (F x)).symm z := by
      change F (g.symm ((chartAt H (F x)).symm z)) = _
      exact g.right_inv (show (chartAt H (F x)).symm z ∈ g.target from hz.2)
    rw [← h1, F.symm_apply_apply]
  have hcont : ContMDiffOn I I ∞ c c.source := by
    have h1 : ContMDiffOn I I ∞ (chartAt H (F x) ∘ F) (F ⁻¹' (chartAt H (F x)).source) :=
      (contMDiffOn_chart (I := I) (x := F x)).comp h.contMDiffOn Subset.rfl
    rw [hsrc]
    exact h1
  have hcont' : ContMDiffOn I I ∞ c.symm c.target := by
    have h1 : ContMDiffOn I I ∞ (F.symm ∘ (chartAt H (F x)).symm) c.target :=
      h'.comp_contMDiffOn ((contMDiffOn_chart_symm (I := I) (x := F x)).mono fun z hz => hz.1)
    exact h1.congr htgt
  exact mem_maximalAtlas_of_contMDiffOn hcont hcont'

end Novikov.DiffStructure

namespace Novikov.Isotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {V : Type*} [TopologicalSpace V] [ChartedSpace H V]
  [IsManifold I ∞ V] {Φ Ψ : ℝ → V → V}

theorem interval_prod_ofChartedSpace :
    DiffStructure.interval.prod (DiffStructure.ofChartedSpace I V) =
      DiffStructure.ofChartedSpace ((𝓡∂ 1).prod I) (unitInterval × V) := by
  set σ := DiffStructure.ofChartedSpace I V with hσ
  refine DiffStructure.eq_of_forall_mem_common _ _ fun x => ?_
  obtain ⟨c, hc, hcx⟩ := DiffStructure.interval.cover x.1
  obtain ⟨d, hd, hdx⟩ := σ.cover x.2
  refine ⟨c.prod d, ?_, IsManifold.mem_maximalAtlas_prod hc hd, hcx, hdx⟩
  exact DiffStructure.prod_mem_atlas _ _ hc hd

def ofInverse (hΦ : Continuous (uncurry Φ)) (hΨ : Continuous (uncurry Ψ))
    (hl : ∀ t x, Ψ t (Φ t x) = x) (hr : ∀ t x, Φ t (Ψ t x) = x) : Isotopy V V where
  toFun z := (z.1, Φ z.1 z.2)
  invFun z := (z.1, Ψ z.1 z.2)
  left_inv _ := Prod.ext rfl (hl _ _)
  right_inv _ := Prod.ext rfl (hr _ _)
  continuous_toFun := continuous_fst.prodMk
    (hΦ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (hΨ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  fst_apply _ := rfl

theorem isSmooth_ofInverse (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry Φ))
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry Ψ))
    (hl : ∀ t x, Ψ t (Φ t x) = x) (hr : ∀ t x, Φ t (Ψ t x) = x) :
    (ofInverse hΦ.continuous hΨ.continuous hl hr).IsSmooth
      (DiffStructure.ofChartedSpace I V) (DiffStructure.ofChartedSpace I V) := by
  have key : ∀ Θ : ℝ → V → V, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry Θ) →
      ContMDiff ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞
        fun z : unitInterval × V => (z.1, Θ z.1 z.2) := by
    intro Θ hΘ
    exact contMDiff_fst.prodMk
      (hΘ.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd))
  change (DiffStructure.interval.prod (DiffStructure.ofChartedSpace I V)).IsImbedding
    (DiffStructure.interval.prod (DiffStructure.ofChartedSpace I V))
    (ofInverse hΦ.continuous hΨ.continuous hl hr).toHomeomorph
  rw [interval_prod_ofChartedSpace]
  exact DiffStructure.isImbedding_of_contMDiff _ (key Φ hΦ) (key Ψ hΨ)

theorem exists_of_inverse [T2Space V] (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry Φ))
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry Ψ))
    (hl : ∀ t x, Ψ t (Φ t x) = x) (hr : ∀ t x, Φ t (Ψ t x) = x) (h0 : ∀ x, Φ 0 x = x)
    {K : Set V} (hK : IsCompact K) (hfix : ∀ t x, x ∉ K → Φ t x = x) :
    ∃ F : Isotopy V V,
      F.IsSmooth (DiffStructure.ofChartedSpace I V) (DiffStructure.ofChartedSpace I V) ∧
      F.slice 0 = Homeomorph.refl V ∧ IsCompact F.support ∧ F.support ⊆ K ∧
      (∀ S, Disjoint S K → F.IsRel S) ∧ ∀ x, F.slice 1 x = Φ 1 x := by
  set F := ofInverse hΦ.continuous hΨ.continuous hl hr with hF
  have hs : ∀ t x, F.slice t x = Φ t x := fun _ _ => rfl
  have hsupp : F.support ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    obtain ⟨t, ht⟩ := hx
    by_contra hxK
    rw [hs, hs, hfix _ x hxK, hfix _ x hxK] at ht
    exact ht rfl
  refine ⟨F, isSmooth_ofInverse hΦ hΨ hl hr, Homeomorph.ext fun x => h0 x,
    hK.of_isClosed_subset isClosed_closure hsupp, hsupp, fun S hS => ?_, fun _ => rfl⟩
  refine ⟨Kᶜ, hK.isClosed.isOpen_compl, hS.subset_compl_right, fun t x hx => ?_⟩
  rw [hs, hs, hfix _ x hx, hfix _ x hx]

end Novikov.Isotopy
