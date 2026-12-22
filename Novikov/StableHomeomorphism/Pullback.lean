module

public import Mathlib.Geometry.Manifold.HasGroupoid
public import Mathlib.Topology.IsLocalHomeomorph

@[expose] public section

noncomputable section

open Set Filter Topology

namespace Novikov

section Pullback

variable {H : Type*} [TopologicalSpace H] {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [ChartedSpace H M] {f : X → M} (hf : IsLocalHomeomorph f)

def localSheet (x : X) : OpenPartialHomeomorph X M :=
  Classical.choose (hf x)

theorem mem_localSheet_source (x : X) : x ∈ (localSheet hf x).source :=
  (Classical.choose_spec (hf x)).1

theorem localSheet_coe (x : X) : ⇑(localSheet hf x) = f :=
  (Classical.choose_spec (hf x)).2.symm

@[implicit_reducible] def pullbackChartedSpace : ChartedSpace H X where
  atlas := range fun x => (localSheet hf x).trans (chartAt H (f x))
  chartAt x := (localSheet hf x).trans (chartAt H (f x))
  mem_chart_source x :=
    ⟨mem_localSheet_source hf x, by
      change localSheet hf x x ∈ (chartAt H (f x)).source
      rw [localSheet_coe]
      exact mem_chart_source H (f x)⟩
  chart_mem_atlas x := ⟨x, rfl⟩

omit [ChartedSpace H M] in
theorem transition_localSheet_mem (G : StructureGroupoid H) [ClosedUnderRestriction G]
    (x y : X) {a b : OpenPartialHomeomorph M H} (hab : a.symm.trans b ∈ G) :
    ((localSheet hf x).trans a).symm.trans ((localSheet hf y).trans b) ∈ G := by
  set c := localSheet hf x with hc
  set d := localSheet hf y with hd
  have hid : ∀ z ∈ (c.symm.trans d).source, c.symm.trans d z = z := by
    intro z hz
    change d (c.symm z) = z
    rw [hd, localSheet_coe, ← localSheet_coe hf x, ← hc]
    exact c.right_inv hz.1
  have h1 : c.symm.trans d ≈ OpenPartialHomeomorph.ofSet (c.symm.trans d).source
      (c.symm.trans d).open_source :=
    ⟨rfl, hid⟩
  have h2 : (c.trans a).symm.trans (d.trans b) ≈
      (a.symm.trans b).restr (a.target ∩ a.symm ⁻¹' (c.symm.trans d).source) := by
    have h3 : (c.trans a).symm.trans (d.trans b) =
        a.symm.trans ((c.symm.trans d).trans b) := by
      simp only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_assoc]
    have h4 : a.symm.trans ((OpenPartialHomeomorph.ofSet (c.symm.trans d).source
        (c.symm.trans d).open_source).trans b) ≈
        (a.symm.trans b).restr (a.target ∩ a.symm ⁻¹' (c.symm.trans d).source) := by
      have ho : IsOpen (a.target ∩ a.symm ⁻¹' (c.symm.trans d).source) :=
        a.isOpen_inter_preimage_symm (c.symm.trans d).open_source
      refine ⟨?_, fun z _ => rfl⟩
      rw [OpenPartialHomeomorph.restr_source' _ _ ho]
      ext z
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.ofSet_source, mem_inter_iff, mem_preimage,
        OpenPartialHomeomorph.ofSet_apply, _root_.id]
      tauto
    rw [h3]
    exact Setoid.trans (OpenPartialHomeomorph.EqOnSource.trans' (Setoid.refl _)
      (OpenPartialHomeomorph.EqOnSource.trans' h1 (Setoid.refl _))) h4
  exact G.mem_of_eqOnSource (closedUnderRestriction' hab
    (a.isOpen_inter_preimage_symm (c.symm.trans d).open_source)) h2

theorem hasGroupoid_pullback (G : StructureGroupoid H) [ClosedUnderRestriction G]
    [HasGroupoid M G] :
    @HasGroupoid H _ X _ (pullbackChartedSpace hf) G := by
  let := pullbackChartedSpace (H := H) hf
  refine ⟨?_⟩
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  exact transition_localSheet_mem hf G x y
    (G.compatible (chart_mem_atlas H (f x)) (chart_mem_atlas H (f y)))

theorem mem_maximalAtlas_pullback (G : StructureGroupoid H) [ClosedUnderRestriction G]
    [HasGroupoid M G] {e : OpenPartialHomeomorph M H} (he : e ∈ G.maximalAtlas M) (x : X) :
    letI := pullbackChartedSpace (H := H) hf
    (localSheet hf x).trans e ∈ G.maximalAtlas X := by
  let := pullbackChartedSpace (H := H) hf
  rintro _ ⟨y, rfl⟩
  exact ⟨transition_localSheet_mem hf G x y (he _ (chart_mem_atlas H (f y))).1,
    transition_localSheet_mem hf G y x (he _ (chart_mem_atlas H (f y))).2⟩

end Pullback

theorem isLocalHomeomorph_pullback_fst {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Z} {g : Y → Z} (hf : Continuous f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Function.Pullback.fst : Function.Pullback f g → X) := by
  intro z
  obtain ⟨c, hz, hc⟩ := hg z.snd
  have hcg : ∀ y, c y = g y := fun y => (congrFun hc y).symm
  have hfst : Continuous (Function.Pullback.fst : Function.Pullback f g → X) :=
    continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous (Function.Pullback.snd : Function.Pullback f g → Y) :=
    continuous_snd.comp continuous_subtype_val
  classical
  let inv : X → Function.Pullback f g := fun x =>
    if h : f x ∈ c.target then
      ⟨(x, c.symm (f x)), by rw [← hcg, c.right_inv h]⟩
    else z
  have hinv : ∀ x (h : f x ∈ c.target), inv x = ⟨(x, c.symm (f x)), by rw [← hcg, c.right_inv h]⟩ :=
    fun x h => dite_eq_left h
  have hw2 : ∀ w : Function.Pullback f g, f w.fst = c w.snd := fun w => w.2.trans (hcg _).symm
  have hmem : ∀ w : Function.Pullback f g, w.snd ∈ c.source → f w.fst ∈ c.target := by
    intro w hw
    rw [hw2]
    exact c.map_source hw
  refine ⟨{
    toFun := Function.Pullback.fst
    invFun := inv
    source := Function.Pullback.snd ⁻¹' c.source
    target := f ⁻¹' c.target
    map_source' := hmem
    map_target' := fun x (hx : f x ∈ c.target) => by
      rw [hinv x hx]
      exact c.map_target hx
    left_inv' := fun w hw => by
      have h := hmem w hw
      rw [hinv w.fst h]
      refine Subtype.ext (Prod.ext rfl ?_)
      change c.symm (f w.fst) = w.snd
      rw [hw2]
      exact c.left_inv hw
    right_inv' := fun x (hx : f x ∈ c.target) => by
      rw [hinv x hx]
      rfl
    open_source := c.open_source.preimage hsnd
    open_target := c.open_target.preimage hf
    continuousOn_toFun := hfst.continuousOn
    continuousOn_invFun := by
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
      refine ContinuousOn.congr (f := fun x => (x, c.symm (f x))) ?_ fun x hx => ?_
      · exact continuousOn_id.prodMk (c.continuousOn_symm.comp hf.continuousOn fun _ hx => hx)
      · exact congrArg Subtype.val (hinv x hx) }, hz, rfl⟩

end Novikov
