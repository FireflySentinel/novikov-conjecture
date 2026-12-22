module

public import Novikov.StableSmoothing.StraighteningModel
public import Novikov.Microbundle.HomotopyTheorem
public import Novikov.Microbundle.AppendixA

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric
open scoped ContDiff unitInterval

namespace Novikov.StableSmoothing

namespace StraighteningData

variable {n d : ℕ} (D : StraighteningData n d)

abbrev Ambient (n d : ℕ) := ℝ × ModelTarget n d

abbrev AmbientParam (n d : ℕ) := ℝ × ModelSource n d

def flatSet : Set (Coords n) := interior (D.cut ⁻¹' {1})

theorem cut_flat {p : Coords n} (h : p ∈ D.flatSet) : D.cut p = 1 := by
  have h1 : p ∈ D.cut ⁻¹' {1} := interior_subset h
  exact h1

theorem mem_tsupport_of_flat {p : Coords n} (h : p ∈ D.flatSet) : p ∈ tsupport D.cut :=
  subset_tsupport _ (by
    change D.cut p ≠ 0
    rw [D.cut_flat h]
    exact one_ne_zero)

def shearedChart : OpenPartialHomeomorph (Coords n × (Coords (d+n) × Coords (d+n)))
    (ModelTarget n d) where
  toFun z := (D.chart (z.1,((appendCoords d n).symm z.2.1).1),
    z.1 + ((appendCoords d n).symm z.2.1).2,z.2.2)
  invFun w := ((D.chart.symm w.1).1,
    appendCoords d n ((D.chart.symm w.1).2,w.2.1 - (D.chart.symm w.1).1),w.2.2)
  source := {z | (z.1,((appendCoords d n).symm z.2.1).1) ∈ D.chart.source}
  target := {w | w.1 ∈ D.chart.target}
  map_source' _ h := D.chart.map_source h
  map_target' w h := by
    change (_,((appendCoords d n).symm (appendCoords d n _)).1) ∈ D.chart.source
    rw [(appendCoords d n).symm_apply_apply]
    exact D.chart.map_target h
  left_inv' z h := by
    have e := D.chart.left_inv h
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change (D.chart.symm (D.chart (z.1,((appendCoords d n).symm z.2.1).1))).1 = z.1
      rw [e]
    change appendCoords d n ((D.chart.symm (D.chart (z.1,_))).2,
      z.1 + _ - (D.chart.symm (D.chart (z.1,_))).1) = z.2.1
    rw [e,add_sub_cancel_left,Prod.mk.eta,(appendCoords d n).apply_symm_apply]
  right_inv' w h := by
    have e := D.chart.right_inv h
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change D.chart (_,((appendCoords d n).symm (appendCoords d n _)).1) = w.1
      rw [(appendCoords d n).symm_apply_apply,Prod.mk.eta,e]
    · change _ + ((appendCoords d n).symm (appendCoords d n _)).2 = w.2.1
      rw [(appendCoords d n).symm_apply_apply,add_sub_cancel]
  open_source := D.chart.open_source.preimage (continuous_fst.prodMk
    (((appendCoords d n).symm.continuous.comp (continuous_fst.comp continuous_snd)).fst))
  open_target := D.chart.open_target.preimage continuous_fst
  continuousOn_toFun := by
    have h : Continuous fun z : Coords n × (Coords (d+n) × Coords (d+n)) =>
        (appendCoords d n).symm z.2.1 :=
      (appendCoords d n).symm.continuous.comp (continuous_fst.comp continuous_snd)
    refine (D.chart.continuousOn.comp (continuous_fst.prodMk h.fst).continuousOn
      fun z hz => hz).prodMk ((continuous_fst.add h.snd).prodMk
        (continuous_snd.comp continuous_snd)).continuousOn
  continuousOn_invFun := by
    have h : ContinuousOn (fun w : ModelTarget n d => D.chart.symm w.1) {w | w.1 ∈ D.chart.target} :=
      D.chart.continuousOn_symm.comp continuous_fst.continuousOn fun _ hw => hw
    refine h.fst.prodMk (ContinuousOn.prodMk ?_ (continuous_snd.comp continuous_snd).continuousOn)
    exact (appendCoords d n).continuous.comp_continuousOn (h.snd.prodMk
      ((continuous_fst.comp continuous_snd).continuousOn.sub h.fst))

def liftLine {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : OpenPartialHomeomorph A B) : OpenPartialHomeomorph (ℝ × A) (ℝ × B) :=
  (OpenPartialHomeomorph.refl ℝ).prod e

def relabel (z : Coords n × (Coords (d+n) × Coords (d+n))) :
    Coords n × (Coords (d+n) × Coords (d+n)) :=
  let x := appendCoords d n
    (D.fiber (z.1,((appendCoords d n).symm z.2.1).1),((appendCoords d n).symm z.2.1).2)
  (z.1,x,D.tangent z.1 (z.2.2 - x))

def relabelDomain : Set (Coords n × (Coords (d+n) × Coords (d+n))) :=
  {z | z.1 ∈ D.flatSet ∧ (z.1,((appendCoords d n).symm z.2.1).1) ∈ D.fiberDomain}

theorem isOpen_relabelDomain : IsOpen D.relabelDomain :=
  (isOpen_interior.preimage continuous_fst).inter (D.isOpen_fiberDomain.preimage
    (continuous_fst.prodMk
      (((appendCoords d n).symm.continuous.comp (continuous_fst.comp continuous_snd)).fst)))

theorem continuousOn_relabel : ContinuousOn D.relabel D.relabelDomain := by
  have h : Continuous fun z : Coords n × (Coords (d+n) × Coords (d+n)) =>
      (appendCoords d n).symm z.2.1 :=
    (appendCoords d n).symm.continuous.comp (continuous_fst.comp continuous_snd)
  have hf : ContinuousOn (fun z : Coords n × (Coords (d+n) × Coords (d+n)) =>
      D.fiber (z.1,((appendCoords d n).symm z.2.1).1)) D.relabelDomain :=
    D.continuousOn_fiber.comp (continuous_fst.prodMk h.fst).continuousOn fun _ hz => hz.2
  have hx : ContinuousOn (fun z : Coords n × (Coords (d+n) × Coords (d+n)) =>
      appendCoords d n (D.fiber (z.1,((appendCoords d n).symm z.2.1).1),
        ((appendCoords d n).symm z.2.1).2)) D.relabelDomain :=
    (appendCoords d n).continuous.comp_continuousOn (hf.prodMk h.snd.continuousOn)
  have hT : ContinuousOn (fun z : Coords n × (Coords (d+n) × Coords (d+n)) => D.tangent z.1)
      D.relabelDomain := fun z hz =>
    ((D.contDiffAt_tangent (D.mem_tsupport_of_flat hz.1)).continuousAt.comp
      (f := Prod.fst) (x := z) continuous_fst.continuousAt).continuousWithinAt
  exact continuous_fst.continuousOn.prodMk (hx.prodMk
    (hT.clm_apply ((continuous_snd.comp continuous_snd).continuousOn.sub hx)))

theorem model_relabel {z : Coords n × (Coords (d+n) × Coords (d+n))} (h : z ∈ D.relabelDomain) :
    D.model (D.relabel z) = D.shearedChart z := by
  have hp := D.mem_tsupport_of_flat h.1
  have hc := D.cut_flat h.1
  have hs := D.fiber_spec _ h.2
  set x := appendCoords d n
    (D.fiber (z.1,((appendCoords d n).symm z.2.1).1),((appendCoords d n).symm z.2.1).2) with hx
  have hx' : (appendCoords d n).symm x =
      (D.fiber (z.1,((appendCoords d n).symm z.2.1).1),((appendCoords d n).symm z.2.1).2) :=
    (appendCoords d n).symm_apply_apply _
  change (D.center z.1 + D.increment (z.1,((appendCoords d n).symm x).1) +
      (D.cut z.1 ^ 2 - 1) • D.tangent z.1 (z.2.2 - x),
    z.1 + D.cut z.1 • ((appendCoords d n).symm x).2,
    x + D.cut z.1 • D.cotangent z.1 (D.tangent z.1 (z.2.2 - x))) =
    (D.chart (z.1,((appendCoords d n).symm z.2.1).1),z.1 + ((appendCoords d n).symm z.2.1).2,z.2.2)
  rw [hx',hc,one_pow,sub_self,zero_smul,add_zero,one_smul,one_smul,D.cotangent_tangent hp,
    add_sub_cancel]
  refine Prod.ext ?_ rfl
  change D.center z.1 + D.cut z.1 • (D.smoothChart _ - D.smoothChart (z.1,0)) = _
  rw [hc,one_smul,(D.center_eventually _ hp).eq_of_nhds,add_sub_cancel]
  exact hs.2.2.symm

def blend (u : ℝ) : ℝ := max 0 (min 1 (3 * u - 1))

theorem continuous_blend : Continuous blend :=
  continuous_const.max (continuous_const.min ((continuous_const.mul continuous_id).sub
    continuous_const))

theorem blend_of_le {u : ℝ} (h : u ≤ 1/3) : blend u = 0 := by
  have h1 : 3 * u - 1 ≤ 0 := by linarith
  rw [blend,min_eq_right (h1.trans zero_le_one),max_eq_left h1]

theorem blend_of_ge {u : ℝ} (h : 2/3 ≤ u) : blend u = 1 := by
  have h1 : 1 ≤ 3 * u - 1 := by linarith
  rw [blend,min_eq_left h1,max_eq_right zero_le_one]

def track (u : ℝ) (p : Coords n) : Coords (d+n) :=
  (1 - blend u) • D.chart (p,0) + blend u • D.center p

def graphPoint (z : ℝ × Coords n) : Ambient n d := (z.1,D.track z.1 z.2,z.2,0)

theorem continuous_track : Continuous fun z : ℝ × Coords n => D.track z.1 z.2 := by
  have h : Continuous fun p : Coords n => D.chart (p,(0 : Coords d)) :=
    D.chart.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) D.zero_mem
  exact ((continuous_const.sub (continuous_blend.comp continuous_fst)).smul
    (h.comp continuous_snd)).add ((continuous_blend.comp continuous_fst).smul
    (D.contDiff_center.continuous.comp continuous_snd))

theorem continuous_graphPoint : Continuous D.graphPoint :=
  continuous_fst.prodMk (D.continuous_track.prodMk (continuous_snd.prodMk continuous_const))

def graph : Set (Ambient n d) := range D.graphPoint

def graphHomeomorph : (ℝ × Coords n) ≃ₜ D.graph where
  toFun z := ⟨D.graphPoint z,mem_range_self z⟩
  invFun q := (q.1.1,q.1.2.2.1)
  left_inv _ := rfl
  right_inv q := by
    obtain ⟨z,hz⟩ := q.2
    apply Subtype.ext
    change D.graphPoint (q.1.1,q.1.2.2.1) = q.1
    rw [←hz]
    rfl
  continuous_toFun := D.continuous_graphPoint.subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

theorem isClosed_graph : IsClosed D.graph := by
  have h : D.graph = {q | D.graphPoint (q.1,q.2.2.1) = q} := by
    ext q
    constructor
    · rintro ⟨z,rfl⟩
      rfl
    · intro h
      exact ⟨_,h⟩
  rw [h]
  exact isClosed_eq (D.continuous_graphPoint.comp (continuous_fst.prodMk
    (continuous_fst.comp (continuous_snd.comp continuous_snd)))) continuous_id

def lowerSource : Set (AmbientParam n d) :=
  {z | z.2 ∈ D.shearedChart.source ∧
    (z.1 < 1/3 ∨ (z.2 ∈ D.relabelDomain ∧ D.relabel z.2 ∈ D.embeddingDomain))}

theorem isOpen_lowerSource : IsOpen D.lowerSource := by
  have h : IsOpen (D.relabelDomain ∩ D.relabel ⁻¹' D.embeddingDomain) :=
    D.continuousOn_relabel.isOpen_inter_preimage D.isOpen_relabelDomain D.isOpen_embeddingDomain
  exact (D.shearedChart.open_source.preimage continuous_snd).inter
    ((isOpen_lt continuous_fst continuous_const).union (h.preimage continuous_snd))

def lowerChart : OpenPartialHomeomorph (AmbientParam n d) (Ambient n d) :=
  (liftLine D.shearedChart).restrOpen D.lowerSource D.isOpen_lowerSource

theorem lowerChart_source : D.lowerChart.source = D.lowerSource := by
  change (univ ×ˢ D.shearedChart.source) ∩ D.lowerSource = D.lowerSource
  exact inter_eq_right.mpr fun z hz => ⟨mem_univ _,hz.1⟩

def upperSource : Set (AmbientParam n d) := {z | 2/3 < z.1 ∧ z.2 ∈ D.embeddingDomain}

theorem isOpen_upperSource : IsOpen D.upperSource :=
  (isOpen_lt continuous_const continuous_fst).inter
    (D.isOpen_embeddingDomain.preimage continuous_snd)

def upperChart : OpenPartialHomeomorph (AmbientParam n d) (Ambient n d) :=
  (liftLine D.modelHomeomorph).restrOpen D.upperSource D.isOpen_upperSource

theorem upperChart_source : D.upperChart.source = D.upperSource := by
  change (univ ×ˢ D.embeddingDomain) ∩ D.upperSource = D.upperSource
  exact inter_eq_right.mpr fun z hz => ⟨mem_univ _,hz.2⟩

theorem overlap_base {z w : AmbientParam n d} (hz : z ∈ D.lowerSource) (hw : w ∈ D.upperSource)
    (h : D.lowerChart z = D.upperChart w) : z.1 = w.1 ∧ z.2.1 = w.2.1 := by
  have h' : (z.1,D.shearedChart z.2) = (w.1,D.model w.2) := h
  have h1 : z.1 = w.1 := (Prod.ext_iff.mp h').1
  have h2 : D.shearedChart z.2 = D.model w.2 := (Prod.ext_iff.mp h').2
  refine ⟨h1,?_⟩
  rcases hz.2 with hz' | ⟨hr,he⟩
  · have := hw.1
    rw [←h1] at this
    linarith
  rw [←D.model_relabel hr] at h2
  have h3 : D.relabel z.2 = w.2 := D.injOn_model he hw.2 h2
  exact (Prod.ext_iff.mp h3).1

def bundleTotal : Set (Ambient n d) := D.lowerChart.target ∪ D.upperChart.target

theorem isOpen_bundleTotal : IsOpen D.bundleTotal :=
  D.lowerChart.open_target.union D.upperChart.open_target

open Classical in
def basePoint (q : Ambient n d) : ℝ × Coords n :=
  if q ∈ D.lowerChart.target then ((D.lowerChart.symm q).1,(D.lowerChart.symm q).2.1)
  else ((D.upperChart.symm q).1,(D.upperChart.symm q).2.1)

theorem basePoint_lower {z : AmbientParam n d} (hz : z ∈ D.lowerSource) :
    D.basePoint (D.lowerChart z) = (z.1,z.2.1) := by
  rw [←D.lowerChart_source] at hz
  rw [basePoint,ite_eq_left (D.lowerChart.map_source hz),D.lowerChart.left_inv hz]

theorem basePoint_upper {z : AmbientParam n d} (hz : z ∈ D.upperSource) :
    D.basePoint (D.upperChart z) = (z.1,z.2.1) := by
  have hz' : z ∈ D.upperChart.source := by rwa [D.upperChart_source]
  by_cases h : D.upperChart z ∈ D.lowerChart.target
  · rw [basePoint,ite_eq_left h]
    have hw := D.lowerChart.map_target h
    have he := D.lowerChart.right_inv h
    rw [D.lowerChart_source] at hw
    obtain ⟨h1,h2⟩ := D.overlap_base hw hz he
    exact Prod.ext h1 h2
  · rw [basePoint,ite_eq_right h,D.upperChart.left_inv hz']

theorem basePoint_upper_symm {q : Ambient n d} (hq : q ∈ D.upperChart.target) :
    D.basePoint q = ((D.upperChart.symm q).1,(D.upperChart.symm q).2.1) := by
  have hz := D.upperChart.map_target hq
  rw [D.upperChart_source] at hz
  have h := D.basePoint_upper hz
  rwa [D.upperChart.right_inv hq] at h

theorem continuousOn_basePoint : ContinuousOn D.basePoint D.bundleTotal := by
  refine ContinuousOn.union_of_isOpen ?_ ?_ D.lowerChart.open_target D.upperChart.open_target
  · have h : ContinuousOn (fun q => ((D.lowerChart.symm q).1,(D.lowerChart.symm q).2.1))
        D.lowerChart.target :=
      D.lowerChart.continuousOn_symm.fst.prodMk D.lowerChart.continuousOn_symm.snd.fst
    exact h.congr fun q hq => ite_eq_left hq
  · have h : ContinuousOn (fun q => ((D.upperChart.symm q).1,(D.upperChart.symm q).2.1))
        D.upperChart.target :=
      D.upperChart.continuousOn_symm.fst.prodMk D.upperChart.continuousOn_symm.snd.fst
    exact h.congr fun q hq => D.basePoint_upper_symm hq

def goodBase : Set (ℝ × Coords n) := {z | z.1 < 1/3 ∨ 2/3 < z.1 ∨ z.2 ∈ D.flatSet}

theorem isOpen_goodBase : IsOpen D.goodBase :=
  (isOpen_lt continuous_fst continuous_const).union
    ((isOpen_lt continuous_const continuous_fst).union (isOpen_interior.preimage continuous_snd))

theorem graphPoint_lower {z : ℝ × Coords n} (h : z.1 < 1/3 ∨ z.2 ∈ D.flatSet) :
    D.graphPoint z = D.lowerChart (z.1,z.2,0) := by
  have e : D.track z.1 z.2 = D.chart (z.2,0) := by
    rcases h with h | h
    · rw [track,blend_of_le h.le,sub_zero,one_smul,zero_smul,add_zero]
    · rw [track,←D.chart_zero _ (D.mem_tsupport_of_flat h),←add_smul,sub_add_cancel,one_smul]
  change (z.1,D.track z.1 z.2,z.2,(0:Coords (d+n))) =
    (z.1,D.chart (z.2,((appendCoords d n).symm (0 : Coords (d+n))).1),
      z.2 + ((appendCoords d n).symm (0 : Coords (d+n))).2,0)
  rw [e,map_zero]
  change _ = (z.1,D.chart (z.2,0),z.2 + 0,0)
  rw [add_zero]

theorem graphPoint_upper {z : ℝ × Coords n} (h : 2/3 < z.1) :
    D.graphPoint z = D.upperChart (z.1,z.2,0) := by
  have e : D.track z.1 z.2 = D.center z.2 := by
    rw [track,blend_of_ge h.le,sub_self,zero_smul,one_smul,zero_add]
  have hm : D.model (z.2,0) = (D.center z.2,z.2,0) := by
    change (D.center z.2 + D.cut z.2 • (D.smoothChart (z.2,((appendCoords d n).symm
        (0 : Coords (d+n))).1) - D.smoothChart (z.2,0)) + (D.cut z.2 ^ 2 - 1) • (0:Coords (d+n)),
      z.2 + D.cut z.2 • ((appendCoords d n).symm (0 : Coords (d+n))).2,
      (0:Coords (d+n)) + D.cut z.2 • D.cotangent z.2 0) = _
    rw [map_zero,map_zero]
    change (D.center z.2 + D.cut z.2 • (D.smoothChart (z.2,0) - D.smoothChart (z.2,0)) +
      (D.cut z.2 ^ 2 - 1) • (0:Coords (d+n)),z.2 + D.cut z.2 • (0 : Coords n),_) = _
    simp
  change (z.1,D.track z.1 z.2,z.2,(0:Coords (d+n))) = (z.1,D.model (z.2,0))
  rw [e,hm]

theorem lower_zero_mem {z : ℝ × Coords n} (h : z.1 < 1/3 ∨ z.2 ∈ D.flatSet) :
    ((z.1,z.2,0) : AmbientParam n d) ∈ D.lowerSource := by
  have hz : D.relabel (z.2,0) = (z.2,0) ∨ z.1 < 1/3 := by
    rcases h with h | h
    · exact Or.inr h
    left
    have hf : D.fiber (z.2,((appendCoords d n).symm (0 : Coords (d+n))).1) = 0 := by
      rw [map_zero]
      exact D.fiber_zero _ (D.zero_mem_fiberDomain _ h)
    have hx : appendCoords d n (D.fiber (z.2,((appendCoords d n).symm (0 : Coords (d+n))).1),
        ((appendCoords d n).symm (0 : Coords (d+n))).2) = 0 := by
      rw [hf,map_zero]
      exact map_zero (appendCoords d n)
    change (z.2,appendCoords d n (D.fiber (z.2,((appendCoords d n).symm (0 : Coords (d+n))).1),
        ((appendCoords d n).symm (0 : Coords (d+n))).2),
      D.tangent z.2 (0 - appendCoords d n
        (D.fiber (z.2,((appendCoords d n).symm (0 : Coords (d+n))).1),
          ((appendCoords d n).symm (0 : Coords (d+n))).2))) = (z.2,0)
    rw [hx,sub_zero,map_zero]
    rfl
  refine ⟨?_,?_⟩
  · change (z.2,((appendCoords d n).symm (0 : Coords (d+n))).1) ∈ D.chart.source
    rw [map_zero]
    exact D.zero_mem _
  rcases h with h | h
  · exact Or.inl h
  rcases hz with hz | hz
  swap
  · exact Or.inl hz
  refine Or.inr ⟨⟨h,?_⟩,?_⟩
  · change (z.2,((appendCoords d n).symm (0 : Coords (d+n))).1) ∈ D.fiberDomain
    rw [map_zero]
    exact D.zero_mem_fiberDomain _ h
  · change D.relabel (z.2,0) ∈ D.embeddingDomain
    rw [hz]
    exact D.zero_mem_embeddingDomain _

theorem upper_zero_mem {z : ℝ × Coords n} (h : 2/3 < z.1) :
    ((z.1,z.2,0) : AmbientParam n d) ∈ D.upperSource :=
  ⟨h,D.zero_mem_embeddingDomain _⟩

theorem graphPoint_mem_bundleTotal {z : ℝ × Coords n} (h : z ∈ D.goodBase) :
    D.graphPoint z ∈ D.bundleTotal := by
  have low (h : z.1 < 1/3 ∨ z.2 ∈ D.flatSet) : D.graphPoint z ∈ D.bundleTotal := by
    rw [D.graphPoint_lower h]
    refine Or.inl (D.lowerChart.map_source ?_)
    rw [D.lowerChart_source]
    exact D.lower_zero_mem h
  rcases h with h | h | h
  · exact low (Or.inl h)
  · rw [D.graphPoint_upper h]
    refine Or.inr (D.upperChart.map_source ?_)
    rw [D.upperChart_source]
    exact D.upper_zero_mem h
  · exact low (Or.inr h)

theorem basePoint_mem_goodBase {q : Ambient n d} (h : q ∈ D.bundleTotal) :
    D.basePoint q ∈ D.goodBase := by
  rcases h with h | h
  · have hz := D.lowerChart.map_target h
    rw [D.lowerChart_source] at hz
    have e := D.basePoint_lower hz
    rw [D.lowerChart.right_inv h] at e
    rw [e]
    rcases hz.2 with h1 | ⟨h1,_⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1.1)
  · have hz := D.upperChart.map_target h
    rw [D.upperChart_source] at hz
    rw [D.basePoint_upper_symm h]
    exact Or.inr (Or.inl hz.1)

theorem basePoint_graphPoint {z : ℝ × Coords n} (h : z ∈ D.goodBase) :
    D.basePoint (D.graphPoint z) = z := by
  have low (h : z.1 < 1/3 ∨ z.2 ∈ D.flatSet) : D.basePoint (D.graphPoint z) = z := by
    rw [D.graphPoint_lower h,D.basePoint_lower (D.lower_zero_mem h)]
  rcases h with h | h | h
  · exact low (Or.inl h)
  · rw [D.graphPoint_upper h,D.basePoint_upper (D.upper_zero_mem h)]
  · exact low (Or.inr h)

def graphBase (b : Ambient n d) : ℝ × Coords n := (b.1,b.2.2.1)

theorem continuous_graphBase : Continuous (graphBase (n := n) (d := d)) :=
  continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))

theorem graphPoint_graphBase {b : Ambient n d} (h : b ∈ D.graphPoint '' D.goodBase) :
    D.graphPoint (graphBase b) = b := by
  obtain ⟨z,_,rfl⟩ := h
  rfl

def bundleChart {k : ℕ} (κ : (Coords (d+n) × Coords (d+n)) ≃L[ℝ] (Fin k → ℝ))
    (Φ : OpenPartialHomeomorph (AmbientParam n d) (Ambient n d))
    (ht : Φ.target ⊆ D.bundleTotal)
    (hbase : ∀ p ∈ Φ.source, D.basePoint (Φ p) = (p.1,p.2.1)) :
    OpenPartialHomeomorph D.bundleTotal ((D.graphPoint '' D.goodBase) × (Fin k → ℝ)) := by
  classical
  have hb (q : D.bundleTotal) : D.graphPoint (D.basePoint q.1) ∈ D.graphPoint '' D.goodBase :=
    mem_image_of_mem _ (D.basePoint_mem_goodBase q.2)
  let param (w : (D.graphPoint '' D.goodBase) × (Fin k → ℝ)) : AmbientParam n d :=
    ((graphBase w.1.1).1,(graphBase w.1.1).2,κ.symm w.2)
  have hparam : Continuous param :=
    ((continuous_fst.comp (continuous_graphBase.comp
      (continuous_subtype_val.comp continuous_fst))).prodMk
      ((continuous_snd.comp (continuous_graphBase.comp
        (continuous_subtype_val.comp continuous_fst))).prodMk (κ.symm.continuous.comp continuous_snd)))
  have hsymm (q : D.bundleTotal) (hq : q.1 ∈ Φ.target) :
      param (⟨_,hb q⟩,κ (Φ.symm q.1).2.2) = Φ.symm q.1 := by
    have hs := Φ.map_target hq
    have e := hbase _ hs
    rw [Φ.right_inv hq] at e
    change ((D.basePoint q.1).1,(D.basePoint q.1).2,κ.symm (κ (Φ.symm q.1).2.2)) = _
    rw [e,κ.symm_apply_apply]
  let inv (w : (D.graphPoint '' D.goodBase) × (Fin k → ℝ)) : D.bundleTotal :=
    if h : Φ (param w) ∈ D.bundleTotal then ⟨_,h⟩
    else ⟨D.graphPoint (graphBase w.1.1), by
      obtain ⟨z,hz,e⟩ := w.1.2
      rw [←e]
      exact D.graphPoint_mem_bundleTotal hz⟩
  have hinv (w) (hw : param w ∈ Φ.source) : (inv w).1 = Φ (param w) := by
    have h : Φ (param w) ∈ D.bundleTotal := ht (Φ.map_source hw)
    change (dite _ _ _ : D.bundleTotal).1 = _
    rw [dite_eq_left h]
  refine
    { toFun := fun q => (⟨_,hb q⟩,κ (Φ.symm q.1).2.2)
      invFun := inv
      source := {q | q.1 ∈ Φ.target}
      target := {w | param w ∈ Φ.source}
      map_source' := fun q hq => by
        change param _ ∈ Φ.source
        rw [hsymm q hq]
        exact Φ.map_target hq
      map_target' := fun w hw => by
        change (inv w).1 ∈ Φ.target
        rw [hinv w hw]
        exact Φ.map_source hw
      left_inv' := fun q hq => by
        have h : param (⟨_,hb q⟩,κ (Φ.symm q.1).2.2) ∈ Φ.source := by
          rw [hsymm q hq]
          exact Φ.map_target hq
        refine Subtype.ext ?_
        rw [hinv _ h,hsymm q hq,Φ.right_inv hq]
      right_inv' := fun w hw => by
        have e1 : (inv w).1 = Φ (param w) := hinv w hw
        have e2 : D.basePoint (inv w).1 = graphBase w.1.1 := by
          rw [e1,hbase _ hw]
        have e3 : D.graphPoint (graphBase w.1.1) = w.1.1 := D.graphPoint_graphBase w.1.2
        refine Prod.ext (Subtype.ext ?_) ?_
        · change D.graphPoint (D.basePoint (inv w).1) = w.1.1
          rw [e2,e3]
        · change κ (Φ.symm (inv w).1).2.2 = w.2
          rw [e1,Φ.left_inv hw]
          exact κ.apply_symm_apply _
      open_source := Φ.open_target.preimage continuous_subtype_val
      open_target := Φ.open_source.preimage hparam
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · have h1 : ContinuousOn (fun q : D.bundleTotal => Φ.symm q.1) {q | q.1 ∈ Φ.target} :=
      Φ.continuousOn_symm.comp continuous_subtype_val.continuousOn fun _ h => h
    have h2 : Continuous fun q : D.bundleTotal => D.basePoint q.1 :=
      D.continuousOn_basePoint.comp_continuous continuous_subtype_val fun q => q.2
    refine ((D.continuous_graphPoint.comp h2).subtype_mk _).continuousOn.prodMk ?_
    exact κ.continuous.comp_continuousOn h1.snd.snd
  · refine IsInducing.subtypeVal.continuousOn_iff.mpr ?_
    refine (Φ.continuousOn.comp hparam.continuousOn fun w hw => hw).congr fun w hw => ?_
    exact hinv w hw

theorem lowerChart_section {p : AmbientParam n d} (hp : p ∈ D.lowerSource)
    (h : D.lowerChart p = D.graphPoint (p.1,p.2.1)) : p = (p.1,p.2.1,0) := by
  have e : D.shearedChart p.2 = (D.track p.1 p.2.1,p.2.1,(0 : Coords (d+n))) :=
    (Prod.ext_iff.mp h).2
  have e1 : D.chart (p.2.1,((appendCoords d n).symm p.2.2.1).1) = D.track p.1 p.2.1 :=
    (Prod.ext_iff.mp e).1
  have e2 : p.2.1 + ((appendCoords d n).symm p.2.2.1).2 = p.2.1 :=
    (Prod.ext_iff.mp (Prod.ext_iff.mp e).2).1
  have e3 : p.2.2.2 = 0 := (Prod.ext_iff.mp (Prod.ext_iff.mp e).2).2
  have low : p.1 < 1/3 ∨ p.2.1 ∈ D.flatSet := by
    rcases hp.2 with h | h
    · exact Or.inl h
    · exact Or.inr h.1.1
  have ht : D.track p.1 p.2.1 = D.chart (p.2.1,0) := by
    rcases low with h | h
    · rw [track,blend_of_le h.le,sub_zero,one_smul,zero_smul,add_zero]
    · rw [track,←D.chart_zero _ (D.mem_tsupport_of_flat h),←add_smul,sub_add_cancel,one_smul]
  rw [ht] at e1
  have e4 := D.chart.injOn hp.1 (D.zero_mem _) e1
  have e5 : ((appendCoords d n).symm p.2.2.1).1 = 0 := (Prod.ext_iff.mp e4).2
  have e6 : ((appendCoords d n).symm p.2.2.1).2 = 0 := add_left_cancel (e2.trans (add_zero _).symm)
  have e7 : p.2.2.1 = 0 := by
    have h : (appendCoords d n).symm p.2.2.1 = 0 := Prod.ext e5 e6
    have h' := congrArg (appendCoords d n) h
    rwa [(appendCoords d n).apply_symm_apply,map_zero] at h'
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext e7 e3))

theorem upperChart_section {p : AmbientParam n d} (hp : p ∈ D.upperSource)
    (h : D.upperChart p = D.graphPoint (p.1,p.2.1)) : p = (p.1,p.2.1,0) := by
  have h0 := D.upper_zero_mem (z := (p.1,p.2.1)) hp.1
  rw [D.graphPoint_upper (z := (p.1,p.2.1)) hp.1] at h
  have e : D.model p.2 = D.model (p.2.1,0) := (Prod.ext_iff.mp h).2
  have := D.injOn_model hp.2 h0.2 e
  exact Prod.ext rfl this

def totalPoint (x : D.graphPoint '' D.goodBase) : D.bundleTotal :=
  ⟨x.1,by
    obtain ⟨z,hz,e⟩ := x.2
    rw [←e]
    exact D.graphPoint_mem_bundleTotal hz⟩

def baseImage (q : D.bundleTotal) : D.graphPoint '' D.goodBase :=
  ⟨D.graphPoint (D.basePoint q.1),mem_image_of_mem _ (D.basePoint_mem_goodBase q.2)⟩

theorem exists_bundle_coordinates (k : ℕ)
    (κ : (Coords (d+n) × Coords (d+n)) ≃L[ℝ] (Fin k → ℝ)) (x : D.graphPoint '' D.goodBase) :
    ∃ c : OpenPartialHomeomorph D.bundleTotal ((D.graphPoint '' D.goodBase) × (Fin k → ℝ)),
      D.totalPoint x ∈ c.source ∧ (∀ q ∈ c.source, (c q).1 = D.baseImage q) ∧
        ∀ y, D.totalPoint y ∈ c.source → c (D.totalPoint y) = (y,0) := by
  obtain ⟨z,hz,e⟩ := x.2
  have key (Φ : OpenPartialHomeomorph (AmbientParam n d) (Ambient n d))
      (ht : Φ.target ⊆ D.bundleTotal)
      (hbase : ∀ p ∈ Φ.source, D.basePoint (Φ p) = (p.1,p.2.1))
      (hsec : ∀ p ∈ Φ.source, Φ p = D.graphPoint (p.1,p.2.1) → p = (p.1,p.2.1,0))
      (hx : x.1 ∈ Φ.target) :
      ∃ c : OpenPartialHomeomorph D.bundleTotal
          ((D.graphPoint '' D.goodBase) × (Fin k → ℝ)),
        D.totalPoint x ∈ c.source ∧ (∀ q ∈ c.source, (c q).1 = D.baseImage q) ∧
          ∀ y, D.totalPoint y ∈ c.source → c (D.totalPoint y) = (y,0) := by
    refine ⟨D.bundleChart κ Φ ht hbase,hx,fun q _ => rfl,fun y hys => ?_⟩
    have hyt : y.1 ∈ Φ.target := hys
    obtain ⟨w,hw,ew⟩ := y.2
    have hp := Φ.map_target hyt
    have e1 := hbase _ hp
    rw [Φ.right_inv hyt,←ew,D.basePoint_graphPoint hw] at e1
    have e2 : Φ (Φ.symm y.1) = D.graphPoint ((Φ.symm y.1).1,(Φ.symm y.1).2.1) := by
      rw [Φ.right_inv hyt,←ew,←e1]
    have e3 := hsec _ hp e2
    refine Prod.ext (Subtype.ext ?_) ?_
    · change D.graphPoint (D.basePoint y.1) = y.1
      rw [←ew,D.basePoint_graphPoint hw]
    · change κ (Φ.symm y.1).2.2 = 0
      rw [e3]
      exact map_zero κ
  by_cases h : z.1 < 1/3 ∨ z.2 ∈ D.flatSet
  · have hm : ((z.1,z.2,0) : AmbientParam n d) ∈ D.lowerChart.source := by
      rw [D.lowerChart_source]
      exact D.lower_zero_mem h
    have hx : x.1 ∈ D.lowerChart.target := by
      rw [←e,D.graphPoint_lower h]
      exact D.lowerChart.map_source hm
    obtain ⟨c,hc⟩ := key D.lowerChart subset_union_left
      (fun p hp => D.basePoint_lower (D.lowerChart_source ▸ hp))
      (fun p hp => D.lowerChart_section (D.lowerChart_source ▸ hp)) hx
    exact ⟨c,hc⟩
  · have h2 : 2/3 < z.1 := by
      rcases hz with h1 | h1 | h1
      · exact absurd (Or.inl h1) h
      · exact h1
      · exact absurd (Or.inr h1) h
    have hm : ((z.1,z.2,0) : AmbientParam n d) ∈ D.upperChart.source := by
      rw [D.upperChart_source]
      exact D.upper_zero_mem h2
    have hx : x.1 ∈ D.upperChart.target := by
      rw [←e,D.graphPoint_upper h2]
      exact D.upperChart.map_source hm
    obtain ⟨c,hc⟩ := key D.upperChart subset_union_right
      (fun p hp => D.basePoint_upper (D.upperChart_source ▸ hp))
      (fun p hp => D.upperChart_section (D.upperChart_source ▸ hp)) hx
    exact ⟨c,hc⟩

def normalBundle (k : ℕ) (κ : (Coords (d+n) × Coords (d+n)) ≃L[ℝ] (Fin k → ℝ)) :
    TopologicalMicrobundle (D.graphPoint '' D.goodBase) D.bundleTotal (Fin k → ℝ) where
  sectionMap := ⟨D.totalPoint,continuous_subtype_val.subtype_mk _⟩
  projection := ⟨D.baseImage,
    (D.continuous_graphPoint.comp (D.continuousOn_basePoint.comp_continuous
      continuous_subtype_val fun q => q.2)).subtype_mk _⟩
  projection_section x := by
    obtain ⟨z,hz,e⟩ := x.2
    apply Subtype.ext
    change D.graphPoint (D.basePoint x.1) = x.1
    rw [←e,D.basePoint_graphPoint hz]
  localCoordinates := D.exists_bundle_coordinates k κ

def normalData (k : ℕ) (κ : (Coords (d+n) × Coords (d+n)) ≃L[ℝ] (Fin k → ℝ)) :
    NormalMicrobundle (D.graphPoint '' D.goodBase) k :=
  ⟨D.bundleTotal,D.isOpen_bundleTotal,D.normalBundle k κ,fun _ => rfl⟩

theorem exists_straightening {C : Set (Coords n)} (hC : IsClosed C) (hCf : C ⊆ D.flatSet) :
    ∃ (s : ℕ) (H : FiberGermRepresentative (Coords n)
        ((Coords (d+n) × Coords (d+n)) × (Fin s → ℝ))),
      ∀ p ∈ C, ∀ᶠ v in 𝓝 (p,(0 : (Coords (d+n) × Coords (d+n)) × (Fin s → ℝ))),
        H.coordinates v = (v.1,((D.relabel (v.1,v.2.1)).2,v.2.2)) := by
  classical
  obtain ⟨N₀,hN₀,hCN,hNf⟩ := normal_exists_closure_subset hC
    (isOpen_interior : IsOpen D.flatSet) hCf
  set C₀ := closure N₀ with hC₀
  have hCU : C ⊆ interior C₀ := hCN.trans (interior_maximal subset_closure hN₀)
  let w := (n+1) + ((d+n) + (d+n))
  have hfin : Module.finrank ℝ (Ambient n d) = Module.finrank ℝ (Fin w → ℝ) := by
    simp only [Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_self,w]
    omega
  let eW : Ambient n d ≃L[ℝ] (Fin w → ℝ) := ContinuousLinearEquiv.ofFinrankEq hfin
  let _ : ChartedSpace (Fin w → ℝ) (Ambient n d) :=
    eW.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
  have hfin' : Module.finrank ℝ (ℝ × Coords n) = Module.finrank ℝ (Fin (n+1) → ℝ) := by
    simp only [Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_self]
    omega
  let eM : D.graph ≃ₜ (Fin (n+1) → ℝ) := D.graphHomeomorph.symm.trans
    (ContinuousLinearEquiv.ofFinrankEq hfin').toHomeomorph
  let _ : ChartedSpace (Fin (n+1) → ℝ) D.graph :=
    eM.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let base (q : D.graph) : ℝ × Coords n := D.graphHomeomorph.symm q
  have hbasec : Continuous base := D.graphHomeomorph.symm.continuous
  have hbase (q : D.graph) : D.graphPoint (base q) = q.1 :=
    congrArg Subtype.val (D.graphHomeomorph.apply_symm_apply q)
  let U : Set D.graph := {q | base q ∈ D.goodBase}
  let Cg : Set D.graph := {q | (base q).1 ≤ 1/4 ∨ 3/4 ≤ (base q).1 ∨ (base q).2 ∈ C₀}
  have hU : IsOpen U := D.isOpen_goodBase.preimage hbasec
  have hCg : IsClosed Cg :=
    (isClosed_le (continuous_fst.comp hbasec) continuous_const).union
      ((isClosed_le continuous_const (continuous_fst.comp hbasec)).union
        (isClosed_closure.preimage (continuous_snd.comp hbasec)))
  have hCgU : Cg ⊆ U := by
    rintro q (h | h | h)
    · exact Or.inl (lt_of_le_of_lt h (by norm_num))
    · exact Or.inr (Or.inl (lt_of_lt_of_le (by norm_num) h))
    · exact Or.inr (Or.inr (hNf h))
  have hUimg : (Subtype.val '' U : Set (Ambient n d)) = D.graphPoint '' D.goodBase := by
    ext b
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨_,hq,hbase q⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨⟨_,mem_range_self z⟩,?_,rfl⟩
      exact hz
  have hk : Module.finrank ℝ (Coords (d+n) × Coords (d+n)) =
      Module.finrank ℝ (Fin (w - (n+1)) → ℝ) := by
    simp only [Module.finrank_prod,Module.finrank_fin_fun,w]
    omega
  let κ : (Coords (d+n) × Coords (d+n)) ≃L[ℝ] (Fin (w - (n+1)) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq hk
  obtain ⟨γ,hγt,hγp⟩ : ∃ γ : NormalMicrobundle (Subtype.val '' U : Set (Ambient n d)) (w - (n+1)),
      γ.total = D.bundleTotal ∧ ∀ q (hq : q ∈ γ.total),
        (γ.bundle.projection ⟨q,hq⟩).1 = D.graphPoint (D.basePoint q) := by
    rw [hUimg]
    exact ⟨D.normalData _ κ,rfl,fun _ _ => rfl⟩
  obtain ⟨s,ξ,G,hG,hCG,hGξ,hGγ,hagree⟩ :=
    normalMicrobundle_stable_existence (m := n+1) (w := w) (M := D.graph) D.isClosed_graph hCg hU
      hCgU γ
  let A := Ambient n d × (Fin s → ℝ)
  have hGp (a : A) (ha : a ∈ G) (z : ℝ × Coords n) (hz : D.basePoint a.1 = z) :
      (ξ.bundle.projection ⟨a,hGξ ha⟩).1 = (D.graphPoint z,0) := by
    have h := hagree ⟨a,ha⟩
    rw [h]
    change ((γ.bundle.projection ⟨a.1,_⟩).1,(0 : Fin s → ℝ)) = _
    rw [hγp a.1 (hGγ ha).1,hz]
  have hGb (a : A) (ha : a ∈ G) (z : ℝ × Coords n)
      (h : (ξ.bundle.projection ⟨a,hGξ ha⟩).1 = (D.graphPoint z,0)) :
      D.graphPoint (D.basePoint a.1) = D.graphPoint z := by
    have h' := hagree ⟨a,ha⟩
    rw [h'] at h
    have h1 := (Prod.ext_iff.mp h).1
    change (γ.bundle.projection ⟨a.1,_⟩).1 = _ at h1
    rwa [hγp a.1 (hGγ ha).1] at h1
  have hbp (a : A) (ha : a ∈ G) (z : ℝ × Coords n)
      (h : (ξ.bundle.projection ⟨a,hGξ ha⟩).1 = (D.graphPoint z,0)) :
      D.basePoint a.1 = z := by
    have h1 := congrArg graphBase (hGb a ha z h)
    exact h1
  have hjmem (t : ℝ) (p : Coords n) :
      (D.graphPoint (t,p),(0 : Fin s → ℝ)) ∈ (D.graph ×ˢ ({0} : Set (Fin s → ℝ))) :=
    ⟨mem_range_self _,rfl⟩
  let j : C(I × Coords n,(D.graph ×ˢ ({0} : Set (Fin s → ℝ)) : Set A)) :=
    ⟨fun z => ⟨(D.graphPoint ((z.1:ℝ),z.2),0),hjmem _ _⟩,
      ((D.continuous_graphPoint.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)).prodMk continuous_const).subtype_mk _⟩
  let ζ := ξ.bundle.comap j
  have hζsec (z : I × Coords n) : ((ζ.sectionMap z).1.2 : A) = (D.graphPoint ((z.1:ℝ),z.2),0) :=
    ξ.section_eq (j z)
  have hζp (z) : ζ.projection z = z.1.1 := rfl
  have hCmem (t : ℝ) (p : Coords n) (h : t ≤ 1/4 ∨ 3/4 ≤ t ∨ p ∈ C₀) :
      (D.graphPoint (t,p),(0 : Fin s → ℝ)) ∈ G := by
    refine hCG ⟨?_,rfl⟩
    exact ⟨⟨_,mem_range_self (t,p)⟩,h,rfl⟩
  let flatSource : Set (AmbientParam n d) :=
    {z | z ∈ D.lowerSource ∧ z.2 ∈ D.relabelDomain ∧ D.relabel z.2 ∈ D.embeddingDomain}
  have hflat_mem (z : AmbientParam n d) (h : z.2 ∈ D.shearedChart.source)
      (h1 : z.2 ∈ D.relabelDomain) (h2 : D.relabel z.2 ∈ D.embeddingDomain) : z ∈ flatSource :=
    ⟨⟨h,Or.inr ⟨h1,h2⟩⟩,h1,h2⟩
  have hflat_open : IsOpen flatSource := by
    have h : IsOpen (D.relabelDomain ∩ D.relabel ⁻¹' D.embeddingDomain) :=
      D.continuousOn_relabel.isOpen_inter_preimage D.isOpen_relabelDomain D.isOpen_embeddingDomain
    exact D.isOpen_lowerSource.inter (h.preimage continuous_snd)
  let T : Set (Ambient n d) := D.lowerChart '' flatSource
  have hflat_sub : flatSource ⊆ D.lowerChart.source := by
    rw [D.lowerChart_source]
    exact fun z hz => hz.1
  have hT : IsOpen T := D.lowerChart.isOpen_image_of_subset_source hflat_open hflat_sub
  have hTshift (q : Ambient n d) (hq : q ∈ T) (t : ℝ) : (t,q.2) ∈ T := by
    obtain ⟨z,hz,rfl⟩ := hq
    exact ⟨(t,z.2),hflat_mem _ hz.1.1 hz.2.1 hz.2.2,rfl⟩
  have hTb (q : Ambient n d) (hq : q ∈ T) : (D.basePoint q).1 = q.1 := by
    obtain ⟨z,hz,rfl⟩ := hq
    rw [D.basePoint_lower hz.1]
    rfl
  have hTzero (t : ℝ) (p : Coords n) (hp : p ∈ D.flatSet) : D.graphPoint (t,p) ∈ T := by
    have h := D.lower_zero_mem (z := (0,p)) (Or.inr hp)
    have h2 : D.relabel (p,0) ∈ D.embeddingDomain := by
      have h3 := D.lower_zero_mem (z := (1,p)) (Or.inr hp)
      rcases h3.2 with h4 | h4
      · norm_num at h4
      · exact h4.2
    have h1 : (p,(0 : Coords (d+n) × Coords (d+n))) ∈ D.relabelDomain := by
      refine ⟨hp,?_⟩
      change (p,((appendCoords d n).symm (0 : Coords (d+n))).1) ∈ D.fiberDomain
      rw [map_zero]
      exact D.zero_mem_fiberDomain _ hp
    refine ⟨(t,p,0),hflat_mem _ h.1 h1 h2,?_⟩
    exact (D.graphPoint_lower (z := (t,p)) (Or.inr hp)).symm
  let U' := interior C₀
  have hU'f : U' ⊆ D.flatSet := interior_subset.trans hNf
  let Z := {z : (I × Coords n) × ξ.total // j z.1 = ξ.bundle.projection z.2}
  let Z₀ := {w : Coords n × Z // ((0:I),w.1) = ζ.projection w.2}
  let good (a : A) (t : ℝ) : Prop := a ∈ G ∧ (((t,a.1.2),a.2) : A) ∈ G
  have hZb (z : Z) (ha : (z.1.2 : A) ∈ G) : D.basePoint (z.1.2 : A).1 = ((z.1.1.1:ℝ),z.1.1.2) :=
    hbp _ ha _ (congrArg Subtype.val z.2).symm
  have hmkZ (t : I) (p : Coords n) (a : A) (ha : a ∈ G) (h : D.basePoint a.1 = ((t:ℝ),p)) :
      j (t,p) = ξ.bundle.projection ⟨a,hGξ ha⟩ :=
    Subtype.ext (hGp a ha _ h).symm
  have f'data : ∃ f' : TopologicalMicrobundle.MicroIsomorphism (ζ.restrict (univ ×ˢ U'))
      ((ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.restrict (univ ×ˢ U')),
      (∀ z ∈ f'.map.source, ∀ (x : Coords n) (h : ζ.projection z.1 = (0,x)),
        (f'.map z).1 = (0,⟨(x,z.1),h.symm⟩)) ∧
      (∀ z : ζ.projection ⁻¹' (univ ×ˢ U'), z ∈ f'.map.source ↔
        good (z.1.1.2 : A) 0 ∧ (z.1.1.2 : A).1 ∈ T) ∧
      (∀ z ∈ f'.map.source, ((f'.map z).1.2.1.2.1.2 : A) =
        ((0,(z.1.1.2 : A).1.2),(z.1.1.2 : A).2)) := by
    let S : Set (ζ.projection ⁻¹' (univ ×ˢ U')) :=
      {z | good (z.1.1.2 : A) 0 ∧ (z.1.1.2 : A).1 ∈ T}
    let R : Set ((ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.projection ⁻¹' (univ ×ˢ U')) :=
      {w | good (w.1.2.1.2.1.2 : A) (w.1.1:ℝ) ∧ (w.1.2.1.2.1.2 : A).1 ∈ T}
    have hSb (z : ζ.projection ⁻¹' (univ ×ˢ U')) (hz : z ∈ S) :
        (z.1.1.2 : A).1.1 = (z.1.1.1.1:ℝ) ∧
        D.basePoint ((0,(z.1.1.2 : A).1.2) : Ambient n d) = (0,z.1.1.1.2) := by
      have h1 := hZb z.1 hz.1.1
      have h2 := hTb _ hz.2
      rw [h1] at h2
      refine ⟨h2.symm,?_⟩
      have h3 := hTshift _ hz.2 0
      refine Prod.ext (hTb _ h3) ?_
      obtain ⟨y,hy,e⟩ := hz.2
      have e1 : (D.basePoint (z.1.1.2 : A).1).2 = y.2.1 := by
        rw [←e,D.basePoint_lower hy.1]
      have e2 : (z.1.1.2 : A).1.2 = D.shearedChart y.2 := by
        rw [←e]
        rfl
      have e3 : D.basePoint ((0,(z.1.1.2 : A).1.2) : Ambient n d) = (0,y.2.1) := by
        rw [e2]
        exact D.basePoint_lower (z := (0,y.2)) (hflat_mem (0,y.2) hy.1.1 hy.2.1 hy.2.2).1
      rw [e3]
      change y.2.1 = z.1.1.1.2
      rw [←e1,h1]
    have hRb (w : (ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.projection ⁻¹' (univ ×ˢ U'))
        (hw : w ∈ R) : (w.1.2.1.2.1.2 : A).1.1 = 0 ∧
        D.basePoint (((w.1.1:ℝ),(w.1.2.1.2.1.2 : A).1.2) : Ambient n d) =
          ((w.1.1:ℝ),w.1.2.1.1) := by
      have h0 : w.1.2.1.2.1.1 = ((0:I),w.1.2.1.1) := w.1.2.2.symm
      have h1 : D.basePoint (w.1.2.1.2.1.2 : A).1 = (0,w.1.2.1.1) := by
        have h := hZb w.1.2.1.2 hw.1.1
        rw [h0] at h
        exact h
      have h2 := hTb _ hw.2
      rw [h1] at h2
      refine ⟨h2.symm,?_⟩
      have h3 := hTshift _ hw.2 (w.1.1:ℝ)
      refine Prod.ext (hTb _ h3) ?_
      obtain ⟨y,hy,e⟩ := hw.2
      have e1 : (D.basePoint (w.1.2.1.2.1.2 : A).1).2 = y.2.1 := by
        rw [←e,D.basePoint_lower hy.1]
      have e2 : (w.1.2.1.2.1.2 : A).1.2 = D.shearedChart y.2 := by
        rw [←e]
        rfl
      have e3 : D.basePoint (((w.1.1:ℝ),(w.1.2.1.2.1.2 : A).1.2) : Ambient n d) =
          ((w.1.1:ℝ),y.2.1) := by
        rw [e2]
        exact D.basePoint_lower (z := ((w.1.1:ℝ),y.2))
          (hflat_mem ((w.1.1:ℝ),y.2) hy.1.1 hy.2.1 hy.2.2).1
      rw [e3]
      change y.2.1 = w.1.2.1.1
      rw [←e1,h1]
    have toMk (z : ζ.projection ⁻¹' (univ ×ˢ U')) (hz : z ∈ S) :
        j (0,z.1.1.1.2) = ξ.bundle.projection
          ⟨((0,(z.1.1.2 : A).1.2),(z.1.1.2 : A).2),hGξ hz.1.2⟩ :=
      hmkZ 0 _ _ hz.1.2 (hSb z hz).2
    have invMk (w : (ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.projection ⁻¹' (univ ×ˢ U'))
        (hw : w ∈ R) : j (w.1.1,w.1.2.1.1) = ξ.bundle.projection
          ⟨(((w.1.1:ℝ),(w.1.2.1.2.1.2 : A).1.2),(w.1.2.1.2.1.2 : A).2),hGξ hw.1.2⟩ :=
      hmkZ w.1.1 _ _ hw.1.2 (hRb w hw).2
    have hU'S (z : ζ.projection ⁻¹' (univ ×ˢ U')) : z.1.1.1.2 ∈ U' := z.2.2
    have hU'R (w : (ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.projection ⁻¹' (univ ×ˢ U')) :
        w.1.2.1.1 ∈ U' := w.2.2
    let tof (z : S) : (ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.projection ⁻¹' (univ ×ˢ U') :=
      ⟨(z.1.1.1.1.1,⟨(z.1.1.1.1.2,⟨((0,z.1.1.1.1.2),
        ⟨((0,(z.1.1.1.2 : A).1.2),(z.1.1.1.2 : A).2),hGξ z.2.1.2⟩),toMk z.1 z.2⟩),rfl⟩),
        mem_univ _,hU'S z.1⟩
    let back (w : R) : ζ.projection ⁻¹' (univ ×ˢ U') :=
      ⟨⟨((w.1.1.1,w.1.1.2.1.1),
        ⟨(((w.1.1.1:ℝ),(w.1.1.2.1.2.1.2 : A).1.2),(w.1.1.2.1.2.1.2 : A).2),hGξ w.2.1.2⟩),
        invMk w.1 w.2⟩,mem_univ _,hU'R w.1⟩
    have hζt : Continuous fun z : ζ.projection ⁻¹' (univ ×ˢ U') => z.1.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hζa : Continuous fun z : ζ.projection ⁻¹' (univ ×ˢ U') => (z.1.1.2 : A) :=
      continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val))
    have hct : Continuous fun w :
        (ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.projection ⁻¹' (univ ×ˢ U') => w.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hcp : Continuous fun w :
        (ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.projection ⁻¹' (univ ×ˢ U') => w.1.2.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hca : Continuous fun w :
        (ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.projection ⁻¹' (univ ×ˢ U') =>
          (w.1.2.1.2.1.2 : A) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val)))))
    have hshift (t : ℝ) : Continuous fun a : A => (((t,a.1.2),a.2) : A) :=
      (continuous_const.prodMk (continuous_snd.comp continuous_fst)).prodMk continuous_snd
    have hSo : IsOpen S := by
      exact ((hG.preimage hζa).inter (hG.preimage ((hshift 0).comp hζa))).inter
        (hT.preimage (continuous_fst.comp hζa))
    have hRo : IsOpen R := by
      have h : Continuous fun w :
          (ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.projection ⁻¹' (univ ×ˢ U') =>
            ((((w.1.1:ℝ),(w.1.2.1.2.1.2 : A).1.2),(w.1.2.1.2.1.2 : A).2) : A) :=
        ((continuous_subtype_val.comp hct).prodMk
          (continuous_snd.comp (continuous_fst.comp hca))).prodMk (continuous_snd.comp hca)
      exact ((hG.preimage hca).inter (hG.preimage h)).inter
        (hT.preimage (continuous_fst.comp hca))
    have hto_mem (z : S) : tof z ∈ R := by
      refine ⟨⟨z.2.1.2,?_⟩,hTshift _ z.2.2 0⟩
      have e : (((z.1.1.1.1.1:ℝ),(z.1.1.1.2 : A).1.2),(z.1.1.1.2 : A).2) = (z.1.1.1.2 : A) := by
        rw [←(hSb z.1 z.2).1]
      change (((z.1.1.1.1.1:ℝ),(z.1.1.1.2 : A).1.2),(z.1.1.1.2 : A).2) ∈ G
      rw [e]
      exact z.2.1.1
    have hback_mem (w : R) : back w ∈ S := by
      have e : (((0:ℝ),(w.1.1.2.1.2.1.2 : A).1.2),(w.1.1.2.1.2.1.2 : A).2) =
          (w.1.1.2.1.2.1.2 : A) := by
        rw [←(hRb w.1 w.2).1]
      refine ⟨⟨w.2.1.2,?_⟩,hTshift _ w.2.2 _⟩
      change (((0:ℝ),(w.1.1.2.1.2.1.2 : A).1.2),(w.1.1.2.1.2.1.2 : A).2) ∈ G
      rw [e]
      exact w.2.1.1
    have hleft (z : S) : back ⟨tof z,hto_mem z⟩ = z.1 := by
      apply Subtype.ext
      apply Subtype.ext
      refine Prod.ext rfl (Subtype.ext ?_)
      change (((z.1.1.1.1.1:ℝ),(z.1.1.1.2 : A).1.2),(z.1.1.1.2 : A).2) = (z.1.1.1.2 : A)
      rw [←(hSb z.1 z.2).1]
    have hright (w : R) : tof ⟨back w,hback_mem w⟩ = w.1 := by
      apply Subtype.ext
      refine Prod.ext rfl (Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext ?_ (Subtype.ext ?_)))))
      · exact w.1.1.2.2
      · change (((0:ℝ),(w.1.1.2.1.2.1.2 : A).1.2),(w.1.1.2.1.2.1.2 : A).2) =
          (w.1.1.2.1.2.1.2 : A)
        rw [←(hRb w.1 w.2).1]
    have htoc : Continuous tof := by
      refine Continuous.subtype_mk ?_ _
      refine (continuous_fst.comp (hζt.comp continuous_subtype_val)).prodMk ?_
      refine Continuous.subtype_mk ?_ _
      have hp : Continuous fun z : S => z.1.1.1.1.2 :=
        continuous_snd.comp (hζt.comp continuous_subtype_val)
      refine hp.prodMk (Continuous.subtype_mk ?_ _)
      refine (continuous_const.prodMk hp).prodMk (Continuous.subtype_mk ?_ _)
      exact (hshift 0).comp (hζa.comp continuous_subtype_val)
    have hbackc : Continuous back := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      refine ((hct.comp continuous_subtype_val).prodMk (hcp.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk ?_ _)
      exact ((continuous_subtype_val.comp (hct.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp (continuous_fst.comp (hca.comp continuous_subtype_val)))).prodMk
        (continuous_snd.comp (hca.comp continuous_subtype_val))
    have hne : ∀ z : ζ.projection ⁻¹' (univ ×ˢ U'),
        Nonempty ((ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.projection ⁻¹' (univ ×ˢ U')) :=
      fun z => ⟨(ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.restrict (univ ×ˢ U')
        |>.sectionMap ⟨z.1.1.1,mem_univ _,hU'S z⟩⟩
    let toF (z : ζ.projection ⁻¹' (univ ×ˢ U')) :
        (ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.projection ⁻¹' (univ ×ˢ U') :=
      if h : z ∈ S then tof ⟨z,h⟩ else
        ((ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.restrict (univ ×ˢ U')).sectionMap
          ⟨z.1.1.1,mem_univ _,hU'S z⟩
    let backF (w : (ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.projection ⁻¹' (univ ×ˢ U')) :
        ζ.projection ⁻¹' (univ ×ˢ U') :=
      if h : w ∈ R then back ⟨w,h⟩ else
        (ζ.restrict (univ ×ˢ U')).sectionMap ⟨(w.1.1,w.1.2.1.1),mem_univ _,hU'R w⟩
    have htoF (z) (h : z ∈ S) : toF z = tof ⟨z,h⟩ := dite_eq_left h
    have hbackF (w) (h : w ∈ R) : backF w = back ⟨w,h⟩ := dite_eq_left h
    let e : OpenPartialHomeomorph (ζ.projection ⁻¹' (univ ×ˢ U'))
        ((ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.projection ⁻¹' (univ ×ˢ U')) :=
      { toFun := toF
        invFun := backF
        source := S
        target := R
        map_source' := fun z h => by
          rw [htoF z h]
          exact hto_mem ⟨z,h⟩
        map_target' := fun w h => by
          rw [hbackF w h]
          exact hback_mem ⟨w,h⟩
        left_inv' := fun z h => by
          rw [htoF z h,hbackF _ (hto_mem ⟨z,h⟩)]
          exact hleft ⟨z,h⟩
        right_inv' := fun w h => by
          rw [hbackF w h,htoF _ (hback_mem ⟨w,h⟩)]
          exact hright ⟨w,h⟩
        open_source := hSo
        open_target := hRo
        continuousOn_toFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          have h : S.domRestrict toF = tof := funext fun z => htoF z.1 z.2
          rw [h]
          exact htoc
        continuousOn_invFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          have h : R.domRestrict backF = back := funext fun w => hbackF w.1 w.2
          rw [h]
          exact hbackc }
    have hsecS (z : ↥(univ ×ˢ U' : Set (I × Coords n))) :
        (ζ.restrict (univ ×ˢ U')).sectionMap z ∈ S := by
      have hz : z.1.2 ∈ U' := z.2.2
      have ha : (((ζ.restrict (univ ×ˢ U')).sectionMap z).1.1.2 : A) =
          (D.graphPoint ((z.1.1:ℝ),z.1.2),0) := hζsec z.1
      have hz0 : z.1.2 ∈ C₀ := interior_subset hz
      refine ⟨⟨?_,?_⟩,?_⟩
      · rw [ha]
        exact hCmem _ _ (Or.inr (Or.inr hz0))
      · rw [ha]
        have e0 : (((0:ℝ),(D.graphPoint ((z.1.1:ℝ),z.1.2)).2),(0 : Fin s → ℝ)) =
            (D.graphPoint (0,z.1.2),0) := by
          refine Prod.ext ?_ rfl
          change ((0:ℝ),D.track (z.1.1:ℝ) z.1.2,z.1.2,(0 : Coords (d+n))) =
            (0,D.track 0 z.1.2,z.1.2,0)
          have h1 (t : ℝ) : D.track t z.1.2 = D.chart (z.1.2,0) := by
            rw [track,←D.chart_zero _ (D.mem_tsupport_of_flat (hU'f hz)),←add_smul,
              sub_add_cancel,one_smul]
          rw [h1,h1]
        rw [e0]
        exact hCmem _ _ (Or.inl (by norm_num))
      · rw [ha]
        exact hTzero _ _ (hU'f hz)
    have hsec (z : ↥(univ ×ˢ U' : Set (I × Coords n))) :
        toF ((ζ.restrict (univ ×ˢ U')).sectionMap z) =
          ((ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.restrict (univ ×ˢ U')).sectionMap z := by
      rw [htoF _ (hsecS z)]
      have hz : z.1.2 ∈ U' := z.2.2
      have ha : (((ζ.restrict (univ ×ˢ U')).sectionMap z).1.1.2 : A) =
          (D.graphPoint ((z.1.1:ℝ),z.1.2),0) := hζsec z.1
      apply Subtype.ext
      refine Prod.ext rfl (Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl (Subtype.ext ?_)))))
      change (((0:ℝ),(((ζ.restrict (univ ×ˢ U')).sectionMap z).1.1.2 : A).1.2),
          (((ζ.restrict (univ ×ˢ U')).sectionMap z).1.1.2 : A).2) =
        ((ζ.sectionMap (0,z.1.2)).1.2 : A)
      rw [ha,hζsec]
      refine Prod.ext ?_ rfl
      change ((0:ℝ),D.track (z.1.1:ℝ) z.1.2,z.1.2,(0 : Coords (d+n))) =
        (0,D.track 0 z.1.2,z.1.2,0)
      have h1 (t : ℝ) : D.track t z.1.2 = D.chart (z.1.2,0) := by
        rw [track,←D.chart_zero _ (D.mem_tsupport_of_flat (hU'f hz)),←add_smul,sub_add_cancel,
          one_smul]
      rw [h1,h1]
    have hproj (z) (h : z ∈ e.source) :
        ((ζ.comap (TopologicalMicrobundle.zeroSlice (Coords n))).cylinder.restrict (univ ×ˢ U')).projection (e z) =
          (ζ.restrict (univ ×ˢ U')).projection z := by
      rw [show e z = tof ⟨z,h⟩ from htoF z h]
      rfl
    refine ⟨⟨e,hsecS,hsec,hproj⟩,fun z hz x h => ?_,fun z => Iff.rfl,fun z hz => ?_⟩
    · have e1 : (e z) = tof ⟨z,hz⟩ := htoF z hz
      change (e z).1 = _
      rw [e1]
      have hzp : z.1.1.1 = (0,x) := h
      have ht : z.1.1.1.1 = 0 := (Prod.ext_iff.mp hzp).1
      have hx : z.1.1.1.2 = x := (Prod.ext_iff.mp hzp).2
      refine Prod.ext ht (Subtype.ext (Prod.ext hx (Subtype.ext (Prod.ext ?_ (Subtype.ext ?_)))))
      · change ((0:I),z.1.1.1.2) = z.1.1.1
        rw [hx]
        exact hzp.symm
      · change (((0:ℝ),(z.1.1.2 : A).1.2),(z.1.1.2 : A).2) = (z.1.1.2 : A)
        have h0 := (hSb z hz).1
        rw [ht] at h0
        have h00 : (z.1.1.2 : A).1.1 = 0 := h0
        rw [←h00]
    · change ((e z).1.2.1.2.1.2 : A) = _
      rw [show e z = tof ⟨z,hz⟩ from htoF z hz]
  obtain ⟨f',hf'0,hf'src,hf'val⟩ := f'data
  obtain ⟨f,-,Wf,hWf,hWfsec,hWfsrc,hWff⟩ := microbundle_homotopy_relative ζ hC
    (isOpen_interior : IsOpen U') hCU f' hf'0
  let F := (Coords (d+n) × Coords (d+n)) × (Fin s → ℝ)
  have hH : ∃ H : FiberGermRepresentative (Coords n) F,
      ∀ p ∈ C, ∀ᶠ v in 𝓝 (p,(0 : F)),
        H.coordinates v = (v.1,((D.relabel (v.1,v.2.1)).2,v.2.2)) := by
    let low (v : Coords n × F) : A := (D.lowerChart (0,v.1,v.2.1),v.2.2)
    let up (v : Coords n × F) : A := (D.upperChart (1,v.1,v.2.1),v.2.2)
    let O₀ : Set (Coords n × F) := {v | (0,v.1,v.2.1) ∈ D.lowerSource ∧ low v ∈ G}
    let O₁ : Set (Coords n × F) := {v | (1,v.1,v.2.1) ∈ D.upperSource ∧ up v ∈ G}
    have hlow1 : ∀ v ∈ O₀, (0,v.1,v.2.1) ∈ D.lowerChart.source := fun v h => by
      rw [D.lowerChart_source]
      exact h.1
    have hup1 : ∀ v ∈ O₁, (1,v.1,v.2.1) ∈ D.upperChart.source := fun v h => by
      rw [D.upperChart_source]
      exact h.1
    have hparam (t : ℝ) : Continuous fun v : Coords n × F => ((t,v.1,v.2.1) : AmbientParam n d) :=
      continuous_const.prodMk (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hσ : Continuous fun v : Coords n × F => v.2.2 := continuous_snd.comp continuous_snd
    have hO₀ : IsOpen O₀ := by
      have h1 : IsOpen ((fun v : Coords n × F => ((0,v.1,v.2.1) : AmbientParam n d)) ⁻¹'
          D.lowerSource) := D.isOpen_lowerSource.preimage (hparam 0)
      have h2 : ContinuousOn low ((fun v : Coords n × F => ((0,v.1,v.2.1) : AmbientParam n d)) ⁻¹'
          D.lowerSource) :=
        (D.lowerChart.continuousOn.comp (hparam 0).continuousOn fun v h => by
          rw [D.lowerChart_source]
          exact h).prodMk hσ.continuousOn
      exact h2.isOpen_inter_preimage h1 hG
    have hO₁ : IsOpen O₁ := by
      have h1 : IsOpen ((fun v : Coords n × F => ((1,v.1,v.2.1) : AmbientParam n d)) ⁻¹'
          D.upperSource) := D.isOpen_upperSource.preimage (hparam 1)
      have h2 : ContinuousOn up ((fun v : Coords n × F => ((1,v.1,v.2.1) : AmbientParam n d)) ⁻¹'
          D.upperSource) :=
        (D.upperChart.continuousOn.comp (hparam 1).continuousOn fun v h => by
          rw [D.upperChart_source]
          exact h).prodMk hσ.continuousOn
      exact h2.isOpen_inter_preimage h1 hG
    have hbase₀ (v) (h : v ∈ O₀) : D.basePoint (low v).1 = (0,v.1) := D.basePoint_lower h.1
    have hbase₁ (v) (h : v ∈ O₁) : D.basePoint (up v).1 = (1,v.1) := D.basePoint_upper h.1
    let z₀ (v : O₀) : Z := ⟨(((0:I),v.1.1),⟨low v.1,hGξ v.2.2⟩),
      hmkZ 0 _ _ v.2.2 (hbase₀ _ v.2)⟩
    let z₁ (v : O₁) : Z := ⟨(((1:I),v.1.1),⟨up v.1,hGξ v.2.2⟩),
      hmkZ 1 _ _ v.2.2 (hbase₁ _ v.2)⟩
    have hz₀ : Continuous z₀ := by
      refine Continuous.subtype_mk ((continuous_const.prodMk
        (continuous_fst.comp continuous_subtype_val)).prodMk (Continuous.subtype_mk ?_ _)) _
      exact ((continuousOn_iff_continuous_domRestrict.mp
        ((D.lowerChart.continuousOn.comp (hparam 0).continuousOn (s := O₀) hlow1).prodMk
          hσ.continuousOn)))
    have hz₁ : Continuous z₁ := by
      refine Continuous.subtype_mk ((continuous_const.prodMk
        (continuous_fst.comp continuous_subtype_val)).prodMk (Continuous.subtype_mk ?_ _)) _
      exact ((continuousOn_iff_continuous_domRestrict.mp
        ((D.upperChart.continuousOn.comp (hparam 1).continuousOn (s := O₁) hup1).prodMk
          hσ.continuousOn)))
    let y₀ (v : O₀) : Z₀ := ⟨(v.1.1,z₀ v),rfl⟩
    have hy₀ : Continuous y₀ :=
      Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk hz₀) _
    let w₀ (v : O₀) : I × Z₀ := (1,y₀ v)
    have hw₀ : Continuous w₀ := continuous_const.prodMk hy₀
    have hfproj (z : Z) (hz : z ∈ f.map.source) :
        ((f.map z).1,(f.map z).2.1.1) = z.1.1 := f.projection_eq z hz
    have hfsymm (w : I × Z₀) (hw : w ∈ f.map.target) : (f.map.symm w).1.1 = (w.1,w.2.1.1) := by
      have h := hfproj _ (f.map.map_target hw)
      rw [f.map.right_inv hw] at h
      exact h.symm
    let S₁ : Set (Coords n × F) := {v | ∃ h : v ∈ O₀, w₀ ⟨v,h⟩ ∈ f.map.target ∧
      ((f.map.symm (w₀ ⟨v,h⟩)).1.2 : A) ∈ G ∧
      ((f.map.symm (w₀ ⟨v,h⟩)).1.2 : A).1 ∈ D.upperChart.target}
    let T₁ : Set (Coords n × F) := {v | ∃ h : v ∈ O₁, z₁ ⟨v,h⟩ ∈ f.map.source ∧
      ((f.map (z₁ ⟨v,h⟩)).2.1.2.1.2 : A) ∈ G ∧
      ((f.map (z₁ ⟨v,h⟩)).2.1.2.1.2 : A).1 ∈ D.lowerChart.target}
    let out (a : A) (p : Coords n) : Coords n × F := (p,((D.upperChart.symm a.1).2.2,a.2))
    let back (a : A) (p : Coords n) : Coords n × F := (p,((D.lowerChart.symm a.1).2.2,a.2))
    let toF (v : Coords n × F) : Coords n × F :=
      if h : v ∈ O₀ then out ((f.map.symm (w₀ ⟨v,h⟩)).1.2 : A) v.1 else v
    let invF (v : Coords n × F) : Coords n × F :=
      if h : v ∈ O₁ then back ((f.map (z₁ ⟨v,h⟩)).2.1.2.1.2 : A) v.1 else v
    have htoF (v) (h : v ∈ O₀) : toF v = out ((f.map.symm (w₀ ⟨v,h⟩)).1.2 : A) v.1 := dite_eq_left h
    have hinvF (v) (h : v ∈ O₁) : invF v = back ((f.map (z₁ ⟨v,h⟩)).2.1.2.1.2 : A) v.1 :=
      dite_eq_left h
    have key₁ (v) (hv : v ∈ S₁) : ∃ h₁ : toF v ∈ O₁,
        z₁ ⟨toF v,h₁⟩ = f.map.symm (w₀ ⟨v,hv.fst⟩) := by
      obtain ⟨h0,ht,hG1,hU1⟩ := hv
      set z := f.map.symm (w₀ ⟨v,h0⟩) with hz
      have hzp : z.1.1 = ((1:I),v.1) := hfsymm _ ht
      have hb : D.basePoint (z.1.2 : A).1 = (1,v.1) := by
        rw [hZb z hG1,hzp]
        rfl
      have hq := D.upperChart.map_target hU1
      have hqr := D.upperChart.right_inv hU1
      rw [D.upperChart_source] at hq
      have hb' := D.basePoint_upper_symm hU1
      rw [hb] at hb'
      have hq1 : (D.upperChart.symm (z.1.2 : A).1).1 = 1 := (Prod.ext_iff.mp hb').1.symm
      have hq2 : (D.upperChart.symm (z.1.2 : A).1).2.1 = v.1 := (Prod.ext_iff.mp hb').2.symm
      have hqe : (D.upperChart.symm (z.1.2 : A).1) =
          (1,v.1,(D.upperChart.symm (z.1.2 : A).1).2.2) :=
        Prod.ext hq1 (Prod.ext hq2 rfl)
      have hup : up (out (z.1.2 : A) v.1) = (z.1.2 : A) := by
        refine Prod.ext ?_ rfl
        change D.upperChart (1,v.1,(D.upperChart.symm (z.1.2 : A).1).2.2) = (z.1.2 : A).1
        rw [←hqe,hqr]
      have h1 : out (z.1.2 : A) v.1 ∈ O₁ := by
        refine ⟨?_,by rw [hup]; exact hG1⟩
        change (1,v.1,(D.upperChart.symm (z.1.2 : A).1).2.2) ∈ D.upperSource
        rw [←hqe]
        exact hq
      have e : toF v = out (z.1.2 : A) v.1 := htoF v h0
      refine ⟨e ▸ h1,?_⟩
      apply Subtype.ext
      have h2 : ∀ (u : Coords n × F) (hu : u ∈ O₁), u = out (z.1.2 : A) v.1 → (z₁ ⟨u,hu⟩).1 = z.1 := by
        rintro u hu rfl
        refine Prod.ext hzp.symm (Subtype.ext ?_)
        exact hup
      exact h2 _ _ e
    have key₀ (v) (hv : v ∈ T₁) : ∃ h₀ : invF v ∈ O₀,
        w₀ ⟨invF v,h₀⟩ = f.map (z₁ ⟨v,hv.fst⟩) := by
      obtain ⟨h1,hs,hG0,hU0⟩ := hv
      set w := f.map (z₁ ⟨v,h1⟩) with hw
      have hwp : (w.1,w.2.1.1) = ((1:I),v.1) := hfproj _ hs
      have hw1 : w.1 = 1 := (Prod.ext_iff.mp hwp).1
      have hw2 : w.2.1.1 = v.1 := (Prod.ext_iff.mp hwp).2
      have hy : w.2.1.2.1.1 = ((0:I),v.1) := by
        have h : ((0:I),w.2.1.1) = w.2.1.2.1.1 := w.2.2
        rw [←h,hw2]
      have hb : D.basePoint (w.2.1.2.1.2 : A).1 = (0,v.1) := by
        rw [hZb w.2.1.2 hG0,hy]
        rfl
      have hq := D.lowerChart.map_target hU0
      have hqr := D.lowerChart.right_inv hU0
      rw [D.lowerChart_source] at hq
      have hb' := D.basePoint_lower hq
      rw [hqr,hb] at hb'
      have hq1 : (D.lowerChart.symm (w.2.1.2.1.2 : A).1).1 = 0 := (Prod.ext_iff.mp hb').1.symm
      have hq2 : (D.lowerChart.symm (w.2.1.2.1.2 : A).1).2.1 = v.1 := (Prod.ext_iff.mp hb').2.symm
      have hqe : (D.lowerChart.symm (w.2.1.2.1.2 : A).1) =
          (0,v.1,(D.lowerChart.symm (w.2.1.2.1.2 : A).1).2.2) :=
        Prod.ext hq1 (Prod.ext hq2 rfl)
      have hlo : low (back (w.2.1.2.1.2 : A) v.1) = (w.2.1.2.1.2 : A) := by
        refine Prod.ext ?_ rfl
        change D.lowerChart (0,v.1,(D.lowerChart.symm (w.2.1.2.1.2 : A).1).2.2) =
          (w.2.1.2.1.2 : A).1
        rw [←hqe,hqr]
      have h0 : back (w.2.1.2.1.2 : A) v.1 ∈ O₀ := by
        refine ⟨?_,by rw [hlo]; exact hG0⟩
        change (0,v.1,(D.lowerChart.symm (w.2.1.2.1.2 : A).1).2.2) ∈ D.lowerSource
        rw [←hqe]
        exact hq
      have e : invF v = back (w.2.1.2.1.2 : A) v.1 := hinvF v h1
      refine ⟨e ▸ h0,?_⟩
      have h2 : ∀ (u : Coords n × F) (hu : u ∈ O₀), u = back (w.2.1.2.1.2 : A) v.1 →
          w₀ ⟨u,hu⟩ = w := by
        rintro u hu rfl
        refine Prod.ext hw1.symm (Subtype.ext (Prod.ext hw2.symm (Subtype.ext
          (Prod.ext hy.symm (Subtype.ext ?_)))))
        exact hlo
      exact h2 _ _ e
    have hleft (v) (hv : v ∈ S₁) : ∃ h : toF v ∈ T₁, invF (toF v) = v := by
      obtain ⟨h1,e⟩ := key₁ v hv
      obtain ⟨h0,ht,hG1,hU1⟩ := hv
      have hfz : f.map (z₁ ⟨toF v,h1⟩) = w₀ ⟨v,h0⟩ := by rw [e,f.map.right_inv ht]
      have hs : z₁ ⟨toF v,h1⟩ ∈ f.map.source := by
        rw [e]
        exact f.map.map_target ht
      have ha : ((f.map (z₁ ⟨toF v,h1⟩)).2.1.2.1.2 : A) = low v := by rw [hfz]
      have hinv : invF (toF v) = v := by
        rw [hinvF _ h1,ha]
        have h3 : (toF v).1 = v.1 := by rw [htoF v h0]
        rw [h3]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        change (D.lowerChart.symm (D.lowerChart (0,v.1,v.2.1))).2.2 = v.2.1
        rw [D.lowerChart.left_inv (hlow1 v h0)]
      refine ⟨⟨h1,hs,?_,?_⟩,hinv⟩
      · rw [ha]
        exact h0.2
      · rw [ha]
        exact D.lowerChart.map_source (hlow1 v h0)
    have hright (v) (hv : v ∈ T₁) : ∃ h : invF v ∈ S₁, toF (invF v) = v := by
      obtain ⟨h0,e⟩ := key₀ v hv
      obtain ⟨h1,hs,hG0,hU0⟩ := hv
      have ht : w₀ ⟨invF v,h0⟩ ∈ f.map.target := by
        rw [e]
        exact f.map.map_source hs
      have hfw : f.map.symm (w₀ ⟨invF v,h0⟩) = z₁ ⟨v,h1⟩ := by rw [e,f.map.left_inv hs]
      have ha : ((f.map.symm (w₀ ⟨invF v,h0⟩)).1.2 : A) = up v := by rw [hfw]
      have htoinv : toF (invF v) = v := by
        rw [htoF _ h0,ha]
        have h3 : (invF v).1 = v.1 := by rw [hinvF v h1]
        rw [h3]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        change (D.upperChart.symm (D.upperChart (1,v.1,v.2.1))).2.2 = v.2.1
        rw [D.upperChart.left_inv (hup1 v h1)]
      refine ⟨⟨h0,ht,?_,?_⟩,htoinv⟩
      · rw [ha]
        exact h1.2
      · rw [ha]
        exact D.upperChart.map_source (hup1 v h1)
    have hAo : Continuous fun z : Z => (z.1.2 : A) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hS₁ : IsOpen S₁ ∧ ContinuousOn toF S₁ := by
      let g (v : O₀) : I × Z₀ := w₀ v
      let W1 : Set O₀ := g ⁻¹' f.map.target
      have hW1 : IsOpen W1 := f.map.open_target.preimage hw₀
      let k (v : W1) : A := ((f.map.symm (w₀ v.1)).1.2 : A)
      have hk : Continuous k :=
        hAo.comp (f.map.continuousOn_symm.comp_continuous
          (hw₀.comp continuous_subtype_val) fun v => v.2)
      let W2 : Set W1 := k ⁻¹' (G ∩ Prod.fst ⁻¹' D.upperChart.target)
      have hW2 : IsOpen W2 :=
        (hG.inter (D.upperChart.open_target.preimage continuous_fst)).preimage hk
      let ι : W2 → Coords n × F := fun v => v.1.1.1
      have hι : IsOpenEmbedding ι :=
        hO₀.isOpenEmbedding_subtypeVal.comp
          (hW1.isOpenEmbedding_subtypeVal.comp hW2.isOpenEmbedding_subtypeVal)
      have hr : range ι = S₁ := by
        ext v
        constructor
        · rintro ⟨u,rfl⟩
          exact ⟨u.1.1.2,u.1.2,u.2.1,u.2.2⟩
        · rintro ⟨h0,ht,hG1,hU1⟩
          exact ⟨⟨⟨⟨v,h0⟩,ht⟩,hG1,hU1⟩,rfl⟩
      refine ⟨hr ▸ hι.isOpen_range,?_⟩
      rw [←hr,←image_univ,hι.isInducing.continuousOn_image_iff,continuousOn_univ]
      have h : toF ∘ ι = fun v : W2 => out (k v.1) (ι v).1 :=
        funext fun v => htoF _ v.1.1.2
      rw [h]
      have hkv : Continuous fun v : W2 => k v.1 := hk.comp continuous_subtype_val
      have hp : Continuous fun v : W2 => (ι v).1 := continuous_fst.comp hι.continuous
      have hsy : Continuous fun v : W2 => D.upperChart.symm (k v.1).1 :=
        D.upperChart.continuousOn_symm.comp_continuous (continuous_fst.comp hkv) fun v => v.2.2
      exact hp.prodMk ((continuous_snd.comp (continuous_snd.comp hsy)).prodMk
        (continuous_snd.comp hkv))
    have hT₁ : IsOpen T₁ ∧ ContinuousOn invF T₁ := by
      let W1 : Set O₁ := z₁ ⁻¹' f.map.source
      have hW1 : IsOpen W1 := f.map.open_source.preimage hz₁
      let k (v : W1) : A := ((f.map (z₁ v.1)).2.1.2.1.2 : A)
      have hk : Continuous k := by
        have h : Continuous fun v : W1 => f.map (z₁ v.1) :=
          f.map.continuousOn.comp_continuous (hz₁.comp continuous_subtype_val) fun v => v.2
        exact hAo.comp (continuous_snd.comp (continuous_subtype_val.comp
          (continuous_snd.comp h)))
      let W2 : Set W1 := k ⁻¹' (G ∩ Prod.fst ⁻¹' D.lowerChart.target)
      have hW2 : IsOpen W2 :=
        (hG.inter (D.lowerChart.open_target.preimage continuous_fst)).preimage hk
      let ι : W2 → Coords n × F := fun v => v.1.1.1
      have hι : IsOpenEmbedding ι :=
        hO₁.isOpenEmbedding_subtypeVal.comp
          (hW1.isOpenEmbedding_subtypeVal.comp hW2.isOpenEmbedding_subtypeVal)
      have hr : range ι = T₁ := by
        ext v
        constructor
        · rintro ⟨u,rfl⟩
          exact ⟨u.1.1.2,u.1.2,u.2.1,u.2.2⟩
        · rintro ⟨h1,hs,hG0,hU0⟩
          exact ⟨⟨⟨⟨v,h1⟩,hs⟩,hG0,hU0⟩,rfl⟩
      refine ⟨hr ▸ hι.isOpen_range,?_⟩
      rw [←hr,←image_univ,hι.isInducing.continuousOn_image_iff,continuousOn_univ]
      have h : invF ∘ ι = fun v : W2 => back (k v.1) (ι v).1 :=
        funext fun v => hinvF _ v.1.1.2
      rw [h]
      have hkv : Continuous fun v : W2 => k v.1 := hk.comp continuous_subtype_val
      have hp : Continuous fun v : W2 => (ι v).1 := continuous_fst.comp hι.continuous
      have hsy : Continuous fun v : W2 => D.lowerChart.symm (k v.1).1 :=
        D.lowerChart.continuousOn_symm.comp_continuous (continuous_fst.comp hkv) fun v => v.2.2
      exact hp.prodMk ((continuous_snd.comp (continuous_snd.comp hsy)).prodMk
        (continuous_snd.comp hkv))
    let e : OpenPartialHomeomorph (Coords n × F) (Coords n × F) :=
      { toFun := toF
        invFun := invF
        source := S₁
        target := T₁
        map_source' := fun v h => (hleft v h).fst
        map_target' := fun v h => (hright v h).fst
        left_inv' := fun v h => (hleft v h).snd
        right_inv' := fun v h => (hright v h).snd
        open_source := hS₁.1
        open_target := hT₁.1
        continuousOn_toFun := hS₁.2
        continuousOn_invFun := hT₁.2 }
    have hfsec (p : Coords n) : ζ.sectionMap ((1:I),p) ∈ f.map.source ∧
        f.map (ζ.sectionMap ((1:I),p)) =
          (1,⟨(p,ζ.sectionMap ((0:I),p)),rfl⟩) := by
      refine ⟨f.section_mem _,?_⟩
      exact f.section_eq ((1:I),p)
    have hlow0 (p : Coords n) : ∃ h : (p,(0:F)) ∈ O₀,
        z₀ ⟨(p,0),h⟩ = ζ.sectionMap ((0:I),p) := by
      have h0 : ((0:ℝ),p,(0 : Coords (d+n) × Coords (d+n))) ∈ D.lowerSource :=
        D.lower_zero_mem (z := (0,p)) (Or.inl (by norm_num))
      have e : low (p,0) = (D.graphPoint (0,p),0) :=
        Prod.ext (D.graphPoint_lower (z := (0,p)) (Or.inl (by norm_num))).symm rfl
      have h1 : (p,(0:F)) ∈ O₀ := ⟨h0,by rw [e]; exact hCmem 0 p (Or.inl (by norm_num))⟩
      refine ⟨h1,Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
      change low (p,0) = ((ζ.sectionMap ((0:I),p)).1.2 : A)
      rw [e,hζsec]
      rfl
    have hup0 (p : Coords n) : ∃ h : (p,(0:F)) ∈ O₁,
        z₁ ⟨(p,0),h⟩ = ζ.sectionMap ((1:I),p) := by
      have h0 : ((1:ℝ),p,(0 : Coords (d+n) × Coords (d+n))) ∈ D.upperSource :=
        D.upper_zero_mem (z := (1,p)) (by norm_num)
      have e : up (p,0) = (D.graphPoint (1,p),0) :=
        Prod.ext (D.graphPoint_upper (z := (1,p)) (by norm_num)).symm rfl
      have h1 : (p,(0:F)) ∈ O₁ := ⟨h0,by rw [e]; exact hCmem 1 p (Or.inr (Or.inl (by norm_num)))⟩
      refine ⟨h1,Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
      change up (p,0) = ((ζ.sectionMap ((1:I),p)).1.2 : A)
      rw [e,hζsec]
      rfl
    have hzero (p : Coords n) : (p,(0:F)) ∈ S₁ ∧ toF (p,0) = (p,0) := by
      obtain ⟨h0,e0⟩ := hlow0 p
      obtain ⟨h1,e1⟩ := hup0 p
      obtain ⟨hs,hf⟩ := hfsec p
      have ew : w₀ ⟨(p,0),h0⟩ = f.map (ζ.sectionMap ((1:I),p)) := by
        rw [hf]
        refine Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_))
        exact e0
      have ht : w₀ ⟨(p,0),h0⟩ ∈ f.map.target := by
        rw [ew]
        exact f.map.map_source hs
      have hz : f.map.symm (w₀ ⟨(p,0),h0⟩) = z₁ ⟨(p,0),h1⟩ := by
        rw [ew,f.map.left_inv hs,e1]
      have ha : ((f.map.symm (w₀ ⟨(p,0),h0⟩)).1.2 : A) = up (p,0) := by rw [hz]
      refine ⟨⟨h0,ht,?_,?_⟩,?_⟩
      · rw [ha]
        exact h1.2
      · rw [ha]
        exact D.upperChart.map_source (hup1 _ h1)
      · rw [htoF _ h0,ha]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        change (D.upperChart.symm (D.upperChart (1,p,0))).2.2 = 0
        rw [show D.upperChart.symm (D.upperChart (1,p,0)) = (1,p,0) from
          D.upperChart.left_inv (hup1 _ h1)]
    have hproj (v) (hv : v ∈ S₁) : (toF v).1 = v.1 := by
      rw [htoF v hv.fst]
    refine ⟨⟨e,fun p => (hzero p).1,fun p => (hzero p).2,hproj⟩,fun p hp => ?_⟩
    have hpf : p ∈ D.flatSet := hCf hp
    obtain ⟨h0,e0⟩ := hlow0 p
    have hpU : p ∈ interior C₀ := hCU hp
    let mid (v : Coords n × F) : A := (D.lowerChart (1,v.1,v.2.1),v.2.2)
    let O : Set (Coords n × F) := {v | v.1 ∈ interior C₀ ∧ v ∈ O₀ ∧
      (1,v.1,v.2.1) ∈ D.lowerSource ∧ mid v ∈ G ∧ (v.1,v.2.1) ∈ D.relabelDomain ∧
      D.relabel (v.1,v.2.1) ∈ D.embeddingDomain}
    have hOn : O ∈ 𝓝 (p,(0:F)) := by
      have hc : ContinuousAt (fun v : Coords n × F => ((1,v.1,v.2.1) : AmbientParam n d)) (p,0) :=
        (hparam 1).continuousAt
      have h1 : ((1:ℝ),p,(0 : Coords (d+n) × Coords (d+n))) ∈ D.lowerSource :=
        D.lower_zero_mem (z := (1,p)) (Or.inr hpf)
      have h2 : (p,(0 : Coords (d+n) × Coords (d+n))) ∈ D.relabelDomain ∧
          D.relabel (p,0) ∈ D.embeddingDomain := by
        rcases h1.2 with h | h
        · norm_num at h
        · exact h
      have hmid0 : mid (p,0) = (D.graphPoint (1,p),0) :=
        Prod.ext (D.graphPoint_lower (z := (1,p)) (Or.inr hpf)).symm rfl
      have h3 : mid (p,0) ∈ G := by
        rw [hmid0]
        exact hCmem 1 p (Or.inr (Or.inl (by norm_num)))
      have hmc : ContinuousAt mid (p,0) := by
        have h : (1,p,(0 : Coords (d+n) × Coords (d+n))) ∈ D.lowerChart.source := by
          rw [D.lowerChart_source]
          exact h1
        exact ((D.lowerChart.continuousAt h).comp
          (f := fun v : Coords n × F => ((1,v.1,v.2.1) : AmbientParam n d)) hc).prodMk
          hσ.continuousAt
      have hrc : ContinuousAt (fun v : Coords n × F => (v.1,v.2.1)) (p,0) :=
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
      have h4 : ∀ᶠ v in 𝓝 (p,(0:F)), (v.1,v.2.1) ∈ D.relabelDomain ∧
          D.relabel (v.1,v.2.1) ∈ D.embeddingDomain := by
        have ho : IsOpen (D.relabelDomain ∩ D.relabel ⁻¹' D.embeddingDomain) :=
          D.continuousOn_relabel.isOpen_inter_preimage D.isOpen_relabelDomain
            D.isOpen_embeddingDomain
        exact hrc.preimage_mem_nhds (ho.mem_nhds h2)
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds hpU),hO₀.mem_nhds h0,
        hc.preimage_mem_nhds (D.isOpen_lowerSource.mem_nhds h1),
        hmc.preimage_mem_nhds (hG.mem_nhds h3),h4] with v a b c d' e'
      exact ⟨a,b,c,d',e'.1,e'.2⟩
    let z₂ (v : O) : Z := ⟨(((1:I),v.1.1),⟨mid v.1,hGξ v.2.2.2.2.1⟩),
      hmkZ 1 _ _ v.2.2.2.2.1 (D.basePoint_lower v.2.2.2.1)⟩
    have hz₂ : Continuous z₂ := by
      refine Continuous.subtype_mk ((continuous_const.prodMk
        (continuous_fst.comp continuous_subtype_val)).prodMk (Continuous.subtype_mk ?_ _)) _
      have h : ContinuousOn mid O :=
        (D.lowerChart.continuousOn.comp (hparam 1).continuousOn fun v (hv : v ∈ O) => by
          rw [D.lowerChart_source]
          exact hv.2.2.1).prodMk hσ.continuousOn
      exact continuousOn_iff_continuous_domRestrict.mp h
    have hOo : IsOpen (interior O) := isOpen_interior
    have hmemO : (p,(0:F)) ∈ O := mem_of_mem_nhds hOn
    have hz₂0 : z₂ ⟨(p,0),hmemO⟩ = ζ.sectionMap ((1:I),p) := by
      refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
      change mid (p,0) = ((ζ.sectionMap ((1:I),p)).1.2 : A)
      rw [hζsec]
      exact Prod.ext (D.graphPoint_lower (z := (1,p)) (Or.inr hpf)).symm rfl
    have hW2 : ∀ᶠ v : O in 𝓝 ⟨(p,0),hmemO⟩, z₂ v ∈ Wf := by
      refine hz₂.continuousAt.preimage_mem_nhds (hWf.mem_nhds ?_)
      rw [hz₂0]
      exact hWfsec ⟨((1:I),p),⟨mem_univ _,hp⟩,rfl⟩
    have h5 : ∀ᶠ v in 𝓝 (p,(0:F)), ∀ hv : v ∈ O, z₂ ⟨v,hv⟩ ∈ Wf := by
      have h6 := map_nhds_subtype_val (s := O) ⟨(p,0),hmemO⟩
      rw [nhdsWithin_eq_nhds.mpr hOn] at h6
      rw [←h6,eventually_map]
      filter_upwards [hW2] with v hv _
      exact hv
    filter_upwards [hOn,h5] with v hv hvW
    have h7 := hvW hv
    obtain ⟨hA,hf'm,hfe⟩ := hWff _ h7
    have h8 : (f.map (z₂ ⟨v,hv⟩)) = w₀ ⟨v,hv.2.1⟩ := by
      rw [hfe]
      have hgood := (hf'src ⟨z₂ ⟨v,hv⟩,hA⟩).mp hf'm
      have hval := hf'val ⟨z₂ ⟨v,hv⟩,hA⟩ hf'm
      have hpr := f'.projection_eq _ hf'm
      have hpr' : ((f'.map ⟨z₂ ⟨v,hv⟩,hA⟩).1.1,(f'.map ⟨z₂ ⟨v,hv⟩,hA⟩).1.2.1.1) =
          ((1:I),v.1) := congrArg Subtype.val hpr
      have h9 : ((f'.map ⟨z₂ ⟨v,hv⟩,hA⟩).1.2.1.2.1.2 : A) = low v := by
        rw [hval]
        refine Prod.ext ?_ rfl
        change ((0:ℝ),(D.lowerChart (1,v.1,v.2.1)).2) = D.lowerChart (0,v.1,v.2.1)
        rfl
      have h10 : (f'.map ⟨z₂ ⟨v,hv⟩,hA⟩).1.2.1.2.1.1 = ((0:I),v.1) := by
        have h := (f'.map ⟨z₂ ⟨v,hv⟩,hA⟩).1.2.2
        exact h.symm.trans (by rw [show (f'.map ⟨z₂ ⟨v,hv⟩,hA⟩).1.2.1.1 = v.1 from
          (Prod.ext_iff.mp hpr').2]; rfl)
      refine Prod.ext (Prod.ext_iff.mp hpr').1 (Subtype.ext (Prod.ext (Prod.ext_iff.mp hpr').2
        (Subtype.ext (Prod.ext h10 (Subtype.ext h9)))))
    have hs2 : z₂ ⟨v,hv⟩ ∈ f.map.source := hWfsrc h7
    have ht : w₀ ⟨v,hv.2.1⟩ ∈ f.map.target := by
      rw [←h8]
      exact f.map.map_source hs2
    have hz : f.map.symm (w₀ ⟨v,hv.2.1⟩) = z₂ ⟨v,hv⟩ := by rw [←h8,f.map.left_inv hs2]
    have ha : ((f.map.symm (w₀ ⟨v,hv.2.1⟩)).1.2 : A) = mid v := by rw [hz]
    have hrel := D.model_relabel hv.2.2.2.2.1
    have hup : (1,D.relabel (v.1,v.2.1)) ∈ D.upperSource :=
      ⟨by norm_num,hv.2.2.2.2.2⟩
    have heq : D.upperChart (1,D.relabel (v.1,v.2.1)) = D.lowerChart (1,v.1,v.2.1) := by
      change ((1:ℝ),D.model (D.relabel (v.1,v.2.1))) = ((1:ℝ),D.shearedChart (v.1,v.2.1))
      rw [hrel]
    change toF v = _
    rw [htoF _ hv.2.1,ha]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change (D.upperChart.symm (D.lowerChart (1,v.1,v.2.1))).2.2 = _
    have hm : (1,D.relabel (v.1,v.2.1)) ∈ D.upperChart.source := by
      rw [D.upperChart_source]
      exact hup
    rw [←heq,D.upperChart.left_inv hm]
  exact ⟨s,hH⟩

end StraighteningData

end Novikov.StableSmoothing
