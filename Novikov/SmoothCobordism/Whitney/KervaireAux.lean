module

public import Novikov.SmoothCobordism.Whitney.Complements
public import Novikov.SmoothCobordism.Whitney.ArcData
public import Novikov.SmoothCobordism.Slide.Sphere

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

def Sheets (X : Type*) (α : ℕ) := X × Fin α

namespace Sheets

variable {X E : Type*} {α : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance [TopologicalSpace X] : TopologicalSpace (Sheets X α) :=
  inferInstanceAs (TopologicalSpace (X × Fin α))

instance [TopologicalSpace X] [CompactSpace X] : CompactSpace (Sheets X α) :=
  inferInstanceAs (CompactSpace (X × Fin α))

def point (x : Sheets X α) : X := Prod.fst (show X × Fin α from x)

def index (x : Sheets X α) : Fin α := Prod.snd (show X × Fin α from x)

def mk (x : X) (k : Fin α) : Sheets X α := (x, k)

theorem continuous_point [TopologicalSpace X] : Continuous (point : Sheets X α → X) :=
  continuous_fst (X := X) (Y := Fin α)

theorem continuous_index [TopologicalSpace X] : Continuous (index : Sheets X α → Fin α) :=
  continuous_snd (X := X) (Y := Fin α)

theorem continuous_mk [TopologicalSpace X] (k : Fin α) : Continuous fun x : X => mk x k :=
  continuous_id.prodMk (continuous_const (y := k))

def sliceChart [TopologicalSpace X] (c : OpenPartialHomeomorph X E) (k : Fin α) :
    OpenPartialHomeomorph (Sheets X α) E where
  toFun p := c p.point
  invFun z := mk (c.symm z) k
  source := {p | p.point ∈ c.source ∧ p.index = k}
  target := c.target
  map_source' _ hp := c.map_source hp.1
  map_target' _ hz := ⟨c.map_target hz, rfl⟩
  left_inv' p hp := by
    change ((c.symm (c p.point), k) : X × Fin α) = p
    rw [c.left_inv hp.1, ← hp.2]
    rfl
  right_inv' _ hz := c.right_inv hz
  open_source := (c.open_source.preimage continuous_point).inter
    ((isOpen_discrete {k}).preimage continuous_index)
  open_target := c.open_target
  continuousOn_toFun := c.continuousOn.comp continuous_point.continuousOn fun _ hp => hp.1
  continuousOn_invFun := (continuous_mk k).comp_continuousOn c.continuousOn_symm

instance [TopologicalSpace X] [ChartedSpace E X] : ChartedSpace E (Sheets X α) where
  atlas := {e | ∃ c ∈ atlas E X, ∃ k : Fin α, e = sliceChart c k}
  chartAt p := sliceChart (chartAt E p.point) p.index
  mem_chart_source p := ⟨mem_chart_source E p.point, rfl⟩
  chart_mem_atlas p := ⟨_, chart_mem_atlas E p.point, _, rfl⟩

instance [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] :
    IsManifold 𝓘(ℝ, E) ∞ (Sheets X α) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨c, hc, k, rfl⟩ ⟨c', hc', k', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id_eq, id_eq, range_id, inter_univ]
  have h : c.symm.trans c' ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := HasGroupoid.compatible hc hc'
  have h1 : ContDiffOn ℝ ∞ (c' ∘ c.symm) (c.symm.trans c').source :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_contDiffGroupoid h)
  refine h1.mono fun z hz => ?_
  exact ⟨hz.1, hz.2.1⟩

theorem contMDiff_point [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (point : Sheets X α → X) := by
  intro p
  refine contMDiffAt_iff.mpr ⟨continuous_point.continuousAt, ?_⟩
  have h : (extChartAt 𝓘(ℝ, E) p.point ∘ point ∘ (extChartAt 𝓘(ℝ, E) p).symm) =ᶠ[𝓝
      (extChartAt 𝓘(ℝ, E) p p)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) p] with z hz
    have h1 : z ∈ (chartAt E p.point).target := by
      have h2 : z ∈ (sliceChart (chartAt E p.point) p.index).target := by
        have h3 : z ∈ (chartAt E p).target := by
          simpa using hz
        exact h3
      exact h2
    exact (chartAt E p.point).right_inv h1
  exact (contDiffAt_id.congr_of_eventuallyEq h).contDiffWithinAt

theorem contMDiff_mk [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (k : Fin α) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun x : X => mk x k := by
  intro x
  refine contMDiffAt_iff.mpr ⟨(continuous_mk k).continuousAt, ?_⟩
  have h : (extChartAt 𝓘(ℝ, E) (mk x k) ∘ (fun y => mk y k) ∘ (extChartAt 𝓘(ℝ, E) x).symm) =ᶠ[𝓝
      (extChartAt 𝓘(ℝ, E) x x)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) x] with z hz
    have h1 : z ∈ (chartAt E x).target := by
      simpa using hz
    exact (chartAt E x).right_inv h1
  exact (contDiffAt_id.congr_of_eventuallyEq h).contDiffWithinAt

end Sheets

theorem mfderiv_eq_id_of_chart {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]
    {f : X → Y} {x : X} (hc : ContinuousAt f x)
    (h : ∀ᶠ z in 𝓝 (chartAt E x x), chartAt E (f x) (f ((chartAt E x).symm z)) = z) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f x ∧
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) = ContinuousLinearMap.id ℝ E := by
  have he : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x f =ᶠ[𝓝 (chartAt E x x)] _root_.id := h
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f x := by
    refine ⟨hc.continuousWithinAt, ?_⟩
    have h1 : DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x f) (chartAt E x x) :=
      differentiableAt_id.congr_of_eventuallyEq he
    exact h1.differentiableWithinAt
  refine ⟨hd, ?_⟩
  rw [hd.mfderiv]
  change fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x f) (range 𝓘(ℝ, E))
    (chartAt E x x) = _
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ, he.fderiv_eq]
  exact fderiv_id

theorem mfderiv_subtype_val_id {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] (U : Opens X) (y : U) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → X) y ∧
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → X) y) =
        ContinuousLinearMap.id ℝ E := by
  refine mfderiv_eq_id_of_chart continuous_subtype_val.continuousAt ?_
  filter_upwards [(chartAt E y).open_target.mem_nhds (mem_chart_target E y)] with z hz
  have h := (chartAt E y).right_inv hz
  exact h

theorem mfderiv_chart_restrict {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℝ, E) ∞ Y] {g : X → Y} {x : X} {y0 : Y}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) g x ∧
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x) = ContinuousLinearMap.id ℝ E)
    (hx : g x ∈ (chartAt E y0).source) {ch : X → E}
    (hch : ch =ᶠ[𝓝 x] fun w => chartAt E y0 (g w)) :
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ch x) =
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y0) (g x)) := by
  have hcd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y0) (g x) :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := y0)).contMDiffAt
      ((chartAt E y0).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := mfderiv_comp x (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
    (g := chartAt E y0) (f := g) hcd hg.1
  rw [hch.mfderiv_eq]
  refine ContinuousLinearMap.ext fun v => ?_
  exact (DFunLike.congr_fun h v).trans (congrArg _ (DFunLike.congr_fun hg.2 v))

theorem exists_extend_isotopy {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace V] [T2Space V] [ChartedSpace E V] [IsManifold 𝓘(ℝ, E) ∞ V] (U : Opens V)
    [Nonempty U] (F : Isotopy U U)
    (hF : F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, E) U)
      (DiffStructure.ofChartedSpace 𝓘(ℝ, E) U))
    (h0 : F.slice 0 = Homeomorph.refl U) (hc : IsCompact F.support) :
    ∃ G : Isotopy V V,
      G.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, E) V)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, E) V) ∧
      G.slice 0 = Homeomorph.refl V ∧ IsCompact G.support ∧ G.support ⊆ U ∧
      (∀ t (x : U), G.slice t x = (F.slice t x : V)) ∧ ∀ t x, x ∉ U → G.slice t x = x := by
  classical
  obtain ⟨f1, f2⟩ := F.contMDiff_of_isSmooth (I := 𝓘(ℝ, E)) hF
  set proj : V → U := fun x => if h : x ∈ U then ⟨x, h⟩ else Classical.arbitrary U with hproj
  have hpv : ∀ u : U, proj u.val = u := fun u => by
    change (if h : u.val ∈ U then (⟨u.val, h⟩ : U) else _) = u
    rw [dite_eq_left u.2]
  have hvp : ∀ x ∈ U, (proj x).val = x := fun x hx => by
    change ((if h : x ∈ U then (⟨x, h⟩ : U) else Classical.arbitrary U) : U).val = x
    rw [dite_eq_left hx]
  set K : Set V := Subtype.val '' F.support with hK
  have hKc : IsCompact K := hc.image continuous_subtype_val
  have hKU : K ⊆ U := Subtype.coe_image_subset _ _
  have hfix : ∀ (t : unitInterval) (u : U), u.val ∉ K → F.slice t u = u := by
    intro t u hu
    by_contra h
    refine hu ⟨u, subset_closure ⟨t, ?_⟩, rfl⟩
    rw [h0]
    exact h
  have hfix1 : ∀ z : unitInterval × U, z.2.val ∉ K → F.toHomeomorph z = z := by
    intro z hz
    exact Prod.ext (F.fst_apply z) (hfix z.1 z.2 hz)
  have hfix2 : ∀ z : unitInterval × U, z.2.val ∉ K → F.toHomeomorph.symm z = z := by
    intro z hz
    rw [F.toHomeomorph.symm_apply_eq]
    exact (hfix1 z hz).symm
  have ext : ∀ H : unitInterval × U → unitInterval × U,
      ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) ((𝓡∂ 1).prod 𝓘(ℝ, E)) ∞ H →
      (∀ z, z.2.val ∉ K → H z = z) →
      ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) ((𝓡∂ 1).prod 𝓘(ℝ, E)) ∞ fun z : unitInterval × V =>
        if h : z.2 ∈ U then ((H (z.1, ⟨z.2, h⟩)).1, ((H (z.1, ⟨z.2, h⟩)).2 : V)) else z := by
    intro H hH hHfix z
    by_cases hz : z.2 ∈ U
    · have hps : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ proj z.2 := by
        refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 (contMDiffAt_id.congr_of_eventuallyEq ?_)
        filter_upwards [U.isOpen.mem_nhds hz] with x hx
        exact hvp x hx
      have h1 : ContMDiffAt ((𝓡∂ 1).prod 𝓘(ℝ, E)) ((𝓡∂ 1).prod 𝓘(ℝ, E)) ∞
          (fun w : unitInterval × V => (w.1, proj w.2)) z :=
        contMDiffAt_fst.prodMk (hps.comp z contMDiffAt_snd)
      have h2 := (hH.contMDiffAt.comp z h1)
      have h3 : ContMDiffAt ((𝓡∂ 1).prod 𝓘(ℝ, E)) ((𝓡∂ 1).prod 𝓘(ℝ, E)) ∞
          (fun w : unitInterval × V => ((H (w.1, proj w.2)).1,
            ((H (w.1, proj w.2)).2 : V))) z :=
        h2.fst.prodMk (contMDiff_subtype_val.contMDiffAt.comp z h2.snd)
      refine h3.congr_of_eventuallyEq ?_
      have h4 : ∀ᶠ w : unitInterval × V in 𝓝 z, w.2 ∈ U :=
        continuous_snd.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hz)
      filter_upwards [h4] with w hw
      have h5 : proj w.2 = ⟨w.2, hw⟩ := Subtype.ext (hvp _ hw)
      rw [dite_eq_left hw, h5]
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      have h4 : ∀ᶠ w : unitInterval × V in 𝓝 z, w.2 ∉ K :=
        continuous_snd.continuousAt.preimage_mem_nhds
          (hKc.isClosed.isOpen_compl.mem_nhds fun h => hz (hKU h))
      filter_upwards [h4] with w hw
      split_ifs with h
      · rw [hHfix (w.1, ⟨w.2, h⟩) hw]
        rfl
      · rfl
  set Φ : unitInterval × V → unitInterval × V := fun z =>
    if h : z.2 ∈ U then ((F.toHomeomorph (z.1, ⟨z.2, h⟩)).1,
      ((F.toHomeomorph (z.1, ⟨z.2, h⟩)).2 : V)) else z with hΦ
  set Ψ : unitInterval × V → unitInterval × V := fun z =>
    if h : z.2 ∈ U then ((F.toHomeomorph.symm (z.1, ⟨z.2, h⟩)).1,
      ((F.toHomeomorph.symm (z.1, ⟨z.2, h⟩)).2 : V)) else z with hΨ
  have hΦs := ext F.toHomeomorph f1 hfix1
  have hΨs := ext F.toHomeomorph.symm f2 hfix2
  have hΦin : ∀ (z : unitInterval × V) (h : z.2 ∈ U), Φ z =
      ((F.toHomeomorph (z.1, ⟨z.2, h⟩)).1, ((F.toHomeomorph (z.1, ⟨z.2, h⟩)).2 : V)) :=
    fun z h => dite_eq_left h
  have hΨin : ∀ (z : unitInterval × V) (h : z.2 ∈ U), Ψ z =
      ((F.toHomeomorph.symm (z.1, ⟨z.2, h⟩)).1,
        ((F.toHomeomorph.symm (z.1, ⟨z.2, h⟩)).2 : V)) := fun z h => dite_eq_left h
  have hΦout : ∀ z : unitInterval × V, z.2 ∉ U → Φ z = z := fun z h => dite_eq_right h
  have hΨout : ∀ z : unitInterval × V, z.2 ∉ U → Ψ z = z := fun z h => dite_eq_right h
  have hl : LeftInverse Ψ Φ := by
    intro z
    by_cases h : z.2 ∈ U
    · rw [hΦin z h, hΨin _ (F.toHomeomorph (z.1, ⟨z.2, h⟩)).2.2]
      simp
    · rw [hΦout z h, hΨout z h]
  have hr : RightInverse Ψ Φ := by
    intro z
    by_cases h : z.2 ∈ U
    · rw [hΨin z h, hΦin _ (F.toHomeomorph.symm (z.1, ⟨z.2, h⟩)).2.2]
      simp
    · rw [hΨout z h, hΦout z h]
  have hfst : ∀ z, (Φ z).1 = z.1 := by
    intro z
    by_cases h : z.2 ∈ U
    · rw [hΦin z h]
      exact F.fst_apply _
    · rw [hΦout z h]
  set G : Isotopy V V :=
    { toFun := Φ
      invFun := Ψ
      left_inv := hl
      right_inv := hr
      continuous_toFun := hΦs.continuous
      continuous_invFun := hΨs.continuous
      fst_apply := hfst } with hG
  have hsl : ∀ t (x : U), G.slice t x = (F.slice t x : V) := by
    intro t x
    change (Φ (t, x.val)).2 = _
    rw [hΦin (t, x.val) x.2]
    rfl
  have hout : ∀ t x, x ∉ U → G.slice t x = x := by
    intro t x hx
    change (Φ (t, x)).2 = x
    rw [hΦout (t, x) hx]
  have hoK : ∀ t x, x ∉ K → G.slice t x = x := by
    intro t x hx
    by_cases h : x ∈ U
    · rw [show x = (⟨x, h⟩ : U).val from rfl, hsl]
      exact congrArg Subtype.val (hfix t ⟨x, h⟩ hx)
    · exact hout t x h
  have hG0 : G.slice 0 = Homeomorph.refl V := by
    ext x
    by_cases h : x ∈ U
    · rw [show x = (⟨x, h⟩ : U).val from rfl, hsl, h0]
      rfl
    · exact hout 0 x h
  have hsupp : G.support ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hKc.isClosed
    obtain ⟨t, ht⟩ := hx
    by_contra h
    refine ht ?_
    rw [hG0]
    exact hoK t x h
  exact ⟨G, Isotopy.isSmooth_of_contMDiff (I := 𝓘(ℝ, E)) G hΦs hΨs, hG0,
    hKc.of_isClosed_subset isClosed_closure hsupp, hsupp.trans hKU, hsl, hout⟩

theorem loop_null_of_crossingElement_eq {V M N : Type*} [TopologicalSpace V]
    [TopologicalSpace M] [TopologicalSpace N] [SimplyConnectedSpace M] [SimplyConnectedSpace N]
    {i : M → V} {j : N → V} (hi : Continuous i) (hj : Continuous j) {v₀ : V} {m₀ : M} {n₀ : N}
    (δ : Path v₀ (i m₀)) (δ' : Path (j n₀) v₀) (x1 x2 : M) (y1 y2 : N) (h1 : i x1 = j y1)
    (h2 : i x2 = j y2) (he : crossingElement hi hj δ δ' x1 y1 h1 =
      crossingElement hi hj δ δ' x2 y2 h2) (γ : Path x1 x2) (γ' : Path y2 y1) :
    ((γ.map hi).trans ((γ'.map hj).cast h2 h1)).Homotopic (Path.refl (i x1)) := by
  set a1 : Path (i m₀) (i x1) := (PathConnectedSpace.somePath m₀ x1).map hi with ha1
  set a2 : Path (i m₀) (i x2) := (PathConnectedSpace.somePath m₀ x2).map hi with ha2
  set b1 : Path (i x1) (j n₀) := ((PathConnectedSpace.somePath y1 n₀).map hj).cast h1 rfl with hb1
  set b2 : Path (i x2) (j n₀) := ((PathConnectedSpace.somePath y2 n₀).map hj).cast h2 rfl with hb2
  have h3 : Path.Homotopic.Quotient.mk (δ.trans (a1.trans (b1.trans δ'))) =
      Path.Homotopic.Quotient.mk (δ.trans (a2.trans (b2.trans δ'))) :=
    congrArg FundamentalGroup.toPath he
  simp only [Path.Homotopic.Quotient.mk_trans] at h3
  set D := Path.Homotopic.Quotient.mk δ with hD
  set D' := Path.Homotopic.Quotient.mk δ' with hD'
  set A1 := Path.Homotopic.Quotient.mk a1 with hA1
  set A2 := Path.Homotopic.Quotient.mk a2 with hA2
  set B1 := Path.Homotopic.Quotient.mk b1 with hB1
  set B2 := Path.Homotopic.Quotient.mk b2 with hB2
  have h4 : A1.trans B1 = A2.trans B2 := by
    have h5 := congrArg (fun q => (D.symm.trans q).trans D'.symm) h3
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at h5
    simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] using h5
  have hU : Path.Homotopic.Quotient.mk (γ.map hi) = A1.symm.trans A2 := by
    have h : γ.Homotopic ((PathConnectedSpace.somePath m₀ x1).symm.trans
        (PathConnectedSpace.somePath m₀ x2)) := SimplyConnectedSpace.paths_homotopic _ _
    have h' := Path.Homotopic.Quotient.eq.mpr (h.map ⟨i, hi⟩)
    refine h'.trans ?_
    rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, ← Path.map_symm,
      Path.Homotopic.Quotient.mk_symm]
  have hW : Path.Homotopic.Quotient.mk ((γ'.map hj).cast h2 h1) = B2.trans B1.symm := by
    have h : γ'.Homotopic ((PathConnectedSpace.somePath y2 n₀).trans
        (PathConnectedSpace.somePath y1 n₀).symm) := SimplyConnectedSpace.paths_homotopic _ _
    have h' : ((γ'.map hj).cast h2 h1).Homotopic (b2.trans b1.symm) := by
      have h6 := h.map ⟨j, hj⟩
      rw [Path.map_trans, ← Path.map_symm] at h6
      exact h6.pathCast _ _
    rw [Path.Homotopic.Quotient.eq.mpr h', Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
  refine Path.Homotopic.Quotient.exact ?_
  rw [Path.Homotopic.Quotient.mk_trans, hU, hW, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc A2, ← h4,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.symm_trans]

theorem crossingElement_of_homotopy {V M N : Type*} [TopologicalSpace V] [TopologicalSpace M]
    [TopologicalSpace N] [PathConnectedSpace M] [PathConnectedSpace N] {i i2 : M → V}
    {j : N → V} (hi : Continuous i) (hi2 : Continuous i2) (hj : Continuous j) {v₀ : V} {m₀ : M}
    {n₀ : N} (δ : Path v₀ (i m₀)) (δ' : Path (j n₀) v₀) (H : ContinuousMap.Homotopy
      ⟨i, hi⟩ ⟨i2, hi2⟩) (x : M) (y : N) (h : i x = j y) (h' : i2 x = j y)
    (hfix : ∀ s, H (s, x) = i x) :
    crossingElement hi2 hj (δ.trans (H.evalAt m₀)) δ' x y h' =
      crossingElement hi hj δ δ' x y h := by
  set a := PathConnectedSpace.somePath m₀ x with ha
  set b := PathConnectedSpace.somePath y n₀ with hb
  refine congrArg FundamentalGroup.fromPath ?_
  have hsq := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H a)
  have hx : i2 x = i x := h'.trans h.symm
  have hconst : H.evalAt x = (Path.refl (i x)).cast rfl hx := by
    ext s
    exact hfix s
  have hsq' : Path.Homotopic.Quotient.mk ((H.evalAt m₀).trans (a.map hi2)) =
      Path.Homotopic.Quotient.mk ((a.map hi).cast rfl hx) := by
    rw [Path.Homotopic.Quotient.mk_trans]
    change _ = Path.Homotopic.Quotient.mk ((a.map hi).cast rfl hx)
    have h1 : Path.Homotopic.Quotient.mk (((a.map hi).trans (H.evalAt x))) =
        Path.Homotopic.Quotient.mk ((a.map hi).cast rfl hx) := by
      rw [hconst]
      refine Path.Homotopic.Quotient.eq.mpr ?_
      have h2 : (a.map hi).trans ((Path.refl (i x)).cast rfl hx) =
          ((a.map hi).trans (Path.refl (i x))).cast rfl hx := by
        ext s
        rfl
      rw [h2]
      exact Path.Homotopic.pathCast ⟨(Path.Homotopy.transRefl (a.map hi))⟩ _ _
    rw [← h1, ← Path.Homotopic.Quotient.mk_trans]
    exact (Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H a)).symm
  have key : ∀ (w : Path (i x) v₀), Path.Homotopic.Quotient.mk ((δ.trans (H.evalAt m₀)).trans
      ((a.map hi2).trans (w.cast hx rfl))) =
      Path.Homotopic.Quotient.mk (δ.trans ((a.map hi).trans w)) := by
    intro w
    have h1 : (a.map hi2).trans (w.cast hx rfl) =
        ((a.map hi2).cast rfl hx.symm).trans w := by
      ext s
      rfl
    have h2 : Path.Homotopic.Quotient.mk ((H.evalAt m₀).trans ((a.map hi2).cast rfl hx.symm)) =
        Path.Homotopic.Quotient.mk (a.map hi) := by
      have h3 : (H.evalAt m₀).trans ((a.map hi2).cast rfl hx.symm) =
          ((H.evalAt m₀).trans (a.map hi2)).cast rfl hx.symm := by
        ext s
        rfl
      refine Path.Homotopic.Quotient.eq.mpr ?_
      rw [h3]
      have h4 := (Path.Homotopic.Quotient.eq.mp hsq').pathCast rfl hx.symm
      have h5 : ((a.map hi).cast rfl hx).cast rfl hx.symm = a.map hi := by
        ext s
        rfl
      rwa [h5] at h4
    rw [h1]
    change Path.Homotopic.Quotient.mk ((δ.trans (H.evalAt m₀)).trans
      (((a.map hi2).cast rfl hx.symm).trans w)) = _
    simp only [Path.Homotopic.Quotient.mk_trans] at h2 ⊢
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk (H.evalAt m₀)), h2]
  have h6 : (b.map hj).cast h' rfl = ((b.map hj).cast h rfl).cast hx rfl := by
    ext s
    rfl
  have h7 : (((b.map hj).cast h rfl).cast hx rfl).trans δ' =
      (((b.map hj).cast h rfl).trans δ').cast hx rfl := by
    ext s
    rfl
  rw [h6, h7]
  exact key _

end Novikov.SmoothCobordism.Whitney
