module

public import Novikov.StableHomeomorphism.End.Cut.Defs
public import Novikov.StableHomeomorphism.End.Cut.Level
public import Novikov.StableHomeomorphism.End.Glue.Product
public import Novikov.SmoothCobordism.MorseExistence.Quadrant
public import Novikov.HomotopySphere.CollaredPair
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

noncomputable section

open Set Function Topology
open Novikov.SmoothCobordism
open scoped Manifold ContDiff NNReal

namespace Novikov.EndCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Type*} [TopologicalSpace W] [ChartedSpace E W]
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {R : Set W}

structure AmbientChart (I : ModelWithCorners ℝ F H) (R : Set W) where
  chart : OpenPartialHomeomorph W F
  smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ chart chart.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ chart.symm chart.target
  mem_iff : ∀ y ∈ chart.source, y ∈ R ↔ chart y ∈ range I

namespace AmbientChart

theorem symm_mem (φ : AmbientChart (E := E) I R) {h : H} (hh : I h ∈ φ.chart.target) :
    φ.chart.symm (I h) ∈ R := by
  rw [φ.mem_iff _ (φ.chart.map_target hh), φ.chart.right_inv hh]
  exact mem_range_self h

theorem coe_symm (φ : AmbientChart (E := E) I R) (y : R) (hy : (y : W) ∈ φ.chart.source) :
    I (I.symm (φ.chart y)) = φ.chart y :=
  I.right_inv ((φ.mem_iff _ hy).1 y.2)

open scoped Classical in
def restrict (φ : AmbientChart (E := E) I R) (d : R) : OpenPartialHomeomorph R H where
  toFun y := I.symm (φ.chart y)
  invFun h := if hh : I h ∈ φ.chart.target then ⟨φ.chart.symm (I h), φ.symm_mem hh⟩ else d
  source := Subtype.val ⁻¹' φ.chart.source
  target := I ⁻¹' φ.chart.target
  map_source' y hy := by
    change I (I.symm (φ.chart y)) ∈ φ.chart.target
    rw [φ.coe_symm y hy]
    exact φ.chart.map_source hy
  map_target' h hh := by
    change I h ∈ φ.chart.target at hh
    change ((if hh : I h ∈ φ.chart.target then (⟨_, φ.symm_mem hh⟩ : R) else d) : R).1 ∈
      φ.chart.source
    rw [dite_eq_left hh]
    exact φ.chart.map_target hh
  left_inv' y hy := by
    have h1 : I (I.symm (φ.chart y)) ∈ φ.chart.target := by
      rw [φ.coe_symm y hy]
      exact φ.chart.map_source hy
    refine (dite_eq_left h1).trans (Subtype.ext ?_)
    change φ.chart.symm (I (I.symm (φ.chart y))) = y
    rw [φ.coe_symm y hy, φ.chart.left_inv hy]
  right_inv' h hh := by
    change I h ∈ φ.chart.target at hh
    rw [dite_eq_left hh]
    change I.symm (φ.chart (φ.chart.symm (I h))) = h
    rw [φ.chart.right_inv hh, I.left_inv]
  open_source := φ.chart.open_source.preimage continuous_subtype_val
  open_target := φ.chart.open_target.preimage I.continuous
  continuousOn_toFun :=
    I.continuous_symm.comp_continuousOn
      (φ.chart.continuousOn.comp continuous_subtype_val.continuousOn fun _ hy => hy)
  continuousOn_invFun := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine (φ.chart.continuousOn_symm.comp I.continuous.continuousOn
      (fun h (hh : I h ∈ φ.chart.target) => hh)).congr fun h hh => ?_
    change I h ∈ φ.chart.target at hh
    change ((if hh : I h ∈ φ.chart.target then
      (⟨_, φ.symm_mem hh⟩ : R) else d) : R).1 = φ.chart.symm (I h)
    rw [dite_eq_left hh]

theorem restrict_symm_coe (φ : AmbientChart (E := E) I R) (d : R) {h : H}
    (hh : I h ∈ φ.chart.target) : ((φ.restrict d).symm h : W) = φ.chart.symm (I h) := by
  classical
  change ((if hh : I h ∈ φ.chart.target then (⟨_, φ.symm_mem hh⟩ : R) else d) : R).1 = _
  rw [dite_eq_left hh]

theorem transition [IsManifold 𝓘(ℝ, E) ∞ W] (φ ψ : AmbientChart (E := E) I R) (d d' : R) :
    (φ.restrict d).symm.trans (ψ.restrict d') ∈ contDiffGroupoid ∞ I := by
  have key : ∀ (φ ψ : AmbientChart (E := E) I R) (d d' : R),
      ContDiffOn ℝ ∞ (I ∘ (φ.restrict d).symm.trans (ψ.restrict d') ∘ I.symm)
        (I.symm ⁻¹' ((φ.restrict d).symm.trans (ψ.restrict d')).source ∩ range I) := by
    intro φ ψ d d'
    have h1 : ContDiffOn ℝ ∞ (ψ.chart ∘ φ.chart.symm)
        (φ.chart.target ∩ φ.chart.symm ⁻¹' ψ.chart.source) := by
      refine contMDiffOn_iff_contDiffOn.1 (ψ.smooth.comp (φ.smooth_symm.mono inter_subset_left)
        fun u hu => hu.2)
    have h2 : ∀ u ∈ I.symm ⁻¹' ((φ.restrict d).symm.trans (ψ.restrict d')).source ∩ range I,
        u ∈ φ.chart.target ∩ φ.chart.symm ⁻¹' ψ.chart.source ∧
          I ((φ.restrict d).symm.trans (ψ.restrict d') (I.symm u)) = ψ.chart (φ.chart.symm u) := by
      rintro u ⟨⟨hu, hu'⟩, hr⟩
      have e : I (I.symm u) = u := I.right_inv hr
      change I (I.symm u) ∈ φ.chart.target at hu
      change ((φ.restrict d).symm (I.symm u) : W) ∈ ψ.chart.source at hu'
      rw [φ.restrict_symm_coe d hu, e] at hu'
      have hu'' : I (I.symm u) ∈ φ.chart.target := hu
      rw [e] at hu
      refine ⟨⟨hu, hu'⟩, ?_⟩
      change I (I.symm (ψ.chart ((φ.restrict d).symm (I.symm u) : W))) = _
      rw [φ.restrict_symm_coe d hu'', e]
      have hm : φ.chart.symm u ∈ R := by
        have := φ.symm_mem hu''
        rwa [e] at this
      exact ψ.coe_symm ⟨_, hm⟩ hu'
    exact (h1.mono fun u hu => (h2 u hu).1).congr fun u hu => (h2 u hu).2
  exact ⟨key φ ψ d d', key ψ φ d' d⟩

end AmbientChart

variable (φ : R → AmbientChart (E := E) I R) (hφ : ∀ x : R, (x : W) ∈ (φ x).chart.source)

@[implicit_reducible]
def chartedSpace : ChartedSpace H R where
  atlas := range fun x => (φ x).restrict x
  chartAt x := (φ x).restrict x
  mem_chart_source := hφ
  chart_mem_atlas x := mem_range_self x

theorem isManifold [IsManifold 𝓘(ℝ, E) ∞ W] :
    letI := chartedSpace φ hφ
    IsManifold I ∞ R := by
  let := chartedSpace φ hφ
  have : HasGroupoid R (contDiffGroupoid ∞ I) := by
    constructor
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact (φ x).transition (φ y) x y
  exact IsManifold.mk' I ∞ R

theorem restrict_mem_maximalAtlas [IsManifold 𝓘(ℝ, E) ∞ W] (ψ : AmbientChart (E := E) I R)
    (d : R) :
    letI := chartedSpace φ hφ
    ψ.restrict d ∈ IsManifold.maximalAtlas I ∞ R := by
  let := chartedSpace φ hφ
  rintro _ ⟨x, rfl⟩
  exact ⟨ψ.transition (φ x) d x, (φ x).transition ψ x d⟩

theorem contMDiff_val [IsManifold 𝓘(ℝ, E) ∞ W] :
    letI := chartedSpace φ hφ
    ContMDiff I 𝓘(ℝ, E) ∞ (Subtype.val : R → W) := by
  let := chartedSpace φ hφ
  have := isManifold φ hφ
  intro x
  have hx : extChartAt I x x = (φ x).chart x := (φ x).coe_symm x (hφ x)
  have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (φ x).chart.symm (extChartAt I x x) := by
    rw [hx]
    exact (φ x).smooth_symm.contMDiffAt
      ((φ x).chart.open_target.mem_nhds ((φ x).chart.map_source (hφ x)))
  refine (h1.comp x contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  have hn : Subtype.val ⁻¹' (φ x).chart.source ∈ 𝓝 x :=
    ((φ x).chart.open_source.preimage continuous_subtype_val).mem_nhds (hφ x)
  filter_upwards [hn] with y hy
  change (y : W) = (φ x).chart.symm (I (I.symm ((φ x).chart y)))
  rw [(φ x).coe_symm y hy, (φ x).chart.left_inv hy]

theorem contMDiffOn_of_val [IsManifold 𝓘(ℝ, E) ∞ W] {F' H' N : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [TopologicalSpace H'] {J : ModelWithCorners ℝ F' H'} [TopologicalSpace N]
    [ChartedSpace H' N] {g : N → R} {s : Set N}
    (hg : ContMDiffOn J 𝓘(ℝ, E) ∞ (fun y => (g y : W)) s) :
    letI := chartedSpace φ hφ
    ContMDiffOn J I ∞ g s := by
  let := chartedSpace φ hφ
  have := isManifold φ hφ
  intro y hy
  rw [contMDiffWithinAt_iff_target]
  have hc : ContinuousWithinAt g s y :=
    IsInducing.subtypeVal.continuousWithinAt_iff.2 (hg.continuousOn y hy)
  refine ⟨hc, ?_⟩
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (φ (g y)).chart (g y : W) :=
    (φ (g y)).smooth.contMDiffAt ((φ (g y)).chart.open_source.mem_nhds (hφ (g y)))
  refine (h1.comp_contMDiffWithinAt y (hg y hy)).congr_of_eventuallyEq ?_
    ((φ (g y)).coe_symm (g y) (hφ (g y)))
  have hn : ∀ᶠ z in 𝓝[s] y, (g z : W) ∈ (φ (g y)).chart.source :=
    hc.eventually (((φ (g y)).chart.open_source.preimage continuous_subtype_val).mem_nhds
      (hφ (g y)))
  filter_upwards [hn] with z hz
  exact (φ (g y)).coe_symm (g z) hz

theorem isBoundaryPoint_iff (x : R) :
    letI := chartedSpace φ hφ
    I.IsBoundaryPoint x ↔ (φ x).chart x ∈ frontier (range I) := by
  let := chartedSpace φ hφ
  change I (I.symm ((φ x).chart x)) ∈ frontier (range I) ↔ _
  rw [(φ x).coe_symm x (hφ x)]

theorem exists_homotopyEquiv_of_deformation {X : Type*} [TopologicalSpace X] {P Q : Set X}
    (hP : IsClosed P) (hQ : IsClosed Q) (hcov : P ∪ Q = univ) (D : C(Q × unitInterval, Q))
    (h0 : ∀ q, D (q, 0) = q) (h1 : ∀ q, (D (q, 1) : X) ∈ P)
    (hfix : ∀ q : Q, (q : X) ∈ P → ∀ t, D (q, t) = q) :
    ∃ e : ContinuousMap.HomotopyEquiv P X, (∀ x : P, e x = x) ∧ ∀ x : P, e.invFun x = x := by
  classical
  let G : X × unitInterval → X := fun p =>
    if h : p.1 ∈ Q then (D (⟨p.1, h⟩, p.2) : X) else p.1
  have hGP : ∀ p : X × unitInterval, p.1 ∈ P → G p = p.1 := fun p hp => by
    by_cases h : p.1 ∈ Q
    · change dite _ _ _ = _
      rw [dite_eq_left h, hfix ⟨p.1, h⟩ hp]
    · exact dite_eq_right h
  have hG : Continuous G := by
    have c1 : ContinuousOn G (P ×ˢ univ) :=
      continuous_fst.continuousOn.congr fun p hp => hGP p hp.1
    have c2 : ContinuousOn G (Q ×ˢ univ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (Q ×ˢ univ).domRestrict G = fun p : (Q ×ˢ (univ : Set unitInterval)) =>
          (D (⟨p.1.1, p.2.1⟩, p.1.2) : X) := funext fun p => dite_eq_left p.2.1
      rw [this]
      exact continuous_subtype_val.comp (D.continuous.comp
        (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)))
    have c := c1.union_of_isClosed c2 (hP.prod isClosed_univ) (hQ.prod isClosed_univ)
    rwa [← union_prod, hcov, univ_prod_univ, continuousOn_univ] at c
  have hG1 : ∀ x, G (x, 1) ∈ P := fun x => by
    by_cases h : x ∈ Q
    · change dite _ _ _ ∈ P
      rw [dite_eq_left h]
      exact h1 _
    · have : x ∈ P := by
        have hx : x ∈ P ∪ Q := hcov ▸ mem_univ x
        exact hx.resolve_right h
      rwa [hGP (x, 1) this]
  have hG0 : ∀ x, G (x, 0) = x := fun x => by
    by_cases h : x ∈ Q
    · change dite _ _ _ = _
      rw [dite_eq_left h, h0]
    · exact dite_eq_right h
  refine ⟨⟨⟨Subtype.val, continuous_subtype_val⟩,
    ⟨fun x => ⟨G (x, 1), hG1 x⟩,
      (hG.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩, ?_, ?_⟩, fun _ => rfl,
    fun x => Subtype.ext (hGP (x.1, 1) x.2)⟩
  · have : (⟨fun x => ⟨G (x, 1), hG1 x⟩,
        (hG.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩ : C(X, P)).comp
        ⟨Subtype.val, continuous_subtype_val⟩ = ContinuousMap.id P :=
      ContinuousMap.ext fun x => Subtype.ext (hGP (x.1, 1) x.2)
    rw [this]
  · exact ⟨ContinuousMap.Homotopy.symm
      { toContinuousMap := ⟨fun p => G (p.2, p.1), hG.comp continuous_swap⟩
        map_zero_left := hG0
        map_one_left := fun _ => rfl }⟩

section

universe u

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

namespace Cut

variable (c : Cut m W)

theorem exists_deformation [T2Space W] (A : Set W) (σ : ℝ ≃ₜ ℝ) (hσ0 : σ 0 = 0)
    (hA : c.map ⁻¹' A = univ ×ˢ (σ ⁻¹' Ici (0 : ℝ))) (i : C(c.S, A))
    (hi0 : ∀ s, (i s : W) = c.map (s, 0))
    (hi : ∃ e : ContinuousMap.HomotopyEquiv c.S A, e.toFun = i) :
    ∃ D : C(A × unitInterval, A), (∀ x, D (x, 0) = x) ∧ (∀ x, (D (x, 1) : W) ∈ c.level) ∧
      ∀ x : A, (x : W) ∈ c.level → ∀ t, D (x, t) = x := by
  have mem : ∀ (s : c.S) (t : ℝ≥0), ((s, σ.symm t) : c.S × ℝ) ∈ c.map ⁻¹' A := fun s t => by
    rw [hA]
    exact ⟨mem_univ _, by rw [mem_preimage, σ.apply_symm_apply]; exact t.2⟩
  have nonneg : ∀ p : c.map ⁻¹' A, 0 ≤ σ p.1.2 := fun p => by
    have : p.1 ∈ univ ×ˢ (σ ⁻¹' Ici (0 : ℝ)) := hA ▸ p.2
    exact this.2
  let φ : c.S × ℝ≥0 ≃ₜ c.map ⁻¹' A :=
    { toFun := fun p => ⟨(p.1, σ.symm p.2), mem p.1 p.2⟩
      invFun := fun p => (p.1.1, ⟨σ p.1.2, nonneg p⟩)
      left_inv := fun p => Prod.ext rfl (Subtype.ext (σ.apply_symm_apply _))
      right_inv := fun p => Subtype.ext (Prod.ext rfl (σ.symm_apply_apply _))
      continuous_toFun :=
        (continuous_fst.prodMk (σ.symm.continuous.comp
          (NNReal.continuous_coe.comp continuous_snd))).subtype_mk _
      continuous_invFun :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((σ.continuous.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _) }
  set κ : c.S × ℝ≥0 → A := A.restrictPreimage c.map ∘ φ with hκ
  have hκo : IsOpenEmbedding κ :=
    (Set.restrictPreimage_isOpenEmbedding A c.smooth.isOpenEmbedding).comp φ.isOpenEmbedding
  have h0 : σ.symm 0 = 0 := σ.symm_apply_eq.2 hσ0.symm
  have hκ0 : ∀ a, κ (a, 0) = i a := fun a => Subtype.ext <| by
    change c.map (a, σ.symm 0) = _
    rw [h0, hi0]
  obtain ⟨D, hD0, hD1, hDfix⟩ :=
    HomotopySphere.exists_strongDeformationRetraction_of_collar i κ hκo hκ0 hi
  refine ⟨D, hD0, fun x => ?_, fun x hx t => ?_⟩
  · obtain ⟨a, ha⟩ := hD1 x
    rw [← ha, hi0]
    exact ⟨a, rfl⟩
  · obtain ⟨a, ha⟩ := hx
    have : i a = x := Subtype.ext (by rw [hi0]; exact ha)
    rw [← this, hDfix]

theorem exists_deformation_side [T2Space W] (h : c.IsHomotopyCut) :
    ∃ D : C(c.side × unitInterval, c.side), (∀ x, D (x, 0) = x) ∧
      (∀ x, (D (x, 1) : W) ∈ c.level) ∧ ∀ x : c.side, (x : W) ∈ c.level → ∀ t, D (x, t) = x :=
  c.exists_deformation c.side (Homeomorph.refl ℝ) rfl c.preimage_side c.toSide (fun _ => rfl)
    h.side_equiv

theorem exists_deformation_coside [T2Space W] (h : c.IsHomotopyCut) :
    ∃ D : C(c.coside × unitInterval, c.coside), (∀ x, D (x, 0) = x) ∧
      (∀ x, (D (x, 1) : W) ∈ c.level) ∧ ∀ x : c.coside, (x : W) ∈ c.level → ∀ t, D (x, t) = x := by
  refine c.exists_deformation c.coside (Homeomorph.neg ℝ) neg_zero ?_ c.toCoside (fun _ => rfl)
    h.coside_equiv
  ext ⟨s, t⟩
  change c.map (s, t) ∈ c.coside ↔ s ∈ univ ∧ 0 ≤ -t
  rw [c.mem_coside, neg_nonneg]
  simp

theorem nonempty_homotopyEquiv [T2Space W] (h : c.IsHomotopyCut) :
    Nonempty (ContinuousMap.HomotopyEquiv c.S W) := by
  obtain ⟨D, h0, h1, hfix⟩ := c.exists_deformation_coside h
  obtain ⟨e, -, -⟩ := exists_homotopyEquiv_of_deformation c.isClosed c.isClosed_coside
    c.side_union_coside D h0 (fun x => c.level_subset_side (h1 x))
    (fun x hx t => hfix x (c.mem_level hx x.2) t)
  obtain ⟨e', -⟩ := h.side_equiv
  exact ⟨e'.trans e⟩

theorem closure_interior_side : closure (interior c.side) = c.side := by
  refine (closure_minimal interior_subset c.isClosed).antisymm fun x hx => ?_
  by_cases h : x ∈ interior c.side
  · exact subset_closure h
  · obtain ⟨s, rfl⟩ := c.mem_level hx h
    have h0 : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact self_mem_Ici
    exact map_mem_closure (f := fun t : ℝ => c.map (s, t))
      (c.smooth.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)) h0
      fun t ht => (c.mem_interior_side s t).2 ht

theorem interior_coside : interior c.coside = c.sideᶜ := by
  rw [coside, interior_compl, closure_interior_side]

def reverseDiffeomorph : Diffeomorph ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ))
    ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (c.S × ℝ) (c.S × ℝ) ∞ :=
  (Diffeomorph.refl (closedModel (m + 1)) c.S ∞).prodCongr
    (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph

def reverse : Cut m W where
  S := c.S
  map p := c.map (p.1, -p.2)
  smooth :=
    ⟨c.smooth.isOpenEmbedding.comp c.reverseDiffeomorph.toHomeomorph.isOpenEmbedding,
      fun p => IsLocalDiffeomorphAt.comp
        (hf := c.reverseDiffeomorph.isLocalDiffeomorph p)
        (hg := c.smooth.isLocalDiffeomorph _)⟩
  side := c.coside
  isClosed := c.isClosed_coside
  preimage_side := by
    ext ⟨s, t⟩
    change c.map (s, -t) ∈ c.coside ↔ s ∈ univ ∧ 0 ≤ t
    rw [c.mem_coside, neg_nonpos]
    simp
  frontier_side := by
    rw [coside, frontier_compl, frontier, closure_interior_side, interior_interior]
    simp only [neg_zero]
    rw [← c.frontier_side, c.isClosed.frontier_eq]

theorem coside_reverse : c.reverse.coside = c.side := by
  change (interior c.coside)ᶜ = c.side
  rw [interior_coside, compl_compl]

theorem IsHomotopyCut.reverse {c : Cut m W} (h : c.IsHomotopyCut) : c.reverse.IsHomotopyCut := by
  obtain ⟨e, he⟩ := h.side_equiv
  obtain ⟨e', he'⟩ := h.coside_equiv
  refine ⟨⟨e', ContinuousMap.ext fun s => Subtype.ext ?_⟩,
    ⟨e.trans (Homeomorph.setCongr c.coside_reverse.symm).toHomotopyEquiv,
      ContinuousMap.ext fun s => Subtype.ext ?_⟩⟩
  · change (e'.toFun s : W) = c.map (s, -0)
    rw [he', neg_zero]
    rfl
  · change (e.toFun s : W) = c.map (s, -0)
    rw [he, neg_zero]
    rfl

end Cut

def region (c₀ c₁ : Cut m W) : Set W := c₀.side ∩ c₁.coside

theorem exists_region_equiv [T2Space W] {c₀ c₁ : Cut m W} (h₀ : c₀.IsHomotopyCut)
    (h₁ : c₁.IsHomotopyCut) (hsub : c₁.side ⊆ interior c₀.side)
    (lower : C(c₀.S, region c₀ c₁)) (hl : ∀ s, (lower s : W) = c₀.map (s, 0))
    (upper : C(c₁.S, region c₀ c₁)) (hu : ∀ s, (upper s : W) = c₁.map (s, 0)) :
    (∃ e : ContinuousMap.HomotopyEquiv c₀.S (region c₀ c₁), e.toFun = lower) ∧
      ∃ e : ContinuousMap.HomotopyEquiv c₁.S (region c₀ c₁), e.toFun = upper := by
  have key : ∀ (X Q : Set W) (S : Type u) [TopologicalSpace S] (i : C(S, X))
      (f : C(S, region c₀ c₁)), (∀ s, (f s : W) = i s) → region c₀ c₁ ⊆ X → IsClosed Q →
      Q ⊆ X → X ⊆ region c₀ c₁ ∪ Q → ∀ D : C(Q × unitInterval, Q), (∀ x, D (x, 0) = x) →
      (∀ x, (D (x, 1) : W) ∈ region c₀ c₁) →
      (∀ x : Q, (x : W) ∈ region c₀ c₁ → ∀ t, D (x, t) = x) →
      (∃ e : ContinuousMap.HomotopyEquiv S X, e.toFun = i) →
      ∃ e : ContinuousMap.HomotopyEquiv S (region c₀ c₁), e.toFun = f := by
    intro X Q S _ i f hfi hPX hQ hQX hcov D hD0 hD1 hDfix ⟨e, he⟩
    let P' : Set X := Subtype.val ⁻¹' region c₀ c₁
    let Q' : Set X := Subtype.val ⁻¹' Q
    have hP : IsClosed (region c₀ c₁) := c₀.isClosed.inter c₁.isClosed_coside
    let q : Q' ≃ₜ Q :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hQX x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    let D' : C(Q' × unitInterval, Q') :=
      ⟨fun p => q.symm (D (q p.1, p.2)), q.symm.continuous.comp (D.continuous.comp
        ((q.continuous.comp continuous_fst).prodMk continuous_snd))⟩
    obtain ⟨g, hg, hg'⟩ := exists_homotopyEquiv_of_deformation (X := X) (P := P') (Q := Q')
      (hP.preimage continuous_subtype_val) (hQ.preimage continuous_subtype_val)
      (eq_univ_of_forall fun x => hcov x.2) D'
      (fun x => by
        change q.symm (D (q x, 0)) = x
        rw [hD0, q.symm_apply_apply])
      (fun x => hD1 (q x))
      (fun x hx t => by
        change q.symm (D (q x, t)) = x
        rw [hDfix (q x) hx, q.symm_apply_apply])
    let j : P' ≃ₜ region c₀ c₁ :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hPX x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    refine ⟨e.trans (g.symm.trans j.toHomotopyEquiv), ContinuousMap.ext fun s => ?_⟩
    change j (g.invFun (e.toFun s)) = f s
    have h1 : e.toFun s = g.toFun (j.symm (f s)) := by
      rw [he]
      rw [hg]
      exact Subtype.ext (hfi s).symm
    have h2 : g.invFun (g.toFun (j.symm (f s))) = j.symm (f s) := by
      rw [show g.toFun (j.symm (f s)) = (j.symm (f s) : X) from hg _]
      exact hg' _
    rw [h1, h2, j.apply_symm_apply]
  have level₀ : c₀.level ⊆ region c₀ c₁ := by
    refine subset_inter c₀.level_subset_side fun x hx h => ?_
    exact c₀.level_subset_coside hx (hsub (interior_subset h))
  have level₁ : c₁.level ⊆ region c₀ c₁ :=
    subset_inter (c₁.level_subset_side.trans (hsub.trans interior_subset)) c₁.level_subset_coside
  have cos : c₀.coside ⊆ c₁.coside := compl_subset_compl.2
    (interior_subset.trans (hsub.trans subset_rfl))
  constructor
  · obtain ⟨D, hD0, hD1, hDfix⟩ := c₁.exists_deformation_side h₁
    refine key c₀.side c₁.side c₀.S c₀.toSide lower hl inter_subset_left c₁.isClosed
      (hsub.trans interior_subset) (fun x hx => ?_) D hD0 (fun x => level₁ (hD1 x))
      (fun x hx t => hDfix x (c₁.mem_level x.2 hx.2) t) h₀.side_equiv
    by_cases h : x ∈ interior c₁.side
    · exact Or.inr (interior_subset h)
    · exact Or.inl ⟨hx, h⟩
  · obtain ⟨D, hD0, hD1, hDfix⟩ := c₀.exists_deformation_coside h₀
    refine key c₁.coside c₀.coside c₁.S c₁.toCoside upper hu inter_subset_right
      c₀.isClosed_coside cos (fun x hx => ?_) D hD0 (fun x => level₀ (hD1 x))
      (fun x hx t => hDfix x (c₀.mem_level hx.1 x.2) t) h₁.coside_equiv
    by_cases h : x ∈ c₀.side
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr fun h' => h (interior_subset h')

def sliceChart (S : CompactManifold.{u} (closedModel (m + 1))) (s : S) :
    AmbientChart (E := Fin (m + 1) → ℝ) (manifoldModel (m + 1)) (univ : Set S) where
  chart := ((chartAt (Fin (m + 1) → ℝ) s).trans
    (Homeomorph.addRight (Pi.single 0 (1 - chartAt (Fin (m + 1) → ℝ) s s 0) :
      Fin (m + 1) → ℝ)).toOpenPartialHomeomorph).trans
      (OpenPartialHomeomorph.ofSet {v : Fin (m + 1) → ℝ | 0 < v 0}
        (isOpen_lt continuous_const (continuous_apply 0)))
  smooth := by
    refine ContMDiffOn.congr (f := fun y => chartAt (Fin (m + 1) → ℝ) s y +
      Pi.single 0 (1 - chartAt (Fin (m + 1) → ℝ) s s 0)) ?_ fun _ _ => rfl
    exact (contMDiffOn_chart.mono fun y hy => hy.1.1).add contMDiffOn_const
  smooth_symm := by
    refine ContMDiffOn.congr (f := fun v => (chartAt (Fin (m + 1) → ℝ) s).symm
      (v + -Pi.single 0 (1 - chartAt (Fin (m + 1) → ℝ) s s 0))) ?_ fun _ _ => rfl
    exact contMDiffOn_chart_symm.comp (contMDiff_id.add contMDiff_const).contMDiffOn
      fun v hv => hv.2.2
  mem_iff y hy := by
    refine iff_of_true (mem_univ _) ?_
    rw [MorseExistence.range_manifoldModel]
    exact le_of_lt (show (0 : ℝ) < _ from hy.2)

theorem mem_sliceChart_source (S : CompactManifold.{u} (closedModel (m + 1))) (s : S) :
    s ∈ (sliceChart S s).chart.source := by
  refine ⟨⟨mem_chart_source _ s, mem_univ _⟩, ?_⟩
  change 0 < (chartAt (Fin (m + 1) → ℝ) s s + Pi.single 0 (1 - chartAt (Fin (m + 1) → ℝ) s s 0) :
    Fin (m + 1) → ℝ) 0
  simp

theorem sliceChart_self (S : CompactManifold.{u} (closedModel (m + 1))) (s : S) :
    (sliceChart S s).chart s 0 = 1 := by
  change (chartAt (Fin (m + 1) → ℝ) s s + Pi.single 0 (1 - chartAt (Fin (m + 1) → ℝ) s s 0) :
    Fin (m + 1) → ℝ) 0 = 1
  simp

theorem sliceChart_pos (S : CompactManifold.{u} (closedModel (m + 1))) (s : S)
    {v : Fin (m + 1) → ℝ} (hv : v ∈ (sliceChart S s).chart.target) : 0 < v 0 :=
  hv.1

def thicken (S : CompactManifold.{u} (closedModel (m + 1))) :
    CompactManifold.{u} (manifoldModel (m + 1)) :=
  letI := chartedSpace (fun x : (univ : Set S) => sliceChart S x.1)
    fun x => mem_sliceChart_source S x.1
  haveI := isManifold (fun x : (univ : Set S) => sliceChart S x.1)
    fun x => mem_sliceChart_source S x.1
  haveI : CompactSpace (univ : Set S) := isCompact_iff_compactSpace.1 isCompact_univ
  { carrier := (univ : Set S) }

theorem lineCoordinate_smooth (σ : ℝ) :
    ContDiff ℝ ∞ fun t : ℝ => (EuclideanSpace.single (0 : Fin 1) (σ * t)) := by
  have h : (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) (σ * t)) =
      fun t => (σ * t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    funext t
    ext i
    fin_cases i
    simp
  rw [h]
  exact (contDiff_const.mul contDiff_id).smul contDiff_const

def lineHomeomorph (σ : ℝ) (hσ : σ * σ = 1) : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) where
  toFun t := EuclideanSpace.single 0 (σ * t)
  invFun v := σ * v 0
  left_inv t := by simp [← mul_assoc, hσ]
  right_inv v := by
    ext i
    fin_cases i
    simp [← mul_assoc, hσ]
  continuous_toFun := (lineCoordinate_smooth σ).continuous
  continuous_invFun := continuous_const.mul (PiLp.continuous_apply 2 _ 0)

namespace Cut

variable (c : Cut m W)

def openChart (s : c.S) : OpenPartialHomeomorph (c.S × ℝ) W :=
  haveI : Nonempty (c.S × ℝ) := ⟨(s, 0)⟩
  c.smooth.isOpenEmbedding.toOpenPartialHomeomorph c.map

def bicollarChart (σ : ℝ) (hσ : σ * σ = 1) (s : c.S) (O : Set W) (hO : IsOpen O) :
    OpenPartialHomeomorph W ((Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :=
  ((c.openChart s).symm.trans
    ((sliceChart c.S s).chart.prod (lineHomeomorph σ hσ).toOpenPartialHomeomorph)).restrOpen O hO

theorem bicollarChart_apply (σ : ℝ) (hσ : σ * σ = 1) (s s' : c.S) (O : Set W) (hO : IsOpen O)
    (t : ℝ) : c.bicollarChart σ hσ s O hO (c.map (s', t)) =
      ((sliceChart c.S s).chart s', EuclideanSpace.single 0 (σ * t)) := by
  have : Nonempty (c.S × ℝ) := ⟨(s, 0)⟩
  have h : (c.openChart s).symm (c.map (s', t)) = (s', t) :=
    c.smooth.isOpenEmbedding.toOpenPartialHomeomorph_left_inv c.map
  change ((sliceChart c.S s).chart ((c.openChart s).symm (c.map (s', t))).1,
    lineHomeomorph σ hσ ((c.openChart s).symm (c.map (s', t))).2) = _
  rw [h]
  rfl

theorem bicollarChart_source (σ : ℝ) (hσ : σ * σ = 1) (s : c.S) (O : Set W) (hO : IsOpen O)
    (y : W) : y ∈ (c.bicollarChart σ hσ s O hO).source ↔
      (∃ s' ∈ (sliceChart c.S s).chart.source, ∃ t, c.map (s', t) = y) ∧ y ∈ O := by
  have : Nonempty (c.S × ℝ) := ⟨(s, 0)⟩
  have h : ∀ p, (c.openChart s).symm (c.map p) = p := fun p =>
    c.smooth.isOpenEmbedding.toOpenPartialHomeomorph_left_inv c.map
  have ht : (c.openChart s).target = range c.map :=
    c.smooth.isOpenEmbedding.toOpenPartialHomeomorph_target c.map
  simp only [bicollarChart, OpenPartialHomeomorph.restrOpen_source,
    OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.prod_source, Homeomorph.toOpenPartialHomeomorph_source, ht]
  constructor
  · rintro ⟨⟨⟨⟨s', t⟩, rfl⟩, h1⟩, h2⟩
    rw [mem_preimage, h] at h1
    exact ⟨⟨s', h1.1, t, rfl⟩, h2⟩
  · rintro ⟨⟨s', h1, t, rfl⟩, h2⟩
    refine ⟨⟨mem_range_self _, ?_⟩, h2⟩
    rw [mem_preimage, h]
    exact ⟨h1, mem_univ _⟩

theorem bicollarChart_target (σ : ℝ) (hσ : σ * σ = 1) (s : c.S) (O : Set W) (hO : IsOpen O)
    {v : (Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)}
    (hv : v ∈ (c.bicollarChart σ hσ s O hO).target) : v.1 ∈ (sliceChart c.S s).chart.target := by
  set e := c.bicollarChart σ hσ s O hO with he
  obtain ⟨⟨s', hs, t, ht⟩, -⟩ := (c.bicollarChart_source σ hσ s O hO _).1 (e.map_target hv)
  have h : v = ((sliceChart c.S s).chart s', EuclideanSpace.single 0 (σ * t)) := by
    rw [← c.bicollarChart_apply σ hσ s s' O hO t, ht]
    exact (e.right_inv hv).symm
  rw [h]
  exact (sliceChart c.S s).chart.map_source hs

def bicollarAmbient [IsManifold (closedModel (m + 2)) ∞ W] (σ : ℝ) (hσ : σ * σ = 1) (s : c.S)
    (O : Set W) (hO : IsOpen O) (R : Set W)
    (hR : ∀ s' t, c.map (s', t) ∈ O → (c.map (s', t) ∈ R ↔ 0 ≤ σ * t)) :
    AmbientChart (E := Fin (m + 2) → ℝ) (cobordismModel (m + 1)) R where
  chart := c.bicollarChart σ hσ s O hO
  smooth := by
    have : Nonempty (c.S × ℝ) := ⟨(s, 0)⟩
    set e := c.bicollarChart σ hσ s O hO with he
    have hinv : ContMDiffOn (closedModel (m + 2)) ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) ∞
        (c.openChart s).symm e.source :=
      (EndGlue.contMDiffOn_symm_of_isSmoothOpenEmbedding c.smooth).mono fun y hy => by
        obtain ⟨⟨s', -, t, rfl⟩, -⟩ := (c.bicollarChart_source σ hσ s O hO y).1 hy
        exact mem_range_self _
    have h1 : ContMDiffOn (closedModel (m + 2)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
        (fun y => (sliceChart c.S s).chart ((c.openChart s).symm y).1) e.source :=
      (sliceChart c.S s).smooth.comp (contMDiff_fst.comp_contMDiffOn hinv) fun y hy => by
        obtain ⟨⟨s', hs, t, rfl⟩, -⟩ := (c.bicollarChart_source σ hσ s O hO y).1 hy
        change ((c.openChart s).symm (c.map (s', t))).1 ∈ (sliceChart c.S s).chart.source
        rw [show (c.openChart s).symm (c.map (s', t)) = (s', t) from
            c.smooth.isOpenEmbedding.toOpenPartialHomeomorph_left_inv c.map]
        exact hs
    have h2 : ContMDiffOn (closedModel (m + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (fun y => EuclideanSpace.single (0 : Fin 1) (σ * ((c.openChart s).symm y).2)) e.source :=
      (lineCoordinate_smooth σ).contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hinv)
    exact (h1.prodMk_space h2).congr fun _ _ => rfl
  smooth_symm := by
    set e := c.bicollarChart σ hσ s O hO with he
    have h1 : ContMDiffOn 𝓘(ℝ, (Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
        𝓘(ℝ, Fin (m + 1) → ℝ) ∞ (fun v => (sliceChart c.S s).chart.symm v.1) e.target :=
      (sliceChart c.S s).smooth_symm.comp
        (ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ)
          (EuclideanSpace ℝ (Fin 1))).contMDiff.contMDiffOn fun v hv =>
            c.bicollarChart_target σ hσ s O hO hv
    have h2 : ContMDiff 𝓘(ℝ, (Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) ∞
        fun v : (Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) => σ * v.2 0 :=
      (contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd)).contMDiff
    exact (c.smooth.isLocalDiffeomorph.contMDiff.comp_contMDiffOn
      (h1.prodMk h2.contMDiffOn)).congr fun _ _ => rfl
  mem_iff y hy := by
    obtain ⟨⟨s', hs, t, rfl⟩, hyO⟩ := (c.bicollarChart_source σ hσ s O hO y).1 hy
    have hpos := sliceChart_pos c.S s ((sliceChart c.S s).chart.map_source hs)
    rw [hR s' t hyO, c.bicollarChart_apply, MorseExistence.range_cobordismModel]
    change _ ↔ ∀ i, 0 ≤ MorseExistence.coord m i
      ((sliceChart c.S s).chart s', EuclideanSpace.single 0 (σ * t))
    simp [Fin.forall_fin_two, MorseExistence.coord, hpos.le]

end Cut

def modelShift (x : W) : (Fin (m + 2) → ℝ) ≃ₜ ((Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :=
  let L : (Fin (m + 2) → ℝ) ≃L[ℝ] ((Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  L.toHomeomorph.trans (Homeomorph.addRight
    ((fun _ => 1, EuclideanSpace.single 0 1) - L (chartAt (Fin (m + 2) → ℝ) x x)))

def quadrant (m : ℕ) : Set ((Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :=
  {v | 0 < v.1 0 ∧ 0 < v.2 0}

theorem isOpen_quadrant : IsOpen (quadrant m) :=
  (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_fst)).inter
    (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_snd))

def innerChart (x : W) (O : Set W) (hO : IsOpen O) :
    OpenPartialHomeomorph W ((Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :=
  (((chartAt (Fin (m + 2) → ℝ) x).trans (modelShift x).toOpenPartialHomeomorph).trans
    (OpenPartialHomeomorph.ofSet (quadrant m) isOpen_quadrant)).restrOpen O hO

theorem modelShift_self (x : W) :
    modelShift x (chartAt (Fin (m + 2) → ℝ) x x) =
      ((fun _ => 1, EuclideanSpace.single 0 1) :
        (Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :=
  add_sub_cancel _ _

theorem innerChart_source (x : W) (O : Set W) (hO : IsOpen O) (y : W) :
    y ∈ (innerChart (m := m) x O hO).source ↔
      (y ∈ (chartAt (Fin (m + 2) → ℝ) x).source ∧
        modelShift x (chartAt (Fin (m + 2) → ℝ) x y) ∈ quadrant m) ∧ y ∈ O := by
  simp only [innerChart, OpenPartialHomeomorph.restrOpen_source,
    OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ, OpenPartialHomeomorph.ofSet_source]
  rfl

theorem mem_innerChart_source (x : W) (O : Set W) (hO : IsOpen O) (hx : x ∈ O) :
    x ∈ (innerChart (m := m) x O hO).source := by
  refine (innerChart_source (m := m) x O hO x).2 ⟨⟨mem_chart_source (Fin (m + 2) → ℝ) x, ?_⟩, hx⟩
  rw [modelShift_self]
  exact ⟨show (0 : ℝ) < 1 by norm_num, by simp⟩

theorem innerChart_self (x : W) (O : Set W) (hO : IsOpen O) :
    innerChart (m := m) x O hO x ∈ quadrant m := by
  change modelShift x (chartAt (Fin (m + 2) → ℝ) x x) ∈ quadrant m
  rw [modelShift_self]
  exact ⟨show (0 : ℝ) < 1 by norm_num, by simp⟩

theorem quadrant_subset_range :
    quadrant m ⊆ range (cobordismModel (m + 1)) := fun v hv => by
  rw [MorseExistence.range_cobordismModel]
  change ∀ i, 0 ≤ MorseExistence.coord m i v
  simp [Fin.forall_fin_two, MorseExistence.coord, hv.1.le, hv.2.le]

def innerAmbient [IsManifold (closedModel (m + 2)) ∞ W] (x : W) (O : Set W) (hO : IsOpen O)
    (R : Set W) (hR : O ⊆ R) : AmbientChart (E := Fin (m + 2) → ℝ) (cobordismModel (m + 1)) R where
  chart := innerChart (m := m) x O hO
  smooth := by
    let L : (Fin (m + 2) → ℝ) ≃L[ℝ] ((Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    set b : (Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
      (fun _ => 1, EuclideanSpace.single 0 1) - L (chartAt (Fin (m + 2) → ℝ) x x) with hb
    have h : ContDiff ℝ ∞ fun u => L u + b := L.contDiff.add contDiff_const
    have h1 : ContMDiffOn (closedModel (m + 2)) (closedModel (m + 2)) ∞
        (chartAt (Fin (m + 2) → ℝ) x) (innerChart (m := m) x O hO).source :=
      contMDiffOn_chart.mono fun y hy => ((innerChart_source (m := m) x O hO y).1 hy).1.1
    exact (h.contMDiff.comp_contMDiffOn h1).congr fun _ _ => rfl
  smooth_symm := by
    let L : (Fin (m + 2) → ℝ) ≃L[ℝ] ((Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    set b : (Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
      (fun _ => 1, EuclideanSpace.single 0 1) - L (chartAt (Fin (m + 2) → ℝ) x x) with hb
    have h : ContDiff ℝ ∞ fun v => L.symm (v + -b) :=
      L.symm.contDiff.comp (contDiff_id.add contDiff_const)
    have h1 : ContMDiffOn (closedModel (m + 2)) (closedModel (m + 2)) ∞
        (chartAt (Fin (m + 2) → ℝ) x).symm (chartAt (Fin (m + 2) → ℝ) x).target :=
      contMDiffOn_chart_symm
    refine (h1.comp (h.contMDiff.contMDiffOn (s := (innerChart (m := m) x O hO).target))
      fun v hv => ?_).congr fun _ _ => rfl
    set e := innerChart (m := m) x O hO with he
    have hs := ((innerChart_source (m := m) x O hO _).1 (e.map_target hv)).1.1
    have hv' : L (chartAt (Fin (m + 2) → ℝ) x (e.symm v)) + b = v := e.right_inv hv
    have : L.symm (v + -b) = chartAt (Fin (m + 2) → ℝ) x (e.symm v) := by
      rw [← L.symm_apply_apply (chartAt (Fin (m + 2) → ℝ) x (e.symm v))]
      exact congrArg L.symm (add_neg_eq_iff_eq_add.2 hv'.symm)
    rw [mem_preimage, this]
    exact (chartAt (Fin (m + 2) → ℝ) x).map_source hs
  mem_iff y hy := by
    have h := (innerChart_source (m := m) x O hO y).1 hy
    exact iff_of_true (hR h.2) (quadrant_subset_range h.1.2)

section RegionManifold

variable [IsManifold (closedModel (m + 2)) ∞ W] (c₀ c₁ : Cut m W)
  (hsub : c₁.side ⊆ interior c₀.side)

include hsub

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem level_lower_notMem (s : c₀.S) : c₀.map (s, 0) ∉ c₁.side := fun h =>
  c₀.level_subset_coside (mem_range_self s) (hsub h)

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem level_lower_mem (s : c₀.S) : c₀.map (s, 0) ∈ region c₀ c₁ :=
  ⟨c₀.level_subset_side (mem_range_self s), fun h =>
    level_lower_notMem c₀ c₁ hsub s (interior_subset h)⟩

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem level_upper_mem (s : c₁.S) : c₁.map (s, 0) ∈ region c₀ c₁ :=
  ⟨interior_subset (hsub (c₁.level_subset_side (mem_range_self s))),
    c₁.level_subset_coside (mem_range_self s)⟩

def lowerAmbient (s : c₀.S) :
    AmbientChart (E := Fin (m + 2) → ℝ) (cobordismModel (m + 1)) (region c₀ c₁) :=
  c₀.bicollarAmbient 1 (one_mul 1) s c₁.sideᶜ c₁.isClosed.isOpen_compl _ fun s' t ht => by
    rw [one_mul, ← c₀.mem_side s' t]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => ht (interior_subset h')⟩⟩

def upperAmbient (s : c₁.S) :
    AmbientChart (E := Fin (m + 2) → ℝ) (cobordismModel (m + 1)) (region c₀ c₁) :=
  c₁.bicollarAmbient (-1) (by norm_num) s (interior c₀.side) isOpen_interior _ fun s' t ht => by
    rw [neg_one_mul, neg_nonneg, ← c₁.mem_coside s' t]
    exact ⟨fun h => h.2, fun h => ⟨interior_subset ht, h⟩⟩

theorem mem_lowerAmbient_source (s : c₀.S) :
    c₀.map (s, 0) ∈ (lowerAmbient c₀ c₁ s).chart.source := by
  change c₀.map (s, 0) ∈
    (c₀.bicollarChart 1 (one_mul 1) s c₁.sideᶜ c₁.isClosed.isOpen_compl).source
  exact (c₀.bicollarChart_source 1 (one_mul 1) s c₁.sideᶜ c₁.isClosed.isOpen_compl _).2
    ⟨⟨s, mem_sliceChart_source _ s, 0, rfl⟩, level_lower_notMem c₀ c₁ hsub s⟩

theorem mem_upperAmbient_source (s : c₁.S) :
    c₁.map (s, 0) ∈ (upperAmbient c₀ c₁ s).chart.source := by
  change c₁.map (s, 0) ∈
    (c₁.bicollarChart (-1) (by norm_num) s (interior c₀.side) isOpen_interior).source
  exact (c₁.bicollarChart_source (-1) (by norm_num) s (interior c₀.side) isOpen_interior _).2
    ⟨⟨s, mem_sliceChart_source _ s, 0, rfl⟩,
      hsub (c₁.level_subset_side (mem_range_self s))⟩

omit [IsManifold (closedModel (m + 2)) ∞ W] hsub in
theorem mem_inner (x : region c₀ c₁) (h : ¬∃ s, c₀.map (s, 0) = x)
    (h' : ¬∃ s, c₁.map (s, 0) = x) : (x : W) ∈ interior c₀.side ∩ c₁.sideᶜ := by
  refine ⟨?_, fun hx => h' ?_⟩
  · by_contra hc
    exact h (c₀.mem_level x.2.1 hc)
  · exact c₁.mem_level hx x.2.2

open scoped Classical in
def regionChart (x : region c₀ c₁) :
    AmbientChart (E := Fin (m + 2) → ℝ) (cobordismModel (m + 1)) (region c₀ c₁) :=
  if h : ∃ s, c₀.map (s, 0) = x then lowerAmbient c₀ c₁ h.choose
  else if h' : ∃ s, c₁.map (s, 0) = x then upperAmbient c₀ c₁ h'.choose
  else innerAmbient x.1 (interior c₀.side ∩ c₁.sideᶜ)
    (isOpen_interior.inter c₁.isClosed.isOpen_compl) _ fun _ hy =>
      ⟨interior_subset hy.1, fun h => hy.2 (interior_subset h)⟩

theorem mem_regionChart_source (x : region c₀ c₁) :
    (x : W) ∈ (regionChart c₀ c₁ x).chart.source := by
  unfold regionChart
  split_ifs with h h'
  · have := mem_lowerAmbient_source c₀ c₁ hsub h.choose
    rwa [h.choose_spec] at this
  · have := mem_upperAmbient_source c₀ c₁ hsub h'.choose
    rwa [h'.choose_spec] at this
  · exact mem_innerChart_source (m := m) x.1 (interior c₀.side ∩ c₁.sideᶜ)
      (isOpen_interior.inter c₁.isClosed.isOpen_compl) (mem_inner c₀ c₁ x h h')

omit hsub in
theorem regionChart_mem_frontier_iff (x : region c₀ c₁) :
    (regionChart c₀ c₁ x).chart x ∈ frontier (range (cobordismModel (m + 1))) ↔
      (x : W) ∈ c₀.level ∨ (x : W) ∈ c₁.level := by
  have hcl : IsClosed (range (cobordismModel (m + 1))) := (cobordismModel (m + 1)).isClosed_range
  have face : ∀ v : Fin (m + 1) → ℝ, 0 < v 0 →
      ((v, EuclideanSpace.single 0 0) : (Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ∈
        frontier (range (cobordismModel (m + 1))) := fun v hv => by
    rw [hcl.frontier_eq]
    refine ⟨?_, fun h => ?_⟩
    · rw [MorseExistence.range_cobordismModel]
      change ∀ i, 0 ≤ MorseExistence.coord m i (v, EuclideanSpace.single 0 0)
      simp [Fin.forall_fin_two, MorseExistence.coord, hv.le]
    · have := (MorseExistence.mem_interior_range_cobordismModel m _).1 h 1
      simp [MorseExistence.coord] at this
  unfold regionChart
  split_ifs with h h'
  · refine iff_of_true ?_ (Or.inl h)
    have e := c₀.bicollarChart_apply 1 (one_mul 1) h.choose h.choose c₁.sideᶜ
      c₁.isClosed.isOpen_compl 0
    rw [h.choose_spec, mul_zero] at e
    change c₀.bicollarChart 1 (one_mul 1) h.choose c₁.sideᶜ c₁.isClosed.isOpen_compl x ∈ _
    rw [e]
    exact face _ (sliceChart_pos _ _
      ((sliceChart c₀.S h.choose).chart.map_source (mem_sliceChart_source _ _)))
  · refine iff_of_true ?_ (Or.inr h')
    have e := c₁.bicollarChart_apply (-1) (by norm_num) h'.choose h'.choose (interior c₀.side)
      isOpen_interior 0
    rw [h'.choose_spec, mul_zero] at e
    change c₁.bicollarChart (-1) (by norm_num) h'.choose (interior c₀.side) isOpen_interior x ∈ _
    rw [e]
    exact face _ (sliceChart_pos _ _
      ((sliceChart c₁.S h'.choose).chart.map_source (mem_sliceChart_source _ _)))
  · refine iff_of_false (fun hf => ?_) (not_or.2 ⟨h, h'⟩)
    rw [hcl.frontier_eq] at hf
    refine hf.2 (mem_interior.2 ⟨quadrant m, quadrant_subset_range, isOpen_quadrant, ?_⟩)
    exact innerChart_self (m := m) x.1 (interior c₀.side ∩ c₁.sideᶜ)
      (isOpen_interior.inter c₁.isClosed.isOpen_compl)

end RegionManifold

def emptyManifold (m : ℕ) : CompactManifold.{u} (closedModel m) :=
  letI : ChartedSpace (Fin m → ℝ) PEmpty.{u + 1} := ChartedSpace.empty _ _
  haveI : HasGroupoid PEmpty.{u + 1} (contDiffGroupoid ∞ (closedModel m)) :=
    ⟨fun h _ => h.elim⟩
  haveI : IsManifold (closedModel m) ∞ PEmpty.{u + 1} := IsManifold.mk' _ _ _
  { carrier := PEmpty.{u + 1} }

instance : IsEmpty (emptyManifold.{u} m) := inferInstanceAs (IsEmpty PEmpty.{u + 1})

theorem not_mem_boundary_thicken (S : CompactManifold.{u} (closedModel (m + 1)))
    (x : thicken S) : x ∉ (manifoldModel (m + 1)).boundary (thicken S) := fun h => by
  have h' := (isBoundaryPoint_iff (fun x : (univ : Set S) => sliceChart S x.1)
    (fun x => mem_sliceChart_source S x.1) x).1 h
  refine h'.2 (mem_interior.2 ⟨{v | 0 < v 0}, fun v hv => ?_,
    isOpen_lt continuous_const (continuous_apply 0), ?_⟩)
  · rw [MorseExistence.range_manifoldModel]
    exact le_of_lt (show (0 : ℝ) < v 0 from hv)
  · exact sliceChart_pos _ _
      ((sliceChart S x.1).chart.map_source (mem_sliceChart_source _ _))

def emptyBoundary (S : CompactManifold.{u} (closedModel (m + 1))) :
    BoundaryParametrization (emptyManifold.{u} m) (thicken S) where
  toFun x := isEmptyElim x
  isSmoothEmbedding :=
    ⟨Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun x => isEmptyElim x,
      Topology.IsEmbedding.of_subsingleton _⟩
  range_eq := by
    rw [range_eq_empty]
    exact (eq_empty_of_forall_notMem (not_mem_boundary_thicken S)).symm

section Cobordism

variable [IsManifold (closedModel (m + 2)) ∞ W] [T2Space W] [SecondCountableTopology W]
  (c₀ c₁ : Cut m W)

def regionManifold (hsub : c₁.side ⊆ interior c₀.side) (hc : IsCompact (region c₀ c₁)) :
    CompactManifold.{u} (cobordismModel (m + 1)) :=
  letI := chartedSpace (regionChart c₀ c₁) (mem_regionChart_source c₀ c₁ hsub)
  haveI := isManifold (regionChart c₀ c₁) (mem_regionChart_source c₀ c₁ hsub)
  haveI : CompactSpace (region c₀ c₁) := isCompact_iff_compactSpace.1 hc
  { carrier := region c₀ c₁ }

omit [SecondCountableTopology W] in
theorem isSmoothEmbedding_level (hsub : c₁.side ⊆ interior c₀.side)
    (hc : IsCompact (region c₀ c₁)) (c : Cut m W) (σ : ℝ) (hσ : σ * σ = 1)
    (f : thicken c.S → region c₀ c₁) (hf : ∀ x, (f x : W) = c.map (x.1, 0))
    (hfc : Continuous f) (hfi : Injective f)
    (ψ : c.S → AmbientChart (E := Fin (m + 2) → ℝ) (cobordismModel (m + 1)) (region c₀ c₁))
    (O : Set W) (hO : IsOpen O) (hψ : ∀ s, (ψ s).chart = c.bicollarChart σ hσ s O hO)
    (hOl : ∀ s, c.map (s, 0) ∈ O) :
    letI := chartedSpace (regionChart c₀ c₁) (mem_regionChart_source c₀ c₁ hsub)
    Manifold.IsSmoothEmbedding (manifoldModel (m + 1)) (cobordismModel (m + 1)) ∞ f := by
  let := chartedSpace (regionChart c₀ c₁) (mem_regionChart_source c₀ c₁ hsub)
  have : CompactSpace (region c₀ c₁) := isCompact_iff_compactSpace.1 hc
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1))
    fun x => ?_, (hfc.isClosedEmbedding hfi).isEmbedding⟩
  have hx : (f x : W) ∈ (ψ x.1).chart.source := by
    rw [hf, hψ]
    exact (c.bicollarChart_source σ hσ x.1 O hO _).2
      ⟨⟨x.1, mem_sliceChart_source _ _, 0, rfl⟩, hOl _⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hfc.continuousAt
    (ContinuousLinearEquiv.refl ℝ ((Fin (m + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
    ((sliceChart c.S x.1).restrict (⟨x.1, mem_univ _⟩ : (univ : Set c.S)))
    ((ψ x.1).restrict (f x)) (mem_sliceChart_source _ x.1) hx
    (restrict_mem_maximalAtlas (fun x : (univ : Set c.S) => sliceChart c.S x.1)
      (fun x => mem_sliceChart_source c.S x.1) _ _)
    (restrict_mem_maximalAtlas (regionChart c₀ c₁) (mem_regionChart_source c₀ c₁ hsub) _ _)
    fun w hw => ?_
  set d := (sliceChart c.S x.1).restrict (⟨x.1, mem_univ _⟩ : (univ : Set c.S)) with hd
  have hJ : (manifoldModel (m + 1)) ((manifoldModel (m + 1)).symm w) = w :=
    (manifoldModel (m + 1)).right_inv (by rw [← ModelWithCorners.target_eq]; exact hw.1)
  have hwt : (manifoldModel (m + 1)) ((manifoldModel (m + 1)).symm w) ∈
      (sliceChart c.S x.1).chart.target := hw.2
  set y : thicken c.S := (d.extend (manifoldModel (m + 1))).symm w with hy
  have hy1 : y.1 = (sliceChart c.S x.1).chart.symm w := by
    have := (sliceChart c.S x.1).restrict_symm_coe
      (⟨x.1, mem_univ _⟩ : (univ : Set c.S)) hwt
    rw [hJ] at this
    exact this
  rw [hJ] at hwt
  have hfy : (f y : W) = c.map ((sliceChart c.S x.1).chart.symm w, 0) := by
    rw [hf, hy1]
  have hys : (f y : W) ∈ (ψ x.1).chart.source := by
    rw [hfy, hψ]
    exact (c.bicollarChart_source σ hσ x.1 O hO _).2
      ⟨⟨_, (sliceChart c.S x.1).chart.map_target hwt, 0, rfl⟩, hOl _⟩
  change (cobordismModel (m + 1)) ((cobordismModel (m + 1)).symm
    ((ψ x.1).chart (f y : W))) = (w, 0)
  rw [(ψ x.1).coe_symm (f y) hys, hfy, hψ, c.bicollarChart_apply,
    (sliceChart c.S x.1).chart.right_inv hwt, mul_zero]
  exact Prod.ext rfl (by ext i; fin_cases i; simp)

def regionCobordism (hsub : c₁.side ⊆ interior c₀.side) (hc : IsCompact (region c₀ c₁)) :
    SmoothCobordism.RelativeCobordism (thicken c₀.S) (thicken c₁.S)
    (emptyManifold m) where
  boundary₀ := emptyBoundary c₀.S
  boundary₁ := emptyBoundary c₁.S
  total := regionManifold c₀ c₁ hsub hc
  lower x := (⟨c₀.map (x.1, 0), level_lower_mem c₀ c₁ hsub x.1⟩ : region c₀ c₁)
  upper x := (⟨c₁.map (x.1, 0), level_upper_mem c₀ c₁ hsub x.1⟩ : region c₀ c₁)
  side p := isEmptyElim p.1
  lower_isSmoothEmbedding :=
    isSmoothEmbedding_level c₀ c₁ hsub hc c₀ 1 (one_mul 1) _ (fun _ => rfl)
      ((c₀.continuous_level.comp continuous_subtype_val).subtype_mk _)
      (fun _ _ h => Subtype.ext (c₀.injective_level (congrArg Subtype.val h)))
      (lowerAmbient c₀ c₁) c₁.sideᶜ c₁.isClosed.isOpen_compl (fun _ => rfl)
      (level_lower_notMem c₀ c₁ hsub)
  upper_isSmoothEmbedding :=
    isSmoothEmbedding_level c₀ c₁ hsub hc c₁ (-1) (by norm_num) _ (fun _ => rfl)
      ((c₁.continuous_level.comp continuous_subtype_val).subtype_mk _)
      (fun _ _ h => Subtype.ext (c₁.injective_level (congrArg Subtype.val h)))
      (upperAmbient c₀ c₁) (interior c₀.side) isOpen_interior (fun _ => rfl)
      (fun s => hsub (c₁.level_subset_side (mem_range_self s)))
  side_isSmoothEmbedding :=
    ⟨Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun p => isEmptyElim p.1,
      Topology.IsEmbedding.of_subsingleton _⟩
  disjoint_lower_upper := disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ => by
    have h : c₀.map (x.1, 0) = c₁.map (y.1, 0) :=
      congrArg Subtype.val (hx.trans hy.symm)
    exact level_lower_notMem c₀ c₁ hsub x.1
      (h ▸ c₁.level_subset_side (mem_range_self y.1))
  side_zero b := isEmptyElim b
  side_one b := isEmptyElim b
  eq_zero_of_side_mem_lower p := isEmptyElim p.1
  eq_one_of_side_mem_upper p := isEmptyElim p.1
  boundary_total := by
    ext x
    refine (isBoundaryPoint_iff (regionChart c₀ c₁) (mem_regionChart_source c₀ c₁ hsub) x).trans
      ((regionChart_mem_frontier_iff c₀ c₁ x).trans ?_)
    constructor
    · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
      · exact Or.inl (Or.inl ⟨⟨s, mem_univ _⟩, Subtype.ext hs⟩)
      · exact Or.inr ⟨⟨s, mem_univ _⟩, Subtype.ext hs⟩
    · rintro ((⟨s, hs⟩ | ⟨p, -⟩) | ⟨s, hs⟩)
      · exact Or.inl ⟨s.1, congrArg Subtype.val hs⟩
      · exact isEmptyElim p.1
      · exact Or.inr ⟨s.1, congrArg Subtype.val hs⟩
  isCorner_side_zero b := isEmptyElim b
  isCorner_side_one b := isEmptyElim b

theorem isHCobordism_regionCobordism (hsub : c₁.side ⊆ interior c₀.side)
    (hc : IsCompact (region c₀ c₁)) (h₀ : c₀.IsHomotopyCut) (h₁ : c₁.IsHomotopyCut) :
    (regionCobordism c₀ c₁ hsub hc).IsHCobordism := by
  let q₀ : thicken c₀.S ≃ₜ c₀.S := Homeomorph.Set.univ c₀.S
  let q₁ : thicken c₁.S ≃ₜ c₁.S := Homeomorph.Set.univ c₁.S
  obtain ⟨⟨e₀, he₀⟩, e₁, he₁⟩ := exists_region_equiv h₀ h₁ hsub
    ⟨fun s => ⟨c₀.map (s, 0), level_lower_mem c₀ c₁ hsub s⟩, c₀.continuous_level.subtype_mk _⟩
    (fun _ => rfl)
    ⟨fun s => ⟨c₁.map (s, 0), level_upper_mem c₀ c₁ hsub s⟩, c₁.continuous_level.subtype_mk _⟩
    (fun _ => rfl)
  exact ⟨⟨q₀.toHomotopyEquiv.trans e₀, funext fun x => congrFun (congrArg DFunLike.coe he₀) x.1⟩,
    ⟨q₁.toHomotopyEquiv.trans e₁, funext fun x => congrFun (congrArg DFunLike.coe he₁) x.1⟩⟩

omit [IsManifold (closedModel (m + 2)) ∞ W] [T2Space W] [SecondCountableTopology W] in
theorem contMDiff_thicken_val (S : CompactManifold.{u} (closedModel (m + 1))) :
    ContMDiff (manifoldModel (m + 1)) (closedModel (m + 1)) ∞
      fun x : thicken S => (x : (univ : Set S)).1 :=
  contMDiff_val (fun x : (univ : Set S) => sliceChart S x.1)
    fun x => mem_sliceChart_source S x.1

theorem exists_productCoordinates (hsub : c₁.side ⊆ interior c₀.side)
    (hc : IsCompact (region c₀ c₁)) (hprod : (regionCobordism c₀ c₁ hsub hc).IsProduct) :
    ∃ (G : c₀.S × ℝ → W) (τ : W → ℝ),
      ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2)) ∞ G
        (univ ×ˢ Icc 0 1) ∧
      (∀ p, ∀ t ∈ Icc (0 : ℝ) 1, τ (G (p, t)) = t) ∧
      (∀ x ∈ region c₀ c₁, τ x ∈ Icc (0 : ℝ) 1 ∧ ∃ p, G (p, τ x) = x) ∧
      (∀ p, G (p, 0) ∈ range fun q => c₀.map (q, 0)) ∧
      (∀ p, G (p, 1) ∈ range fun q => c₁.map (q, 0)) ∧
      (∀ p, τ (c₀.map (p, 0)) = 0) ∧ (∀ p, τ (c₁.map (p, 0)) = 1) ∧
      ContMDiffOn (closedModel (m + 2)) 𝓘(ℝ, ℝ) ∞ τ (interior c₀.side \ c₁.side) ∧
      ∀ {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
        (J : ModelWithCorners ℝ E' H') {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]
        (f : N → W) (s : Set N), (N → c₀.S) →
        ContMDiffOn J (closedModel (m + 2)) ∞ f s → (∀ y ∈ s, f y ∈ region c₀ c₁) →
        ∃ x : N → c₀.S, ContMDiffOn J (closedModel (m + 1)) ∞ x s ∧
          ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (τ ∘ f) s ∧ ∀ y ∈ s, G (x y, τ (f y)) = f y := by
  classical
  obtain ⟨Φ, h0, -, h1⟩ := hprod
  let := chartedSpace (regionChart c₀ c₁) (mem_regionChart_source c₀ c₁ hsub)
  let Ψ : (thicken c₀.S × unitInterval) ≃ₘ^∞⟮cobordismModel (m + 1), cobordismModel (m + 1)⟯
    region c₀ c₁ := Φ
  set ι : c₀.S → thicken c₀.S := fun p => (⟨p, mem_univ _⟩ : (univ : Set c₀.S)) with hι
  set G : c₀.S × ℝ → W := fun z => (Ψ (ι z.1, projIcc 0 1 zero_le_one z.2) : W) with hG
  set τ : W → ℝ := fun x =>
    if h : x ∈ region c₀ c₁ then ((Ψ.symm ⟨x, h⟩).2 : ℝ) else 0 with hτ
  have hτv : ∀ x (h : x ∈ region c₀ c₁), τ x = ((Ψ.symm ⟨x, h⟩).2 : ℝ) := fun x h =>
    dite_eq_left h
  have hτG : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, τ (G (p, t)) = t := by
    intro p t ht
    refine (hτv _ (Ψ (ι p, projIcc 0 1 zero_le_one t)).2).trans ?_
    rw [Subtype.coe_eta, Ψ.symm_apply_apply, projIcc_of_mem _ ht]
  have hGτ : ∀ x ∈ region c₀ c₁, τ x ∈ Icc (0 : ℝ) 1 ∧ ∃ p, G (p, τ x) = x := by
    intro x h
    rw [hτv x h]
    refine ⟨(Ψ.symm ⟨x, h⟩).2.2, (Ψ.symm ⟨x, h⟩).1.1, ?_⟩
    change (Ψ ((Ψ.symm ⟨x, h⟩).1,
      projIcc 0 1 zero_le_one ((Ψ.symm ⟨x, h⟩).2 : ℝ)) : W) = x
    rw [projIcc_val, Prod.mk.eta, Ψ.apply_symm_apply]
  have hbot : ∀ p, G (p, 0) = c₀.map (p, 0) := fun p => by
    change (Ψ (ι p, projIcc 0 1 zero_le_one 0) : W) = _
    rw [projIcc_left]
    exact congrArg Subtype.val (h0 (ι p))
  have htop : ∀ p, ∃ q : c₁.S, G (p, 1) = c₁.map (q, 0) := fun p => by
    have h : Ψ (ι p, 1) ∈ range (regionCobordism c₀ c₁ hsub hc).upper :=
      h1 ▸ mem_range_self (ι p)
    obtain ⟨q, hq⟩ := h
    refine ⟨q.1, ?_⟩
    change (Ψ (ι p, projIcc 0 1 zero_le_one 1) : W) = _
    rw [projIcc_right]
    exact (congrArg Subtype.val hq).symm
  have htop' : ∀ q : c₁.S, ∃ p : c₀.S, G (p, 1) = c₁.map (q, 0) := fun q => by
    have h : (regionCobordism c₀ c₁ hsub hc).upper (⟨q, mem_univ _⟩ : (univ : Set c₁.S)) ∈
        range fun x => Φ (x, 1) :=
      h1.symm ▸ mem_range_self _
    obtain ⟨x, hx⟩ := h
    refine ⟨x.1, ?_⟩
    change (Ψ (x, projIcc 0 1 zero_le_one 1) : W) = _
    rw [projIcc_right]
    exact congrArg Subtype.val hx
  have hιs : ContMDiff (closedModel (m + 1)) (manifoldModel (m + 1)) ∞ ι :=
    contMDiffOn_univ.1 (contMDiffOn_of_val (fun x : (univ : Set c₀.S) => sliceChart c₀.S x.1)
      (fun x => mem_sliceChart_source c₀.S x.1) (g := ι) contMDiffOn_id)
  have hGs : ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2)) ∞ G
      (univ ×ˢ Icc 0 1) := by
    have h2 : ContMDiffOn ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (cobordismModel (m + 1)) ∞
        (fun z : c₀.S × ℝ => (ι z.1, projIcc (0 : ℝ) 1 zero_le_one z.2)) (univ ×ˢ Icc 0 1) :=
      (hιs.comp contMDiff_fst).contMDiffOn.prodMk
        (contMDiffOn_projIcc.comp contMDiff_snd.contMDiffOn fun z hz => hz.2)
    exact (contMDiff_val (regionChart c₀ c₁)
      (mem_regionChart_source c₀ c₁ hsub)).comp_contMDiffOn (Ψ.contMDiff.comp_contMDiffOn h2)
  have hlift : ∀ {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
      (J : ModelWithCorners ℝ E' H') {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]
      (f : N → W) (s : Set N), (N → c₀.S) →
      ContMDiffOn J (closedModel (m + 2)) ∞ f s → (∀ y ∈ s, f y ∈ region c₀ c₁) →
      ∃ x : N → c₀.S, ContMDiffOn J (closedModel (m + 1)) ∞ x s ∧
        ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (τ ∘ f) s ∧ ∀ y ∈ s, G (x y, τ (f y)) = f y := by
    intro E' H' _ _ _ J N _ _ f s d hf hfR
    set r : N → region c₀ c₁ := fun y =>
      if h : f y ∈ region c₀ c₁ then ⟨f y, h⟩ else Ψ (ι (d y), 0) with hr
    have hrv : ∀ y (hy : y ∈ s), r y = ⟨f y, hfR y hy⟩ := fun y hy => dite_eq_left (hfR y hy)
    have hrs : ContMDiffOn J (cobordismModel (m + 1)) ∞ r s :=
      contMDiffOn_of_val (regionChart c₀ c₁) (mem_regionChart_source c₀ c₁ hsub) (g := r)
        (hf.congr fun y hy => congrArg Subtype.val (hrv y hy))
    have hz := Ψ.symm.contMDiff.comp_contMDiffOn hrs
    have hτr : ∀ y ∈ s, τ (f y) = ((Ψ.symm (r y)).2 : ℝ) := fun y hy => by
      rw [hτv _ (hfR y hy), hrv y hy]
    refine ⟨fun y => ((Ψ.symm (r y)).1 : (univ : Set c₀.S)).1, ?_, ?_, fun y hy => ?_⟩
    · exact (contMDiff_thicken_val c₀.S).comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn hz)
    · exact (contMDiff_subtypeVal_Icc.comp_contMDiffOn
        (contMDiff_snd.comp_contMDiffOn hz)).congr hτr
    · rw [hτr y hy]
      change (Ψ ((Ψ.symm (r y)).1,
        projIcc 0 1 zero_le_one ((Ψ.symm (r y)).2 : ℝ)) : W) = f y
      rw [projIcc_val, Prod.mk.eta, Ψ.apply_symm_apply, hrv y hy]
  refine ⟨G, τ, hGs, hτG, hGτ, fun p => ⟨p, (hbot p).symm⟩, fun p => ?_, fun p => ?_,
    fun q => ?_, fun x hx => ?_, hlift⟩
  · obtain ⟨q, hq⟩ := htop p
    exact ⟨q, hq.symm⟩
  · rw [← hbot]
    exact hτG p 0 (left_mem_Icc.2 zero_le_one)
  · obtain ⟨p, hp⟩ := htop' q
    rw [← hp]
    exact hτG p 1 (right_mem_Icc.2 zero_le_one)
  · have hR : interior c₀.side \ c₁.side ⊆ region c₀ c₁ := fun y hy =>
      ⟨interior_subset hy.1, fun h => hy.2 (interior_subset h)⟩
    obtain ⟨-, -, h, -⟩ := hlift (closedModel (m + 2)) (id : W → W) _
      (fun _ => ((Ψ.symm ⟨x, hR hx⟩).1 : (univ : Set c₀.S)).1) contMDiffOn_id hR
    exact h x hx

theorem exists_diffeomorph_of_isProduct (c : ℤ → Cut m W)
    (hsub : ∀ i, (c (i + 1)).side ⊆ interior (c i).side)
    (hc : ∀ i, IsCompact (region (c i) (c (i + 1))))
    (hexh : ∀ K : Set W, IsCompact K → ∃ i, Disjoint K (c i).side)
    (hcoexh : ∀ K : Set W, IsCompact K → ∃ i, K ⊆ interior (c i).side)
    (hprod : ∀ i, (regionCobordism (c i) (c (i + 1)) (hsub i) (hc i)).IsProduct) :
    ∃ Φ : W ≃ₘ^∞⟮closedModel (m + 2), (closedModel (m + 1)).prod 𝓘(ℝ, ℝ)⟯ (c 0).S × ℝ,
      Φ ⁻¹' (univ ×ˢ Ici 0) = (c 0).side := by
  choose G τ hG hτG hGτ hG0 hG1 hτ0 hτ1 hτ hlift using fun i =>
    exists_productCoordinates (c i) (c (i + 1)) (hsub i) (hc i) (hprod i)
  refine EndGlue.exists_diffeomorph_of_products (fun i => (c i).S) (fun i => (c i).map)
    (fun i => (c i).smooth) (fun i => (c i).side) (fun i => (c i).isClosed)
    (fun i => (c i).mem_side) (fun i => (c i).mem_interior_side)
    (fun i _ h h' => (c i).mem_level h h') hsub hc (fun x => ?_) (fun x => ?_) G τ hG hτG hGτ
    hG0 (fun i j hj => ?_) hτ0 (fun i j hj => ?_) hτ (fun i ε hε h => ?_)
    (fun i j hj ε hε h => ?_)
  · obtain ⟨i, hi⟩ := hexh {x} isCompact_singleton
    exact ⟨i, disjoint_singleton_left.1 hi⟩
  · obtain ⟨i, hi⟩ := hcoexh {x} isCompact_singleton
    exact ⟨i, interior_subset (singleton_subset_iff.1 hi)⟩
  · subst hj
    exact hG1 i
  · subst hj
    exact hτ1 i
  · obtain ⟨x, hx, hτf, hGx⟩ := hlift i ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (c i).map
      (univ ×ˢ Icc 0 ε) Prod.fst (c i).smooth.isLocalDiffeomorph.contMDiff.contMDiffOn
      (fun y hy => h y.1 y.2 hy.2)
    exact ⟨x, hx, hτf, fun p s hs => hGx (p, s) ⟨mem_univ _, hs⟩⟩
  · subst hj
    have d : ∀ q : (c (i + 1)).S, ∃ p : (c i).S,
        G i (p, τ i ((c (i + 1)).map (q, 0))) = (c (i + 1)).map (q, 0) := fun q =>
      (hGτ i _ (h q 0 ⟨neg_nonpos.2 hε.le, le_rfl⟩)).2
    choose d _ using d
    obtain ⟨x, hx, hτf, hGx⟩ := hlift i ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (c (i + 1)).map
      (univ ×ˢ Icc (-ε) 0) (fun y => d y.1)
      (c (i + 1)).smooth.isLocalDiffeomorph.contMDiff.contMDiffOn (fun y hy => h y.1 y.2 hy.2)
    exact ⟨x, hx, hτf, fun p s hs => hGx (p, s) ⟨mem_univ _, hs⟩⟩

end Cobordism

end

end Novikov.EndCollar
