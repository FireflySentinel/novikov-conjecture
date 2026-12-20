module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

noncomputable section

open Set Function Module
open scoped ContDiff Topology Manifold

namespace Novikov

structure RegularSection (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (n k : ℕ) where
  domain : Set E
  isOpen_domain : IsOpen domain
  projection : E → V →L[ℝ] V
  vector : E → V
  contDiffOn_projection : ContDiffOn ℝ ∞ projection domain
  contDiffOn_vector : ContDiffOn ℝ ∞ vector domain
  projection_idem : ∀ x ∈ domain, (projection x).comp (projection x) = projection x
  finrank_range : ∀ x ∈ domain, finrank ℝ (LinearMap.range (projection x : V →ₗ[ℝ] V)) = k
  finrank_domain : finrank ℝ E = n + k
  regular : ∀ x ∈ domain, projection x (vector x) = 0 → ∀ y, projection x y = y →
    ∃ h, fderiv ℝ (fun z => projection z (vector z)) x h = y

namespace RegularSection

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n k : ℕ}
  (S : RegularSection E V n k)

def value (x : E) : V := S.projection x (S.vector x)

abbrev ZeroSet := {x : E // x ∈ S.domain ∧ S.value x = 0}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem contDiffOn_value : ContDiffOn ℝ ∞ S.value S.domain :=
  S.contDiffOn_projection.clm_apply S.contDiffOn_vector

def fibre (z : S.ZeroSet) : Submodule ℝ V := LinearMap.range (S.projection z.1 : V →ₗ[ℝ] V)

def fibreMap (z : S.ZeroSet) : V →L[ℝ] S.fibre z :=
  (S.projection z.1).codRestrict (S.fibre z) (fun v => LinearMap.mem_range_self _ v)

def coordinate (z : S.ZeroSet) (x : E) : S.fibre z := S.fibreMap z (S.value x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem contDiffOn_coordinate (z : S.ZeroSet) : ContDiffOn ℝ ∞ (S.coordinate z) S.domain :=
  (S.fibreMap z).contDiff.comp_contDiffOn S.contDiffOn_value

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem differentiableAt_value {x : E} (hx : x ∈ S.domain) : DifferentiableAt ℝ S.value x :=
  (S.contDiffOn_value.contDiffAt (S.isOpen_domain.mem_nhds hx)).differentiableAt (by simp)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem fderiv_coordinate_surjective (z : S.ZeroSet) :
    Surjective (fderiv ℝ (S.coordinate z) z.1) := by
  intro y
  obtain ⟨v, hv⟩ := y.2
  have hidem (u : V) : S.projection z.1 (S.projection z.1 u) = S.projection z.1 u :=
    DFunLike.congr_fun (S.projection_idem z.1 z.2.1) u
  have hy : S.projection z.1 y.1 = y.1 := by
    rw [← hv]
    exact hidem v
  obtain ⟨h, hh⟩ := S.regular z.1 z.2.1 z.2.2 y.1 hy
  refine ⟨h, Subtype.ext ?_⟩
  have hd : HasFDerivAt (S.coordinate z) ((S.fibreMap z).comp (fderiv ℝ S.value z.1)) z.1 :=
    (S.fibreMap z).hasFDerivAt.comp z.1 (S.differentiableAt_value z.2.1).hasFDerivAt
  rw [hd.fderiv]
  change S.projection z.1 (fderiv ℝ S.value z.1 h) = y.1
  rw [show fderiv ℝ S.value z.1 h = y.1 from hh, hy]

theorem exists_complement (z : S.ZeroSet) :
    ∃ T : E →L[ℝ] (Fin n → ℝ), Bijective ((fderiv ℝ (S.coordinate z) z.1).prod T) := by
  let D : E →ₗ[ℝ] S.fibre z := fderiv ℝ (S.coordinate z) z.1
  have hD : Surjective D := S.fderiv_coordinate_surjective z
  have hW : finrank ℝ (S.fibre z) = k := S.finrank_range z.1 z.2.1
  have hsum := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hD, finrank_top, hW, S.finrank_domain] at hsum
  have hK : finrank ℝ (LinearMap.ker D) = finrank ℝ (Fin n → ℝ) := by
    rw [finrank_fin_fun]
    omega
  obtain ⟨q, hq⟩ := (LinearMap.ker D).subtype.exists_leftInverse_of_injective (LinearMap.ker D).ker_subtype
  let e : LinearMap.ker D ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofFinrankEq _ _ hK
  let T : E →L[ℝ] (Fin n → ℝ) := (e.toLinearMap.comp q).toContinuousLinearMap
  have hinj : Injective ((fderiv ℝ (S.coordinate z) z.1).prod T) := by
    refine (injective_iff_map_eq_zero _).mpr fun h hh => ?_
    have h₁ : D h = 0 := congrArg Prod.fst hh
    have h₂ : e (q h) = 0 := congrArg Prod.snd hh
    have h₃ : q h = 0 := e.injective (h₂.trans e.map_zero.symm)
    have h₄ : q h = ⟨h, h₁⟩ := DFunLike.congr_fun hq ⟨h, h₁⟩
    exact congrArg Subtype.val (h₄.symm.trans h₃)
  refine ⟨T, hinj, ?_⟩
  have hdim : finrank ℝ E = finrank ℝ (S.fibre z × (Fin n → ℝ)) := by
    rw [finrank_prod, hW, finrank_fin_fun, S.finrank_domain, add_comm]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((fderiv ℝ (S.coordinate z) z.1).prod T : E →ₗ[ℝ] S.fibre z × (Fin n → ℝ))) hdim).mp hinj

def complement (z : S.ZeroSet) : E →L[ℝ] (Fin n → ℝ) := (S.exists_complement z).choose

def chartMap (z : S.ZeroSet) (x : E) : S.fibre z × (Fin n → ℝ) :=
  (S.coordinate z x, S.complement z (x - z.1))

theorem contDiffOn_chartMap (z : S.ZeroSet) : ContDiffOn ℝ ∞ (S.chartMap z) S.domain :=
  (S.contDiffOn_coordinate z).prodMk
    ((S.complement z).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn

theorem hasFDerivAt_chartMap (z : S.ZeroSet) {x : E} (hx : x ∈ S.domain) :
    HasFDerivAt (S.chartMap z) ((fderiv ℝ (S.coordinate z) x).prod (S.complement z)) x := by
  have h₁ : HasFDerivAt (S.coordinate z) (fderiv ℝ (S.coordinate z) x) x :=
    (((S.contDiffOn_coordinate z).contDiffAt (S.isOpen_domain.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt (fun y => S.complement z (y - z.1)) (S.complement z) x :=
    (S.complement z).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z.1)
  exact h₁.prodMk h₂

def centerEquiv (z : S.ZeroSet) : E ≃L[ℝ] S.fibre z × (Fin n → ℝ) :=
  (LinearEquiv.ofBijective
    ((fderiv ℝ (S.coordinate z) z.1).prod (S.complement z) : E →ₗ[ℝ] S.fibre z × (Fin n → ℝ))
    (S.exists_complement z).choose_spec).toContinuousLinearEquiv

def good (z : S.ZeroSet) : Set E :=
  (S.domain ∩ (fun x => ‖S.projection x - S.projection z.1‖) ⁻¹' Iio 1) ∩
    fderiv ℝ (S.chartMap z) ⁻¹' range ((↑) : (E ≃L[ℝ] S.fibre z × (Fin n → ℝ)) → E →L[ℝ] S.fibre z × (Fin n → ℝ))

theorem isOpen_good (z : S.ZeroSet) : IsOpen (S.good z) := by
  have h₁ : IsOpen (S.domain ∩ (fun x => ‖S.projection x - S.projection z.1‖) ⁻¹' Iio 1) :=
    ((S.contDiffOn_projection.continuousOn.sub continuousOn_const).norm).isOpen_inter_preimage
      S.isOpen_domain isOpen_Iio
  have h₂ : ContinuousOn (fderiv ℝ (S.chartMap z)) S.domain :=
    (S.contDiffOn_chartMap z).continuousOn_fderiv_of_isOpen S.isOpen_domain (by exact_mod_cast le_top)
  exact (h₂.mono inter_subset_left).isOpen_inter_preimage h₁ ContinuousLinearEquiv.isOpen

theorem mem_good_self (z : S.ZeroSet) : z.1 ∈ S.good z := by
  refine ⟨⟨z.2.1, ?_⟩, S.centerEquiv z, ?_⟩
  · simp
  · exact (S.hasFDerivAt_chartMap z z.2.1).fderiv.symm

theorem contDiffAt_chartMap_self (z : S.ZeroSet) : ContDiffAt ℝ ∞ (S.chartMap z) z.1 :=
  (S.contDiffOn_chartMap z).contDiffAt (S.isOpen_domain.mem_nhds z.2.1)

def localChart (z : S.ZeroSet) : OpenPartialHomeomorph E (S.fibre z × (Fin n → ℝ)) :=
  ((S.contDiffAt_chartMap_self z).toOpenPartialHomeomorph (S.chartMap z)
    (f' := S.centerEquiv z) (S.hasFDerivAt_chartMap z z.2.1) (by simp)).restrOpen
      (S.good z) (S.isOpen_good z)

theorem localChart_coe (z : S.ZeroSet) : ⇑(S.localChart z) = S.chartMap z := rfl

theorem localChart_source_subset (z : S.ZeroSet) : (S.localChart z).source ⊆ S.good z :=
  fun _ hx => hx.2

theorem mem_localChart_source (z : S.ZeroSet) : z.1 ∈ (S.localChart z).source :=
  ⟨(S.contDiffAt_chartMap_self z).mem_toOpenPartialHomeomorph_source
    (f' := S.centerEquiv z) (S.hasFDerivAt_chartMap z z.2.1) (by simp), S.mem_good_self z⟩

theorem symm_zero_mem (z : S.ZeroSet) {u : Fin n → ℝ}
    (hu : ((0 : S.fibre z), u) ∈ (S.localChart z).target) :
    (S.localChart z).symm (0, u) ∈ S.domain ∧ S.value ((S.localChart z).symm (0, u)) = 0 := by
  let x := (S.localChart z).symm (0, u)
  have hx : x ∈ S.good z := S.localChart_source_subset z ((S.localChart z).map_target hu)
  have hchart : S.chartMap z x = (0, u) := (S.localChart z).right_inv hu
  refine ⟨hx.1.1, ?_⟩
  have h₁ : S.projection z.1 (S.value x) = 0 := congrArg (fun p => (p.1 : V)) hchart
  have h₂ : S.projection x (S.value x) = S.value x :=
    DFunLike.congr_fun (S.projection_idem x hx.1.1) (S.vector x)
  have h₃ : (S.projection x - S.projection z.1) (S.value x) = S.value x := by
    change S.projection x (S.value x) - S.projection z.1 (S.value x) = S.value x
    rw [h₁, h₂, sub_zero]
  have h₄ : ‖S.value x‖ ≤ ‖S.projection x - S.projection z.1‖ * ‖S.value x‖ := by
    conv_lhs => rw [← h₃]
    exact (S.projection x - S.projection z.1).le_opNorm _
  have h₅ : ‖S.projection x - S.projection z.1‖ < 1 := hx.1.2
  have h₆ : ‖S.value x‖ = 0 := by
    by_contra h
    have h₇ := mul_lt_mul_of_pos_right h₅ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
    rw [one_mul] at h₇
    exact absurd (h₄.trans_lt h₇) (lt_irrefl _)
  exact norm_eq_zero.mp h₆

theorem chartMap_of_zero (z : S.ZeroSet) (y : S.ZeroSet) :
    S.chartMap z y.1 = (0, (S.chartMap z y.1).2) := by
  refine Prod.ext ?_ rfl
  change S.fibreMap z (S.value y.1) = 0
  rw [y.2.2, map_zero]

def zeroChart (z : S.ZeroSet) : OpenPartialHomeomorph S.ZeroSet (Fin n → ℝ) := by
  classical
  exact
    { toFun := fun y => (S.chartMap z y.1).2
      invFun := fun u => if h : ((0 : S.fibre z), u) ∈ (S.localChart z).target then
        ⟨(S.localChart z).symm (0, u), S.symm_zero_mem z h⟩ else z
      source := Subtype.val ⁻¹' (S.localChart z).source
      target := (fun u => ((0 : S.fibre z), u)) ⁻¹' (S.localChart z).target
      map_source' := fun y hy => by
        change ((0 : S.fibre z), (S.chartMap z y.1).2) ∈ (S.localChart z).target
        rw [← S.chartMap_of_zero z y]
        exact (S.localChart z).map_source hy
      map_target' := fun u hu => by
        change (((if h : ((0 : S.fibre z), u) ∈ (S.localChart z).target then
          (⟨(S.localChart z).symm (0, u), S.symm_zero_mem z h⟩ : S.ZeroSet) else z) : S.ZeroSet) : E) ∈
            (S.localChart z).source
        rw [dite_eq_left (show ((0 : S.fibre z), u) ∈ (S.localChart z).target from hu)]
        exact (S.localChart z).map_target hu
      left_inv' := fun y hy => by
        have h : ((0 : S.fibre z), (S.chartMap z y.1).2) ∈ (S.localChart z).target := by
          rw [← S.chartMap_of_zero z y]
          exact (S.localChart z).map_source hy
        rw [dite_eq_left h]
        apply Subtype.ext
        change (S.localChart z).symm (0, (S.chartMap z y.1).2) = y.1
        rw [← S.chartMap_of_zero z y]
        exact (S.localChart z).left_inv hy
      right_inv' := fun u hu => by
        rw [dite_eq_left (show ((0 : S.fibre z), u) ∈ (S.localChart z).target from hu)]
        exact congrArg Prod.snd ((S.localChart z).right_inv hu)
      open_source := (S.localChart z).open_source.preimage continuous_subtype_val
      open_target := (S.localChart z).open_target.preimage (Continuous.prodMk_right _)
      continuousOn_toFun := by
        refine continuous_snd.comp_continuousOn ?_
        exact (S.localChart z).continuousOn.comp continuous_subtype_val.continuousOn (fun y hy => hy)
      continuousOn_invFun := by
        refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
        refine ((S.localChart z).continuousOn_symm.comp
          (Continuous.prodMk_right (0 : S.fibre z)).continuousOn (fun u hu => hu)).congr ?_
        intro u hu
        change (((if h : ((0 : S.fibre z), u) ∈ (S.localChart z).target then
          (⟨(S.localChart z).symm (0, u), S.symm_zero_mem z h⟩ : S.ZeroSet) else z) : S.ZeroSet) : E) =
            (S.localChart z).symm (0, u)
        rw [dite_eq_left (show ((0 : S.fibre z), u) ∈ (S.localChart z).target from hu)] }

instance chartedSpace : ChartedSpace (Fin n → ℝ) S.ZeroSet where
  atlas := range S.zeroChart
  chartAt := S.zeroChart
  mem_chart_source z := S.mem_localChart_source z
  chart_mem_atlas z := mem_range_self z

theorem contDiffAt_localChart_symm (z : S.ZeroSet) {p : S.fibre z × (Fin n → ℝ)}
    (hp : p ∈ (S.localChart z).target) : ContDiffAt ℝ ∞ (S.localChart z).symm p := by
  have hx : (S.localChart z).symm p ∈ S.good z :=
    S.localChart_source_subset z ((S.localChart z).map_target hp)
  obtain ⟨e, he⟩ := hx.2
  refine (S.localChart z).contDiffAt_symm (f₀' := e) hp ?_ ?_
  · rw [he]
    exact (S.hasFDerivAt_chartMap z hx.1.1).differentiableAt.hasFDerivAt
  · exact (S.contDiffOn_chartMap z).contDiffAt (S.isOpen_domain.mem_nhds hx.1.1)

instance isManifold : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ S.ZeroSet := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, Fin n → ℝ) ∞ S.ZeroSet ?_
  rintro _ _ ⟨z, rfl⟩ ⟨w, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id,
    preimage_id_eq, id_eq, range_id, inter_univ]
  intro u hu
  have hu₁ : ((0 : S.fibre z), u) ∈ (S.localChart z).target := hu.1
  have hu₂ : ((S.zeroChart z).symm u).1 ∈ (S.localChart w).source := hu.2
  have hsymm : ∀ v, ((0 : S.fibre z), v) ∈ (S.localChart z).target →
      ((S.zeroChart z).symm v).1 = (S.localChart z).symm (0, v) := by
    intro v hv
    classical
    change (((if h : ((0 : S.fibre z), v) ∈ (S.localChart z).target then
      (⟨(S.localChart z).symm (0, v), S.symm_zero_mem z h⟩ : S.ZeroSet) else z) : S.ZeroSet) : E) = _
    rw [dite_eq_left hv]
  have hinner : ContDiffAt ℝ ∞ (fun v => (S.localChart z).symm (0, v)) u :=
    (S.contDiffAt_localChart_symm z hu₁).comp u (contDiffAt_const.prodMk contDiffAt_id)
  have hx : (S.localChart z).symm (0, u) ∈ S.domain := (S.symm_zero_mem z hu₁).1
  have houter : ContDiffAt ℝ ∞ (fun x => (S.chartMap w x).2) ((S.localChart z).symm (0, u)) :=
    ((S.contDiffOn_chartMap w).contDiffAt (S.isOpen_domain.mem_nhds hx)).snd
  refine ((houter.comp u hinner).congr_of_eventuallyEq ?_).contDiffWithinAt
  have hev : ∀ᶠ v in 𝓝 u, ((0 : S.fibre z), v) ∈ (S.localChart z).target :=
    ((S.localChart z).open_target.preimage (Continuous.prodMk_right _)).mem_nhds hu₁
  filter_upwards [hev] with v hv
  change (S.chartMap w ((S.zeroChart z).symm v).1).2 = (S.chartMap w ((S.localChart z).symm (0, v))).2
  rw [hsymm v hv]

theorem contMDiff_val : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) ∞ (Subtype.val : S.ZeroSet → E) := by
  classical
  intro z
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  refine ContDiffAt.contDiffWithinAt ?_
  change ContDiffAt ℝ ∞ (fun u => ((S.zeroChart z).symm u).1) (S.zeroChart z z)
  have hz : z ∈ (S.zeroChart z).source := S.mem_localChart_source z
  have h₀ : S.zeroChart z z ∈ (S.zeroChart z).target := (S.zeroChart z).map_source hz
  have h₁ : ((0 : S.fibre z), S.zeroChart z z) ∈ (S.localChart z).target := h₀
  have h₂ : ContDiffAt ℝ ∞ (fun u => (S.localChart z).symm (0, u)) (S.zeroChart z z) :=
    (S.contDiffAt_localChart_symm z h₁).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  refine h₂.congr_of_eventuallyEq ?_
  filter_upwards [(S.zeroChart z).open_target.mem_nhds h₀] with u hu
  have hu' : ((0 : S.fibre z), u) ∈ (S.localChart z).target := hu
  change (((if h : ((0 : S.fibre z), u) ∈ (S.localChart z).target then
    (⟨(S.localChart z).symm (0, u), S.symm_zero_mem z h⟩ : S.ZeroSet) else z) : S.ZeroSet) : E) =
      (S.localChart z).symm (0, u)
  rw [dite_eq_left hu']

theorem contMDiffAt_of_val {F H Q : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace Q] [ChartedSpace H Q]
    {g : Q → S.ZeroSet} {x : Q} (hg : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y => (g y).1) x) :
    ContMDiffAt I 𝓘(ℝ, Fin n → ℝ) ∞ g x := by
  have hc : ContinuousAt g x :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hg.continuousAt
  rw [contMDiffAt_iff_target]
  refine ⟨hc, ?_⟩
  have h : ContDiffAt ℝ ∞ (fun y => (S.chartMap (g x) y).2) (g x).1 :=
    ((S.contDiffOn_chartMap (g x)).contDiffAt
      (S.isOpen_domain.mem_nhds (g x).2.1)).snd
  exact h.contMDiffAt.comp x (f := fun y => (g y).1) hg

end RegularSection

end Novikov
