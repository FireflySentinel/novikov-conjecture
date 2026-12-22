module

public import Novikov.TopologicalPontryagin
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric
open scoped ContDiff

namespace Novikov.StableSmoothing

abbrev Coords (n : ℕ) := Fin n → ℝ

def appendCoords (d n : ℕ) : (Coords d × Coords n) ≃L[ℝ] Coords (d+n) :=
  ((LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin n) ℝ ℝ).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)).toContinuousLinearEquiv

theorem appendCoords_symm_snd (d n : ℕ) (x : Coords (d+n)) (i : Fin n) :
    ((appendCoords d n).symm x).2 i = x (finSumFinEquiv (.inr i)) :=
  rfl

theorem norm_appendCoords_symm_snd (d n : ℕ) (x : Coords (d+n)) :
    ‖((appendCoords d n).symm x).2‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => by
    rw [appendCoords_symm_snd]
    exact norm_le_pi_norm x _

structure StraighteningData (n d : ℕ) where
  chart : OpenPartialHomeomorph (Coords n × Coords d) (Coords (d+n))
  zero_mem : ∀ p, (p,0) ∈ chart.source
  cut : Coords n → ℝ
  contDiff_cut : ContDiff ℝ ∞ cut
  cut_mem : ∀ p, cut p ∈ Icc (0:ℝ) 1
  domain : Set (Coords n × Coords d)
  isOpen_domain : IsOpen domain
  zero_mem_domain : ∀ p ∈ tsupport cut, (p,0) ∈ domain
  smoothChart : Coords n × Coords d → Coords (d+n)
  contDiffOn_smoothChart : ContDiffOn ℝ ∞ smoothChart domain
  center : Coords n → Coords (d+n)
  contDiff_center : ContDiff ℝ ∞ center
  center_eventually : ∀ p ∈ tsupport cut, center =ᶠ[𝓝 p] fun q => smoothChart (q,0)
  chart_zero : ∀ p ∈ tsupport cut, chart (p,0) = center p
  injective_tangent : ∀ p ∈ tsupport cut, Injective fun x : Coords (d+n) =>
    fderiv ℝ smoothChart (p,0) (-((appendCoords d n).symm x).2,((appendCoords d n).symm x).1)
  fiber : Coords n × Coords d → Coords d
  fiberDomain : Set (Coords n × Coords d)
  isOpen_fiberDomain : IsOpen fiberDomain
  zero_mem_fiberDomain : ∀ p ∈ interior (cut ⁻¹' {1}), (p,0) ∈ fiberDomain
  continuousOn_fiber : ContinuousOn fiber fiberDomain
  fiber_zero : ∀ p, (p,(0:Coords d)) ∈ fiberDomain → fiber (p,0) = 0
  fiber_spec : ∀ z ∈ fiberDomain, z ∈ chart.source ∧ (z.1,fiber z) ∈ domain ∧
    chart z = smoothChart (z.1,fiber z)

namespace StraighteningData

variable {n d : ℕ} (D : StraighteningData n d)

def tangentInput (d n : ℕ) : Coords (d+n) →L[ℝ] Coords n × Coords d :=
  (-((ContinuousLinearMap.snd ℝ (Coords d) (Coords n)).comp
      ((appendCoords d n).symm : Coords (d+n) →L[ℝ] Coords d × Coords n))).prod
    ((ContinuousLinearMap.fst ℝ (Coords d) (Coords n)).comp
      ((appendCoords d n).symm : Coords (d+n) →L[ℝ] Coords d × Coords n))

def tangent (p : Coords n) : Coords (d+n) →L[ℝ] Coords (d+n) :=
  (fderiv ℝ D.smoothChart (p,0)).comp (tangentInput d n)

def cotangent (p : Coords n) : Coords (d+n) →L[ℝ] Coords (d+n) := Ring.inverse (D.tangent p)

theorem isUnit_tangent {p : Coords n} (hp : p ∈ tsupport D.cut) : IsUnit (D.tangent p) := by
  have hi : Injective (D.tangent p).toLinearMap := D.injective_tangent p hp
  let e := (LinearEquiv.ofInjectiveEndo (D.tangent p).toLinearMap hi).toContinuousLinearEquiv
  have h : D.tangent p = (e : Coords (d+n) →L[ℝ] Coords (d+n)) :=
    ContinuousLinearMap.ext fun x => rfl
  rw [h]
  exact ⟨⟨e,e.symm,ContinuousLinearMap.ext e.apply_symm_apply,
    ContinuousLinearMap.ext e.symm_apply_apply⟩,rfl⟩

theorem tangent_cotangent {p : Coords n} (hp : p ∈ tsupport D.cut) (x : Coords (d+n)) :
    D.tangent p (D.cotangent p x) = x :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel _ (D.isUnit_tangent hp)) x

theorem cotangent_tangent {p : Coords n} (hp : p ∈ tsupport D.cut) (x : Coords (d+n)) :
    D.cotangent p (D.tangent p x) = x :=
  DFunLike.congr_fun (Ring.inverse_mul_cancel _ (D.isUnit_tangent hp)) x

theorem contDiffAt_smoothChart_zero {p : Coords n} (hp : p ∈ tsupport D.cut) :
    ContDiffAt ℝ ∞ D.smoothChart (p,0) :=
  D.contDiffOn_smoothChart.contDiffAt (D.isOpen_domain.mem_nhds (D.zero_mem_domain p hp))

theorem contDiffAt_tangent {p : Coords n} (hp : p ∈ tsupport D.cut) :
    ContDiffAt ℝ ∞ D.tangent p := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ D.smoothChart) (p,0) :=
    (D.contDiffAt_smoothChart_zero hp).fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun q : Coords n => fderiv ℝ D.smoothChart (q,0)) p :=
    h1.comp p (contDiffAt_id.prodMk contDiffAt_const)
  exact h2.clm_comp contDiffAt_const

theorem cut_eventually_zero {p : Coords n} (hp : p ∉ tsupport D.cut) : D.cut =ᶠ[𝓝 p] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp hp

theorem contDiff_cotangent : ContDiff ℝ ∞ fun p => D.cut p • D.cotangent p := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hp : p ∈ tsupport D.cut
  · obtain ⟨u,hu⟩ := D.isUnit_tangent hp
    have h1 : ContDiffAt ℝ ∞ Ring.inverse (D.tangent p) := by
      rw [←hu]
      exact contDiffAt_ringInverse ℝ u
    exact D.contDiff_cut.contDiffAt.smul (h1.comp p (D.contDiffAt_tangent hp))
  · refine (contDiffAt_const (c := (0 : Coords (d+n) →L[ℝ] Coords (d+n)))).congr_of_eventuallyEq ?_
    filter_upwards [D.cut_eventually_zero hp] with q hq
    rw [hq]
    exact zero_smul _ _

abbrev ModelSource (n d : ℕ) := Coords n × (Coords (d+n) × Coords (d+n))

abbrev ModelTarget (n d : ℕ) := Coords (d+n) × Coords n × Coords (d+n)

def increment (z : Coords n × Coords d) : Coords (d+n) :=
  D.cut z.1 • (D.smoothChart z - D.smoothChart (z.1,0))

def model (z : ModelSource n d) : ModelTarget n d :=
  (D.center z.1 + D.increment (z.1,((appendCoords d n).symm z.2.1).1) +
      (D.cut z.1 ^ 2 - 1) • z.2.2,
    z.1 + D.cut z.1 • ((appendCoords d n).symm z.2.1).2,
    z.2.1 + D.cut z.1 • D.cotangent z.1 z.2.2)

def modelDomain : Set (ModelSource n d) :=
  {z | z.1 ∈ tsupport D.cut → (z.1,((appendCoords d n).symm z.2.1).1) ∈ D.domain}

theorem isOpen_modelDomain : IsOpen D.modelDomain := by
  have h : D.modelDomain = (Prod.fst ⁻¹' (tsupport D.cut)ᶜ) ∪
      (fun z : ModelSource n d => (z.1,((appendCoords d n).symm z.2.1).1)) ⁻¹' D.domain := by
    ext z
    exact imp_iff_not_or
  rw [h]
  exact ((isClosed_tsupport _).isOpen_compl.preimage continuous_fst).union
    (D.isOpen_domain.preimage (continuous_fst.prodMk
      (((appendCoords d n).symm.continuous.comp (continuous_fst.comp continuous_snd)).fst)))

theorem zero_mem_modelDomain (p : Coords n) : ((p,0) : ModelSource n d) ∈ D.modelDomain :=
  fun hp => by
    change (p,((appendCoords d n).symm (0 : Coords (d+n))).1) ∈ D.domain
    rw [map_zero]
    exact D.zero_mem_domain p hp

theorem contDiffAt_increment {z : Coords n × Coords d} (h : z.1 ∈ tsupport D.cut → z ∈ D.domain) :
    ContDiffAt ℝ ∞ D.increment z := by
  by_cases hp : z.1 ∈ tsupport D.cut
  · have h1 : ContDiffAt ℝ ∞ D.smoothChart z :=
      D.contDiffOn_smoothChart.contDiffAt (D.isOpen_domain.mem_nhds (h hp))
    have h2 : ContDiffAt ℝ ∞ (fun w : Coords n × Coords d => D.smoothChart (w.1,0)) z :=
      (D.contDiffAt_smoothChart_zero hp).comp z (contDiffAt_fst.prodMk contDiffAt_const)
    exact (D.contDiff_cut.contDiffAt.comp z contDiffAt_fst).smul (h1.sub h2)
  · refine (contDiffAt_const (c := (0 : Coords (d+n)))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (D.cut_eventually_zero hp)] with w hw
    change D.cut w.1 • _ = 0
    rw [hw]
    exact zero_smul _ _

theorem contDiffAt_model {z : ModelSource n d} (hz : z ∈ D.modelDomain) :
    ContDiffAt ℝ ∞ D.model z := by
  have hx : ContDiffAt ℝ ∞ (fun w : ModelSource n d => (appendCoords d n).symm w.2.1) z :=
    (appendCoords d n).symm.contDiff.contDiffAt.comp z (contDiffAt_fst.comp z contDiffAt_snd)
  have h1 : ContDiffAt ℝ ∞ (fun w : ModelSource n d => w.1) z := contDiffAt_fst
  have hc : ContDiffAt ℝ ∞ (fun w : ModelSource n d => D.cut w.1) z :=
    D.contDiff_cut.contDiffAt.comp z h1
  have hy : ContDiffAt ℝ ∞ (fun w : ModelSource n d => w.2.2) z :=
    contDiffAt_snd.comp z contDiffAt_snd
  have hinc : ContDiffAt ℝ ∞
      (fun w : ModelSource n d => D.increment (w.1,((appendCoords d n).symm w.2.1).1)) z :=
    ContDiffAt.comp z (g := D.increment)
      (f := fun w : ModelSource n d => (w.1,((appendCoords d n).symm w.2.1).1))
      (D.contDiffAt_increment (z := (z.1,((appendCoords d n).symm z.2.1).1)) hz)
      (h1.prodMk (contDiffAt_fst.comp z hx))
  have hS : ContDiffAt ℝ ∞ (fun w : ModelSource n d => D.cut w.1 • D.cotangent w.1) z :=
    D.contDiff_cotangent.contDiffAt.comp z h1
  refine (((D.contDiff_center.contDiffAt.comp z h1).add hinc).add
    (((hc.pow 2).sub contDiffAt_const).smul hy)).prodMk
    ((h1.add (hc.smul (contDiffAt_snd.comp z hx))).prodMk ?_)
  exact (contDiffAt_fst.comp z contDiffAt_snd).add (hS.clm_apply hy)

def modelDerivative (p : Coords n) : ModelSource n d →L[ℝ] ModelTarget n d :=
  let δ : ModelSource n d →L[ℝ] Coords n := ContinuousLinearMap.fst ℝ _ _
  let x : ModelSource n d →L[ℝ] Coords (d+n) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let y : ModelSource n d →L[ℝ] Coords (d+n) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let v : ModelSource n d →L[ℝ] Coords d := (ContinuousLinearMap.fst ℝ _ _).comp
    (((appendCoords d n).symm : Coords (d+n) →L[ℝ] Coords d × Coords n).comp x)
  let b : ModelSource n d →L[ℝ] Coords n := (ContinuousLinearMap.snd ℝ _ _).comp
    (((appendCoords d n).symm : Coords (d+n) →L[ℝ] Coords d × Coords n).comp x)
  ((fderiv ℝ D.center p).comp δ +
      D.cut p • (fderiv ℝ D.smoothChart (p,0)).comp ((0 : ModelSource n d →L[ℝ] Coords n).prod v) +
      (D.cut p ^ 2 - 1) • y).prod
    ((δ + D.cut p • b).prod (x + (D.cut p • D.cotangent p).comp y))

theorem hasFDerivAt_increment (p : Coords n) :
    HasFDerivAt D.increment (D.cut p • (fderiv ℝ D.smoothChart (p,0)).comp
      ((0 : Coords n × Coords d →L[ℝ] Coords n).prod (ContinuousLinearMap.snd ℝ _ _))) (p,0) := by
  by_cases hp : p ∈ tsupport D.cut
  · have h1 : HasFDerivAt D.smoothChart (fderiv ℝ D.smoothChart (p,0)) (p,0) :=
      ((D.contDiffAt_smoothChart_zero hp).differentiableAt (by simp)).hasFDerivAt
    let i : Coords n × Coords d →L[ℝ] Coords n × Coords d :=
      (ContinuousLinearMap.fst ℝ _ _).prod 0
    have h2 : HasFDerivAt (fun w : Coords n × Coords d => D.smoothChart (w.1,0))
        ((fderiv ℝ D.smoothChart (p,0)).comp i) (p,0) :=
      HasFDerivAt.comp (p,0) (g := D.smoothChart) (f := i) h1 i.hasFDerivAt
    have hc : HasFDerivAt (fun w : Coords n × Coords d => D.cut w.1)
        ((fderiv ℝ D.cut p).comp (ContinuousLinearMap.fst ℝ _ _)) (p,0) :=
      HasFDerivAt.comp (p,0) (g := D.cut) (f := Prod.fst)
        (D.contDiff_cut.differentiable (by simp) p).hasFDerivAt hasFDerivAt_fst
    have h := hc.smul (h1.sub h2)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    change D.cut p • (fderiv ℝ D.smoothChart (p,0) w - fderiv ℝ D.smoothChart (p,0) (w.1,0)) +
      (fderiv ℝ D.cut p w.1) • (D.smoothChart (p,0) - D.smoothChart (p,0)) =
      D.cut p • fderiv ℝ D.smoothChart (p,0) (0,w.2)
    rw [sub_self,smul_zero,add_zero,←map_sub]
    congr 2
    exact Prod.ext (sub_self w.1) (sub_zero w.2)
  · have h0 : D.cut p = 0 := image_eq_zero_of_notMem_tsupport hp
    rw [h0,zero_smul]
    refine (hasFDerivAt_const (0 : Coords (d+n)) (p,(0 : Coords d))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (D.cut_eventually_zero hp)] with w hw
    change D.cut w.1 • _ = 0
    rw [hw]
    exact zero_smul _ _

theorem hasFDerivAt_model (p : Coords n) :
    HasFDerivAt D.model (D.modelDerivative p) (p,0) := by
  have h1 : HasFDerivAt (fun w : ModelSource n d => w.1) (ContinuousLinearMap.fst ℝ _ _) (p,0) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun w : ModelSource n d => w.2) (ContinuousLinearMap.snd ℝ _ _) (p,0) :=
    hasFDerivAt_snd
  have hx := h2.fst
  have hy := h2.snd
  have hA : HasFDerivAt (fun w : ModelSource n d => (appendCoords d n).symm w.2.1)
      (((appendCoords d n).symm : Coords (d+n) →L[ℝ] Coords d × Coords n).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ (Coords n) _))) (p,0) :=
    HasFDerivAt.comp (p,0) (g := (appendCoords d n).symm)
      (appendCoords d n).symm.hasFDerivAt hx
  have hA0 : (appendCoords d n).symm ((0 : Coords (d+n) × Coords (d+n)).1) = 0 := map_zero _
  have hv := hA.fst
  have hb := hA.snd
  have hc : HasFDerivAt (fun w : ModelSource n d => D.cut w.1)
      ((fderiv ℝ D.cut p).comp (ContinuousLinearMap.fst ℝ _ _)) (p,0) :=
    HasFDerivAt.comp (p,0) (g := D.cut) (f := Prod.fst)
      (D.contDiff_cut.differentiable (by simp) p).hasFDerivAt h1
  have hg : HasFDerivAt (fun w : ModelSource n d => D.center w.1)
      ((fderiv ℝ D.center p).comp (ContinuousLinearMap.fst ℝ _ _)) (p,0) :=
    HasFDerivAt.comp (p,0) (g := D.center) (f := Prod.fst)
      (D.contDiff_center.differentiable (by simp) p).hasFDerivAt h1
  have hinc : HasFDerivAt
      (fun w : ModelSource n d => D.increment (w.1,((appendCoords d n).symm w.2.1).1))
      ((D.cut p • (fderiv ℝ D.smoothChart (p,0)).comp
        ((0 : Coords n × Coords d →L[ℝ] Coords n).prod (ContinuousLinearMap.snd ℝ _ _))).comp
        ((ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp
          (((appendCoords d n).symm : Coords (d+n) →L[ℝ] Coords d × Coords n).comp
            ((ContinuousLinearMap.fst ℝ _ _).comp
              (ContinuousLinearMap.snd ℝ (Coords n) _)))))) (p,0) := by
    refine HasFDerivAt.comp (p,0) (g := D.increment)
      (f := fun w : ModelSource n d => (w.1,((appendCoords d n).symm w.2.1).1)) ?_ (h1.prodMk hv)
    have e : ((appendCoords d n).symm (0 : Coords (d+n))).1 = 0 := by rw [map_zero]; rfl
    change HasFDerivAt D.increment _ (p,((appendCoords d n).symm (0 : Coords (d+n))).1)
    rw [e]
    exact D.hasFDerivAt_increment p
  have hS : HasFDerivAt (fun w : ModelSource n d => D.cut w.1 • D.cotangent w.1)
      ((fderiv ℝ (fun q => D.cut q • D.cotangent q) p).comp (ContinuousLinearMap.fst ℝ _ _))
      (p,0) :=
    HasFDerivAt.comp (p,0) (g := fun q => D.cut q • D.cotangent q) (f := Prod.fst)
      (D.contDiff_cotangent.differentiable (by simp) p).hasFDerivAt h1
  have h := ((hg.add hinc).add (((hc.pow 2).sub_const 1).smul hy)).prodMk
    ((h1.add (hc.smul hb)).prodMk (hx.add (hS.clm_apply hy)))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  have z1 : (appendCoords d n).symm (0 : Coords (d+n)) = 0 := map_zero _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [modelDerivative]
  · simp [modelDerivative,z1]
  · simp [modelDerivative]

theorem injective_modelDerivative (p : Coords n) : Injective (D.modelDerivative p) := by
  refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
  obtain ⟨δ,x,y⟩ := w
  set v := ((appendCoords d n).symm x).1 with hv
  set b := ((appendCoords d n).symm x).2 with hb
  have h1 : fderiv ℝ D.center p δ + D.cut p • fderiv ℝ D.smoothChart (p,0) (0,v) +
      (D.cut p ^ 2 - 1) • y = 0 := congrArg Prod.fst hw
  have h2 : δ + D.cut p • b = 0 := congrArg (fun q => q.2.1) hw
  have h3 : x + D.cut p • D.cotangent p y = 0 := congrArg (fun q => q.2.2) hw
  have key : y = 0 ∧ x = 0 := by
    by_cases hc : D.cut p = 0
    · rw [hc,zero_smul,add_zero] at h3
      rw [hc,zero_smul,add_zero] at h2
      rw [hc,zero_smul,add_zero,h2,map_zero,zero_add] at h1
      refine ⟨?_,h3⟩
      have h4 : (0:ℝ) ^ 2 - 1 = -1 := by norm_num
      rw [h4,neg_smul,one_smul,neg_eq_zero] at h1
      exact h1
    · have hp : p ∈ tsupport D.cut := subset_tsupport _ hc
      have hg : fderiv ℝ D.center p =
          (fderiv ℝ D.smoothChart (p,0)).comp ((ContinuousLinearMap.id ℝ _).prod 0) := by
        rw [(D.center_eventually p hp).fderiv_eq]
        exact (HasFDerivAt.comp p (g := D.smoothChart) (f := fun q : Coords n => (q,(0:Coords d)))
          ((D.contDiffAt_smoothChart_zero hp).differentiableAt (by simp)).hasFDerivAt
          ((hasFDerivAt_id p).prodMk (hasFDerivAt_const 0 p))).fderiv
      have hδ : δ = -(D.cut p • b) := eq_neg_of_add_eq_zero_left h2
      have hx : x = -(D.cut p • D.cotangent p y) := eq_neg_of_add_eq_zero_left h3
      have hT : D.tangent p x = fderiv ℝ D.smoothChart (p,0) (-b,v) := rfl
      have h4 : fderiv ℝ D.center p δ + D.cut p • fderiv ℝ D.smoothChart (p,0) (0,v) =
          D.cut p • D.tangent p x := by
        rw [hg,hT,ContinuousLinearMap.comp_apply,←map_smul,←map_smul,←map_add]
        congr 1
        rw [hδ]
        refine Prod.ext ?_ ?_
        · change -(D.cut p • b) + D.cut p • (0 : Coords n) = D.cut p • -b
          rw [smul_zero,add_zero,smul_neg]
        · change (0 : Coords d) + D.cut p • v = D.cut p • v
          rw [zero_add]
      have h5 : D.tangent p x = -(D.cut p • y) := by
        rw [hx,map_neg,map_smul,D.tangent_cotangent hp]
      rw [h4,h5] at h1
      have h6 : y = 0 := by
        have h7 : D.cut p • -(D.cut p • y) + (D.cut p ^ 2 - 1) • y = -y := by module
        rw [h7,neg_eq_zero] at h1
        exact h1
      refine ⟨h6,?_⟩
      rw [hx,h6,map_zero,smul_zero,neg_zero]
  obtain ⟨hy,hx⟩ := key
  have hb0 : b = 0 := by
    rw [hb,hx,map_zero]
    rfl
  have hδ : δ = 0 := by rwa [hb0,smul_zero,add_zero] at h2
  rw [hδ,hx,hy]
  rfl

def regularDomain : Set (ModelSource n d) :=
  {z | z ∈ D.modelDomain ∧ Injective (fderiv ℝ D.model z)}

theorem zero_mem_regularDomain (p : Coords n) : ((p,0) : ModelSource n d) ∈ D.regularDomain := by
  refine ⟨D.zero_mem_modelDomain p,?_⟩
  rw [(D.hasFDerivAt_model p).fderiv]
  exact D.injective_modelDerivative p

theorem isOpen_regularDomain : IsOpen D.regularDomain := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have hc : ContinuousAt (fderiv ℝ D.model) z :=
    ((D.contDiffAt_model hz.1).fderiv_right (m := ∞) (by simp)).continuousAt
  have ho : IsOpen {L : ModelSource n d →L[ℝ] ModelTarget n d | Injective L} :=
    ContinuousLinearMap.isOpen_injective
  filter_upwards [D.isOpen_modelDomain.mem_nhds hz.1,hc.preimage_mem_nhds (ho.mem_nhds hz.2)]
    with w hw hi
  exact ⟨hw,hi⟩

theorem finrank_model : Module.finrank ℝ (ModelSource n d) = Module.finrank ℝ (ModelTarget n d) := by
  simp only [Module.finrank_prod,Module.finrank_fin_fun]
  omega

theorem hasStrictFDerivAt_model {z : ModelSource n d} (hz : z ∈ D.regularDomain) :
    ∃ e : ModelSource n d ≃L[ℝ] ModelTarget n d,
      HasStrictFDerivAt D.model (e : ModelSource n d →L[ℝ] ModelTarget n d) z := by
  let e := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ D.model z).toLinearMap hz.2
    finrank_model).toContinuousLinearEquiv
  refine ⟨e,?_⟩
  have h := (D.contDiffAt_model hz.1).hasStrictFDerivAt' (n := ∞)
    ((D.contDiffAt_model hz.1).differentiableAt (by simp)).hasFDerivAt (by simp)
  exact h.congr_fderiv (ContinuousLinearMap.ext fun w => rfl)

def radiusSet (p : Coords n) : Set ℝ :=
  {ρ | 0 ≤ ρ ∧ ρ ≤ 1 ∧ ball ((p,0) : ModelSource n d) ρ ⊆ D.regularDomain ∧
    InjOn D.model (ball (p,0) ρ)}

def radius (p : Coords n) : ℝ := sSup (D.radiusSet p)

theorem zero_mem_radiusSet (p : Coords n) : 0 ∈ D.radiusSet p := by
  refine ⟨le_rfl,zero_le_one,?_,?_⟩
  · rw [ball_zero]
    exact empty_subset _
  · rw [ball_zero]
    exact injOn_empty _

theorem bddAbove_radiusSet (p : Coords n) : BddAbove (D.radiusSet p) := ⟨1,fun _ h => h.2.1⟩

theorem radius_pos (p : Coords n) : 0 < D.radius p := by
  have hz := D.zero_mem_regularDomain p
  obtain ⟨e,he⟩ := D.hasStrictFDerivAt_model hz
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp
    (D.isOpen_regularDomain.inter (he.toOpenPartialHomeomorph D.model).open_source) (p,0)
    ⟨hz,he.mem_toOpenPartialHomeomorph_source⟩
  have h : min ε 1 ∈ D.radiusSet p := by
    refine ⟨(lt_min hε one_pos).le,min_le_right _ _,fun w hw => ?_,fun w hw w' hw' h => ?_⟩
    · exact (hsub (ball_subset_ball (min_le_left _ _) hw)).1
    · exact (he.toOpenPartialHomeomorph D.model).injOn
        (hsub (ball_subset_ball (min_le_left _ _) hw)).2
        (hsub (ball_subset_ball (min_le_left _ _) hw')).2 h
  exact lt_of_lt_of_le (lt_min hε one_pos) (le_csSup (D.bddAbove_radiusSet p) h)

theorem radius_le_add (p q : Coords n) : D.radius p ≤ D.radius q + dist p q := by
  refine csSup_le ⟨0,D.zero_mem_radiusSet p⟩ fun ρ hρ => ?_
  by_cases h : ρ ≤ dist p q
  · have h0 : 0 ≤ D.radius q := le_csSup (D.bddAbove_radiusSet q) (D.zero_mem_radiusSet q)
    linarith
  have hsub : ball ((q,0) : ModelSource n d) (ρ - dist p q) ⊆ ball (p,0) ρ := by
    refine ball_subset_ball' ?_
    have e : dist ((q,0) : ModelSource n d) (p,0) = dist p q := by
      rw [Prod.dist_eq,dist_self,dist_comm,max_eq_left dist_nonneg]
    linarith
  have hm : ρ - dist p q ∈ D.radiusSet q :=
    ⟨sub_nonneg.mpr (not_le.mp h).le,by
      have := dist_nonneg (x := p) (y := q)
      linarith [hρ.2.1],hsub.trans hρ.2.2.1,hρ.2.2.2.mono hsub⟩
  have := le_csSup (D.bddAbove_radiusSet q) hm
  change ρ - dist p q ≤ D.radius q at this
  linarith

theorem continuous_radius : Continuous D.radius :=
  (LipschitzWith.of_le_add fun p q => D.radius_le_add p q).continuous

def embeddingDomain : Set (ModelSource n d) := {z | ‖z.2‖ < D.radius z.1 / 8}

theorem isOpen_embeddingDomain : IsOpen D.embeddingDomain :=
  isOpen_lt (continuous_norm.comp continuous_snd)
    ((D.continuous_radius.comp continuous_fst).div_const 8)

theorem zero_mem_embeddingDomain (p : Coords n) : ((p,0) : ModelSource n d) ∈ D.embeddingDomain := by
  change ‖(0 : Coords (d+n) × Coords (d+n))‖ < D.radius p / 8
  rw [norm_zero]
  exact div_pos (D.radius_pos p) (by norm_num)

theorem mem_ball_of_model_eq {z w : ModelSource n d} (hz : z ∈ D.embeddingDomain)
    (hw : w ∈ D.embeddingDomain) (h : D.model z = D.model w) :
    z ∈ ball (z.1,0) (D.radius z.1 / 2) ∧ w ∈ ball (z.1,0) (D.radius z.1 / 2) := by
  have hr := D.radius_pos z.1
  have hz' : ‖z.2‖ < D.radius z.1 / 8 := hz
  have hw' : ‖w.2‖ < D.radius w.1 / 8 := hw
  have hb (u : ModelSource n d) :
      ‖D.cut u.1 • ((appendCoords d n).symm u.2.1).2‖ ≤ ‖u.2‖ := by
    rw [norm_smul,Real.norm_of_nonneg (D.cut_mem _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (D.cut_mem _).2).trans
      ((norm_appendCoords_symm_snd d n _).trans (norm_fst_le _))
  have h2 : z.1 + D.cut z.1 • ((appendCoords d n).symm z.2.1).2 =
      w.1 + D.cut w.1 • ((appendCoords d n).symm w.2.1).2 := congrArg (fun q => q.2.1) h
  have hdist : dist z.1 w.1 ≤ ‖z.2‖ + ‖w.2‖ := by
    rw [dist_eq_norm]
    have e : z.1 - w.1 = D.cut w.1 • ((appendCoords d n).symm w.2.1).2 -
        D.cut z.1 • ((appendCoords d n).symm z.2.1).2 := by
      rw [sub_eq_sub_iff_add_eq_add,h2,add_comm]
    rw [e]
    exact (norm_sub_le _ _).trans (by
      rw [add_comm]
      exact add_le_add (hb z) (hb w))
  have hlip := D.radius_le_add w.1 z.1
  rw [dist_comm w.1] at hlip
  have h3 : dist z.1 w.1 < 2 * D.radius z.1 / 7 := by linarith
  constructor
  · rw [mem_ball,Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _)]
    linarith
  · rw [mem_ball,Prod.dist_eq,dist_zero_right,dist_comm]
    exact max_lt (by linarith) (by linarith)

theorem exists_injective_ball (p : Coords n) :
    ball ((p,0) : ModelSource n d) (D.radius p / 2) ⊆ D.regularDomain ∧
      InjOn D.model (ball (p,0) (D.radius p / 2)) := by
  obtain ⟨ρ,hρ,h⟩ := exists_lt_of_lt_csSup ⟨0,D.zero_mem_radiusSet p⟩
    (show D.radius p / 2 < sSup (D.radiusSet p) from half_lt_self (D.radius_pos p))
  exact ⟨(ball_subset_ball h.le).trans hρ.2.2.1,hρ.2.2.2.mono (ball_subset_ball h.le)⟩

theorem embeddingDomain_subset : D.embeddingDomain ⊆ D.regularDomain := fun z hz =>
  (D.exists_injective_ball z.1).1 (D.mem_ball_of_model_eq hz hz rfl).1

theorem injOn_model : InjOn D.model D.embeddingDomain := fun z hz w hw h => by
  obtain ⟨h1,h2⟩ := D.mem_ball_of_model_eq hz hw h
  exact (D.exists_injective_ball z.1).2 h1 h2 h

theorem continuousOn_model : ContinuousOn D.model D.embeddingDomain := fun _ hz =>
  (D.contDiffAt_model (D.embeddingDomain_subset hz).1).continuousAt.continuousWithinAt

theorem isOpenMap_model : IsOpenMap (D.embeddingDomain.domRestrict D.model) := by
  refine isOpenMap_iff_nhds_le.mpr fun z => ?_
  obtain ⟨e,he⟩ := D.hasStrictFDerivAt_model (D.embeddingDomain_subset z.2)
  have h1 : map (Subtype.val : D.embeddingDomain → _) (𝓝 z) = 𝓝 z.1 :=
    D.isOpen_embeddingDomain.isOpenEmbedding_subtypeVal.map_nhds_eq z
  change 𝓝 (D.model z.1) ≤ map (D.model ∘ Subtype.val) (𝓝 z)
  rw [←Filter.map_map,h1,he.map_nhds_eq_of_equiv]

def modelHomeomorph : OpenPartialHomeomorph (ModelSource n d) (ModelTarget n d) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (D.injOn_model.toPartialEquiv D.model _)
    D.continuousOn_model D.isOpenMap_model D.isOpen_embeddingDomain

end StraighteningData

end Novikov.StableSmoothing
