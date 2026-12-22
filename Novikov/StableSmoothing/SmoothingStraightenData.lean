module

public import Novikov.StableSmoothing.Smoothing
public import Novikov.StableSmoothing.Straightening
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval

namespace Novikov.StableSmoothing

abbrev StabCover (k n d : ℕ) := TorusCover k n × Coords d

structure RelativeSmoothing (k n d : ℕ) where
  source : (Fin k → ℝ) × Coords d → Coords d
  target : (Fin k → ℝ) × Coords d → Coords d
  isOpenEmbedding_source : IsOpenEmbedding fun z => (z.1,source z)
  isOpenEmbedding_target : IsOpenEmbedding fun z => (z.1,target z)
  flow : I × StabCover k n d ≃ₜ I × StabCover k n d
  flow_fst : ∀ z, (flow z).1 = z.1
  flow_zero : ∀ q, flow (0,q) = (0,q)
  radius : ℝ
  flow_exterior : ∀ t q, radius < ‖q.1.1‖ → flow (t,q) = (t,q)
  last : StabCover k n d ≃ₜ StabCover k n d
  flow_one : ∀ q, flow (1,q) = (1,last q)
  contDiffOn_last : ContDiffOn ℝ ∞
    (fun q => coverEmbedding target (last (invFun (coverEmbedding (n := n) source) q)))
    (range (coverEmbedding (n := n) source))
  contDiffOn_last_symm : ContDiffOn ℝ ∞
    (fun q => coverEmbedding source (last.symm (invFun (coverEmbedding (n := n) target) q)))
    (range (coverEmbedding (n := n) target))
  matrix : (Fin k → ℝ) → Coords d →L[ℝ] Coords d
  matrixInv : (Fin k → ℝ) → Coords d →L[ℝ] Coords d
  contDiffOn_matrix : ContDiffOn ℝ ∞ matrix {x | radius < ‖x‖}
  continuousOn_matrixInv : ContinuousOn matrixInv {x | radius < ‖x‖}
  matrix_matrixInv : ∀ x, radius < ‖x‖ → ∀ v, matrix x (matrixInv x v) = v
  source_zero : ∀ x, source (x,0) = 0
  target_zero : ∀ x, target (x,0) = 0
  exterior : ∀ x, radius < ‖x‖ → ∀ᶠ z in 𝓝 (x,(0 : Coords d)), target z = matrix z.1 (source z)

def baseEquiv (k n : ℕ) : Coords (1+(k+n)) ≃L[ℝ] ℝ × TorusCover k n :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp only [Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_self])

def fiberEquiv (k n d : ℕ) : Coords (d+(k+n)) ≃L[ℝ] Coords d × TorusCover k n :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp only [Module.finrank_prod,Module.finrank_fin_fun])

def totalEquiv (k n d : ℕ) :
    Coords ((d+(k+n))+(1+(k+n))) ≃L[ℝ] (ℝ × StabCover k n d) × TorusCover k n :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp only [Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_self]
    omega)

def pairShuffle (k n d : ℕ) : ((ℝ × TorusCover k n) × (Coords d × TorusCover k n)) ≃L[ℝ]
    (ℝ × StabCover k n d) × TorusCover k n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => ((w.1.1,(w.1.2,w.2.1)),w.2.2)
      invFun := fun y => ((y.1.1,y.1.2.1),(y.1.2.2,y.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def pairEquiv (k n d : ℕ) : (Coords (1+(k+n)) × Coords (d+(k+n))) ≃L[ℝ]
    (ℝ × StabCover k n d) × TorusCover k n :=
  ((baseEquiv k n).prodCongr (fiberEquiv k n d)).trans (pairShuffle k n d)

namespace RelativeSmoothing

variable {k n d : ℕ} (P : RelativeSmoothing k n d)

def embSource : StabCover k n d → StabCover k n d := coverEmbedding P.source

def embTarget : StabCover k n d → StabCover k n d := coverEmbedding P.target

theorem isOpenEmbedding_embSource : IsOpenEmbedding P.embSource :=
  isOpenEmbedding_coverEmbedding P.isOpenEmbedding_source

theorem isOpenEmbedding_embTarget : IsOpenEmbedding P.embTarget :=
  isOpenEmbedding_coverEmbedding P.isOpenEmbedding_target

def chartSource : OpenPartialHomeomorph (StabCover k n d) (StabCover k n d) :=
  P.isOpenEmbedding_embSource.toOpenPartialHomeomorph P.embSource

def chartTarget : OpenPartialHomeomorph (StabCover k n d) (StabCover k n d) :=
  P.isOpenEmbedding_embTarget.toOpenPartialHomeomorph P.embTarget

theorem emb_chartSource_symm {q} (hq : q ∈ range P.embSource) :
    P.embSource (P.chartSource.symm q) = q :=
  P.chartSource.right_inv (by rwa [chartSource,IsOpenEmbedding.toOpenPartialHomeomorph_target])

theorem chartSource_symm_emb (x) : P.chartSource.symm (P.embSource x) = x :=
  P.chartSource.left_inv (by
    rw [chartSource,IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ _)

theorem chartTarget_symm_emb (x) : P.chartTarget.symm (P.embTarget x) = x :=
  P.chartTarget.left_inv (by
    rw [chartTarget,IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ _)

theorem continuousOn_chartSource_symm : ContinuousOn P.chartSource.symm (range P.embSource) := by
  have h := P.chartSource.continuousOn_symm
  rwa [chartSource,IsOpenEmbedding.toOpenPartialHomeomorph_target] at h

theorem chartSource_symm_fst {q} (hq : q ∈ range P.embSource) : (P.chartSource.symm q).1 = q.1 := by
  have h := congrArg Prod.fst (P.emb_chartSource_symm hq)
  exact h

theorem invFun_embSource {q} (hq : q ∈ range P.embSource) :
    invFun P.embSource q = P.chartSource.symm q :=
  P.isOpenEmbedding_embSource.injective (by rw [P.emb_chartSource_symm hq,invFun_eq hq])

def twist (q : StabCover k n d) : Coords d := P.target (q.1.1,(P.chartSource.symm q).2)

theorem embTarget_chartSource {q} (hq : q ∈ range P.embSource) :
    P.embTarget (P.chartSource.symm q) = (q.1,P.twist q) := by
  have h := P.chartSource_symm_fst hq
  refine Prod.ext h ?_
  change P.target ((P.chartSource.symm q).1.1,(P.chartSource.symm q).2) = _
  rw [h]
  rfl

def time (t : ℝ) : I := projIcc 0 1 zero_le_one (3 * t - 1)

theorem continuous_time : Continuous time :=
  continuous_projIcc.comp ((continuous_const.mul continuous_id).sub continuous_const)

def isotopy (t : ℝ) (q : StabCover k n d) : StabCover k n d :=
  P.embTarget (P.flow (time t,P.chartSource.symm q)).2

def one (q : StabCover k n d) : StabCover k n d := P.embTarget (P.last (P.chartSource.symm q))

def oneInv (q : StabCover k n d) : StabCover k n d :=
  P.embSource (P.last.symm (P.chartTarget.symm q))

theorem isotopy_of_le {t : ℝ} (ht : t ≤ 1/3) {q} (hq : q ∈ range P.embSource) :
    P.isotopy t q = (q.1,P.twist q) := by
  have h : time t = 0 := projIcc_of_le_left zero_le_one (by linarith)
  rw [isotopy,h,P.flow_zero]
  exact P.embTarget_chartSource hq

theorem isotopy_of_ge {t : ℝ} (ht : 2/3 ≤ t) (q) : P.isotopy t q = P.one q := by
  have h : time t = 1 := projIcc_of_right_le zero_le_one (by linarith)
  rw [isotopy,h,P.flow_one]
  rfl

theorem isotopy_of_exterior (t : ℝ) {q} (hr : P.radius < ‖q.1.1‖) (hq : q ∈ range P.embSource) :
    P.isotopy t q = (q.1,P.twist q) := by
  rw [isotopy,P.flow_exterior _ _ (by rwa [P.chartSource_symm_fst hq])]
  exact P.embTarget_chartSource hq

theorem one_of_exterior {q} (hr : P.radius < ‖q.1.1‖) (hq : q ∈ range P.embSource) :
    P.one q = (q.1,P.twist q) := by
  rw [← P.isotopy_of_ge (show (2:ℝ)/3 ≤ 1 by norm_num)]
  exact P.isotopy_of_exterior 1 hr hq

theorem contDiffOn_one : ContDiffOn ℝ ∞ P.one (range P.embSource) :=
  P.contDiffOn_last.congr fun q hq => by
    change P.embTarget (P.last (P.chartSource.symm q)) =
      P.embTarget (P.last (invFun P.embSource q))
    rw [P.invFun_embSource hq]

theorem contDiffOn_oneInv : ContDiffOn ℝ ∞ P.oneInv (range P.embTarget) :=
  P.contDiffOn_last_symm.congr fun q hq => by
    have h : invFun P.embTarget q = P.chartTarget.symm q :=
      P.isOpenEmbedding_embTarget.injective (by
        have h2 : P.embTarget (invFun P.embTarget q) = q := invFun_eq hq
        rw [h2]
        exact (P.chartTarget.right_inv (by
          rwa [chartTarget,IsOpenEmbedding.toOpenPartialHomeomorph_target])).symm)
    change P.embSource (P.last.symm (P.chartTarget.symm q)) =
      P.embSource (P.last.symm (invFun P.embTarget q))
    rw [h]

theorem oneInv_one {q} (hq : q ∈ range P.embSource) : P.oneInv (P.one q) = q := by
  rw [oneInv,one,P.chartTarget_symm_emb,P.last.symm_apply_apply,P.emb_chartSource_symm hq]

theorem embSource_zero (z : TorusCover k n) : P.embSource (z,0) = (z,0) :=
  Prod.ext rfl (P.source_zero z.1)

theorem zero_mem_range (z : TorusCover k n) : ((z,0) : StabCover k n d) ∈ range P.embSource :=
  ⟨_,P.embSource_zero z⟩

theorem chartSource_symm_zero (z : TorusCover k n) : P.chartSource.symm (z,0) = (z,0) := by
  have h := P.chartSource_symm_emb (z,0)
  rwa [P.embSource_zero] at h

theorem twist_zero (z : TorusCover k n) : P.twist (z,0) = 0 := by
  rw [twist,P.chartSource_symm_zero]
  exact P.target_zero _

theorem continuousOn_twist : ContinuousOn P.twist (range P.embSource) := by
  have h : Continuous P.target := continuous_snd.comp P.isOpenEmbedding_target.continuous
  exact h.comp_continuousOn ((continuous_fst.comp continuous_fst).continuousOn.prodMk
    P.continuousOn_chartSource_symm.snd)

def agreeSet : Set (StabCover k n d) :=
  interior {q | q ∈ range P.embSource ∧ P.twist q = P.matrix q.1.1 q.2}

theorem agreeSet_range {q} (h : q ∈ P.agreeSet) : q ∈ range P.embSource := (interior_subset h).1

theorem agreeSet_twist {q} (h : q ∈ P.agreeSet) : P.twist q = P.matrix q.1.1 q.2 :=
  (interior_subset h).2

theorem zero_mem_agreeSet {z : TorusCover k n} (hz : P.radius < ‖z.1‖) :
    ((z,0) : StabCover k n d) ∈ P.agreeSet := by
  refine mem_interior_iff_mem_nhds.mpr ?_
  have ho : range P.embSource ∈ 𝓝 ((z,0) : StabCover k n d) :=
    P.isOpenEmbedding_embSource.isOpen_range.mem_nhds (P.zero_mem_range z)
  have hc : ContinuousAt (fun q : StabCover k n d => (q.1.1,(P.chartSource.symm q).2)) (z,0) :=
    (continuous_fst.comp continuous_fst).continuousAt.prodMk
      (P.continuousOn_chartSource_symm.continuousAt ho).snd
  have e : (fun q : StabCover k n d => (q.1.1,(P.chartSource.symm q).2)) (z,0) = (z.1,0) := by
    change (z.1,(P.chartSource.symm (z,0)).2) = (z.1,0)
    rw [P.chartSource_symm_zero]
  have h := P.exterior z.1 hz
  rw [← e] at h
  filter_upwards [ho,hc.eventually h] with q hq hh
  refine ⟨hq,?_⟩
  change P.target (q.1.1,(P.chartSource.symm q).2) = _
  rw [hh]
  have h2 := congrArg Prod.snd (P.emb_chartSource_symm hq)
  change P.source ((P.chartSource.symm q).1.1,(P.chartSource.symm q).2) = q.2 at h2
  rw [P.chartSource_symm_fst hq] at h2
  rw [h2]

def tangentOne (z : TorusCover k n) :
    (Coords d × TorusCover k n) →L[ℝ] (Coords d × TorusCover k n) :=
  let Q := ContinuousLinearEquiv.prodComm ℝ (TorusCover k n) (Coords d)
  (Q : StabCover k n d →L[ℝ] Coords d × TorusCover k n).comp
    ((fderiv ℝ P.one (z,0)).comp (Q.symm : Coords d × TorusCover k n →L[ℝ] StabCover k n d))

theorem contDiffAt_one {q} (hq : q ∈ range P.embSource) : ContDiffAt ℝ ∞ P.one q :=
  P.contDiffOn_one.contDiffAt (P.isOpenEmbedding_embSource.isOpen_range.mem_nhds hq)

theorem contDiff_tangentOne : ContDiff ℝ ∞ P.tangentOne := by
  have h : ContDiff ℝ ∞ fun z : TorusCover k n => fderiv ℝ P.one (z,0) := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ P.one) (z,0) :=
      (P.contDiffAt_one (P.zero_mem_range z)).fderiv_right (by simp)
    exact h1.comp z (contDiffAt_id.prodMk contDiffAt_const)
  exact contDiff_const.clm_comp (h.clm_comp contDiff_const)

theorem injective_tangentOne (z : TorusCover k n) : Injective (P.tangentOne z) := by
  have h1 := ((P.contDiffAt_one (P.zero_mem_range z)).differentiableAt (by simp)).hasFDerivAt
  have hm : P.one (z,0) ∈ range P.embTarget := mem_range_self _
  have h2 := ((P.contDiffOn_oneInv.contDiffAt
    (P.isOpenEmbedding_embTarget.isOpen_range.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  have h3 := h2.comp (z,0) h1
  have h4 : HasFDerivAt (P.oneInv ∘ P.one) (ContinuousLinearMap.id ℝ (StabCover k n d)) (z,0) := by
    refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [P.isOpenEmbedding_embSource.isOpen_range.mem_nhds (P.zero_mem_range z)]
      with q hq
    exact P.oneInv_one hq
  have h5 := h3.unique h4
  intro a b hab
  let Q := ContinuousLinearEquiv.prodComm ℝ (TorusCover k n) (Coords d)
  have h6 : fderiv ℝ P.one (z,0) (Q.symm a) = fderiv ℝ P.one (z,0) (Q.symm b) := Q.injective hab
  have h7 := congrArg (fderiv ℝ P.oneInv (P.one (z,0))) h6
  exact Q.symm.injective (((DFunLike.congr_fun h5 (Q.symm a)).symm.trans h7).trans
    (DFunLike.congr_fun h5 (Q.symm b)))

theorem isUnit_tangentOne (z : TorusCover k n) : IsUnit (P.tangentOne z) := by
  have hi : Injective (P.tangentOne z).toLinearMap := P.injective_tangentOne z
  let e := (LinearEquiv.ofInjectiveEndo (P.tangentOne z).toLinearMap hi).toContinuousLinearEquiv
  have h : P.tangentOne z =
      (e : (Coords d × TorusCover k n) →L[ℝ] (Coords d × TorusCover k n)) :=
    ContinuousLinearMap.ext fun x => rfl
  rw [h]
  exact ⟨⟨e,e.symm,ContinuousLinearMap.ext e.apply_symm_apply,
    ContinuousLinearMap.ext e.symm_apply_apply⟩,rfl⟩

def cotangentOne (z : TorusCover k n) :
    (Coords d × TorusCover k n) →L[ℝ] (Coords d × TorusCover k n) := Ring.inverse (P.tangentOne z)

theorem tangentOne_cotangentOne (z) (x) : P.tangentOne z (P.cotangentOne z x) = x :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel _ (P.isUnit_tangentOne z)) x

theorem cotangentOne_tangentOne (z) (x) : P.cotangentOne z (P.tangentOne z x) = x :=
  DFunLike.congr_fun (Ring.inverse_mul_cancel _ (P.isUnit_tangentOne z)) x

theorem contDiff_cotangentOne : ContDiff ℝ ∞ P.cotangentOne := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  obtain ⟨u,hu⟩ := P.isUnit_tangentOne z
  have h1 : ContDiffAt ℝ ∞ Ring.inverse (P.tangentOne z) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact h1.comp z P.contDiff_tangentOne.contDiffAt

theorem tangentOne_exterior {z : TorusCover k n} (hz : P.radius < ‖z.1‖)
    (a : Coords d × TorusCover k n) : P.tangentOne z a = (P.matrix z.1 a.1,a.2) := by
  have ho : IsOpen {q : StabCover k n d | P.radius < ‖q.1.1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp continuous_fst))
  have h : P.one =ᶠ[𝓝 (z,0)] fun q => (q.1,P.matrix q.1.1 q.2) := by
    filter_upwards [isOpen_interior.mem_nhds (P.zero_mem_agreeSet hz),
      ho.mem_nhds (x := ((z,0) : StabCover k n d)) hz] with q hq hr
    rw [P.one_of_exterior hr (P.agreeSet_range hq),P.agreeSet_twist hq]
  have hm : DifferentiableAt ℝ P.matrix z.1 :=
    (P.contDiffOn_matrix.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
      hz)).differentiableAt (by simp)
  have hm' : DifferentiableAt ℝ (fun q : StabCover k n d => P.matrix q.1.1) (z,0) :=
    hm.comp (x := ((z,0) : StabCover k n d)) (f := fun q : StabCover k n d => q.1.1)
      (differentiableAt_fst.comp _ differentiableAt_fst)
  have h2 : HasFDerivAt (fun q : StabCover k n d => P.matrix q.1.1 q.2)
      ((P.matrix z.1).comp (ContinuousLinearMap.snd ℝ (TorusCover k n) (Coords d))) (z,0) := by
    refine (hm'.hasFDerivAt.clm_apply hasFDerivAt_snd).congr_fderiv
      (ContinuousLinearMap.ext fun w => ?_)
    simp
  have h3 : fderiv ℝ P.one (z,0) = (ContinuousLinearMap.fst ℝ (TorusCover k n) (Coords d)).prod
      ((P.matrix z.1).comp (ContinuousLinearMap.snd ℝ (TorusCover k n) (Coords d))) :=
    ((hasFDerivAt_fst.prodMk h2).congr_of_eventuallyEq h).fderiv
  change (ContinuousLinearEquiv.prodComm ℝ (TorusCover k n) (Coords d))
    (fderiv ℝ P.one (z,0) (a.2,a.1)) = _
  rw [h3]
  rfl

def levelHomeomorph : ℝ × StabCover k n d ≃ₜ ℝ × StabCover k n d where
  toFun w := (w.1,(P.flow (time w.1,w.2)).2)
  invFun w := (w.1,(P.flow.symm (time w.1,w.2)).2)
  left_inv w := by
    refine Prod.ext rfl ?_
    have h : (time w.1,(P.flow (time w.1,w.2)).2) = P.flow (time w.1,w.2) :=
      Prod.ext (P.flow_fst (time w.1,w.2)).symm rfl
    change (P.flow.symm (time w.1,(P.flow (time w.1,w.2)).2)).2 = w.2
    rw [h,P.flow.symm_apply_apply]
  right_inv w := by
    refine Prod.ext rfl ?_
    have hs : (P.flow.symm (time w.1,w.2)).1 = time w.1 := by
      have h := P.flow_fst (P.flow.symm (time w.1,w.2))
      rw [P.flow.apply_symm_apply] at h
      exact h.symm
    have h : (time w.1,(P.flow.symm (time w.1,w.2)).2) = P.flow.symm (time w.1,w.2) :=
      Prod.ext hs.symm rfl
    change (P.flow (time w.1,(P.flow.symm (time w.1,w.2)).2)).2 = w.2
    rw [h,P.flow.apply_symm_apply]
  continuous_toFun := continuous_fst.prodMk (continuous_snd.comp (P.flow.continuous.comp
    ((continuous_time.comp continuous_fst).prodMk continuous_snd)))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.comp (P.flow.symm.continuous.comp
    ((continuous_time.comp continuous_fst).prodMk continuous_snd)))

def levelChart : OpenPartialHomeomorph (ℝ × StabCover k n d) (ℝ × StabCover k n d) :=
  (((OpenPartialHomeomorph.refl ℝ).prod P.chartSource).symm.trans
    P.levelHomeomorph.toOpenPartialHomeomorph).trans
    ((OpenPartialHomeomorph.refl ℝ).prod P.chartTarget)

theorem mem_levelChart_source {w : ℝ × StabCover k n d} (h : w.2 ∈ range P.embSource) :
    w ∈ P.levelChart.source := by
  simpa [levelChart,chartSource,chartTarget] using h

def chart : OpenPartialHomeomorph (Coords (1+(k+n)) × Coords (d+(k+n)))
    (Coords ((d+(k+n))+(1+(k+n)))) :=
  ((pairEquiv k n d).toHomeomorph.toOpenPartialHomeomorph.trans
    (P.levelChart.prod (OpenPartialHomeomorph.refl (TorusCover k n)))).trans
    (totalEquiv k n d).symm.toHomeomorph.toOpenPartialHomeomorph

theorem mem_chart_source {x : Coords (1+(k+n)) × Coords (d+(k+n))}
    (h : ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1) ∈ range P.embSource) :
    x ∈ P.chart.source :=
  ⟨⟨mem_univ _,P.mem_levelChart_source h,mem_univ _⟩,mem_univ _⟩

def twistedModel (t : ℝ) (z : TorusCover k n) (w : Coords d × TorusCover k n) :
    (ℝ × StabCover k n d) × TorusCover k n :=
  ((t,P.one (z,(P.cotangentOne z w).1)),(P.cotangentOne z w).2)

def model (t : ℝ) (z : TorusCover k n) (w : Coords d × TorusCover k n) :
    (ℝ × StabCover k n d) × TorusCover k n :=
  if 2/3 < t then P.twistedModel t z w else ((t,(z,w.1)),w.2)

def smoothChart (x : Coords (1+(k+n)) × Coords (d+(k+n))) : Coords ((d+(k+n))+(1+(k+n))) :=
  (totalEquiv k n d).symm
    (P.model (baseEquiv k n x.1).1 (baseEquiv k n x.1).2 (fiberEquiv k n d x.2))

def fiberMap (x : Coords (1+(k+n)) × Coords (d+(k+n))) : Coords (d+(k+n)) :=
  (fiberEquiv k n d).symm
    (if (baseEquiv k n x.1).1 ≤ 2/3 then
      (P.twist ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1),(fiberEquiv k n d x.2).2)
    else P.tangentOne (baseEquiv k n x.1).2 (fiberEquiv k n d x.2))

def outerSet : Set (StabCover k n d) :=
  {q | P.radius < ‖q.1.1‖ ∧ (q.1,P.matrixInv q.1.1 q.2) ∈ P.agreeSet}

theorem isOpen_outerSet : IsOpen P.outerSet := by
  have ho : IsOpen {q : StabCover k n d | P.radius < ‖q.1.1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp continuous_fst))
  have hc : ContinuousOn (fun q : StabCover k n d => (q.1,P.matrixInv q.1.1 q.2))
      {q | P.radius < ‖q.1.1‖} :=
    continuous_fst.continuousOn.prodMk ((P.continuousOn_matrixInv.comp
      (continuous_fst.comp continuous_fst).continuousOn fun q hq => hq).clm_apply
      continuous_snd.continuousOn)
  exact hc.isOpen_inter_preimage ho isOpen_interior

theorem model_of_outer (t : ℝ) (z : TorusCover k n) (w : Coords d × TorusCover k n)
    (h : (z,w.1) ∈ P.outerSet) : P.model t z w = ((t,(z,w.1)),w.2) := by
  obtain ⟨hr,hW⟩ := h
  change P.radius < ‖z.1‖ at hr
  change (z,P.matrixInv z.1 w.1) ∈ P.agreeSet at hW
  unfold model
  split_ifs
  swap
  · rfl
  have ht : P.tangentOne z (P.matrixInv z.1 w.1,w.2) = w := by
    rw [P.tangentOne_exterior hr]
    exact Prod.ext (P.matrix_matrixInv z.1 hr w.1) rfl
  have hy : P.cotangentOne z w = (P.matrixInv z.1 w.1,w.2) :=
    (congrArg (P.cotangentOne z) ht.symm).trans (P.cotangentOne_tangentOne _ _)
  have h1 : P.one (z,P.matrixInv z.1 w.1) = (z,w.1) := by
    rw [P.one_of_exterior hr (P.agreeSet_range hW),P.agreeSet_twist hW]
    exact Prod.ext rfl (P.matrix_matrixInv z.1 hr w.1)
  rw [twistedModel,hy,h1]

def linearChart : (Coords (1+(k+n)) × Coords (d+(k+n))) ≃L[ℝ] Coords ((d+(k+n))+(1+(k+n))) :=
  (pairEquiv k n d).trans (totalEquiv k n d).symm

theorem smoothChart_of_linear {x : Coords (1+(k+n)) × Coords (d+(k+n))}
    (h : (baseEquiv k n x.1).1 < 1/3 ∨
      ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1) ∈ P.outerSet) :
    P.smoothChart x = linearChart (k := k) (n := n) (d := d) x := by
  rcases h with h | h
  · rw [smoothChart,model,ite_eq_right (show ¬2/3 < (baseEquiv k n x.1).1 by linarith)]
    rfl
  · rw [smoothChart,P.model_of_outer _ _ _ h]
    rfl

def smoothDomain : Set (Coords (1+(k+n)) × Coords (d+(k+n))) :=
  {x | (baseEquiv k n x.1).1 < 1/3} ∪
    {x | ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1) ∈ P.outerSet} ∪
    {x | 2/3 < (baseEquiv k n x.1).1 ∧ ((baseEquiv k n x.1).2,
      (P.cotangentOne (baseEquiv k n x.1).2 (fiberEquiv k n d x.2)).1) ∈ range P.embSource}

theorem contDiff_time_coord :
    ContDiff ℝ ∞ fun x : Coords (1+(k+n)) × Coords (d+(k+n)) => (baseEquiv k n x.1).1 :=
  (ContinuousLinearMap.fst ℝ ℝ (TorusCover k n)).contDiff.comp
    ((baseEquiv k n).contDiff.comp contDiff_fst)

theorem contDiff_space_coord :
    ContDiff ℝ ∞ fun x : Coords (1+(k+n)) × Coords (d+(k+n)) => (baseEquiv k n x.1).2 :=
  (ContinuousLinearMap.snd ℝ ℝ (TorusCover k n)).contDiff.comp
    ((baseEquiv k n).contDiff.comp contDiff_fst)

theorem contDiff_fiber_coord :
    ContDiff ℝ ∞ fun x : Coords (1+(k+n)) × Coords (d+(k+n)) => fiberEquiv k n d x.2 :=
  (fiberEquiv k n d).contDiff.comp contDiff_snd

theorem contDiff_cotangent_coord : ContDiff ℝ ∞ fun x : Coords (1+(k+n)) × Coords (d+(k+n)) =>
    P.cotangentOne (baseEquiv k n x.1).2 (fiberEquiv k n d x.2) :=
  (P.contDiff_cotangentOne.comp contDiff_space_coord).clm_apply contDiff_fiber_coord

theorem isOpen_twistedPart : IsOpen {x : Coords (1+(k+n)) × Coords (d+(k+n)) |
    2/3 < (baseEquiv k n x.1).1 ∧ ((baseEquiv k n x.1).2,
      (P.cotangentOne (baseEquiv k n x.1).2 (fiberEquiv k n d x.2)).1) ∈ range P.embSource} :=
  (isOpen_lt continuous_const contDiff_time_coord.continuous).inter
    (P.isOpenEmbedding_embSource.isOpen_range.preimage
      (contDiff_space_coord.continuous.prodMk
        (continuous_fst.comp P.contDiff_cotangent_coord.continuous)))

theorem isOpen_smoothDomain : IsOpen P.smoothDomain :=
  ((isOpen_lt contDiff_time_coord.continuous continuous_const).union
    (P.isOpen_outerSet.preimage (contDiff_space_coord.continuous.prodMk
      (continuous_fst.comp contDiff_fiber_coord.continuous)))).union P.isOpen_twistedPart

theorem smoothChart_eventually_linear {x : Coords (1+(k+n)) × Coords (d+(k+n))}
    (h : (baseEquiv k n x.1).1 < 1/3 ∨
      ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1) ∈ P.outerSet) :
    P.smoothChart =ᶠ[𝓝 x] linearChart (k := k) (n := n) (d := d) := by
  have ho : IsOpen ({x : Coords (1+(k+n)) × Coords (d+(k+n)) | (baseEquiv k n x.1).1 < 1/3} ∪
      {x | ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1) ∈ P.outerSet}) :=
    (isOpen_lt contDiff_time_coord.continuous continuous_const).union
      (P.isOpen_outerSet.preimage (contDiff_space_coord.continuous.prodMk
        (continuous_fst.comp contDiff_fiber_coord.continuous)))
  filter_upwards [ho.mem_nhds h] with y hy
  exact P.smoothChart_of_linear hy

theorem smoothChart_eventually_twisted {x : Coords (1+(k+n)) × Coords (d+(k+n))}
    (h : 2/3 < (baseEquiv k n x.1).1) :
    P.smoothChart =ᶠ[𝓝 x] fun y => (totalEquiv k n d).symm
      (P.twistedModel (baseEquiv k n y.1).1 (baseEquiv k n y.1).2 (fiberEquiv k n d y.2)) := by
  filter_upwards [(isOpen_lt continuous_const contDiff_time_coord.continuous).mem_nhds h]
    with y hy
  rw [smoothChart,model,ite_eq_left hy]

theorem contDiffAt_smoothChart {x : Coords (1+(k+n)) × Coords (d+(k+n))}
    (hx : x ∈ P.smoothDomain) : ContDiffAt ℝ ∞ P.smoothChart x := by
  have lin (h : (baseEquiv k n x.1).1 < 1/3 ∨
      ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1) ∈ P.outerSet) :
      ContDiffAt ℝ ∞ P.smoothChart x :=
    (linearChart (k := k) (n := n) (d := d)).contDiff.contDiffAt.congr_of_eventuallyEq
      (P.smoothChart_eventually_linear h)
  rcases hx with (h | h) | h
  · exact lin (Or.inl h)
  · exact lin (Or.inr h)
  refine ContDiffAt.congr_of_eventuallyEq ?_ (P.smoothChart_eventually_twisted h.1)
  have hc := P.contDiff_cotangent_coord.contDiffAt (x := x)
  have h1 : ContDiffAt ℝ ∞ (fun y : Coords (1+(k+n)) × Coords (d+(k+n)) =>
      P.one ((baseEquiv k n y.1).2,
        (P.cotangentOne (baseEquiv k n y.1).2 (fiberEquiv k n d y.2)).1)) x :=
    (P.contDiffAt_one h.2).comp x (f := fun y : Coords (1+(k+n)) × Coords (d+(k+n)) =>
      ((baseEquiv k n y.1).2,
        (P.cotangentOne (baseEquiv k n y.1).2 (fiberEquiv k n d y.2)).1))
      (contDiff_space_coord.contDiffAt.prodMk hc.fst)
  exact (totalEquiv k n d).symm.contDiff.contDiffAt.comp x
    ((contDiff_time_coord.contDiffAt.prodMk h1).prodMk hc.snd)

def goodBase : Set (Coords (1+(k+n))) :=
  {p | (baseEquiv k n p).1 < 1/3 ∨ 2/3 < (baseEquiv k n p).1 ∨ P.radius < ‖(baseEquiv k n p).2.1‖}

def core : Set (Coords (1+(k+n))) :=
  {p | (baseEquiv k n p).1 ≤ 1/4 ∨ 3/4 ≤ (baseEquiv k n p).1 ∨
    P.radius + 1 ≤ ‖(baseEquiv k n p).2.1‖}

theorem isOpen_goodBase : IsOpen P.goodBase := by
  have h1 : Continuous fun p : Coords (1+(k+n)) => (baseEquiv k n p).1 :=
    continuous_fst.comp (baseEquiv k n).continuous
  have h2 : Continuous fun p : Coords (1+(k+n)) => ‖(baseEquiv k n p).2.1‖ :=
    continuous_norm.comp (continuous_fst.comp (continuous_snd.comp (baseEquiv k n).continuous))
  exact (isOpen_lt h1 continuous_const).union
    ((isOpen_lt continuous_const h1).union (isOpen_lt continuous_const h2))

theorem isClosed_core : IsClosed P.core := by
  have h1 : Continuous fun p : Coords (1+(k+n)) => (baseEquiv k n p).1 :=
    continuous_fst.comp (baseEquiv k n).continuous
  have h2 : Continuous fun p : Coords (1+(k+n)) => ‖(baseEquiv k n p).2.1‖ :=
    continuous_norm.comp (continuous_fst.comp (continuous_snd.comp (baseEquiv k n).continuous))
  exact (isClosed_le h1 continuous_const).union
    ((isClosed_le continuous_const h1).union (isClosed_le continuous_const h2))

theorem core_subset_goodBase : P.core ⊆ P.goodBase := by
  rintro p (h | h | h)
  · exact Or.inl (lt_of_le_of_lt h (by norm_num))
  · exact Or.inr (Or.inl (lt_of_lt_of_le (by norm_num) h))
  · exact Or.inr (Or.inr (lt_of_lt_of_le (lt_add_one _) h))

def fiberSet : Set (Coords (1+(k+n)) × Coords (d+(k+n))) :=
  {x | ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1) ∈ range P.embSource ∧
      ((baseEquiv k n x.1).1 < 1/3 ∨ 2/3 < (baseEquiv k n x.1).1)} ∪
    {x | P.radius < ‖(baseEquiv k n x.1).2.1‖ ∧
      ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1) ∈ P.agreeSet}

theorem continuous_point : Continuous fun x : Coords (1+(k+n)) × Coords (d+(k+n)) =>
    ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1) :=
  contDiff_space_coord.continuous.prodMk (continuous_fst.comp contDiff_fiber_coord.continuous)

theorem isOpen_fiberSet : IsOpen P.fiberSet :=
  ((P.isOpenEmbedding_embSource.isOpen_range.preimage continuous_point).inter
    ((isOpen_lt contDiff_time_coord.continuous continuous_const).union
      (isOpen_lt continuous_const contDiff_time_coord.continuous))).union
    ((isOpen_lt continuous_const (continuous_norm.comp
      (continuous_fst.comp contDiff_space_coord.continuous))).inter
      (isOpen_interior.preimage continuous_point))

theorem continuousAt_fiberMap {x : Coords (1+(k+n)) × Coords (d+(k+n))} (hx : x ∈ P.fiberSet) :
    ContinuousAt P.fiberMap x := by
  have hu : ContinuousAt (fun y : Coords (1+(k+n)) × Coords (d+(k+n)) =>
      (fiberEquiv k n d y.2).2) x :=
    (continuous_snd.comp contDiff_fiber_coord.continuous).continuousAt
  have hT : Continuous fun y : Coords (1+(k+n)) × Coords (d+(k+n)) =>
      P.tangentOne (baseEquiv k n y.1).2 (fiberEquiv k n d y.2) :=
    (P.contDiff_tangentOne.continuous.comp contDiff_space_coord.continuous).clm_apply
      contDiff_fiber_coord.continuous
  rcases hx with ⟨hR,ht | ht⟩ | ⟨hr,hW⟩
  · have htw : ContinuousAt (fun y : Coords (1+(k+n)) × Coords (d+(k+n)) =>
        P.twist ((baseEquiv k n y.1).2,(fiberEquiv k n d y.2).1)) x :=
      (P.continuousOn_twist.continuousAt
        (P.isOpenEmbedding_embSource.isOpen_range.mem_nhds hR)).comp
        (f := fun y : Coords (1+(k+n)) × Coords (d+(k+n)) =>
          ((baseEquiv k n y.1).2,(fiberEquiv k n d y.2).1)) continuous_point.continuousAt
    refine ((fiberEquiv k n d).symm.continuous.continuousAt.comp (htw.prodMk hu)).congr ?_
    filter_upwards [(isOpen_lt contDiff_time_coord.continuous continuous_const).mem_nhds ht]
      with y hy
    rw [fiberMap,ite_eq_left (show (baseEquiv k n y.1).1 ≤ 2/3 from
      le_of_lt (lt_trans hy (by norm_num)))]
    rfl
  · refine ((fiberEquiv k n d).symm.continuous.comp hT).continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_const contDiff_time_coord.continuous).mem_nhds ht]
      with y hy
    rw [fiberMap,ite_eq_right (not_le.mpr hy)]
    rfl
  have hr' : IsOpen {y : Coords (1+(k+n)) × Coords (d+(k+n)) |
      P.radius < ‖(baseEquiv k n y.1).2.1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp
      (continuous_fst.comp contDiff_space_coord.continuous))
  have hm : ContinuousAt (fun y : Coords (1+(k+n)) × Coords (d+(k+n)) =>
      P.matrix (baseEquiv k n y.1).2.1) x :=
    (P.contDiffOn_matrix.continuousOn.continuousAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hr)).comp
      (f := fun y : Coords (1+(k+n)) × Coords (d+(k+n)) => (baseEquiv k n y.1).2.1)
      (continuous_fst.comp contDiff_space_coord.continuous).continuousAt
  have hv : ContinuousAt (fun y : Coords (1+(k+n)) × Coords (d+(k+n)) =>
      (fiberEquiv k n d y.2).1) x :=
    (continuous_fst.comp contDiff_fiber_coord.continuous).continuousAt
  refine ((fiberEquiv k n d).symm.continuous.continuousAt.comp
    ((hm.clm_apply hv).prodMk hu)).congr ?_
  filter_upwards [hr'.mem_nhds hr,(isOpen_interior.preimage continuous_point).mem_nhds hW]
    with y hy hyW
  rw [fiberMap]
  split_ifs
  · rw [P.agreeSet_twist hyW]
    rfl
  · rw [P.tangentOne_exterior hy]
    rfl

theorem fiber_spec {x : Coords (1+(k+n)) × Coords (d+(k+n))} (hx : x ∈ P.fiberSet) :
    x ∈ P.chart.source ∧ (x.1,P.fiberMap x) ∈ P.smoothDomain ∧
      P.chart x = P.smoothChart (x.1,P.fiberMap x) := by
  have hR : ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1) ∈ range P.embSource := by
    rcases hx with h | h
    · exact h.1
    · exact P.agreeSet_range h.2
  refine ⟨P.mem_chart_source hR,?_⟩
  have hf : fiberEquiv k n d (P.fiberMap x) =
      (if (baseEquiv k n x.1).1 ≤ 2/3 then
        (P.twist ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1),(fiberEquiv k n d x.2).2)
      else P.tangentOne (baseEquiv k n x.1).2 (fiberEquiv k n d x.2)) :=
    (fiberEquiv k n d).apply_symm_apply _
  have hc : P.chart x = (totalEquiv k n d).symm (((baseEquiv k n x.1).1,
      P.isotopy (baseEquiv k n x.1).1
        ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1)),(fiberEquiv k n d x.2).2) := rfl
  rw [hc]
  by_cases ht : (baseEquiv k n x.1).1 ≤ 2/3
  · rw [ite_eq_left ht] at hf
    have hi : P.isotopy (baseEquiv k n x.1).1
        ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1) =
        ((baseEquiv k n x.1).2,
          P.twist ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1)) := by
      rcases hx with ⟨_,h | h⟩ | h
      · exact P.isotopy_of_le h.le hR
      · exact absurd h (not_lt.mpr ht)
      · exact P.isotopy_of_exterior _ h.1 hR
    refine ⟨?_,?_⟩
    · rcases hx with ⟨_,h | h⟩ | ⟨hr,hW⟩
      · exact Or.inl (Or.inl h)
      · exact absurd h (not_lt.mpr ht)
      refine Or.inl (Or.inr ?_)
      change ((baseEquiv k n x.1).2,(fiberEquiv k n d (P.fiberMap x)).1) ∈ P.outerSet
      rw [hf]
      refine ⟨hr,?_⟩
      have hinv : P.matrixInv (baseEquiv k n x.1).2.1
          (P.twist ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1)) =
          (fiberEquiv k n d x.2).1 := by
        have hs : Surjective (P.matrix (baseEquiv k n x.1).2.1) := fun v =>
          ⟨_,P.matrix_matrixInv _ hr v⟩
        have hi : Injective (P.matrix (baseEquiv k n x.1).2.1) :=
          (LinearMap.injective_iff_surjective
            (f := (P.matrix (baseEquiv k n x.1).2.1).toLinearMap)).mpr hs
        refine hi ?_
        rw [P.matrix_matrixInv _ hr,P.agreeSet_twist hW]
      change ((baseEquiv k n x.1).2,P.matrixInv (baseEquiv k n x.1).2.1
        (P.twist ((baseEquiv k n x.1).2,(fiberEquiv k n d x.2).1))) ∈ P.agreeSet
      rw [hinv]
      exact hW
    · rw [smoothChart,hf,model,ite_eq_right (not_lt.mpr ht),hi]
  · rw [ite_eq_right ht] at hf
    have h2 : 2/3 < (baseEquiv k n x.1).1 := not_le.mp ht
    refine ⟨Or.inr ⟨h2,?_⟩,?_⟩
    · change ((baseEquiv k n x.1).2,(P.cotangentOne (baseEquiv k n x.1).2
        (fiberEquiv k n d (P.fiberMap x))).1) ∈ range P.embSource
      rw [hf,P.cotangentOne_tangentOne]
      exact hR
    · rw [smoothChart,hf,model,ite_eq_left h2,twistedModel,P.cotangentOne_tangentOne,
        P.isotopy_of_ge h2.le]

theorem zero_mem_smoothDomain {p : Coords (1+(k+n))} (hp : p ∈ P.goodBase) :
    ((p,0) : Coords (1+(k+n)) × Coords (d+(k+n))) ∈ P.smoothDomain := by
  have h0 : fiberEquiv k n d 0 = 0 := map_zero _
  rcases hp with h | h | h
  · exact Or.inl (Or.inl h)
  · refine Or.inr ⟨h,?_⟩
    change ((baseEquiv k n p).2,
      (P.cotangentOne (baseEquiv k n p).2 (fiberEquiv k n d 0)).1) ∈ range P.embSource
    rw [h0,map_zero]
    exact P.zero_mem_range _
  · refine Or.inl (Or.inr ?_)
    change ((baseEquiv k n p).2,(fiberEquiv k n d 0).1) ∈ P.outerSet
    rw [h0]
    refine ⟨h,?_⟩
    change ((baseEquiv k n p).2,P.matrixInv (baseEquiv k n p).2.1 0) ∈ P.agreeSet
    rw [map_zero]
    exact P.zero_mem_agreeSet h

theorem zero_mem_fiberSet {p : Coords (1+(k+n))} (hp : p ∈ P.goodBase) :
    ((p,0) : Coords (1+(k+n)) × Coords (d+(k+n))) ∈ P.fiberSet := by
  have h0 : fiberEquiv k n d 0 = 0 := map_zero _
  have hR : ((baseEquiv k n p).2,(fiberEquiv k n d 0).1) ∈ range P.embSource := by
    rw [h0]
    exact P.zero_mem_range _
  rcases hp with h | h | h
  · exact Or.inl ⟨hR,Or.inl h⟩
  · exact Or.inl ⟨hR,Or.inr h⟩
  · refine Or.inr ⟨h,?_⟩
    change ((baseEquiv k n p).2,(fiberEquiv k n d 0).1) ∈ P.agreeSet
    rw [h0]
    exact P.zero_mem_agreeSet h

theorem fiberMap_zero (p : Coords (1+(k+n))) : P.fiberMap (p,0) = 0 := by
  have h0 : fiberEquiv k n d 0 = 0 := map_zero _
  rw [fiberMap]
  change (fiberEquiv k n d).symm (if (baseEquiv k n p).1 ≤ 2/3 then
    (P.twist ((baseEquiv k n p).2,(fiberEquiv k n d 0).1),(fiberEquiv k n d 0).2)
    else P.tangentOne (baseEquiv k n p).2 (fiberEquiv k n d 0)) = 0
  rw [h0,map_zero]
  change (fiberEquiv k n d).symm (if (baseEquiv k n p).1 ≤ 2/3 then
    (P.twist ((baseEquiv k n p).2,0),0) else 0) = 0
  rw [P.twist_zero]
  split_ifs <;> exact map_zero _

def linearInverse (y : Coords ((d+(k+n))+(1+(k+n)))) :
    Coords (1+(k+n)) × Coords (d+(k+n)) :=
  ((baseEquiv k n).symm ((totalEquiv k n d y).1.1,(P.oneInv (totalEquiv k n d y).1.2).1),
    (fiberEquiv k n d).symm (P.tangentOne (P.oneInv (totalEquiv k n d y).1.2).1
      ((P.oneInv (totalEquiv k n d y).1.2).2,(totalEquiv k n d y).2)))

theorem injective_fderiv_smoothChart {p : Coords (1+(k+n))} (hp : p ∈ P.goodBase) :
    Injective (fderiv ℝ P.smoothChart
      ((p,0) : Coords (1+(k+n)) × Coords (d+(k+n)))) := by
  have h0 : fiberEquiv k n d 0 = 0 := map_zero _
  have hd := P.zero_mem_smoothDomain (d := d) hp
  have lin (h : (baseEquiv k n p).1 < 1/3 ∨
      ((baseEquiv k n p).2,(fiberEquiv k n d 0).1) ∈ P.outerSet) :
      Injective (fderiv ℝ P.smoothChart
        ((p,0) : Coords (1+(k+n)) × Coords (d+(k+n)))) := by
    rw [(P.smoothChart_eventually_linear (x := (p,0)) h).fderiv_eq,ContinuousLinearEquiv.fderiv]
    exact (linearChart (k := k) (n := n) (d := d)).injective
  rcases hd with (h | h) | h
  · exact lin (Or.inl h)
  · exact lin (Or.inr h)
  obtain ⟨ht,hR⟩ := h
  have h1 := ((P.contDiffAt_smoothChart (x := (p,0)) (Or.inr ⟨ht,hR⟩)).differentiableAt
    (by simp)).hasFDerivAt
  have he : ∀ᶠ x in 𝓝 ((p,0) : Coords (1+(k+n)) × Coords (d+(k+n))),
      P.linearInverse (P.smoothChart x) = x := by
    filter_upwards [P.isOpen_twistedPart.mem_nhds (x := (p,0)) ⟨ht,hR⟩] with x hx
    have hs : P.smoothChart x = (totalEquiv k n d).symm
        (P.twistedModel (baseEquiv k n x.1).1 (baseEquiv k n x.1).2 (fiberEquiv k n d x.2)) := by
      rw [smoothChart,model,ite_eq_left hx.1]
    rw [hs,linearInverse,(totalEquiv k n d).apply_symm_apply]
    dsimp only [twistedModel]
    rw [P.oneInv_one hx.2]
    dsimp only
    simp only [Prod.mk.eta,P.tangentOne_cotangentOne,ContinuousLinearEquiv.symm_apply_apply]
  have h2 : DifferentiableAt ℝ P.linearInverse (P.smoothChart (p,0)) := by
    have hs : P.smoothChart (p,0) = (totalEquiv k n d).symm
        (P.twistedModel (baseEquiv k n p).1 (baseEquiv k n p).2 (fiberEquiv k n d 0)) := by
      rw [smoothChart,model,ite_eq_left ht]
    have hq : (totalEquiv k n d (P.smoothChart (p,0))).1.2 ∈ range P.embTarget := by
      rw [hs,(totalEquiv k n d).apply_symm_apply]
      exact mem_range_self _
    have hA : DifferentiableAt ℝ (fun y => totalEquiv k n d y) (P.smoothChart (p,0)) :=
      (totalEquiv k n d).differentiableAt
    have ho : DifferentiableAt ℝ
        (fun y => P.oneInv (totalEquiv k n d y).1.2) (P.smoothChart (p,0)) :=
      ((P.contDiffOn_oneInv.contDiffAt (P.isOpenEmbedding_embTarget.isOpen_range.mem_nhds
        hq)).differentiableAt (by simp)).comp (P.smoothChart (p,0))
        (f := fun y => (totalEquiv k n d y).1.2) hA.fst.snd
    have hT : DifferentiableAt ℝ
        (fun y => P.tangentOne (P.oneInv (totalEquiv k n d y).1.2).1) (P.smoothChart (p,0)) :=
      (P.contDiff_tangentOne.differentiable (by simp)).differentiableAt.comp
        (P.smoothChart (p,0)) ho.fst
    exact ((baseEquiv k n).symm.differentiableAt.comp (P.smoothChart (p,0))
      (hA.fst.fst.prodMk ho.fst)).prodMk ((fiberEquiv k n d).symm.differentiableAt.comp
      (P.smoothChart (p,0)) (hT.clm_apply (ho.snd.prodMk hA.snd)))
  have h3 := h2.hasFDerivAt.comp (p,0) h1
  have h4 : HasFDerivAt (P.linearInverse ∘ P.smoothChart)
      (ContinuousLinearMap.id ℝ (Coords (1+(k+n)) × Coords (d+(k+n)))) (p,0) :=
    (hasFDerivAt_id _).congr_of_eventuallyEq he
  have h5 := h3.unique h4
  intro a b hab
  have h6 := congrArg (fderiv ℝ P.linearInverse (P.smoothChart (p,0))) hab
  exact ((DFunLike.congr_fun h5 a).symm.trans h6).trans (DFunLike.congr_fun h5 b)

theorem exists_straighteningData :
    ∃ D : StraighteningData (1+(k+n)) (d+(k+n)), D.fiber = P.fiberMap ∧
      D.smoothChart = P.smoothChart ∧ P.core ⊆ D.flatSet := by
  obtain ⟨χ,h0,h1,h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, Coords (1+(k+n))) (n := ⊤) P.isOpen_goodBase.isClosed_compl P.isClosed_core
    (disjoint_compl_left_iff_subset.mpr P.core_subset_goodBase)
  have hsupp : tsupport χ ⊆ P.goodBase := fun p hp => by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.mpr (eventually_nhdsSet_iff_forall.mp h0 p h) hp
  obtain ⟨ρ,r0,r1,-⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, Coords (1+(k+n))) (n := ⊤) P.isOpen_goodBase.isClosed_compl
    (isClosed_tsupport χ) (disjoint_compl_left_iff_subset.mpr hsupp)
  have hρ : tsupport ρ ⊆ P.goodBase := fun p hp => by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.mpr (eventually_nhdsSet_iff_forall.mp r0 p h) hp
  have hcd : ContDiff ℝ ∞ fun p => ρ p • P.smoothChart (p,0) := by
    refine contDiff_iff_contDiffAt.mpr fun p => ?_
    by_cases hp : p ∈ P.goodBase
    · have h2 : ContDiffAt ℝ ∞ (fun q : Coords (1+(k+n)) =>
          P.smoothChart (q,(0 : Coords (d+(k+n))))) p :=
        (P.contDiffAt_smoothChart (P.zero_mem_smoothDomain hp)).comp p
          (f := fun q : Coords (1+(k+n)) => (q,(0 : Coords (d+(k+n)))))
          (contDiffAt_id.prodMk contDiffAt_const)
      exact ρ.contMDiff.contDiff.contDiffAt.smul h2
    · refine (contDiffAt_const (c := (0 : Coords ((d+(k+n))+(1+(k+n)))))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hρ h)] with q hq
      rw [hq]
      exact zero_smul _ _
  refine ⟨{
    chart := P.chart
    zero_mem := fun p => P.mem_chart_source (by
      change ((baseEquiv k n p).2,(fiberEquiv k n d 0).1) ∈ range P.embSource
      rw [map_zero]
      exact P.zero_mem_range _)
    cut := χ
    contDiff_cut := χ.contMDiff.contDiff
    cut_mem := h01
    domain := P.smoothDomain
    isOpen_domain := P.isOpen_smoothDomain
    zero_mem_domain := fun p hp => P.zero_mem_smoothDomain (hsupp hp)
    smoothChart := P.smoothChart
    contDiffOn_smoothChart := fun x hx => (P.contDiffAt_smoothChart hx).contDiffWithinAt
    center := fun p => ρ p • P.smoothChart (p,0)
    contDiff_center := hcd
    center_eventually := fun p hp => by
      filter_upwards [eventually_nhdsSet_iff_forall.mp r1 p hp] with q hq
      rw [hq,one_smul]
    chart_zero := fun p hp => by
      have h := (P.fiber_spec (P.zero_mem_fiberSet (d := d) (hsupp hp))).2.2
      rw [P.fiberMap_zero] at h
      have hr : ρ p = 1 := (eventually_nhdsSet_iff_forall.mp r1 p hp).self_of_nhds
      change _ = ρ p • _
      rw [hr,one_smul]
      exact h
    injective_tangent := fun p hp => by
      have h : Injective fun x : Coords ((d+(k+n))+(1+(k+n))) =>
          ((-((appendCoords (d+(k+n)) (1+(k+n))).symm x).2,
            ((appendCoords (d+(k+n)) (1+(k+n))).symm x).1) :
              Coords (1+(k+n)) × Coords (d+(k+n))) := fun a b hab =>
        (appendCoords (d+(k+n)) (1+(k+n))).symm.injective
          (Prod.ext (congrArg Prod.snd hab) (neg_injective (congrArg Prod.fst hab)))
      exact (P.injective_fderiv_smoothChart (hsupp hp)).comp h
    fiber := P.fiberMap
    fiberDomain := P.fiberSet
    isOpen_fiberDomain := P.isOpen_fiberSet
    zero_mem_fiberDomain := fun p hp => by
      have h : χ p = 1 := interior_subset (s := χ ⁻¹' {1}) hp
      exact P.zero_mem_fiberSet (hsupp (subset_tsupport χ (by
        change χ p ≠ 0
        rw [h]
        exact one_ne_zero)))
    continuousOn_fiber := fun x hx => (P.continuousAt_fiberMap hx).continuousWithinAt
    fiber_zero := fun p _ => P.fiberMap_zero p
    fiber_spec := fun x hx => P.fiber_spec hx },rfl,rfl,fun p hp => ?_⟩
  exact mem_interior_iff_mem_nhds.mpr (eventually_nhdsSet_iff_forall.mp h1 p hp)

end RelativeSmoothing

end Novikov.StableSmoothing
