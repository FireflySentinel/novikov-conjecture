module

public import Novikov.PathTimeDerivative

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff NNReal

private theorem JointCD.coordinatePlane {f : ℝ→(ℤ→ℝ)→ℝ} (hf : JointCD f)
    (j : ℤ) (v : ℤ→ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ×ℝ=>f z.1 (Function.update v j z.2)) := by
  have he : (fun z : ℝ×ℝ=>f z.1 (Function.update v j z.2)) =
      (fun z : ℝ×(({j} : Finset ℤ)→ℝ)=>f z.1 (updateFinset v {j} z.2)) ∘
      (fun z : ℝ×ℝ=>(z.1,fun _ : ({j} : Finset ℤ)=>z.2)) := by
    funext z
    change f z.1 (Function.update v j z.2)=f z.1 (updateFinset v {j} (fun _=>z.2))
    congr 1
    funext k
    by_cases hk : k=j <;> simp [updateFinset,hk]
  rw [he]
  exact (hf {j} v).comp (contDiff_fst.prodMk (contDiff_pi.2 fun _=>contDiff_snd))

private theorem hasDerivAt_prodFirst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ×ℝ→E) (hF : Differentiable ℝ F) (x y : ℝ) :
    HasDerivAt (fun s=>F (s,y)) (fderiv ℝ F (x,y) (1,0)) x := by
  simpa only [Function.comp_def,id_eq] using
    ((hF (x,y)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)))

private theorem hasDerivAt_prodSecond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ×ℝ→E) (hF : Differentiable ℝ F) (x y : ℝ) :
    HasDerivAt (fun s=>F (x,s)) (fderiv ℝ F (x,y) (0,1)) y := by
  simpa only [Function.comp_def,id_eq] using
    ((hF (x,y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))

private theorem hasDerivAt_mixed_prodFirst (F : ℝ×ℝ→ℝ) (hF : ContDiff ℝ ∞ F) (x y : ℝ) :
    HasDerivAt (fun s=>fderiv ℝ F (s,y) (0,1))
      (fderiv ℝ (fderiv ℝ F) (x,y) (1,0) (0,1)) x := by
  have hD := (hF.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  simpa only [zero_smul,map_zero,add_zero] using
    (hasDerivAt_prodFirst (fderiv ℝ F) hD x y).clm_apply (hasDerivAt_const x ((0,1):ℝ×ℝ))

private theorem hasDerivAt_mixed_prodSecond (F : ℝ×ℝ→ℝ) (hF : ContDiff ℝ ∞ F) (x y : ℝ) :
    HasDerivAt (fun s=>fderiv ℝ F (x,s) (1,0))
      (fderiv ℝ (fderiv ℝ F) (x,y) (0,1) (1,0)) y := by
  have hD := (hF.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  simpa only [zero_smul,map_zero,add_zero] using
    (hasDerivAt_prodSecond (fderiv ℝ F) hD x y).clm_apply (hasDerivAt_const y ((1,0):ℝ×ℝ))

theorem JointCD.parameter_pd {f : ℝ→(ℤ→ℝ)→ℝ} (hf : JointCD f) {f' : (ℤ→ℝ)→ℝ} {t : ℝ}
    (h : ∀ v,HasDerivAt (fun s=>f s v) (f' v) t) (j : ℤ) (v : ℤ→ℝ) :
    HasDerivAt (fun s=>Gr.pd j (f s) v) (Gr.pd j f' v) t := by
  let F : ℝ×ℝ→ℝ := fun z=>f z.1 (Function.update v j z.2)
  have hF : ContDiff ℝ ∞ F := hf.coordinatePlane j v
  have hdiff := hF.differentiable (by simp)
  have he (x : ℝ) : Gr.pd j (f x) v=fderiv ℝ F (x,v j) (0,1) :=
    (hasDerivAt_prodSecond F hdiff x (v j)).deriv
  have he' (y : ℝ) : f' (Function.update v j y)=fderiv ℝ F (t,y) (1,0) :=
    (h (Function.update v j y)).unique (hasDerivAt_prodFirst F hdiff t y)
  have h2 : Gr.pd j f' v=fderiv ℝ (fderiv ℝ F) (t,v j) (0,1) (1,0) := by
    unfold Gr.pd
    simp_rw [he']
    exact (hasDerivAt_mixed_prodSecond F hF t (v j)).deriv
  have hsym := (hF.contDiffAt (x:=(t,v j))).isSymmSndFDerivAt (by simp)
  simp_rw [he]
  rw [h2,hsym.eq (0,1) (1,0)]
  exact hasDerivAt_mixed_prodFirst F hF t (v j)

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff NNReal

variable {G : Type*} [Group G]

theorem ChartHasDerivAt.D (C : ChartConnection G) {f : ℝ→ChartFamily G} {f' : ChartFamily G} {t : ℝ}
    (hf : ChartHasDerivAt f f' t) (hs : JointChartSmooth f) :
    ChartHasDerivAt (fun u=>C.D (f u)) (C.D f') t := by
  intro n labels
  have hd : LocalHasDerivAt (fun u=>Gr.d (f u n labels)) (Gr.d (f' n labels)) t := by
    intro v I
    simp only [Gr.d_apply]
    convert HasDerivAt.sum (u:=I) (fun i _=>
      ((hs n labels (I.erase i)).parameter_pd (fun w=>hf n labels w (I.erase i)) i v).const_smul ((-1:ℤ)^(I.filter (· < i)).card)) using 1
    funext z
    simp [Finset.sum_apply]
  exact hd.add ((hf n labels).leftMul (C.form n labels))

theorem JointChartSmooth.fixedFirst (C : ChartConnection G) {f : ℝ→ChartFamily G}
    (hf : JointChartSmooth f) (a : ExpandedOperator G) :
    JointChartSmooth (fun u=>applyFirst C a (f u)) := by
  cases a with
  | translation g => exact hf.translation g
  | letter a =>
    cases a with
    | differential s => cases s; exact hf.D C; exact hf.parity
    | curvature s => cases s; exact hf.O C; exact hf
    | interval k s u =>
      cases s
      · simpa [Novikov.PathCalculus.applyFirst,TimedOperator.side,applyRealInterval_eq C k .x u] using hf.interval C k (u:=fun _ : ℝ=>(u:ℝ)) contDiff_const
      · cases k <;> first | exact hf.parity | exact hf

theorem JointChartSmooth.fixedSecond (C : ChartConnection G) {f : ℝ→ChartFamily G}
    (hf : JointChartSmooth f) (a : ExpandedOperator G) :
    JointChartSmooth (fun u=>applySecond C a (f u)) := by
  cases a with
  | translation g => exact hf.translation g⁻¹
  | letter a =>
    cases a with
    | differential s => cases s; exact hf; exact hf.D C
    | curvature s => cases s; exact hf; exact hf.O C
    | interval k s u =>
      cases s
      · exact hf
      · simpa [Novikov.PathCalculus.applySecond,TimedOperator.side,applyRealInterval_eq C k .y u] using hf.interval C k (u:=fun _ : ℝ=>(u:ℝ)) contDiff_const

theorem ChartHasDerivAt.applyFirst_all (C : ChartConnection G) {f : ℝ→ChartFamily G} {f' : ChartFamily G} {t : ℝ}
    (hf : ChartHasDerivAt f f' t) (hs : JointChartSmooth f) (a : ExpandedOperator G) :
    ChartHasDerivAt (fun u=>Novikov.PathCalculus.applyFirst C a (f u)) (Novikov.PathCalculus.applyFirst C a f') t := by
  by_cases ha : a.noDifferential
  · exact hf.applyFirst C a ha
  · cases a with
    | translation g => exact False.elim (ha trivial)
    | letter a =>
      cases a with
      | interval k s u => exact False.elim (ha trivial)
      | curvature s => exact False.elim (ha trivial)
      | differential s => cases s; exact hf.D C hs; exact hf.parity

theorem ChartHasDerivAt.applySecond_all (C : ChartConnection G) {f : ℝ→ChartFamily G} {f' : ChartFamily G} {t : ℝ}
    (hf : ChartHasDerivAt f f' t) (hs : JointChartSmooth f) (a : ExpandedOperator G) :
    ChartHasDerivAt (fun u=>Novikov.PathCalculus.applySecond C a (f u)) (Novikov.PathCalculus.applySecond C a f') t := by
  by_cases ha : a.noDifferential
  · exact hf.applySecond C a ha
  · cases a with
    | translation g => exact False.elim (ha trivial)
    | letter a =>
      cases a with
      | interval k s u => exact False.elim (ha trivial)
      | curvature s => exact False.elim (ha trivial)
      | differential s => cases s; exact hf; exact hf.D C hs

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff NNReal

variable {G : Type*} [Group G]

theorem JointChartSmooth.firstWord_fixed (C : ChartConnection G) {f : ℝ→ChartFamily G}
    (hf : JointChartSmooth f) (w : List (ExpandedOperator G)) :
    JointChartSmooth (fun u=>evaluateFirst C w (f u)) := by
  induction w with
  | nil => exact hf
  | cons a w ih => exact ih.fixedFirst C a

theorem JointChartSmooth.secondWord_fixed (C : ChartConnection G) {f : ℝ→ChartFamily G}
    (hf : JointChartSmooth f) (w : List (ExpandedOperator G)) :
    JointChartSmooth (fun u=>evaluateSecond C w (f u)) := by
  induction w generalizing f with
  | nil => exact hf
  | cons a w ih => exact ih (hf.fixedSecond C a)

theorem ChartHasDerivAt.firstWord_all (C : ChartConnection G) {f : ℝ→ChartFamily G} {f' : ChartFamily G} {t : ℝ}
    (hf : ChartHasDerivAt f f' t) (hs : JointChartSmooth f) (w : List (ExpandedOperator G)) :
    ChartHasDerivAt (fun u=>evaluateFirst C w (f u)) (evaluateFirst C w f') t := by
  induction w with
  | nil => exact hf
  | cons a w ih => exact ih.applyFirst_all C (hs.firstWord_fixed C w) a

theorem ChartHasDerivAt.secondWord_all (C : ChartConnection G) {f : ℝ→ChartFamily G} {f' : ChartFamily G} {t : ℝ}
    (hf : ChartHasDerivAt f f' t) (hs : JointChartSmooth f) (w : List (ExpandedOperator G)) :
    ChartHasDerivAt (fun u=>evaluateSecond C w (f u)) (evaluateSecond C w f') t := by
  induction w generalizing f f' with
  | nil => exact hf
  | cons a w ih => exact ih (hf.applySecond_all C hs a) (hs.fixedSecond C a)

theorem actual_contextTimeDerivative_all (C : ChartConnection G) (p q : List (ExpandedOperator G))
    (s : Side) (k : IntervalKind) (hk : k = .K ∨ k = .L) (u : ℝ≥0) (x y : ChartTestValue G) (f g : SmoothChart G) :
    HasDerivAt (fun v => contextRealIntervalValue C p q s k v x y f g)
      (smoothTimeDerivativePair C s k u ((smoothProbe x).comp (smoothFirstWord C p)) ((smoothProbe y).comp (smoothSecondWord C q))
        (smoothFirstWord C q f) (smoothSecondWord C p g)) u := by
  cases s
  · let F := smoothFirstWord C q f
    have hs := (JointChartSmooth.fixed F.property).interval C k (u:=fun z : ℝ=>z) contDiff_id
    have hf := (smoothTimeDerivative_actual C k hk u F).firstWord_all C hs p
    have hx := hf x.n x.labels (cutCoordinates x.v) x.monomial
    have hx' := hx.mul_const (y.evaluate (evaluateSecond C q (evaluateSecond C p g)))
    simpa [F,contextRealIntervalValue,smoothTimeDerivativePair,smoothProbe,smoothFirstWord_eval,smoothSecondWord_eval,ChartTestValue.evaluate] using hx'
  · let F := smoothSecondWord C p g
    have hs := (JointChartSmooth.fixed F.property).interval C k (u:=fun z : ℝ=>z) contDiff_id
    have hg := (smoothTimeDerivative_actual C k hk u F).secondWord_all C hs q
    have hy := hg y.n y.labels (cutCoordinates y.v) y.monomial
    have hy' := hy.const_mul (x.evaluate (evaluateFirst C p (if k = .K then evaluateFirst C q f else parityOperator (evaluateFirst C q f))))
    rcases hk with rfl | rfl <;> simpa [F,contextRealIntervalValue,smoothTimeDerivativePair,smoothProbe,smoothFirstWord_eval,smoothSecondWord_eval,smoothParity,ChartTestValue.evaluate] using hy'

end Novikov.PathCalculus
