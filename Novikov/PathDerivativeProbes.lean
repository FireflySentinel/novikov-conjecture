module

public import Novikov.PathJetScalarWord

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr JetScalarStep Function
open scoped NNReal ContDiff

variable {G : Type*} [Group G]

theorem localDerivs_add (l : List ℤ) (f g : LocalForm) (hf : Gr.GCD ∞ f) (hg : Gr.GCD ∞ g) :
    localDerivs l (f+g)=localDerivs l f+localDerivs l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [localDerivs,ih,localDerivs,localDerivs]
    funext v
    exact gpd_add i ((localDerivs_smooth l f hf).of_le (by simp)) ((localDerivs_smooth l g hg).of_le (by simp)) v

theorem localDerivs_neg (l : List ℤ) (f : LocalForm) :
    localDerivs l (-f)= -localDerivs l f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [localDerivs,ih,localDerivs]
    funext v
    exact gpd_neg i _ v

theorem localDerivs_bar (l : List ℤ) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    localDerivs l (fun v=>Gr.bar (f v))=fun v=>Gr.bar (localDerivs l f v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [localDerivs,ih,localDerivs]
    funext v
    ext I
    simp only [Gr.gpd_apply,Gr.bar_apply]
    exact Gr.pd_zsmul _ ((localDerivs_smooth l f hf I).of_le (by simp)) _ _

def smoothDerivativeProbe (x : ChartTestValue G) (r : List ℤ) : ChartProbe G where
  toFun f := localDerivs r (f.val x.n x.labels) (cutCoordinates x.v) x.monomial
  map_zero' := by
    rw [localDerivs_coeff]
    exact congrFun (formCoordinateDerivs_zero r) _
  map_add' f g := by
    change localDerivs r (f.val x.n x.labels + g.val x.n x.labels) (cutCoordinates x.v) x.monomial = _
    rw [localDerivs_add _ _ _ (f.property _ _) (g.property _ _)]
    rfl

theorem derivativeProbe_parity_abs (x : ChartTestValue G) (r : List ℤ) (f : SmoothChart G) :
    |smoothDerivativeProbe x r (smoothParity f)|=|smoothDerivativeProbe x r f| := by
  change |localDerivs r (fun v=>Gr.bar (f.val x.n x.labels v)) (cutCoordinates x.v) x.monomial|=_
  rw [localDerivs_bar _ _ (f.property _ _)]
  rw [Gr.bar_apply,abs_zsmul,abs_pow,abs_neg,abs_one,one_pow,one_smul]
  rfl

theorem scalarRun_jet_normal_derivative_abs (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (l : List (JetScalarStep G)) (hl : Ordered l) (x : ChartTestValue G) (q : List ℤ) :
    |smoothDerivativeProbe x q (run (R.connection τ) l ⟨x.form.charts,x.form.smooth⟩)| =
      |localDerivs q (((R.connection τ).D^[outer l] (applySingleJetWord (R.connection τ) (letters l) x.form.charts)) x.n x.labels) (cutCoordinates x.v) x.monomial| := by
  let C := R.connection τ
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  change |smoothDerivativeProbe x q (run C l f)|=_
  rw [JetScalarStep.normalize (R.isInvariant τ) l hl]
  have he : (((differential C)^[outer l] (runSingle C (letters l) f) : SmoothChart G) : ChartFamily G) =
      C.D^[outer l] (applySingleJetWord C (letters l) f) := by
    rw [differential_iterate_val,runSingle_eq]
  cases phase l <;> cases parity l <;> simp [JetScalarStep.flip,gradeIf,derivativeProbe_parity_abs]
  all_goals
    change |localDerivs q (((differential C)^[outer l] (runSingle C (letters l) f)).val x.n x.labels) (cutCoordinates x.v) x.monomial|=_
    rw [he]

end Novikov.PathCalculus
