module

public import Novikov.WallSurgery.Tori.CobordismOfEquivTransport
public import Novikov.WallSurgery.Tori.CobordismOfEquivMatrix

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold closedModel)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal
  (ProjectionBundle StableFraming appendStab liftTo contMDiffAt_liftTo ModelEmbedding Recharted
    toRecharted ofRecharted injective_mfderiv_of_eventually contMDiffAt_interval)

variable {k n : ℕ} (y : StructureRep k n)

variable {y' : StructureRep k n} (D : FaceHomotopy y y')

def faceLevel (p : FaceProduct y) : ℝ := 16 * (faceDepth y (p.val y).1 - (p.val y).2 ^ 2)

def faceCut (p : FaceProduct y) : ℝ :=
  faceClamp ((1 / 2 - faceDepth y (p.val y).1) * (32 / 7)) *
    faceClamp (2 - 2 * faceLevel y p)

def faceAngleAt (p : FaceProduct y) : ℝ := faceCut y p * (Real.pi * (p.val y).2 / 4)

def faceRadial (p : FaceProduct y) : ℝ := 1 + 15 * faceCut y p

def faceShear (p : FaceProduct y) : ℝ := 16 * faceCut y p * (p.val y).2

def faceNormalScale (p : FaceProduct y) : ℝ :=
  1 + faceCut y p * ((1 - faceLevel y p / 2) * Real.pi / 4 - 1)

def faceTangentScale (p : FaceProduct y) : ℝ :=
  1 + faceCut y p * ((1 - faceLevel y p / 2) * Real.cos (Real.pi * (p.val y).2 / 4) /
    (1 - faceDepth y (p.val y).1 / 2) - 1)

def faceFrame (p : FaceProduct y) : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
  faceMatrix (faceDir y (p.val y).1) (faceAngleAt y p) (faceRadial y p) (faceShear y p)
    (faceNormalScale y p) (faceTangentScale y p)

theorem faceCut_eq_zero {p : FaceProduct y} (h : 1 / 2 ≤ faceDepth y (p.val y).1) :
    faceCut y p = 0 := by
  rw [faceCut, faceClamp_of_nonpos (by linarith), zero_mul]

theorem faceFrame_of_cut_eq_zero {p : FaceProduct y} (h : faceCut y p = 0)
    (q : (Fin k → ℝ) × ℝ) : faceFrame y p q = Fin.snoc (α := fun _ => ℝ) q.1 q.2 := by
  have h1 : faceAngleAt y p = 0 := by rw [faceAngleAt, h, zero_mul]
  have h2 : faceRadial y p = 1 := by rw [faceRadial, h, mul_zero, add_zero]
  have h3 : faceShear y p = 0 := by rw [faceShear, h, mul_zero, zero_mul]
  have h4 : faceNormalScale y p = 1 := by rw [faceNormalScale, h, zero_mul, add_zero]
  have h5 : faceTangentScale y p = 1 := by rw [faceTangentScale, h, zero_mul, add_zero]
  rw [faceFrame, h1, h2, h3, h4, h5, faceMatrix_trivial]

theorem injective_faceFrame (p : FaceProduct y) : Injective (faceFrame y p) := by
  by_cases h : faceCut y p = 0
  · intro q r hqr
    rw [faceFrame_of_cut_eq_zero y h, faceFrame_of_cut_eq_zero y h] at hqr
    exact Prod.ext (funext fun i => by
      have h1 := congrFun hqr i.castSucc
      rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at h1) (by
      have h1 := congrFun hqr (Fin.last k)
      rwa [Fin.snoc_last, Fin.snoc_last] at h1)
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  have hd : faceDepth y (p.val y).1 < 1 / 2 := by
    have h3 := pos_of_faceClamp_ne_zero h1
    linarith
  have hs : faceLevel y p < 1 := by
    have h3 := pos_of_faceClamp_ne_zero h2
    linarith
  have hτ : (p.val y).2 ^ 2 ≤ faceDepth y (p.val y).1 := by
    have h3 := p.sq_le y
    rwa [faceHeight, faceWeight_of_le hd.le] at h3
  have hs0 : 0 ≤ faceLevel y p := mul_nonneg (by norm_num) (sub_nonneg.2 hτ)
  have hc0 : 0 ≤ faceCut y p := mul_nonneg (faceClamp_nonneg _) (faceClamp_nonneg _)
  have hc1 : faceCut y p ≤ 1 :=
    (mul_le_of_le_one_right (faceClamp_nonneg _) (faceClamp_le_one _)).trans (faceClamp_le_one _)
  have hcp : 0 < faceCut y p := lt_of_le_of_ne hc0 (Ne.symm h)
  have convex : ∀ x : ℝ, 0 < x → 0 < 1 + faceCut y p * (x - 1) := fun x hx => by
    have e : 1 + faceCut y p * (x - 1) = (1 - faceCut y p) + faceCut y p * x := by ring
    rw [e]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hc1) (mul_pos hcp hx)
  have hτ1 : |(p.val y).2| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    linarith
  have hcos : 0 < Real.cos (Real.pi * (p.val y).2 / 4) := by
    have hp := Real.pi_pos
    have h3 := abs_lt.1 hτ1
    have h4 := mul_lt_mul_of_pos_left h3.1 hp
    have h5 := mul_lt_mul_of_pos_left h3.2 hp
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine faceMatrix_injective (norm_faceDir y (hd.trans (by norm_num))) _ _ ?_ ?_ ?_
  · exact (show 0 < faceRadial y p by
      rw [faceRadial]
      linarith).ne'
  · refine (convex _ (div_pos (mul_pos ?_ Real.pi_pos) (by norm_num))).ne'
    linarith
  · refine (convex _ (div_pos (mul_pos ?_ hcos) ?_)).ne'
    · linarith
    · have h3 := faceDepth_nonneg y (p.val y).1
      linarith

theorem continuous_faceFrame :
    Continuous fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) => faceFrame y z.1 z.2 := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  have hd : Continuous fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) =>
      faceDepth y (z.1.val y).1 :=
    (continuous_faceDepth y).comp ((continuous_faceTilde y).comp continuous_fst)
  by_cases h : 1 / 2 < faceDepth y (z₀.1.val y).1
  · have h1 : ContinuousAt (fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) =>
        (Fin.snoc (α := fun _ => ℝ) z.2.1 z.2.2 : Fin (k + 1) → ℝ)) z₀ :=
      (Continuous.finSnoc (A := fun _ => ℝ) (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)).continuousAt
    refine h1.congr ?_
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with z hz
    exact (faceFrame_of_cut_eq_zero y (faceCut_eq_zero y hz.le) _).symm
  have h1 : faceDepth y (z₀.1.val y).1 < 1 := lt_of_le_of_lt (not_lt.1 h) (by norm_num)
  have hτ : Continuous fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) => (z.1.val y).2 :=
    (continuous_faceTau y).comp continuous_fst
  have hs : Continuous fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) => faceLevel y z.1 :=
    continuous_const.mul (hd.sub (hτ.pow 2))
  have hc : Continuous fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) => faceCut y z.1 :=
    (continuous_faceClamp.comp ((continuous_const.sub hd).mul continuous_const)).mul
      (continuous_faceClamp.comp (continuous_const.sub (continuous_const.mul hs)))
  have hZ : Continuous fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) =>
      ((y.map (z.1.val y).1).1 : EuclideanSpace ℝ (Fin k)) :=
    continuous_subtype_val.comp (continuous_fst.comp
      (y.map.continuous.comp ((continuous_faceTilde y).comp continuous_fst)))
  have hv : ∀ i, ContinuousAt (fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) =>
      faceDir y (z.1.val y).1 i) z₀ := fun i => by
    have h2 : ContinuousAt (fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) =>
        faceDir y (z.1.val y).1) z₀ := by
      refine (hZ.norm.continuousAt.inv₀ ?_).smul hZ.continuousAt
      rw [norm_of_faceDepth_lt y h1]
      exact (show (0 : ℝ) < 1 - faceDepth y (z₀.1.val y).1 / 2 by linarith).ne'
    exact (PiLp.continuous_apply 2 _ i).continuousAt.comp h2
  have hq : ∀ i, ContinuousAt (fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) => z.2.1 i) z₀ :=
    fun i => ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt
  have hq2 : ContinuousAt (fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) => z.2.2) z₀ :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hpar : ContinuousAt (fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) =>
      ∑ j, faceDir y (z.1.val y).1 j * z.2.1 j) z₀ :=
    tendsto_finsetSum _ fun j _ => (hv j).mul (hq j)
  have hα : ContinuousAt (fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) =>
      faceAngleAt y z.1) z₀ :=
    (hc.mul ((continuous_const.mul hτ).div_const 4)).continuousAt
  have ha : ContinuousAt (fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) => faceRadial y z.1) z₀ :=
    (continuous_const.add (continuous_const.mul hc)).continuousAt
  have hb : ContinuousAt (fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) => faceShear y z.1) z₀ :=
    ((continuous_const.mul hc).mul hτ).continuousAt
  have hn : ContinuousAt (fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) =>
      faceNormalScale y z.1) z₀ :=
    (continuous_const.add (hc.mul ((((continuous_const.sub (hs.div_const 2)).mul
      continuous_const).div_const 4).sub continuous_const))).continuousAt
  have he : ContinuousAt (fun z : FaceProduct y × ((Fin k → ℝ) × ℝ) =>
      faceTangentScale y z.1) z₀ := by
    refine continuousAt_const.add (hc.continuousAt.mul (ContinuousAt.sub ?_ continuousAt_const))
    refine (((continuous_const.sub (hs.div_const 2)).mul (Real.continuous_cos.comp
      ((continuous_const.mul hτ).div_const 4))).continuousAt).div
        (continuous_const.sub (hd.div_const 2)).continuousAt ?_
    exact (show (0 : ℝ) < 1 - faceDepth y (z₀.1.val y).1 / 2 by linarith).ne'
  have hP := (ha.mul hpar).add (hb.mul hq2)
  have hQ := hn.mul hq2
  have hcos := Real.continuous_cos.continuousAt.comp hα
  have hsin := Real.continuous_sin.continuousAt.comp hα
  refine continuousAt_pi.2 fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    refine ((hsin.mul hP).add (hcos.mul hQ)).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, faceFrame, faceMatrix_apply,
      faceMatrixFun, Fin.snoc_last]
  | cast i =>
    refine ((((hcos.mul hP).sub (hsin.mul hQ)).mul (hv i)).add
      (he.mul ((hq i).sub (hpar.mul (hv i))))).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply, faceFrame,
      faceMatrix_apply, faceMatrixFun, Fin.snoc_castSucc]

end Novikov.WallSurgery.Tori
