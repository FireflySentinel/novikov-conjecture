module

public import NovikovDefinitions.Transport

public import Novikov.ChartMonomials
public import Novikov.PathTrace

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped NNReal

variable {G : Type*} [Group G]



namespace FullChart

def eval (c : FullChart G) (f : ChartFamily G) : Gr ℝ :=
  f c.1 c.2.labels (cutCoordinates c.2.cuts)





omit [Group G] in
theorem coordinates_append {n : ℕ} (c : Chart G n) (g : G) (u : ℝ≥0) :
    moveCuts (chartAxes n) n (update (cutCoordinates c.cuts) n u) =
      cutCoordinates (c.append g u).cuts := by
  funext i
  by_cases hi : i = n
  · subst i
    rw [moveCuts,ite_eq_left rfl,update_self]
    have h := cutCoordinates_axis (c.append g u).cuts (Fin.last n)
    rw [Fin.val_last] at h
    rw [h]
    simp only [Chart.append, Fin.snoc_last]
  rw [moveCuts,ite_eq_right hi,update_of_ne hi,update_self]
  by_cases h : i ∈ chartAxes n
  · rw [ite_eq_left h]
    rw [chartAxes, Finset.mem_Ico] at h
    let j : Fin n := ⟨i.toNat,by omega⟩
    have he : i = (j.val:ℤ) := by unfold j; simp; omega
    rw [he,cutCoordinates_axis,show (j.val:ℤ) = (j.castSucc.val:ℤ) from rfl,
      cutCoordinates_axis (c.append g u).cuts j.castSucc]
    simp only [Chart.append, Fin.snoc_castSucc]
  · rw [ite_eq_right h]
    rw [chartAxes,Finset.mem_Ico] at h
    rw [cutCoordinates,cutCoordinates,
      dite_eq_right (show ¬(0 ≤ i ∧ i.toNat < n) by omega),
      dite_eq_right (show ¬(0 ≤ i ∧ i.toNat < n+1) by omega)]

def omitL (j : ℤ) : Gr ℝ →ₗ[ℝ] Gr ℝ where
  toFun := omitAxis j
  map_add' f g := by ext I; simp only [omitAxis_apply, Gr.add_apply]; split <;> simp
  map_smul' c f := by ext I; simp only [omitAxis_apply,Gr.smul_apply, RingHom.id_apply]; split <;> simp

def insL (j : ℤ) : Gr ℝ →ₗ[ℝ] Gr ℝ where
  toFun := ins j
  map_add' := map_add _
  map_smul' c f := by
    ext I
    simp only [ins_apply,Gr.smul_apply,RingHom.id_apply]
    split
    · rw [smul_zero]
    · exact smul_comm _ _ _

def interiorL (S : Finset ℤ) : Gr ℝ →ₗ[ℝ] Gr ℝ := ∑ j ∈ S, insL j

theorem interiorL_apply (S : Finset ℤ) (f : Gr ℝ) : interiorL S f = interior S f := by
  rw [interiorL, LinearMap.sum_apply, interior_apply]
  rfl

def leftL (a : Gr ℝ) : Gr ℝ →ₗ[ℝ] Gr ℝ := LinearMap.mul ℝ _ a

def motionL (S : Finset ℤ) (j : ℤ) : Gr ℝ →ₗ[ℝ] Gr ℝ :=
  omitL j + (leftL (dv j)).comp ((omitL j).comp (-interiorL (insert j S)))

theorem motionL_apply (S : Finset ℤ) (j : ℤ) (f : Gr ℝ) :
    motionL S j f = omitAxis j f + dv j * omitAxis j (-interior (insert j S) f) := by
  simp only [motionL, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply, interiorL_apply]
  rfl

def intervalL (S : Finset ℤ) (j : ℤ) (a : (ℤ → ℝ) → ℤ → ℝ) (v : ℤ → ℝ)
    (k : IntervalKind) : Gr ℝ →ₗ[ℝ] Gr ℝ :=
  let c := pulledConnectionCoeff S j a
  let W := transportWeight j c v • motionL S j
  let K := (omitL j).comp W
  let H := (insL j).comp W
  match k with
  | .K => K
  | .H => H
  | .Y => -((leftL (curvatureIntegral j c v)).comp H)
  | .L => (leftL (curvatureIntegral j c v)).comp K

def stepL (C : ChartConnection G) (c : FullChart G) :
    SingleLetter G → Gr ℝ →ₗ[ℝ] Gr ℝ
  | .translate _ => LinearMap.id
  | .curvature => leftL (Gr.d (C.form c.1 c.2.labels) (cutCoordinates c.2.cuts))
  | .interval k u => intervalL (chartAxes c.1) c.1 (C.coeff (c.1+1) (Fin.snoc c.2.labels 1))
      (update (cutCoordinates c.2.cuts) c.1 u) k

theorem eval_single (C : ChartConnection G) (c : FullChart G) (a : SingleLetter G)
    (f : ChartFamily G) :
    c.eval (applySingle C a f) = c.stepL C a ((c.next a).eval f) := by
  cases a with
  | translate g => rfl
  | curvature => rfl
  | interval k u =>
    rcases c with ⟨n,c⟩
    have h : motionPullback (chartAxes n) n (f (n+1) (Fin.snoc c.labels 1))
        (update (cutCoordinates c.cuts) n u) =
        motionL (chartAxes n) n (f (n+1) (Fin.snoc c.labels 1)
          (cutCoordinates (c.append 1 u).cuts)) := by
      simp only [motionL_apply, motionPullback, motionHorizontal, motionVertical, horizontal,
        Function.comp_apply, coordinates_append c 1 u]
    cases k <;> simp only [eval,applySingle,ChartConnection.H,ChartConnection.K,
      ChartConnection.Y,ChartConnection.L,evalAtTime,weightedK,weightedH,weightedY,weightedL,
      horizontal,vertical,weightedPullback,h,stepL,next,intervalL,LinearMap.comp_apply,
      LinearMap.smul_apply,LinearMap.neg_apply] <;> rfl

def traceL (C : ChartConnection G) (c : FullChart G) :
    List (SingleLetter G) → Gr ℝ →ₗ[ℝ] Gr ℝ
  | [] => LinearMap.id
  | a::l => (c.stepL C a).comp (traceL C (c.next a) l)

theorem eval_trace (C : ChartConnection G) (c : FullChart G) (l : List (SingleLetter G))
    (f : ChartFamily G) :
    c.eval (applySingleWord C l f) = c.traceL C l ((c.terminal l).eval f) := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    change c.eval (applySingle C a (applySingleWord C l f)) = _
    rw [eval_single,ih]
    rfl

def rowCoefficient (C : ChartConnection G) (c : FullChart G) (l : List (SingleLetter G))
    (I : Finset ℤ) (hc : Chart.Regular (c.terminal l).2.cuts)
    (J : Finset (Fin (c.terminal l).2.path.jumps.card)) : ℝ :=
  c.traceL C l (basisMonomial (J.map ((c.terminal l).2.survivor hc).toEmbedding)) I

theorem eval_row (C : ChartConnection G) (c : FullChart G) (l : List (SingleLetter G))
    (I : Finset ℤ) (hc : Chart.Regular (c.terminal l).2.cuts) (f : TestForm G) :
    c.eval (applySingleWord C l f.charts) I =
      ∑ J : Finset (Fin (c.terminal l).2.path.jumps.card),
        c.rowCoefficient C l I hc J * (RowIndex.ofPath (c.terminal l).2.path J).eval f.charts := by
  rw [eval_trace, eval, test_chart_expansion f _ hc, map_sum, Gr.sum_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, Gr.smul_apply, smul_eq_mul, mul_comm]
  rfl

end FullChart

end Novikov.PathCalculus
