module

public import Novikov.BumpMultiply
public import Novikov.PathFullMotionDerivativeBound
public import Novikov.ChartFaceMotion
public import Novikov.PathExtractionDerivatives

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Sampling Set Function
open scoped ContDiff Classical NNReal

variable {X : Type*} {P : Submodule ℝ (X → ℝ)} {T : Set ℤ} {v : ℤ → ℝ}

structure ProbedScalar (P : Submodule ℝ (X→ℝ)) (T : Set ℤ) (v : ℤ→ℝ)
    (F : X → (ℤ→ℝ) → ℝ) : Prop where
  smooth : ∀ x, Gr.CD ∞ (F x)
  mem : ∀ q : List ℤ, (∀ i∈q, i∈T) → (fun x => formCoordinateDerivs q (F x) v) ∈ P

namespace ProbedScalar

variable {F H : X → (ℤ→ℝ) → ℝ}

theorem zero : ProbedScalar P T v (fun _ _ => 0) := by
  refine ⟨fun _ => Gr.CD.const 0,fun q hq => ?_⟩
  clear hq
  have he : formCoordinateDerivs q (fun _ => 0) = 0 := by
    induction q with
    | nil => rfl
    | cons i q ih =>
      rw [formCoordinateDerivs,ih]
      funext w
      simp [Gr.pd]
  simp only [he]
  exact P.zero_mem

theorem add (hf : ProbedScalar P T v F) (hg : ProbedScalar P T v H) :
    ProbedScalar P T v (fun x w => F x w + H x w) := by
  refine ⟨fun x => (hf.smooth x).add (hg.smooth x),fun q hq => ?_⟩
  have e (x : X) := formCoordinateDerivs_add q (F x) (H x) (hf.smooth x) (hg.smooth x)
  simp_rw [e]
  exact P.add_mem (hf.mem q hq) (hg.mem q hq)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → X → (ℤ→ℝ) → ℝ}
    (hf : ∀ i, ProbedScalar P T v (f i)) :
    ProbedScalar P T v (fun x w => ∑ i∈s, f i x w) := by
  refine ⟨fun x => Gr.CD.sum fun i _ => (hf i).smooth x,fun q hq => ?_⟩
  have e (x : X) := formCoordinateDerivs_sum s q (fun i => f i x) (fun i => (hf i).smooth x)
  simp_rw [e]
  rw [show (fun x => ∑ i∈s, formCoordinateDerivs q (f i x) v) =
    ∑ i∈s, (fun x => formCoordinateDerivs q (f i x) v) by ext; simp]
  exact P.sum_mem fun i _ => (hf i).mem q hq

private theorem split_right {q : List ℤ} (hq : ∀ i∈q,i∈T) (a : List ℤ×List ℤ)
    (ha : a ∈ derivSplit q) : ∀ i∈a.2,i∈T := by
  induction q generalizing a with
  | nil => simp [derivSplit] at ha; subst a; simp
  | cons i q ih =>
    have hq' := fun j hj => hq j (List.mem_cons_of_mem i hj)
    rcases List.mem_append.mp ha with h|h <;> obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    · exact ih hq' p hp
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hk
      · exact hq _ List.mem_cons_self
      · exact ih hq' p hp j hk

theorem mul_left (hf : ProbedScalar P T v F) (f : (ℤ→ℝ)→ℝ) (hc : Gr.CD ∞ f) :
    ProbedScalar P T v (fun x w => f w * F x w) := by
  refine ⟨fun x => hc.mul (hf.smooth x),fun q hq => ?_⟩
  have e (x : X) := formCoordinateDerivs_mul f (F x) hc (hf.smooth x) q
  simp_rw [e]
  suffices hs : ∀ l : List (List ℤ×List ℤ), (∀ a∈l, a∈derivSplit q) →
      (fun x => (l.map (fun a => formCoordinateDerivs a.1 f v * formCoordinateDerivs a.2 (F x) v)).sum) ∈ P from
    hs _ (fun _ h => h)
  intro l
  induction l with
  | nil => intro; exact P.zero_mem
  | cons a l ih =>
    intro hl
    simp only [List.map_cons,List.sum_cons]
    exact P.add_mem
      (P.smul_mem (formCoordinateDerivs a.1 f v) (hf.mem _ (split_right hq a (hl _ List.mem_cons_self))))
      (ih (fun _ h => hl _ (List.mem_cons_of_mem a h)))

theorem zsmul (hf : ProbedScalar P T v F) (z : ℤ) :
    ProbedScalar P T v (fun x w => z • F x w) := by
  simp_rw [zsmul_eq_mul]
  exact hf.mul_left _ (Gr.CD.const _)

theorem neg (hf : ProbedScalar P T v F) : ProbedScalar P T v (fun x w => -F x w) := by
  simpa only [neg_one_zsmul] using hf.zsmul (-1)

theorem pd (hf : ProbedScalar P univ v F) (i : ℤ) :
    ProbedScalar P univ v (fun x => Gr.pd i (F x)) := by
  refine ⟨fun x => (hf.smooth x).pd (by simp) _,fun q hq => ?_⟩
  clear hq
  have he (x : X) : formCoordinateDerivs q (Gr.pd i (F x)) = formCoordinateDerivs (q++[i]) (F x) := by
    induction q with
    | nil => rfl
    | cons _ _ ih => rw [formCoordinateDerivs,ih];rfl
  simp_rw [he]
  exact hf.mem _ (by simp)

theorem move (S : Finset ℤ) (j : ℤ) (hf : ProbedScalar P univ (moveCuts S j v) F) :
    ProbedScalar P {i | i ≠ j} v (fun x => F x ∘ moveCuts S j) := by
  refine ⟨fun x => cd_moveCuts S j (hf.smooth x),fun q hq => ?_⟩
  have he (x : X) : formCoordinateDerivs q (F x ∘ moveCuts S j) =
      formCoordinateDerivs q (F x) ∘ moveCuts S j := by
    induction q with
    | nil => rfl
    | cons i q ih =>
      rw [formCoordinateDerivs,ih (fun k hk => hq k (List.mem_cons_of_mem i hk)),formCoordinateDerivs]
      exact funext (pd_moveCuts_other S (hq i List.mem_cons_self)
        ((coordinateDerivs_smooth _ (hf.smooth x) q).of_le (by simp)))
  simp_rw [he]
  exact hf.mem q (by simp)

end ProbedScalar

def ProbedForm (P : Submodule ℝ (X → ℝ)) (T : Set ℤ) (v : ℤ→ℝ) (F : X→LocalForm) : Prop :=
  ∀ I : Finset ℤ, ProbedScalar P T v (fun x w => F x w I)

namespace ProbedForm

variable {F H : X→LocalForm}

theorem add (hf : ProbedForm P T v F) (hg : ProbedForm P T v H) :
    ProbedForm P T v (fun x w => F x w + H x w) := fun I => (hf I).add (hg I)

theorem neg (hf : ProbedForm P T v F) :
    ProbedForm P T v (fun x w => -F x w) := fun I => (hf I).neg

theorem bar (hf : ProbedForm P T v F) :
    ProbedForm P T v (fun x w => Gr.bar (F x w)) := fun I => (hf I).zsmul _

theorem mul_left (hf : ProbedForm P T v F) (f : LocalForm) (hs : Gr.GCD ∞ f) :
    ProbedForm P T v (fun x w => f w * F x w) := by
  intro I
  simp only [Gr.mul_apply]
  exact ProbedScalar.sum _ fun J => ((hf (I \ J)).mul_left _ (hs J)).zsmul _

theorem smul_left (hf : ProbedForm P T v F) (f : (ℤ→ℝ)→ℝ) (hs : Gr.CD ∞ f) :
    ProbedForm P T v (fun x w => f w • F x w) :=
  fun I => (hf I).mul_left _ hs

theorem exterior (hf : ProbedForm P univ v F) :
    ProbedForm P univ v (fun x => Gr.d (F x)) := by
  intro I
  simp only [Gr.d_apply]
  exact ProbedScalar.sum _ fun i => ((hf (I.erase i)).pd i).zsmul _

theorem horizontal (hf : ProbedForm P T v F) (j : ℤ) :
    ProbedForm P T v (fun x => PathCalculus.horizontal j (F x)) := by
  intro I
  by_cases hi : j∈I
  · simpa only [PathCalculus.horizontal,Gr.omitAxis_apply,ite_eq_left hi] using
      (ProbedScalar.zero (X:=X) (P:=P) (T:=T) (v:=v))
  · simpa only [PathCalculus.horizontal,Gr.omitAxis_apply,ite_eq_right hi] using hf I

theorem vertical (hf : ProbedForm P T v F) (j : ℤ) :
    ProbedForm P T v (fun x => PathCalculus.vertical j (F x)) := by
  intro I
  simp only [PathCalculus.vertical,Gr.ins_apply]
  by_cases hi : j∈I
  · simp only [ite_eq_left hi]
    exact ProbedScalar.zero
  · simp only [ite_eq_right hi]
    exact (hf _).zsmul _

theorem interior (hf : ProbedForm P T v F) (s : Finset ℤ) :
    ProbedForm P T v (fun x w => Gr.interior s (F x w)) := by
  intro I
  simp only [Gr.interior_apply,Gr.sum_apply]
  exact ProbedScalar.sum _ fun i => hf.vertical i I

theorem weighted (S : Finset ℤ) (j : ℤ) (hf : ProbedForm P univ (moveCuts S j v) F)
    (c : (ℤ→ℝ)→ℤ→ℝ) (hc : ∀ i, Gr.CD ∞ (fun w => c w i)) :
    ProbedForm P {i | i≠j} v (fun x => weightedPullback S j c (F x)) := by
  have hm : ProbedForm P {i | i≠j} v (fun x => F x ∘ moveCuts S j) :=
    fun I => ProbedScalar.move S j (hf I)
  have hp := (hm.horizontal j).add
    (((hm.interior (insert j S)).neg.horizontal j).mul_left (fun _ => Gr.dv j) (fun _ => Gr.CD.const _))
  apply hp.smul_left (transportWeight j (pulledConnectionCoeff S j c))
  change Gr.CD ∞ (fun w => Real.exp (timeIntegral j (fun z => pulledConnectionCoeff S j c z j) w))
  exact Gr.CD.comp Real.contDiff_exp (cd_timeIntegral j (pulledConnectionCoeff_smooth S j c hc j))

theorem restrict (hf : ProbedForm P T v F) {S : Set ℤ} (hs : S ⊆ T) :
    ProbedForm P S v F := fun I => ⟨(hf I).smooth,fun q hq => (hf I).mem q (fun i hi => hs (hq i hi))⟩

theorem eval (j : ℤ) (u : ℝ) (hf : ProbedForm P {i|i≠j} (update v j u) F) :
    ProbedForm P {i|i≠j} v (fun x => evalAtTime j u (F x)) := by
  intro I
  refine ⟨fun x => evalAtTime_smooth (fun J => (hf J).smooth x) j u I,fun q hq => ?_⟩
  have e (x : X) : localDerivs q (evalAtTime j u (F x)) = evalAtTime j u (localDerivs q (F x)) := by
    induction q with
    | nil => rfl
    | cons i q ih =>
      rw [localDerivs,ih (fun k hk => hq k (List.mem_cons_of_mem i hk)),localDerivs]
      exact gpd_evaluation_other (hq i List.mem_cons_self) u _
  have e' (x : X) : formCoordinateDerivs q (fun w => evalAtTime j u (F x) w I) v =
      formCoordinateDerivs q (fun w => F x w I) (update v j u) := by
    rw [← localDerivs_coeff,← localDerivs_coeff,e]
    rfl
  simp_rw [e']
  exact (hf I).mem q hq

end ProbedForm

end Novikov.PathCalculus
