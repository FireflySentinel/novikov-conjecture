module

public import Novikov.KernelIntegral
public import Novikov.PathContinuity

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Sampling MeasureTheory ScalarStep IntegratedWords Function Set
open scoped NNReal ContDiff Classical

variable {G : Type*} [Group G] {m : ℕ}

section

variable {X : Type*} [TopologicalSpace X] {f : X → Path G}

def FixedLabels (f : X → Path G) :=
  ∃ (n : ℕ) (c : X → Chart G n) (b : Fin (n+1) → G),
    (∀ x, (c x).labels = b) ∧ Continuous (fun x => (c x).cuts) ∧ ∀ x, (c x).path = f x

omit [Group G] in
theorem FixedLabels.measurable [MeasurableSpace X] [OpensMeasurableSpace X]
    (hf : FixedLabels f) : Measurable f := by
  obtain ⟨n,c,b,hb,hc,he⟩ := hf
  change @Measurable _ _ _ (MeasurableSpace.comap pathTestCoordinates _) _
  rw [measurable_comap_iff]
  have e : pathTestCoordinates ∘ f = (chartCoordinates b) ∘ fun x => (c x).cuts := by
    funext x
    rw [Function.comp_apply,Function.comp_apply,← he,← chartCoordinates_eq_pathCoordinates,hb]
  rw [e]
  exact measurable_pi_iff.mpr fun i =>
    ((continuous_apply i).comp ((chartCoordinates_continuous b).comp hc)).measurable

omit [Group G] in
theorem FixedLabels.append (hf : FixedLabels f) (g : G) (u : X → ℝ≥0) (hu : Continuous u) :
    FixedLabels (fun x => (f x).append g (u x)) := by
  obtain ⟨n,c,b,hb,hc,he⟩ := hf
  refine ⟨n+1,fun x => (c x).append g (u x),Fin.snoc b g,?_,?_,?_⟩
  · intro x
    simp [Chart.append,hb x]
  · refine continuous_pi fun i => ?_
    induction i using Fin.lastCases with
    | last =>
      simp only [Chart.append,Fin.snoc_last]
      exact (continuous_subtype_val.comp hu).neg
    | cast i =>
      simp only [Chart.append,Fin.snoc_castSucc]
      exact ((continuous_apply i).comp hc).sub (continuous_subtype_val.comp hu)
  · intro x
    rw [Chart.append_path,he]

theorem FixedLabels.translate (hf : FixedLabels f) (g : G) :
    FixedLabels (fun x => (f x).translate g) := by
  obtain ⟨n,c,b,hb,hc,he⟩ := hf
  refine ⟨n,fun x => (c x).translate g,fun i => g * b i,?_,hc,?_⟩
  · intro x
    simp only [Chart.translate,hb x]
  · intro x
    rw [Chart.translate_path,he]

end

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → Path G}

theorem FixedLabels.step (hf : FixedLabels f) (s : Side) (a : ParamOperator X G) (ha : a.smooth) :
    FixedLabels (fun x => advance (f x) ((a.specialize x).stepFor s)) := by
  cases a with
  | translation g =>
    exact hf.translate (if s = .x then g else g⁻¹)⁻¹
  | curvature t | differential t =>
    cases s <;> cases t <;> exact hf
  | interval k t u =>
    have hu : Continuous (fun x => Real.toNNReal (u x)) :=
      continuous_real_toNNReal.comp (show ContDiff ℝ ∞ u from ha).continuous
    simp only [ParamOperator.specialize,ExpandedOperator.stepFor,advance_letter,Path.appendOn]
    by_cases h : s=t
    · simp only [h,ite_true]
      exact hf.append _ _ hu
    · simp only [h,ite_false]
      exact hf

def paramSteps (s : Side) (l : List (ParamOperator X G)) (x : X) : List (ScalarStep G) :=
  (l.map (ParamOperator.specialize x)).map (ExpandedOperator.stepFor s)

theorem FixedLabels.steps (s : Side) (l : List (ParamOperator X G)) (hl : ∀ a ∈ l, a.smooth)
    (hf : FixedLabels f) : FixedLabels (fun x => (paramSteps s l x).foldl advance (f x)) := by
  induction l generalizing f with
  | nil => exact hf
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp hl
    exact ih hl (hf.step s a ha)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem paramSteps_phase (s : Side) (l : List (ParamOperator X G)) (x y : X) :
    parity (paramSteps s l x) = parity (paramSteps s l y) ∧
      phase (paramSteps s l x) = phase (paramSteps s l y) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    have e (z : X) : paramSteps s (a::l) z =
        (a.specialize z).stepFor s :: paramSteps s l z := rfl
    rw [e,e,phase,phase,ih.1,ih.2]
    cases a with
    | translation g =>
      simp [ParamOperator.specialize,ExpandedOperator.stepFor,parity,ih.1]
    | differential t | curvature t =>
      cases s <;> cases t <;>
        simp [ParamOperator.specialize,ExpandedOperator.stepFor,TimedOperator.onSide,TimedOperator.side,
          TimedOperator.odd,parity,ih.1]
    | interval k t u =>
      cases s <;> cases t <;> cases k <;>
        simp [ParamOperator.specialize,ExpandedOperator.stepFor,TimedOperator.onSide,TimedOperator.side,
          TimedOperator.odd,parity,odd,ih.1]

end

variable (q : IntegratedWord m) (g : Fin (m+1) → G) (s : Side)

def listOnSide := if s = .x then expandedParamWord q.word g else (expandedParamWord q.word g).reverse

theorem listOnSide_smooth : ∀ a ∈ listOnSide q g s, a.smooth := by
  intro a ha
  apply expandedParamWord_smooth q.word g a
  unfold listOnSide at ha
  split at ha <;> simpa using ha

theorem paramSteps_list (u : Times m) :
    paramSteps s (listOnSide q g s) u = expandedSide q u g s := by
  unfold paramSteps listOnSide expandedSide program
  split <;> simp only [List.map_reverse,expandedParamWord_specialize]

theorem wordSign_constant (u v : Times m) :
    wordSign q u g s = wordSign q v g s := by
  rw [wordSign,wordSign,← paramSteps_list,← paramSteps_list,
    (paramSteps_phase s (listOnSide q g s) u v).2]

def endpoint (u : Times m) :=
  ((standardChart G).terminal (letters (expandedSide q u g s))).2.path

theorem endpoint_fixedLabels : FixedLabels (endpoint q g s) := by
  have h : FixedLabels (fun _ : Times m => (standardChart G).2.path) :=
    ⟨0,fun _ => (standardChart G).2,fun _ => 1,fun _ => rfl,continuous_const,fun _ => rfl⟩
  have e : endpoint q g s = fun u =>
      (paramSteps s (listOnSide q g s) u).foldl advance (standardChart G).2.path := by
    funext u
    rw [endpoint,FullChart.terminal_steps,paramSteps_list]
  rw [e]
  exact FixedLabels.steps s _ (listOnSide_smooth q g s) h

theorem endpoint_measurable : Measurable (endpoint q g s) :=
  (endpoint_fixedLabels q g s).measurable

theorem endpoint_eq (u : Times m) (hu : u ∈ orthant m)
    (ht : ∀ t, 2 ≤ IntegratedWords.sideTime q t u) :
    endpoint q g s u = (kernelSide q u g hu ht s).path := rfl

end Novikov.PathCalculus
