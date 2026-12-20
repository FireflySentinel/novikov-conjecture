module

public import NovikovDefinitions.KernelEstimates

public import Novikov.RegularTimes

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open scoped NNReal
open Function

variable {G : Type*} [Group G]

def Invariant (C : ChartConnection G) : Prop :=
  ∀ g n b w i, C.coeff n (fun j => g * b j) w i = C.coeff n b w i

theorem RegularPathConnection.isInvariant (C : RegularPathConnection G) (t : Set.Icc (0:ℝ) 1) :
    Invariant (C.connection t) := C.invariant t



namespace ScalarStep

def acts (C : ChartConnection G) : ScalarStep G → SmoothChart G →+ SmoothChart G
  | .pass => AddMonoidHom.id _
  | .grade => smoothParity
  | .diff => smoothApply C (.differential .x)
  | .single (.translate g) => smoothTranslation g
  | .single .curvature => smoothApply C (.curvature .x)
  | .single (.interval k u) => smoothApply C (.interval k .x u)



def flip (b : Bool) (x : SmoothChart G) : SmoothChart G := if b then -x else x

def gradeIf (b : Bool) (x : SmoothChart G) : SmoothChart G := if b then smoothParity x else x

theorem flip_comp (b c : Bool) (x : SmoothChart G) : flip b (flip c x) = flip (b ^^ c) x := by
  cases b <;> cases c <;> simp [flip]

theorem map_flip (T : SmoothChart G →+ SmoothChart G) (b : Bool) (x : SmoothChart G) :
    T (flip b x) = flip b (T x) := by
  cases b <;> simp [flip]

theorem grade_comp (b : Bool) (x : SmoothChart G) :
    smoothParity (gradeIf b x) = gradeIf (!b) x := by
  cases b <;> simp [gradeIf,smoothParity_square]

theorem parity_act (C : ChartConnection G) (a : ScalarStep G) (x : SmoothChart G) :
    smoothParity (a.acts C x) = flip a.odd (a.acts C (smoothParity x)) := by
  cases a with
  | pass => rfl
  | grade => rfl
  | diff => exact smoothParity_applyTimed C (.differential .x) x
  | single a =>
    cases a with
    | translate g => rfl
    | curvature => exact smoothParity_applyTimed C (.curvature .x) x
    | interval k u =>
      cases k <;> exact smoothParity_applyTimed C (.interval _ .x u) x

theorem act_grade (C : ChartConnection G) (a : ScalarStep G) (b : Bool) (x : SmoothChart G) :
    a.acts C (gradeIf b x) = flip (b && a.odd) (gradeIf b (a.acts C x)) := by
  cases b
  · rfl
  · unfold gradeIf
    simp only [ite_true,parity_act,flip_comp]
    cases a.odd <;> rfl

def differential (C : ChartConnection G) := acts C (.diff : ScalarStep G)

theorem translation_differential {C : ChartConnection G} (h : Invariant C)
    (g : G) (x : SmoothChart G) :
    smoothTranslation g (differential C x) = differential C (smoothTranslation g x) := by
  apply Subtype.ext
  change translationOperator g (C.D x) = C.D (translationOperator g x)
  funext n b w
  have he : C.form n (fun j => g⁻¹ * b j) w = C.form n b w :=
    congrArg Gr.oneForm (funext (h g⁻¹ n b w))
  simp only [translationOperator,ChartConnection.D,covariant,he]

theorem translation_iterate {C : ChartConnection G} (h : Invariant C)
    (g : G) (r : ℕ) (x : SmoothChart G) :
    smoothTranslation g ((differential C)^[r] x) =
      (differential C)^[r] (smoothTranslation g x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iterate_succ_apply',iterate_succ_apply',translation_differential h,ih]

def run (C : ChartConnection G) : List (ScalarStep G) → SmoothChart G →+ SmoothChart G
  | [] => AddMonoidHom.id _
  | a::l => (a.acts C).comp (run C l)

def runSingle (C : ChartConnection G) : List (SingleLetter G) → SmoothChart G →+ SmoothChart G
  | [] => AddMonoidHom.id _
  | a::l => ((single a).acts C).comp (runSingle C l)

theorem runSingle_eq (C : ChartConnection G) (l : List (SingleLetter G)) (x : SmoothChart G) :
    (runSingle C l x : ChartFamily G) = applySingleWord C l x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (acts C (.single a) (runSingle C l x) : ChartFamily G) =
      applySingle C a (applySingleWord C l x)
    rw [← ih]
    cases a with
    | translate g => rfl
    | curvature => rfl
    | interval k u => cases k <;> rfl

def moving : ScalarStep G → Prop
  | .single (.translate _) => False
  | .single _ => True
  | _ => False

def Ordered (l : List (ScalarStep G)) : Prop :=
  l.Pairwise fun a b => a.moving → b ≠ .diff









omit [Group G] in
theorem outer_zero {l : List (ScalarStep G)} (h : ∀ b ∈ l, b ≠ .diff) : outer l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
    cases a with
    | diff => exact (ha rfl).elim
    | _ => exact ih hl

theorem single_iterate {C : ChartConnection G} (h : Invariant C)
    (a : SingleLetter G) (l : List (ScalarStep G))
    (ha : ∀ b ∈ l, (single a).moving → b ≠ .diff) (x : SmoothChart G) :
    acts C (single a) ((differential C)^[outer l] x) =
      (differential C)^[outer l] (acts C (single a) x) := by
  cases a with
  | translate g => exact translation_iterate h g (outer l) x
  | interval k u =>
    rw [outer_zero (fun b hb => ha b hb trivial)]
    rfl
  | curvature =>
    rw [outer_zero (fun b hb => ha b hb trivial)]
    rfl

theorem normalize {C : ChartConnection G} (h : Invariant C) (l : List (ScalarStep G))
    (hl : Ordered l) (x : SmoothChart G) :
    run C l x = flip (phase l)
      (gradeIf (parity l) ((differential C)^[outer l] (runSingle C (letters l) x))) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hl
    rw [run,AddMonoidHom.comp_apply,ih hl,map_flip,phase]
    cases a with
    | pass => simp [odd]; rfl
    | grade =>
      simp only [acts,grade_comp]
      simp [odd,parity,outer,letters]
    | diff =>
      rw [act_grade,flip_comp]
      change _ = flip _ (gradeIf (parity l) ((differential C)^[outer l+1] (runSingle C (letters l) x)))
      rw [iterate_succ_apply']
      rfl
    | single a =>
      rw [act_grade,flip_comp,single_iterate h a l ha]
      rfl

theorem differential_iterate_val (C : ChartConnection G) (r : ℕ) (x : SmoothChart G) :
    ((differential C)^[r] x : ChartFamily G) = C.D^[r] x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iterate_succ_apply',iterate_succ_apply',← ih]
    rfl



theorem normalize_apply {C : ChartConnection G} (h : Invariant C) (l : List (ScalarStep G))
    (hl : Ordered l) (ht : 2 ≤ elapsed (letters l)) (x : SmoothChart G) :
    (run C l x : ChartFamily G) = if phase l then -((smoothed l ht).operator C x)
      else (smoothed l ht).operator C x := by
  rw [normalize h l hl]
  have he : (gradeIf (parity l)
      ((differential C)^[outer l] (runSingle C (letters l) x)) : ChartFamily G) =
      (smoothed l ht).operator C x := by
    simp only [SmoothedWord.operator,smoothed,← runSingle_eq C (letters l) x,
      ← differential_iterate_val]
    cases parity l <;> rfl
  cases hp : phase l
  · exact he
  · exact congrArg Neg.neg he

end ScalarStep

end Novikov.PathCalculus
