module

public import Novikov.PathJetActions
public import Novikov.PathJetBounds
public import Novikov.PathSyntaxSides

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open scoped NNReal
open Function

variable {G : Type*} [Group G]

inductive JetScalarStep (G : Type*) where
  | pass
  | grade
  | diff
  | single (a : JetSingleLetter G)

namespace JetScalarStep

def acts (C : ChartConnection G) : JetScalarStep G → SmoothChart G →+ SmoothChart G
  | .pass => AddMonoidHom.id _
  | .grade => smoothParity
  | .diff => smoothApply C (.differential .x)
  | .single (.translate g,_) => smoothTranslation g
  | .single (.curvature,_) => smoothApply C (.curvature .x)
  | .single (.interval k u,r) => smoothJet C k u r

def odd : JetScalarStep G → Bool
  | .diff => true
  | .single (.interval .H _,_) => true
  | .single (.interval .L _,_) => true
  | _ => false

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

theorem parity_act (C : ChartConnection G) (a : JetScalarStep G) (x : SmoothChart G) :
    smoothParity (a.acts C x) = flip a.odd (a.acts C (smoothParity x)) := by
  cases a with
  | pass => rfl
  | grade => rfl
  | diff => exact smoothParity_applyTimed C (.differential .x) x
  | single a =>
    rcases a with ⟨a,r⟩
    cases a with
    | translate g => rfl
    | curvature => exact smoothParity_applyTimed C (.curvature .x) x
    | interval k u =>
      have he := congrArg (fun T : ChartEnd G => T x) (smoothParity_jet C k u r)
      cases k <;> exact he

theorem act_grade (C : ChartConnection G) (a : JetScalarStep G) (b : Bool) (x : SmoothChart G) :
    a.acts C (gradeIf b x) = flip (b && a.odd) (gradeIf b (a.acts C x)) := by
  cases b
  · rfl
  · unfold gradeIf
    simp only [ite_true,parity_act,flip_comp]
    cases a.odd <;> rfl

def differential (C : ChartConnection G) := acts C (.diff : JetScalarStep G)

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

def run (C : ChartConnection G) : List (JetScalarStep G) → SmoothChart G →+ SmoothChart G
  | [] => AddMonoidHom.id _
  | a::l => (a.acts C).comp (run C l)

def runSingle (C : ChartConnection G) : List (JetSingleLetter G) → SmoothChart G →+ SmoothChart G
  | [] => AddMonoidHom.id _
  | a::l => ((single a).acts C).comp (runSingle C l)

theorem runSingle_eq (C : ChartConnection G) (l : List (JetSingleLetter G)) (x : SmoothChart G) :
    (runSingle C l x : ChartFamily G) = applySingleJetWord C l x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (acts C (.single a) (runSingle C l x) : ChartFamily G) =
      applySingleJet C a (applySingleJetWord C l x)
    rw [← ih]
    rcases a with ⟨a,r⟩
    cases a <;> rfl

def moving : JetScalarStep G → Prop
  | .single (.translate _,_) => False
  | .single _ => True
  | _ => False

def Ordered (l : List (JetScalarStep G)) : Prop :=
  l.Pairwise fun a b => a.moving → b ≠ .diff

def letters : List (JetScalarStep G) → List (JetSingleLetter G)
  | [] => []
  | .single a::l => a::letters l
  | _::l => letters l

def outer : List (JetScalarStep G) → ℕ
  | [] => 0
  | .diff::l => outer l + 1
  | _::l => outer l

def parity : List (JetScalarStep G) → Bool
  | [] => false
  | .grade :: l => !(parity l)
  | _ :: l => parity l

def phase : List (JetScalarStep G) → Bool
  | [] => false
  | a::l => (phase l) ^^ (parity l && a.odd)

omit [Group G] in
theorem outer_zero {l : List (JetScalarStep G)} (h : ∀ b ∈ l, b ≠ .diff) : outer l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
    cases a with
    | diff => exact (ha rfl).elim
    | _ => exact ih hl

theorem single_iterate {C : ChartConnection G} (h : Invariant C)
    (a : JetSingleLetter G) (l : List (JetScalarStep G))
    (ha : ∀ b ∈ l, (single a).moving → b ≠ .diff) (x : SmoothChart G) :
    acts C (single a) ((differential C)^[outer l] x) =
      (differential C)^[outer l] (acts C (single a) x) := by
  rcases a with ⟨a,r⟩
  cases a with
  | translate g => exact translation_iterate h g (outer l) x
  | interval k u =>
    rw [outer_zero (fun b hb => ha b hb trivial)]
    rfl
  | curvature =>
    rw [outer_zero (fun b hb => ha b hb trivial)]
    rfl

theorem normalize {C : ChartConnection G} (h : Invariant C) (l : List (JetScalarStep G))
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

end JetScalarStep

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open JetScalarStep
open scoped NNReal

variable {G : Type*} [Group G]

def Atom.scalarSteps (s : Side) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (a : Atom) : List (JetScalarStep G) :=
  let letter := if a.op.side=s then
    match a.op with
    | .interval k _ u => JetScalarStep.single (.interval k (time u),a.deriv)
    | .curvature _ => .single (.curvature,0)
    | .differential _ => .diff
  else if s=.x ∧ a.odd then .grade else .pass
  match a.op with
  | .interval _ _ u => [letter,.single (.translate (if s=.x then tr u else (tr u)⁻¹),0)]
  | _ => [letter]

def jetProgram (s : Side) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (w : AtomWord) : List (JetScalarStep G) :=
  let L := w.flatMap (Atom.scalarSteps s time tr)
  if s=.x then L else L.reverse

theorem JetScalarStep.run_append (C : ChartConnection G) (l q : List (JetScalarStep G)) :
    run C (l++q) = (run C l).comp (run C q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (a.acts C).comp (run C (l++q))=_
    rw [ih]
    rfl

theorem jetAction_atom_program (C : ChartConnection G) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (a : Atom) :
    jetAction C time tr a =
      pairAction (run C (a.scalarSteps .x time tr)) (run C (a.scalarSteps .y time tr).reverse) := by
  rcases a with ⟨op,r⟩
  cases op with
  | interval k s u =>
    cases k <;> cases s <;> simp [jetAction,baseJetAction,atomEnd,Atom.scalarSteps,Atom.odd,TimedOperator.side,
      translationAction,pairAction_mul,run,acts]
  | differential s =>
    cases s <;> simp [jetAction,baseJetAction,atomEnd,Atom.scalarSteps,Atom.odd,TimedOperator.side,run,acts]
  | curvature s =>
    cases s <;> simp [jetAction,baseJetAction,atomEnd,Atom.scalarSteps,Atom.odd,TimedOperator.side,run,acts]

theorem jetAction_word_program (C : ChartConnection G) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (w : AtomWord) :
    evaluateWord (jetAction C time tr) w=pairAction (run C (jetProgram .x time tr w)) (run C (jetProgram .y time tr w)) := by
  induction w with
  | nil => exact pairAction_one.symm
  | cons a l ih =>
    change jetAction C time tr a*evaluateWord (jetAction C time tr) l=_
    rw [jetAction_atom_program,ih,pairAction_mul]
    simp [jetProgram,List.flatMap_cons,List.reverse_append,JetScalarStep.run_append]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open JetScalarStep
open scoped NNReal

variable {G : Type*} [Group G]

theorem Atom.scalarSteps_moving (a : Atom) (s : Side) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G)
    (v : JetScalarStep G) (hv : v∈a.scalarSteps s time tr) (hm : v.moving) : a.rank=1 := by
  rcases a with ⟨op,r⟩
  cases op with
  | differential t =>
    cases s <;> cases t <;> simp [Atom.scalarSteps,TimedOperator.side,Atom.odd] at hv <;>
      subst v <;> simp [moving] at hm
  | curvature t => rfl
  | interval k t u => rfl

theorem Atom.scalarSteps_diff (a : Atom) (s : Side) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G)
    (h : JetScalarStep.diff∈a.scalarSteps s time tr) : a.rank=if s=.x then 0 else 2 := by
  rcases a with ⟨op,r⟩
  cases op with
  | differential t => cases s <;> cases t <;> simp [Atom.scalarSteps,TimedOperator.side,Atom.odd,Atom.rank] at h ⊢
  | curvature t => cases s <;> cases t <;> simp [Atom.scalarSteps,TimedOperator.side,Atom.odd] at h
  | interval k t u => cases s <;> cases t <;> cases k <;> simp [Atom.scalarSteps,TimedOperator.side,Atom.odd] at h

theorem Atom.scalarSteps_ordered (a : Atom) (s : Side) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) :
    Ordered (a.scalarSteps s time tr) ∧ Ordered (a.scalarSteps s time tr).reverse := by
  rcases a with ⟨op,r⟩
  cases op with
  | differential t => cases s <;> cases t <;> simp [Atom.scalarSteps,TimedOperator.side,Atom.odd,Ordered]
  | curvature t => cases s <;> cases t <;> simp [Atom.scalarSteps,TimedOperator.side,Atom.odd,Ordered]
  | interval k t u => cases s <;> cases t <;> cases k <;> simp [Atom.scalarSteps,TimedOperator.side,Atom.odd,Ordered,moving]

theorem jetProgram_ordered (s : Side) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (w : AtomWord) (hw : IsNormal w) :
    Ordered (jetProgram s time tr w) := by
  induction w with
  | nil => cases s <;> exact List.Pairwise.nil
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hw
    have H := ih hl
    cases s with
    | x =>
      change Ordered (a.scalarSteps .x time tr++l.flatMap (Atom.scalarSteps .x time tr))
      apply List.pairwise_append.mpr
      refine ⟨(a.scalarSteps_ordered .x time tr).1,H,?_⟩
      intro p hp q hq hm hbad
      subst q
      obtain ⟨b,hb,hq⟩ := List.mem_flatMap.mp hq
      have h1 := a.scalarSteps_moving .x time tr p hp hm
      have h2 := b.scalarSteps_diff .x time tr hq
      have h3 := ha b hb
      simp at h2
      omega
    | y =>
      simp only [jetProgram,show Side.y≠Side.x from by decide,ite_false,List.flatMap_cons,List.reverse_append]
      apply List.pairwise_append.mpr
      refine ⟨H,(a.scalarSteps_ordered .y time tr).2,?_⟩
      intro p hp q hq hm hbad
      subst q
      obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp (by simpa using hp)
      have h1 := b.scalarSteps_moving .y time tr p hp hm
      have h2 := a.scalarSteps_diff .y time tr (by simpa using hq)
      have h3 := ha b hb
      simp at h2
      omega

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open JetScalarStep
open scoped NNReal

variable {G : Type*} [Group G]

omit [Group G] in
theorem JetScalarStep.letters_append (l r : List (JetScalarStep G)) : letters (l++r)=letters l++letters r := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [letters,ih]

omit [Group G] in
theorem JetScalarStep.outer_append (l r : List (JetScalarStep G)) : outer (l++r)=outer l+outer r := by
  induction l with
  | nil => simp [outer]
  | cons a l ih => cases a <;> simp [outer,ih,Nat.add_comm,Nat.add_left_comm]

omit [Group G] in
theorem JetScalarStep.letters_reverse (l : List (JetScalarStep G)) : letters l.reverse=(letters l).reverse := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [JetScalarStep.letters_append,letters,ih]

omit [Group G] in
theorem JetScalarStep.outer_reverse (l : List (JetScalarStep G)) : outer l.reverse=outer l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [JetScalarStep.outer_append,outer,ih,Nat.add_comm]

def jetUnderlying (l : List (JetScalarStep G)) : List (SingleLetter G) := (letters l).map Prod.fst
def jetBudget (l : List (JetScalarStep G)) : ℕ := ((letters l).map Prod.snd).sum+outer l

omit [Group G] in
theorem jetUnderlying_append (l r : List (JetScalarStep G)) :
    jetUnderlying (l++r)=jetUnderlying l++jetUnderlying r := by simp [jetUnderlying,JetScalarStep.letters_append]

omit [Group G] in
theorem jetUnderlying_reverse (l : List (JetScalarStep G)) :
    jetUnderlying l.reverse=(jetUnderlying l).reverse := by simp [jetUnderlying,JetScalarStep.letters_reverse,List.map_reverse]

omit [Group G] in
theorem jetBudget_append (l r : List (JetScalarStep G)) : jetBudget (l++r)=jetBudget l+jetBudget r := by
  simp [jetBudget,JetScalarStep.letters_append,JetScalarStep.outer_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

omit [Group G] in
theorem jetBudget_reverse (l : List (JetScalarStep G)) : jetBudget l.reverse=jetBudget l := by
  simp [jetBudget,JetScalarStep.letters_reverse,JetScalarStep.outer_reverse,List.map_reverse]

omit [Group G] in
theorem intervalNumber_append (l r : List (SingleLetter G)) : intervalNumber (l++r)=intervalNumber l+intervalNumber r := by
  induction l with
  | nil => simp [intervalNumber]
  | cons a l ih => cases a <;> simp [intervalNumber,ih,Nat.add_comm,Nat.add_left_comm]

omit [Group G] in
theorem traceFactorWeight_append (l r : List (SingleLetter G)) :
    traceFactorWeight (l++r)=traceFactorWeight l+traceFactorWeight r := by simp [traceFactorWeight]

theorem jetProgram_pairIntervals (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (w : AtomWord) :
    intervalNumber (jetUnderlying (jetProgram .x time tr w)) + intervalNumber (jetUnderlying (jetProgram .y time tr w))=atomIntervals w := by
  simp only [jetProgram,ite_true,show Side.y≠Side.x from by decide,ite_false,jetUnderlying_reverse,intervalNumber_reverse]
  induction w with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨op,r⟩
    cases op with
    | differential t | curvature t =>
      cases t <;> simp [List.flatMap_cons,Atom.scalarSteps,Atom.odd,TimedOperator.side,
        jetUnderlying,letters,intervalNumber,atomIntervals,Atom.kind,OperatorKind.intervalCount] at ih ⊢ <;> omega
    | interval k t u =>
      cases t <;> cases k <;> simp [List.flatMap_cons,Atom.scalarSteps,Atom.odd,TimedOperator.side,
        jetUnderlying,letters,intervalNumber,atomIntervals,Atom.kind,OperatorKind.intervalCount] at ih ⊢ <;> omega

theorem jetProgram_pairBudget (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (w : AtomWord) :
    jetBudget (jetProgram .x time tr w)+jetBudget (jetProgram .y time tr w) ≤ atomBudget w := by
  simp only [jetProgram,ite_true,show Side.y≠Side.x from by decide,ite_false,jetBudget_reverse]
  induction w with
  | nil => exact le_rfl
  | cons a l ih =>
    rcases a with ⟨op,r⟩
    cases op with
    | differential t | curvature t =>
      cases t <;> simp [List.flatMap_cons,Atom.scalarSteps,Atom.odd,TimedOperator.side,
        jetBudget,letters,outer,atomBudget,Atom.rank,Atom.dCount] at ih ⊢ <;> omega
    | interval k t u =>
      cases t <;> cases k <;> simp [List.flatMap_cons,Atom.scalarSteps,Atom.odd,TimedOperator.side,
        jetBudget,letters,outer,atomBudget,Atom.rank,Atom.dCount] at ih ⊢ <;> omega

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open JetScalarStep
open scoped NNReal

variable {G : Type*} [Group G]

theorem jetProgram_pairWeight (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (w : AtomWord) :
    traceFactorWeight (jetUnderlying (jetProgram .x time tr w)) + traceFactorWeight (jetUnderlying (jetProgram .y time tr w)) +
       outer (jetProgram .x time tr w)+outer (jetProgram .y time tr w)=atomWeight w := by
  simp only [jetProgram,ite_true,show Side.y≠Side.x from by decide,ite_false,jetUnderlying_reverse,traceFactorWeight_reverse,JetScalarStep.outer_reverse]
  induction w with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨op,r⟩
    cases op with
    | differential t | curvature t =>
      cases t <;> simp [List.flatMap_cons,Atom.scalarSteps,Atom.odd,TimedOperator.side,
        jetUnderlying,letters,outer,traceFactorWeight,SingleLetter.factorDegree,atomWeight,Atom.kind,OperatorKind.weight] at ih ⊢ <;> omega
    | interval k t u =>
      cases t <;> cases k <;> simp [List.flatMap_cons,Atom.scalarSteps,Atom.odd,TimedOperator.side,
        jetUnderlying,letters,outer,traceFactorWeight,SingleLetter.factorDegree,atomWeight,Atom.kind,OperatorKind.weight] at ih ⊢ <;> omega

theorem jetProgram_length (s : Side) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (w : AtomWord) :
    (jetUnderlying (jetProgram s time tr w)).length ≤ w.length+atomIntervals w := by
  have h (l : List Atom) :
      (jetUnderlying (l.flatMap (Atom.scalarSteps s time tr))).length ≤ l.length+atomIntervals l := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      rcases a with ⟨op,r⟩
      cases op with
      | differential t | curvature t =>
        cases s <;> cases t <;> simp [List.flatMap_cons,Atom.scalarSteps,Atom.odd,TimedOperator.side,
          jetUnderlying,letters,atomIntervals,Atom.kind,OperatorKind.intervalCount] at ih ⊢ <;> omega
      | interval k t u =>
        cases s <;> cases t <;> cases k <;> simp [List.flatMap_cons,Atom.scalarSteps,Atom.odd,TimedOperator.side,
          jetUnderlying,letters,atomIntervals,Atom.kind,OperatorKind.intervalCount] at ih ⊢ <;> omega
  cases s <;> simpa [jetProgram,jetUnderlying_reverse] using h w

def atomActualTime (s : Side) (time : ℝ≥0→ℝ≥0) (w : AtomWord) : ℝ :=
    ((atomVariables w).map fun p=>if p.1=s then (time p.2:ℝ) else 0).sum

omit [Group G] in
theorem jetElapsed_append (l r : List (SingleLetter G)) : elapsed (l++r)=elapsed l+elapsed r := by simp [elapsed]

theorem jetProgram_time (s : Side) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (w : AtomWord) :
    elapsed (jetUnderlying (jetProgram s time tr w))=atomActualTime s time w := by
  have h (l : List Atom) :
    elapsed (jetUnderlying (l.flatMap (Atom.scalarSteps s time tr)))=atomActualTime s time l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons,jetUnderlying_append,jetElapsed_append,ih]
      rcases a with ⟨op,r⟩
      cases op with
      | differential t | curvature t =>
        cases s <;> cases t <;> simp [Atom.scalarSteps,Atom.odd,TimedOperator.side,jetUnderlying,letters,
          elapsed,SingleLetter.duration,atomActualTime,atomVariables,List.filterMap_cons,Atom.variable]
      | interval k t u =>
        cases s <;> cases t <;> cases k <;> simp [Atom.scalarSteps,Atom.odd,TimedOperator.side,jetUnderlying,letters,
          elapsed,SingleLetter.duration,atomActualTime,atomVariables,Atom.variable]
  cases s <;> simpa [jetProgram,jetUnderlying_reverse,elapsed,List.map_reverse] using h w

end Novikov.PathCalculus
