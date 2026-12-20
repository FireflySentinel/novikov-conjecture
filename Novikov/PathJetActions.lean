module

public import Novikov.PathOperatorJets
public import Novikov.PathPairActions

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr
open scoped NNReal

variable {G : Type*} [Group G]

def smoothJet (C : ChartConnection G) (k : IntervalKind) (u : ℝ≥0) (r : ℕ) : ChartEnd G where
  toFun f := ⟨C.intervalJet k u r f,C.intervalJet_smooth k u r f f.property⟩
  map_add' f g := Subtype.ext (C.intervalJet_add k u r f g f.property g.property)
  map_zero' := by
    apply Subtype.ext
    have h := C.intervalJet_add k u r (0:ChartFamily G) 0 (smoothCharts G).zero_mem (smoothCharts G).zero_mem
    simp only [add_zero] at h
    change C.intervalJet k u r 0=0
    exact (add_left_cancel (show C.intervalJet k u r 0+0=C.intervalJet k u r 0+C.intervalJet k u r 0 by simpa using h)).symm

theorem smoothJet_zero (C : ChartConnection G) (k : IntervalKind) (u : ℝ≥0) :
    smoothJet C k u 0=smoothApply C (.interval k .x u) := by
  apply AddMonoidHom.ext; intro f
  exact Subtype.ext (C.intervalJet_zero k u f)

abbrev smoothD (C : ChartConnection G) : ChartEnd G := smoothApply C (.differential .x)
abbrev smoothO (C : ChartConnection G) : ChartEnd G := smoothApply C (.curvature .x)

theorem smoothDK_jet (C : ChartConnection G) (u : ℝ≥0) (r : ℕ) :
    (smoothD C).comp (smoothJet C .K u r) - (smoothJet C .K u r).comp (smoothD C) = -smoothJet C .L u r := by
  apply AddMonoidHom.ext; intro f
  exact Subtype.ext (C.DK_jet_commutator u r f f.property)

theorem smoothDH_jet (C : ChartConnection G) (u : ℝ≥0) (r : ℕ) :
    (smoothD C).comp (smoothJet C .H u r) + (smoothJet C .H u r).comp (smoothD C) = smoothJet C .K u (r+1) + smoothJet C .Y u r := by
  apply AddMonoidHom.ext; intro f
  exact Subtype.ext (C.DH_jet_commutator u r f f.property)

theorem smoothDL_jet (C : ChartConnection G) (u : ℝ≥0) (r : ℕ) :
    (smoothD C).comp (smoothJet C .L u r) + (smoothJet C .L u r).comp (smoothD C) =
      -((smoothO C).comp (smoothJet C .K u r) - (smoothJet C .K u r).comp (smoothO C)) := by
  apply AddMonoidHom.ext; intro f
  exact Subtype.ext (C.DL_jet_commutator u r f f.property)

theorem smoothDY_jet (C : ChartConnection G) (u : ℝ≥0) (r : ℕ) :
    (smoothD C).comp (smoothJet C .Y u r) - (smoothJet C .Y u r).comp (smoothD C) =
      (smoothO C).comp (smoothJet C .H u r) - (smoothJet C .H u r).comp (smoothO C) + smoothJet C .L u (r+1) := by
  apply AddMonoidHom.ext; intro f
  exact Subtype.ext (C.DY_jet_commutator u r f f.property)

theorem smoothParity_jet (C : ChartConnection G) (k : IntervalKind) (u : ℝ≥0) (r : ℕ) :
    smoothParity.comp (smoothJet C k u r) =
      if k = .H ∨ k = .L then -((smoothJet C k u r).comp smoothParity) else (smoothJet C k u r).comp smoothParity := by
  by_cases h : k = .H ∨ k = .L
  · rw [ite_eq_left h]
    apply AddMonoidHom.ext; intro f
    apply Subtype.ext
    change parityOperator (C.intervalJet k u r f)= -C.intervalJet k u r (parityOperator f)
    simpa only [ite_eq_left h] using C.intervalJet_bar k u r f f.property
  · rw [ite_eq_right h]
    apply AddMonoidHom.ext; intro f
    apply Subtype.ext
    change parityOperator (C.intervalJet k u r f)=C.intervalJet k u r (parityOperator f)
    simpa only [ite_eq_right h] using C.intervalJet_bar k u r f f.property

theorem smoothD_parity (C : ChartConnection G) :
    smoothParity.comp (smoothD C)= -((smoothD C).comp smoothParity) := by
  apply AddMonoidHom.ext; intro f
  exact smoothParity_applyTimed C (.differential .x) f

theorem smoothO_parity (C : ChartConnection G) :
    smoothParity.comp (smoothO C)=(smoothO C).comp smoothParity := by
  apply AddMonoidHom.ext; intro f
  exact smoothParity_applyTimed C (.curvature .x) f

theorem smoothO_D (C : ChartConnection G) : (smoothD C).comp (smoothO C)=(smoothO C).comp (smoothD C) := by
  apply AddMonoidHom.ext; intro f
  exact smoothD_O_commute C .x .x f

theorem smoothParity_comp_square : (smoothParity : ChartEnd G).comp smoothParity = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext; intro f; exact smoothParity_square f

theorem smoothD_translation (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (g : G) :
    (smoothD (R.connection τ)).comp (smoothTranslation g)=(smoothTranslation g).comp (smoothD (R.connection τ)) := by
  apply AddMonoidHom.ext; intro f; exact Subtype.ext (translation_D_chart R τ g f)

theorem smoothO_translation (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (g : G) :
    (smoothO (R.connection τ)).comp (smoothTranslation g)=(smoothTranslation g).comp (smoothO (R.connection τ)) := by
  apply AddMonoidHom.ext; intro f
  apply Subtype.ext
  change (R.connection τ).O (translationOperator g f)=translationOperator g ((R.connection τ).O f)
  have h1 := (R.connection τ).D_square (translationOperator g f) (fun n labels=>f.property n _)
  have h2 := (R.connection τ).D_square (f:ChartFamily G) f.property
  rw [← h1,← h2]
  rw [translation_D_chart R τ g,translation_D_chart R τ g]

theorem smoothParity_translation (g : G) :
    (smoothParity : ChartEnd G).comp (smoothTranslation g)=(smoothTranslation g).comp smoothParity := by
  apply AddMonoidHom.ext; intro f; rfl

def atomEnd (C : ChartConnection G) (time : ℝ≥0→ℝ≥0) (a : Atom) : ChartEnd G :=
  match a.op with
  | .differential _ => smoothD C
  | .curvature _ => smoothO C
  | .interval k _ u => smoothJet C k (time u) a.deriv

def baseJetAction (C : ChartConnection G) (time : ℝ≥0→ℝ≥0) (a : Atom) : PairAction G :=
  if a.op.side = .x then pairAction (atomEnd C time a) (AddMonoidHom.id _)
  else pairAction (if a.odd then smoothParity else AddMonoidHom.id _) (atomEnd C time a)

def translationAction (g : G) : PairAction G := pairAction (smoothTranslation g) (smoothTranslation g⁻¹)

def jetAction (C : ChartConnection G) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (a : Atom) : PairAction G :=
  match a.op with
  | .interval _ _ u => baseJetAction C time a*translationAction (tr u)
  | _ => baseJetAction C time a

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open scoped NNReal

variable {G : Type*} [Group G]

theorem baseJet_bracket (C : ChartConnection G) (time : ℝ≥0→ℝ≥0) (s : Side) (a : Atom)
    (hne : a.op ≠ .differential s) :
    baseJetAction C time (Atom.D s)*baseJetAction C time a -
      a.sign • (baseJetAction C time a*baseJetAction C time (Atom.D s)) =
      evaluateTerms (baseJetAction C time) (Atom.bracket s a) := by
  rcases a with ⟨op,r⟩
  cases s <;> cases op with
  | differential t =>
    cases t <;>
      simp [Atom.D,Atom.sign,Atom.odd,Atom.bracket,baseJetAction,atomEnd,TimedOperator.side,
        evaluateTerms,pairAction_mul,smoothD_parity,pairAction_neg_left] at hne ⊢
  | curvature t =>
    cases t <;> simp [Atom.D,Atom.sign,Atom.odd,Atom.bracket,baseJetAction,atomEnd,TimedOperator.side,
      evaluateTerms,pairAction_mul,smoothO_D,smoothO_parity]
  | interval k t u =>
    cases t <;> cases k <;>
      simp [Atom.D,Atom.O,Atom.interval,Atom.sign,Atom.odd,Atom.bracket,baseJetAction,atomEnd,TimedOperator.side,
        evaluateTerms,evaluateWord,pairAction_mul,smoothD_parity,smoothParity_jet,smoothParity_comp_square,
        pairAction_neg_left,← sub_eq_add_neg]
    all_goals first
      | rw [← pairAction_add_left,smoothDH_jet,pairAction_add_left]
      | rw [← pairAction_sub_left,smoothDK_jet,pairAction_neg_left]
      | rw [← pairAction_sub_left,smoothDY_jet,pairAction_add_left,pairAction_sub_left]; abel
      | rw [← pairAction_add_left,smoothDL_jet,pairAction_neg_left,pairAction_sub_left]; abel
      | have hh := congrArg (pairAction (AddMonoidHom.id (SmoothChart G))) (smoothDH_jet C (time u) r)
        rw [pairAction_add_right,pairAction_add_right] at hh
        exact (add_comm _ _).trans hh
      | rw [← neg_sub,← pairAction_sub_right,smoothDK_jet,pairAction_neg_right]; abel
      | rw [← neg_sub,← pairAction_sub_right,smoothDY_jet,pairAction_add_right,pairAction_sub_right]; abel
      | rw [add_comm _ _,← pairAction_add_right,smoothDL_jet,pairAction_neg_right,pairAction_sub_right]; abel

theorem translationAction_D (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (time : ℝ≥0→ℝ≥0)
    (s : Side) (g : G) :
    translationAction g*baseJetAction (R.connection τ) time (Atom.D s)=
      baseJetAction (R.connection τ) time (Atom.D s)*translationAction g := by
  cases s <;> simp [translationAction,baseJetAction,atomEnd,Atom.D,Atom.odd,TimedOperator.side,
    pairAction_mul,smoothD_translation,smoothParity_translation]

theorem translationAction_O (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (time : ℝ≥0→ℝ≥0)
    (s : Side) (g : G) :
    translationAction g*baseJetAction (R.connection τ) time (Atom.O s)=
      baseJetAction (R.connection τ) time (Atom.O s)*translationAction g := by
  cases s <;> simp [translationAction,baseJetAction,atomEnd,Atom.O,Atom.odd,TimedOperator.side,
    pairAction_mul,smoothO_translation]

theorem jetAction_bracket (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G)
    (s : Side) (a : Atom) (hne : a.op ≠ .differential s) :
    jetAction (R.connection τ) time tr (Atom.D s)*jetAction (R.connection τ) time tr a -
      a.sign • (jetAction (R.connection τ) time tr a*jetAction (R.connection τ) time tr (Atom.D s)) =
      evaluateTerms (jetAction (R.connection τ) time tr) (Atom.bracket s a) := by
  have h := baseJet_bracket (R.connection τ) time s a hne
  rcases a with ⟨op,r⟩
  cases op with
  | differential t => exact h
  | curvature t => exact h
  | interval k t u =>
    change baseJetAction _ time (Atom.D s) * (baseJetAction _ time _ * translationAction (tr u)) - _ •
      (baseJetAction _ time _ * translationAction (tr u) * baseJetAction _ time (Atom.D s)) = _
    rw [mul_assoc _ (translationAction (tr u)),translationAction_D R τ time s,
      ← mul_assoc,← mul_assoc,← smul_mul_assoc,← sub_mul,h]
    cases s <;> cases t <;> cases k <;>
      simp [Atom.bracket,Atom.O,Atom.interval,evaluateTerms,evaluateWord,jetAction,add_mul,mul_assoc]
    all_goals congr 1; exact (translationAction_O R τ time _ _).symm

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open scoped NNReal

variable {G : Type*} [Group G]

theorem jetAction_reduction (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G)
    (a b : Atom) (h : b.rank < a.rank) :
    evaluateWord (jetAction (R.connection τ) time tr) [a,b] =
      evaluateTerms (jetAction (R.connection τ) time tr) (pairReduction a b) := by
  let F := jetAction (R.connection τ) time tr
  by_cases hb : b.rank = 0
  · have hd : b.op=.differential .x := by
      rcases b with ⟨op,r⟩
      cases op with
      | differential t => cases t <;> simp [Atom.rank] at hb ⊢
      | curvature t => simp [Atom.rank] at hb
      | interval k t u => simp [Atom.rank] at hb
    have hne : a.op ≠ .differential .x := by intro he; simp [Atom.rank,he] at h
    have he : F b=F (Atom.D .x) := by simp [F,jetAction,baseJetAction,atomEnd,hd,Atom.D,Atom.odd]
    have H := jetAction_bracket R τ time tr .x a hne
    change F (Atom.D .x)*F a-a.sign • (F a*F (Atom.D .x))=_ at H
    rw [← he] at H
    have hsign : a.sign = 1 ∨ a.sign = -1 := by unfold Atom.sign; split <;> simp
    have hscale (z : ℤ) (l : List (ℤ × AtomWord)) :
        evaluateTerms F (scaleTerms z l)=z • evaluateTerms F l := by
      induction l with
      | nil => simp [evaluateTerms,scaleTerms]
      | cons r l ih =>
        change (z*r.1) • evaluateWord F r.2 + evaluateTerms F (scaleTerms z l) =
          z • (r.1 • evaluateWord F r.2 + evaluateTerms F l)
        rw [ih,smul_add,mul_smul]
    change _ = evaluateTerms F (pairReduction a b)
    rw [pairReduction_head]
    have hcorr : pairCorrections a b = scaleTerms (-a.sign) (Atom.bracket .x a) := by
      simp [pairCorrections,hb,scaleTerms]
    rw [hcorr]
    change F a * F b = pairSign a b • (F b * F a) + evaluateTerms F (scaleTerms (-a.sign) (Atom.bracket .x a))
    rw [hscale,← H]
    rw [pairSign,ite_eq_left hb]
    rcases hsign with hsign|hsign <;> rw [hsign] <;> simp
  · have hbpos : 0 < b.rank := Nat.pos_of_ne_zero hb
    have ha : a.op=.differential .y := by
      rcases a with ⟨op,r⟩
      cases op with
      | differential t =>
        cases t <;> simp [Atom.rank] at h ⊢
      | curvature t => exfalso; exact hb (Nat.lt_one_iff.mp h)
      | interval k t u => exfalso; exact hb (Nat.lt_one_iff.mp h)
    have hne : b.op ≠ .differential .y := by intro he; simp [Atom.rank,he,ha] at h
    have he : F a=F (Atom.D .y) := by simp [F,jetAction,baseJetAction,atomEnd,ha,Atom.D,Atom.odd]
    have H := jetAction_bracket R τ time tr .y b hne
    change F (Atom.D .y)*F b-b.sign • (F b*F (Atom.D .y))=_ at H
    rw [← he] at H
    change _ = evaluateTerms F (pairReduction a b)
    rw [pairReduction_head]
    have hcorr : pairCorrections a b = Atom.bracket .y b := by simp [pairCorrections,hb]
    rw [hcorr]
    change F a*F b = pairSign a b • (F b*F a)+evaluateTerms F (Atom.bracket .y b)
    rw [pairSign,ite_eq_right hb,← H]
    abel

theorem quantitative_actual_normal_form (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (time : ℝ≥0→ℝ≥0) (tr : ℝ≥0→G) (w : AtomWord) :
    ∃ l : List (ℤ × AtomWord), NormalExpansionFor (jetAction (R.connection τ) time tr) w l ∧
      l.length ≤ (1+3*w.length^2)^(dCount w+1) :=
  quantitative_normal_form_for _ (fun a b h=>jetAction_reduction R τ time tr a b h) w

end Novikov.PathCalculus
