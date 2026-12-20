module

public import Novikov.PathCore

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open scoped NNReal

def Atom.kind (a : Atom) : OperatorKind := match a.op with
  | .interval .H _ _ => .H
  | .interval .Y _ _ => .Y
  | .interval .K _ _ => .K
  | .interval .L _ _ => .L
  | .differential _ => .D
  | .curvature _ => .O

def atomIntervals (w : AtomWord) : ℕ := (w.map fun a => a.kind.intervalCount).sum

def atomExceptions (w : AtomWord) : ℕ := (w.map fun a => a.kind.exceptional).sum

def atomWeight (w : AtomWord) : ℕ := (w.map fun a => a.kind.weight).sum

def atomBudget (w : AtomWord) : ℕ := (w.map fun a => a.deriv + a.dCount).sum

@[simp] theorem atomIntervals_append (w z : AtomWord) : atomIntervals (w++z) = atomIntervals w + atomIntervals z := by simp [atomIntervals]
@[simp] theorem atomExceptions_append (w z : AtomWord) : atomExceptions (w++z) = atomExceptions w + atomExceptions z := by simp [atomExceptions]
@[simp] theorem atomWeight_append (w z : AtomWord) : atomWeight (w++z) = atomWeight w + atomWeight z := by simp [atomWeight]
@[simp] theorem atomBudget_append (w z : AtomWord) : atomBudget (w++z) = atomBudget w + atomBudget z := by simp [atomBudget]

private theorem bracket_stats (s : Side) (a : Atom) (r : ℤ × AtomWord) (h : r ∈ Atom.bracket s a) :
    atomIntervals r.2 = a.kind.intervalCount ∧ atomExceptions r.2 ≤ a.kind.exceptional+1 ∧
      atomWeight r.2 ≤ a.kind.weight+1 ∧ atomBudget r.2 ≤ a.deriv+1 ∧ r.2.length ≤ 2 := by
  rcases a with ⟨op,k⟩
  cases op with
  | differential r => simp [Atom.bracket] at h
  | curvature r => simp [Atom.bracket] at h
  | interval i t u =>
    cases s <;> cases t <;> cases i <;>
      simp [Atom.bracket] at h <;> rcases h with rfl | rfl | rfl <;>
      simp [atomIntervals, atomExceptions, atomWeight, atomBudget, Atom.kind, Atom.interval, Atom.O,
        Atom.dCount, Atom.rank, OperatorKind.intervalCount, OperatorKind.exceptional, OperatorKind.weight]

private theorem rank_differential (a : Atom) (h : a.rank ≠ 1) :
    a.kind.intervalCount = 0 ∧ a.kind.exceptional = 1 ∧ a.kind.weight = 1 ∧ a.dCount = 1 := by
  rcases a with ⟨op,k⟩; cases op with
  | interval i s u => simp [Atom.rank] at h
  | curvature s => simp [Atom.rank] at h
  | differential s => cases s <;> simp [Atom.kind, Atom.rank, Atom.dCount, OperatorKind.weight, OperatorKind.exceptional, OperatorKind.intervalCount]

private theorem rank_le_two (a : Atom) : a.rank ≤ 2 := by
  rcases a with ⟨op,k⟩; cases op with
  | interval i s u => simp [Atom.rank]
  | curvature s => simp [Atom.rank]
  | differential s => cases s <;> simp [Atom.rank]

def Atom.variable (a : Atom) : Option (Side × ℝ≥0) := match a.op with
  | .interval _ s u => some (s,u)
  | _ => none

def atomVariables (w : AtomWord) : List (Side × ℝ≥0) := w.filterMap Atom.variable

@[simp] theorem atomVariables_append (w z : AtomWord) : atomVariables (w++z) = atomVariables w ++ atomVariables z := by simp [atomVariables]

private theorem bracket_variables (s : Side) (a : Atom) (r : ℤ × AtomWord) (h : r ∈ Atom.bracket s a) :
    atomVariables r.2 = atomVariables [a] := by
  rcases a with ⟨op,k⟩
  cases op with
  | differential t => simp [Atom.bracket] at h
  | curvature t => simp [Atom.bracket] at h
  | interval i t u =>
    cases s <;> cases t <;> cases i <;>
      simp [Atom.bracket] at h <;> rcases h with rfl | rfl | rfl <;> rfl

private theorem rank_variable (a : Atom) (h : a.rank ≠ 1) : a.variable = none := by
  rcases a with ⟨op,k⟩
  cases op with
  | interval i s u => simp [Atom.rank] at h
  | differential s => rfl
  | curvature s => rfl

def PreservesBounds (w z : AtomWord) : Prop :=
  (∀ s, atomTime z s = atomTime w s) ∧ atomIntervals z = atomIntervals w ∧
  atomExceptions z ≤ atomExceptions w ∧ atomWeight z ≤ atomWeight w ∧
  atomBudget z ≤ atomBudget w ∧ z.length ≤ w.length ∧ atomVariables z = atomVariables w

private theorem pairReduction_bounds (a b : Atom) (hab : b.rank < a.rank) (r : ℤ × AtomWord)
    (hr : r ∈ pairReduction a b) : PreservesBounds [a,b] r.2 := by
  obtain ⟨_, ht⟩ := pairReduction_spec a b hab r hr
  refine ⟨ht,?_⟩
  unfold pairReduction at hr
  by_cases hb : b.rank = 0
  · have hv := rank_variable b (by omega : b.rank ≠ 1)
    simp only [hb, ite_true, List.mem_cons,List.mem_map] at hr
    rcases hr with rfl | ⟨z,hz,rfl⟩
    · cases h : a.variable <;> simp [atomIntervals, atomExceptions, atomWeight, atomBudget, atomVariables, hv,h, add_comm]
    · have h₁ := bracket_stats _ _ _ hz
      have h₂ := rank_differential b (by omega : b.rank ≠ 1)
      have h₃ := bracket_variables _ _ _ hz
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals simp [atomIntervals,atomExceptions,atomWeight,atomBudget,h₂.1,h₂.2.1,h₂.2.2.1,h₂.2.2.2] at h₁ ⊢
      all_goals try omega
      rw [h₃]
      cases h : a.variable <;> simp [atomVariables,hv,h]
  · have ha : a.rank ≠ 1 := by have := rank_le_two a; omega
    have hv := rank_variable a ha
    simp only [hb, ite_false, List.mem_cons] at hr
    rcases hr with rfl | hr
    · cases h : b.variable <;> simp [atomIntervals, atomExceptions, atomWeight, atomBudget, atomVariables, hv,h, add_comm]
    · have h₁ := bracket_stats _ _ _ hr
      have h₂ := rank_differential a ha
      have h₃ := bracket_variables _ _ _ hr
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals simp [atomIntervals,atomExceptions,atomWeight,atomBudget,h₂.1,h₂.2.1,h₂.2.2.1,h₂.2.2.2] at h₁ ⊢
      all_goals try omega
      rw [h₃]
      cases h : b.variable <;> simp [atomVariables,hv,h]

private theorem preservesBounds_context {w z : AtomWord} (p q : AtomWord) (h : PreservesBounds w z) :
    PreservesBounds (p++w++q) (p++z++q) := by
  obtain ⟨ht,hm,hc,hk,hd,hl,hv⟩ := h
  refine ⟨fun s => by simp [ht], by simp [hm], ?_, ?_, ?_, ?_, by simp [hv]⟩ <;>
    simp only [atomExceptions_append,atomWeight_append,atomBudget_append,List.length_append] <;> omega

private theorem preservesBounds_trans {w z r : AtomWord} (h₁ : PreservesBounds w z) (h₂ : PreservesBounds z r) :
    PreservesBounds w r := by
  obtain ⟨ht₁,hm₁,hc₁,hk₁,hd₁,hl₁,hv₁⟩ := h₁
  obtain ⟨ht₂,hm₂,hc₂,hk₂,hd₂,hl₂,hv₂⟩ := h₂
  exact ⟨fun s => (ht₂ s).trans (ht₁ s), hm₂.trans hm₁,hc₂.trans hc₁,hk₂.trans hk₁,hd₂.trans hd₁,hl₂.trans hl₁,hv₂.trans hv₁⟩

def boundedNormalSpan (w : AtomWord) : AddSubgroup WordAlgebra := AddSubgroup.closure
  {x | ∃ z : AtomWord, IsNormal z ∧ PreservesBounds w z ∧ evaluateWord atomValue z = x}

private theorem boundedNormalSpan_mono {w z : AtomWord} (h : PreservesBounds w z) :
    boundedNormalSpan z ≤ boundedNormalSpan w := AddSubgroup.closure_mono fun x hx => by
  obtain ⟨r,hn,hr,he⟩ := hx
  exact ⟨r,hn,preservesBounds_trans h hr,he⟩

theorem bounded_finite_normal_form (w : AtomWord) : evaluateWord atomValue w ∈ boundedNormalSpan w := by
  suffices H : ∀ n : ℕ, ∀ w : AtomWord, dCount w = n → evaluateWord atomValue w ∈ boundedNormalSpan w by exact H _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    suffices K : ∀ j : ℕ, ∀ w : AtomWord, dCount w = n → inversions w = j →
        evaluateWord atomValue w ∈ boundedNormalSpan w by exact fun w hw => K _ w hw rfl
    intro j
    induction j using Nat.strong_induction_on with
    | h j ij =>
      intro w hd hi
      by_cases hn : IsNormal w
      · exact AddSubgroup.subset_closure ⟨w,hn,⟨fun s=>rfl,rfl,le_rfl,le_rfl,le_rfl,le_rfl,rfl⟩,rfl⟩
      · obtain ⟨p,a,b,q,rfl,hab⟩ := inversion_exists w hn
        rw [pairReduction_context p q a b hab]
        apply evaluateTerms_mem
        intro r hr
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
        have hh : PreservesBounds (p++a::b::q) (p++z.2++q) := by
          simpa using preservesBounds_context p q (pairReduction_bounds a b hab z hz)
        apply boundedNormalSpan_mono hh
        obtain ⟨hz',_⟩ := pairReduction_spec a b hab z hz
        rcases hz' with hz' | hz'
        · rw [hz']
          apply ij (inversions (p++[b,a]++q))
          · rw [← hi]; simpa using inversions_swap p q a b hab
          · rw [← hd, show p++a::b::q = p++[a,b]++q by simp]
            simp [dCount,List.map_append,add_comm,add_left_comm,add_assoc]
          · rfl
        · apply ih (dCount (p++z.2++q))
          · rw [← hd, show p++a::b::q = p++[a,b]++q by simp]
            simp only [dCount_append]
            omega
          · rfl

end Novikov.PathCalculus

namespace Novikov.PathCalculus

private theorem inversions_length_bound (w : AtomWord) : inversions w ≤ w.length^2 := by
  induction w with
  | nil => simp [inversions]
  | cons a w ih =>
    have h := List.countP_le_length (p := fun b : Atom => b.rank < a.rank) (l := w)
    simp only [inversions,List.length_cons]
    nlinarith

def pairCorrections (a b : Atom) : List (ℤ × AtomWord) :=
  if b.rank = 0 then (Atom.bracket .x a).map (fun r => (-a.sign*r.1,r.2)) else Atom.bracket .y b

def pairSign (a b : Atom) : ℤ := if b.rank = 0 then a.sign else b.sign

theorem pairReduction_head (a b : Atom) : pairReduction a b = (pairSign a b,[b,a]) :: pairCorrections a b := by
  unfold pairReduction pairSign pairCorrections
  split_ifs <;> rfl

private theorem bracket_length (s : Side) (a : Atom) : (Atom.bracket s a).length ≤ 3 := by
  rcases a with ⟨op,k⟩
  cases op with
  | differential t => simp [Atom.bracket]
  | curvature t => simp [Atom.bracket]
  | interval i t u => cases s <;> cases t <;> cases i <;> simp [Atom.bracket]

private theorem pairCorrections_length (a b : Atom) : (pairCorrections a b).length ≤ 3 := by
  unfold pairCorrections
  split_ifs
  · rw [List.length_map]; exact bracket_length _ _
  · exact bracket_length _ _

private theorem pairCorrections_dCount (a b : Atom) (hab : b.rank < a.rank) (r : ℤ × AtomWord)
    (hr : r ∈ pairCorrections a b) : dCount r.2 < dCount [a,b] := by
  unfold pairCorrections at hr
  by_cases hb : b.rank=0
  · simp only [hb,ite_true,List.mem_map] at hr
    obtain ⟨z,hz,rfl⟩ := hr
    have h := bracket_dCount _ _ _ hz
    change dCount z.2 < dCount [a,b]
    rw [h]
    simp [dCount,Atom.dCount,hb]
  · simp only [hb,ite_false] at hr
    have ha : a.rank = 2 := by have := rank_le_two b; have := rank_le_two a; omega
    have h := bracket_dCount _ _ _ hr
    rw [h]
    simp [dCount,Atom.dCount,ha]

def scaleTerms (a : ℤ) (l : List (ℤ × AtomWord)) : List (ℤ × AtomWord) := l.map fun r => (a*r.1,r.2)

@[simp] theorem scaleTerms_length (a : ℤ) (l : List (ℤ × AtomWord)) : (scaleTerms a l).length = l.length := by simp [scaleTerms]

private theorem evaluateTerms_append {R : Type*} [Ring R] (f : Atom → R) (l t : List (ℤ × AtomWord)) :
    evaluateTerms f (l++t) = evaluateTerms f l + evaluateTerms f t := by simp [evaluateTerms]

private theorem evaluateTerms_scale {R : Type*} [Ring R] (f : Atom → R) (a : ℤ) (l : List (ℤ × AtomWord)) :
    evaluateTerms f (scaleTerms a l) = a • evaluateTerms f l := by
  induction l with
  | nil => simp [scaleTerms,evaluateTerms]
  | cons r l ih =>
    change (a*r.1) • evaluateWord f r.2 + evaluateTerms f (scaleTerms a l) = a • (r.1 • evaluateWord f r.2 + evaluateTerms f l)
    rw [ih,smul_add,mul_smul]

theorem pairReduction_context_for {R : Type*} [Ring R] (f : Atom→R)
    (hf : ∀ a b : Atom, b.rank < a.rank → evaluateWord f [a,b] = evaluateTerms f (pairReduction a b))
    (p q : AtomWord) (a b : Atom) (h : b.rank < a.rank) :
    evaluateWord f (p ++ a::b::q) = evaluateTerms f ((pairReduction a b).map fun z=>(z.1,p++z.2++q)) := by
  rw [← evaluateTerms_context,← hf a b h]
  simp
  noncomm_ring

def NormalExpansionFor {R : Type*} [Ring R] (f : Atom→R) (w : AtomWord) (l : List (ℤ × AtomWord)) : Prop :=
    evaluateTerms f l = evaluateWord f w ∧ ∀ r ∈ l, IsNormal r.2 ∧ PreservesBounds w r.2

def UnitSign (z : ℤ) : Prop := z = 1 ∨ z = -1

theorem UnitSign.mul {z w : ℤ} (hz : UnitSign z) (hw : UnitSign w) : UnitSign (z*w) := by
  rcases hz with hz|hz <;> rcases hw with hw|hw <;> simp [UnitSign,hz,hw]

theorem pairSign_unit (a b : Atom) : UnitSign (pairSign a b) := by
  unfold pairSign Atom.sign
  split_ifs <;> simp [UnitSign]

theorem bracket_unit (s : Side) (a : Atom) (r : ℤ × AtomWord) (h : r∈Atom.bracket s a) : UnitSign r.1 := by
  rcases a with ⟨op,j⟩
  cases op with
  | differential t => simp [Atom.bracket] at h
  | curvature t => simp [Atom.bracket] at h
  | interval k t u =>
    cases s <;> cases t <;> cases k <;>
      simp [Atom.bracket] at h <;> rcases h with rfl|rfl|rfl <;> simp [UnitSign]

theorem pairCorrections_unit (a b : Atom) (r : ℤ × AtomWord) (h : r∈pairCorrections a b) : UnitSign r.1 := by
  unfold pairCorrections at h
  split_ifs at h
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    apply UnitSign.mul _ (bracket_unit .x a q hq)
    unfold Atom.sign
    split_ifs <;> simp [UnitSign]
  · exact bracket_unit .y b r h

def SignedNormalExpansionFor {R : Type*} [Ring R] (f : Atom→R) (w : AtomWord) (l : List (ℤ × AtomWord)) : Prop :=
    evaluateTerms f l = evaluateWord f w ∧ ∀ r ∈ l, IsNormal r.2 ∧ PreservesBounds w r.2 ∧ UnitSign r.1

private theorem normalize_signed_list {R : Type*} [Ring R] (f : Atom→R) (w : AtomWord) (L : List (ℤ × AtomWord)) (M : ℕ)
    (hLsign : ∀ r∈L,UnitSign r.1)
    (h : ∀ r ∈ L, ∃ t : List (ℤ × AtomWord), evaluateTerms f t = evaluateWord f r.2 ∧
      (∀ z ∈ t, IsNormal z.2 ∧ PreservesBounds w z.2 ∧ UnitSign z.1) ∧ t.length ≤ M) :
    ∃ t : List (ℤ × AtomWord), evaluateTerms f t = evaluateTerms f L ∧
      (∀ z ∈ t, IsNormal z.2 ∧ PreservesBounds w z.2 ∧ UnitSign z.1) ∧ t.length ≤ L.length*M := by
  induction L with
  | nil => exact ⟨[],rfl,fun z hz => by simp at hz,by simp⟩
  | cons r l ih =>
    obtain ⟨t,he,ht,hl⟩ := h r (List.mem_cons_self ..)
    obtain ⟨T,hE,hT,hL⟩ := ih (fun r hr=>hLsign r (List.mem_cons_of_mem _ hr)) (fun r hr => h r (List.mem_cons_of_mem _ hr))
    refine ⟨scaleTerms r.1 t ++ T,?_ ,?_ ,?_⟩
    · rw [evaluateTerms_append,evaluateTerms_scale,he,hE]
      rfl
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
        exact ⟨(ht q hq).1,(ht q hq).2.1,UnitSign.mul (hLsign r (by simp)) (ht q hq).2.2⟩
      · exact hT z hz
    · simp only [List.length_append,scaleTerms_length,List.length_cons,Nat.add_mul,one_mul]
      omega

private theorem addSignedExpansion_context {R : Type*} [Ring R] (f : Atom→R) {w z : AtomWord} (h : PreservesBounds w z) (L : List (ℤ × AtomWord)) (hL : SignedNormalExpansionFor f z L) :
    evaluateTerms f L = evaluateWord f z ∧ (∀ r ∈ L, IsNormal r.2 ∧ PreservesBounds w r.2 ∧ UnitSign r.1) :=
  ⟨hL.1,fun r hr => let hh := hL.2 r hr; ⟨hh.1,preservesBounds_trans h hh.2.1,hh.2.2⟩⟩

theorem quantitative_signed_normal_form_for {R : Type*} [Ring R] (f : Atom→R)
    (hf : ∀ a b : Atom, b.rank < a.rank → evaluateWord f [a,b] = evaluateTerms f (pairReduction a b))
    (w : AtomWord) : ∃ l : List (ℤ × AtomWord), SignedNormalExpansionFor f w l ∧
    l.length ≤ (1 + 3*w.length^2) ^ (dCount w + 1) := by
  classical
  have H : ∀ R d : ℕ, ∀ w : AtomWord, w.length ≤ R → dCount w = d →
      ∃ l : List (ℤ × AtomWord), SignedNormalExpansionFor f w l ∧ l.length ≤ (1+3*inversions w)*(1+3*R^2)^d := by
    intro R d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      suffices K : ∀ j : ℕ, ∀ w : AtomWord, w.length ≤ R → dCount w = d → inversions w = j →
        ∃ l : List (ℤ × AtomWord), SignedNormalExpansionFor f w l ∧ l.length ≤ (1+3*j)*(1+3*R^2)^d by
        exact fun w hr hd => K _ w hr hd rfl
      intro j
      induction j using Nat.strong_induction_on with
      | h j ij =>
        intro w hr hd hi
        by_cases hn : IsNormal w
        · refine ⟨[(1,w)],⟨by simp [evaluateTerms],?_⟩,?_⟩
          · intro r h
            rcases List.mem_singleton.mp h with rfl
            exact ⟨hn,⟨fun s=>rfl,rfl,le_rfl,le_rfl,le_rfl,le_rfl,rfl⟩,Or.inl rfl⟩
          · change 1 ≤ _
            exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
        · obtain ⟨p,a,b,q,rfl,hab⟩ := inversion_exists w hn
          let orig := p++a::b::q
          let swap := p++[b,a]++q
          let corrections := (pairCorrections a b).map fun r => (r.1,p++r.2++q)
          have hswap : PreservesBounds orig swap := by
            have h := pairReduction_bounds a b hab (pairSign a b,[b,a]) (by rw [pairReduction_head]; exact List.mem_cons_self ..)
            simpa [orig,swap] using preservesBounds_context p q h
          have hswapj : inversions swap < j := by rw [← hi]; simpa [swap] using inversions_swap p q a b hab
          have hswapd : dCount swap = d := by
            rw [← hd,show p++a::b::q = p++[a,b]++q by simp]
            simp [swap,dCount,List.map_append,add_comm,add_left_comm,add_assoc]
          obtain ⟨L,hL,hlen⟩ := ij _ hswapj swap (hswap.2.2.2.2.2.1.trans hr) hswapd rfl
          have hc : ∀ r ∈ corrections, ∃ t : List (ℤ × AtomWord), evaluateTerms f t = evaluateWord f r.2 ∧
            (∀ z ∈ t, IsNormal z.2 ∧ PreservesBounds orig z.2 ∧ UnitSign z.1) ∧ t.length ≤ (1+3*R^2)^d := by
            intro r h
            obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
            have hpr := pairReduction_bounds a b hab z (by rw [pairReduction_head]; exact List.mem_cons_of_mem _ hz)
            have hctx : PreservesBounds orig (p++z.2++q) := by simpa [orig] using preservesBounds_context p q hpr
            have hlen' : (p++z.2++q).length ≤ R := hctx.2.2.2.2.2.1.trans hr
            have hdc : dCount (p++z.2++q) < d := by
              have hdc := pairCorrections_dCount a b hab z hz
              rw [← hd,show p++a::b::q = p++[a,b]++q by simp]
              simp only [dCount_append]
              omega
            obtain ⟨T,hT,hTl⟩ := ih _ hdc _ hlen' rfl
            have hJ : inversions (p++z.2++q) ≤ R^2 := (inversions_length_bound _).trans (Nat.pow_le_pow_left hlen' _)
            refine ⟨T,hT.1,(addSignedExpansion_context f hctx T hT).2,?_⟩
            calc T.length ≤ (1+3*inversions (p++z.2++q))*(1+3*R^2)^dCount (p++z.2++q) := hTl
              _ ≤ (1+3*R^2)*(1+3*R^2)^dCount (p++z.2++q) := Nat.mul_le_mul_right _ (by omega)
              _ = (1+3*R^2)^(dCount (p++z.2++q)+1) := (pow_succ' _ _).symm
              _ ≤ (1+3*R^2)^d := Nat.pow_le_pow_right (by positivity) (by omega)
          have hcsign : ∀ r∈corrections,UnitSign r.1 := by
            intro r hr; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr; exact pairCorrections_unit a b q hq
          obtain ⟨T,hT,hT',hTl⟩ := normalize_signed_list f orig corrections _ hcsign hc
          refine ⟨scaleTerms (pairSign a b) L ++ T,⟨?_,?_⟩,?_⟩
          · rw [evaluateTerms_append,evaluateTerms_scale,hL.1,hT,pairReduction_context_for f hf p q a b hab,pairReduction_head]
            rfl
          · intro r h
            rcases List.mem_append.mp h with h | h
            · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
              obtain ⟨hN,hB,hS⟩ := (addSignedExpansion_context f hswap L hL).2 z hz
              exact ⟨hN,hB,UnitSign.mul (pairSign_unit a b) hS⟩
            · exact hT' r h
          · simp only [List.length_append,scaleTerms_length]
            have hcor : corrections.length ≤ 3 := by simp [corrections,pairCorrections_length]
            have ht' := hTl.trans (Nat.mul_le_mul_right _ hcor)
            have hl' : L.length ≤ (1+3*(j-1))*(1+3*R^2)^d := hlen.trans (Nat.mul_le_mul_right _ (by omega))
            have hj : 1 ≤ j := by omega
            calc L.length+T.length ≤ (1+3*(j-1))*(1+3*R^2)^d + 3*(1+3*R^2)^d := Nat.add_le_add hl' ht'
              _ = (1+3*j)*(1+3*R^2)^d := by rw [← Nat.add_mul]; congr 1; omega
  obtain ⟨l,hl,hbound⟩ := H w.length (dCount w) w le_rfl rfl
  refine ⟨l,hl,?_⟩
  calc l.length ≤ (1+3*inversions w)*(1+3*w.length^2)^dCount w := hbound
    _ ≤ (1+3*w.length^2)*(1+3*w.length^2)^dCount w := Nat.mul_le_mul_right _ (by have := inversions_length_bound w; omega)
    _ = _ := (pow_succ' _ _).symm


theorem quantitative_normal_form_for {R : Type*} [Ring R] (f : Atom→R)
    (hf : ∀ a b : Atom, b.rank < a.rank → evaluateWord f [a,b] = evaluateTerms f (pairReduction a b))
    (w : AtomWord) : ∃ l : List (ℤ × AtomWord), NormalExpansionFor f w l ∧
    l.length ≤ (1 + 3*w.length^2) ^ (dCount w + 1) := by
  obtain ⟨l,hl,hn⟩ := quantitative_signed_normal_form_for f hf w
  exact ⟨l,⟨hl.1,fun r hr=>⟨(hl.2 r hr).1,(hl.2 r hr).2.1⟩⟩,hn⟩

abbrev NormalExpansion (w : AtomWord) (l : List (ℤ × AtomWord)) : Prop := NormalExpansionFor atomValue w l

theorem quantitative_normal_form (w : AtomWord) : ∃ l : List (ℤ × AtomWord), NormalExpansion w l ∧
    l.length ≤ (1 + 3*w.length^2) ^ (dCount w + 1) :=
  quantitative_normal_form_for atomValue pairReduction_eval w

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open scoped NNReal

def Atom.relabelTime (f : ℝ≥0 → ℝ≥0) (a : Atom) : Atom :=
  match a.op with
  | .interval k s u => Atom.interval k s (f u) a.deriv
  | _ => a

def relabelTerms (f : ℝ≥0 → ℝ≥0) (l : List (ℤ × AtomWord)) : List (ℤ × AtomWord) :=
  l.map fun q => (q.1,q.2.map (Atom.relabelTime f))

@[simp] theorem Atom.rank_relabelTime (f : ℝ≥0 → ℝ≥0) (a : Atom) : (a.relabelTime f).rank = a.rank := by
  rcases a with ⟨op,d⟩; cases op <;> rfl

@[simp] theorem Atom.sign_relabelTime (f : ℝ≥0 → ℝ≥0) (a : Atom) : (a.relabelTime f).sign = a.sign := by
  rcases a with ⟨op,d⟩; cases op with
  | interval k s u => cases k <;> rfl
  | differential s => rfl
  | curvature s => rfl

@[simp] theorem Atom.deriv_relabelTime (f : ℝ≥0 → ℝ≥0) (a : Atom) : (a.relabelTime f).deriv = a.deriv := by
  rcases a with ⟨op,d⟩; cases op <;> rfl

@[simp] theorem Atom.kind_relabelTime (f : ℝ≥0 → ℝ≥0) (a : Atom) : (a.relabelTime f).kind = a.kind := by
  rcases a with ⟨op,d⟩; cases op with
  | interval k s u => cases k <;> rfl
  | differential s => rfl
  | curvature s => rfl

private theorem bracket_relabelTime (f : ℝ≥0 → ℝ≥0) (s : Side) (a : Atom) :
    Atom.bracket s (a.relabelTime f) = relabelTerms f (Atom.bracket s a) := by
  rcases a with ⟨op,d⟩
  cases op with
  | differential t => rfl
  | curvature t => rfl
  | interval k t u => cases k <;> cases t <;> cases s <;> rfl

theorem pairReduction_relabelTime (f : ℝ≥0 → ℝ≥0) (a b : Atom) :
    pairReduction (a.relabelTime f) (b.relabelTime f) = relabelTerms f (pairReduction a b) := by
  unfold pairReduction
  simp only [Atom.rank_relabelTime, Atom.sign_relabelTime, bracket_relabelTime]
  split_ifs <;> simp [relabelTerms,List.map_map,Function.comp_def]

private theorem evaluateWord_relabel (f : ℝ≥0 → ℝ≥0) (w : AtomWord) :
    evaluateWord (atomValue ∘ Atom.relabelTime f) w = evaluateWord atomValue (w.map (Atom.relabelTime f)) := by simp [evaluateWord, List.map_map, Function.comp_def]

private theorem evaluateTerms_relabel (f : ℝ≥0 → ℝ≥0) (l : List (ℤ × AtomWord)) :
    evaluateTerms (atomValue ∘ Atom.relabelTime f) l = evaluateTerms atomValue (relabelTerms f l) := by
  simp [evaluateTerms,relabelTerms,List.map_map,Function.comp_def,evaluateWord]

def timeRelabelHom (f : ℝ≥0 → ℝ≥0) : WordAlgebra →ₐ[ℝ] WordAlgebra :=
  RingQuot.liftAlgHom ℝ ⟨FreeAlgebra.lift ℝ (atomValue ∘ Atom.relabelTime f), by
    intro x y h
    cases h with | pair a b h =>
      let F := FreeAlgebra.lift ℝ (atomValue ∘ Atom.relabelTime f)
      change (F : FreeAlgebra ℝ Atom →+* WordAlgebra) (evaluateWord (FreeAlgebra.ι ℝ) [a,b]) =
        (F : FreeAlgebra ℝ Atom →+* WordAlgebra) (evaluateTerms (FreeAlgebra.ι ℝ) (pairReduction a b))
      rw [map_evaluateWord,map_evaluateTerms]
      have he : (F : FreeAlgebra ℝ Atom →+* WordAlgebra) ∘ FreeAlgebra.ι ℝ = atomValue ∘ Atom.relabelTime f := by
        funext a; exact FreeAlgebra.lift_ι_apply _ _
      rw [he,evaluateWord_relabel,evaluateTerms_relabel,← pairReduction_relabelTime]
      exact pairReduction_eval _ _ (by simpa using h)⟩

@[simp] theorem timeRelabelHom_atomValue (f : ℝ≥0 → ℝ≥0) (a : Atom) :
    timeRelabelHom f (atomValue a) = atomValue (a.relabelTime f) := by
  unfold atomValue timeRelabelHom
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

private theorem relabelVariables (f : ℝ≥0 → ℝ≥0) (w : AtomWord) :
    atomVariables (w.map (Atom.relabelTime f)) = (atomVariables w).map (fun q => (q.1,f q.2)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨op,d⟩
    cases op <;> simp [atomVariables,Atom.relabelTime,Atom.variable,List.filterMap_cons,Atom.interval] at ih ⊢ <;> exact ih

private theorem atomTime_variables (w : AtomWord) (s : Side) :
    atomTime w s = ((atomVariables w).map (fun q => if q.1=s then q.2 else 0)).sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨op,d⟩
    cases op <;> simp [atomTime,wordTime,atomVariables,Atom.variable,TimedOperator.time] at ih ⊢ <;>
      rw [ih] <;> first | rfl | simp [eq_comm]

private theorem preservesBounds_relabel (f : ℝ≥0 → ℝ≥0) {w z : AtomWord} (h : PreservesBounds w z) :
    PreservesBounds (w.map (Atom.relabelTime f)) (z.map (Atom.relabelTime f)) := by
  obtain ⟨ht,hm,hc,hk,hd,hl,hv⟩ := h
  refine ⟨fun s => ?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [atomTime_variables,relabelVariables,hv]
  · simpa [atomIntervals,List.map_map,Function.comp_def] using hm
  · simpa [atomExceptions,List.map_map,Function.comp_def] using hc
  · simpa [atomWeight,List.map_map,Function.comp_def] using hk
  · simpa [atomBudget,List.map_map,Function.comp_def,Atom.dCount] using hd
  · simpa using hl
  · simp [relabelVariables,hv]

theorem normalExpansion_relabelTime {w : AtomWord} {l : List (ℤ × AtomWord)} (h : NormalExpansion w l)
    (f : ℝ≥0 → ℝ≥0) : NormalExpansion (w.map (Atom.relabelTime f)) (relabelTerms f l) := by
  refine ⟨?_,?_⟩
  · have he := congrArg (timeRelabelHom f) h.1
    change (timeRelabelHom f : WordAlgebra →+* WordAlgebra) (evaluateTerms atomValue l) =
      (timeRelabelHom f : WordAlgebra →+* WordAlgebra) (evaluateWord atomValue w) at he
    rw [map_evaluateWord,map_evaluateTerms] at he
    have hh : (timeRelabelHom f : WordAlgebra →+* WordAlgebra) ∘ atomValue = atomValue ∘ Atom.relabelTime f := by
      funext a; exact timeRelabelHom_atomValue f a
    rw [hh,evaluateTerms_relabel,evaluateWord_relabel] at he
    exact he
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hn,hb⟩ := h.2 q hq
    refine ⟨?_,preservesBounds_relabel f hb⟩
    simpa [IsNormal,List.pairwise_map] using hn

theorem uniform_normal_form (w : AtomWord) : ∃ l : List (ℤ × AtomWord),
    l.length ≤ (1+3*w.length^2)^(dCount w+1) ∧
    ∀ f : ℝ≥0 → ℝ≥0, NormalExpansion (w.map (Atom.relabelTime f)) (relabelTerms f l) := by
  obtain ⟨l,hl,hcount⟩ := quantitative_normal_form w
  exact ⟨l,hcount,fun f => normalExpansion_relabelTime hl f⟩

end Novikov.PathCalculus
