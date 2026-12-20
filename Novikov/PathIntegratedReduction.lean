module

public import Novikov.PathIntegratedNormalBounds

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords Set
open scoped NNReal ContDiff

abbrev SignedIntegratedWord := ℝ × GradedWord

def UnitRealSign (c : ℝ) : Prop := c=1 ∨ c= -1

theorem UnitRealSign.mul {c d : ℝ} (hc : UnitRealSign c) (hd : UnitRealSign d) : UnitRealSign (c*d) := by
  rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num [UnitRealSign]

theorem UnitRealSign.neg {c : ℝ} (hc : UnitRealSign c) : UnitRealSign (-c) := by
  rcases hc with rfl|rfl <;> norm_num [UnitRealSign]

theorem paritySign_unit (a : OperatorLetter) : UnitRealSign (Novikov.IntegratedWords.paritySign a) := by
  rcases a with ⟨k,s⟩
  cases k <;> norm_num [Novikov.IntegratedWords.paritySign,UnitRealSign]

def slotIntervalTerm {m : ℕ} (a : WordSlot) (ha : a.letter.kind.intervalCount=1)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m) (k : IntervalKind) (φ : Times m→ℝ) : IntegratedWord m :=
  ⟨slotIntervalWord a k,(slotIntervalWord_length a k ha).trans hlen,φ⟩

def slotCurvatureTerm {m : ℕ} (a : WordSlot) (ha : a.letter.kind.intervalCount=1)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m) (k : IntervalKind) (b : Bool)
    (φ : Times m→ℝ) : IntegratedWord m :=
  ⟨slotCurvatureIntervalWord a a.letter.side k b,(slotCurvatureIntervalWord_length a a.letter.side k b ha).trans hlen,φ⟩

theorem slotCurvatureTerm_H_word {m : ℕ} (a : WordSlot) (ha : a.letter.kind.intervalCount=1)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m) (b : Bool) (φ : Times m→ℝ) :
    (slotCurvatureTerm a ha hlen .H b φ).word=slotCurvatureWord a a.letter.side b := by cases b <;> rfl

def slotInteriorCorrections {n : ℕ} (a : WordSlot) (ha : a.letter.kind.intervalCount=1)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1) (φ : Times (n+1)→ℝ) :
    List SignedIntegratedWord :=
  let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
  let Dφ := coordDeriv i φ
  let T := slotIntervalTerm a ha hlen
  let O := slotCurvatureTerm a ha hlen
  let σ : ℝ := if a.letter.side=.x then 1 else -1
  match a.letter.kind with
  | .H => [(1,⟨n+1,T .Y φ⟩),(-1,⟨n,faceWord (T .K φ) i⟩),(-1,⟨n+1,T .K Dφ⟩)]
  | .Y => [(1,⟨n+1,O .H true φ⟩),(-1,⟨n+1,O .H false φ⟩),(-σ,⟨n+1,T .L Dφ⟩)]
  | .K => [(-σ,⟨n+1,T .L φ⟩)]
  | .L => [(-σ,⟨n+1,O .K true φ⟩),(σ,⟨n+1,O .K false φ⟩)]
  | .D | .O => []

theorem slotInteriorCorrections_length {n : ℕ} (a : WordSlot) (ha : a.letter.kind.intervalCount=1)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1) (φ : Times (n+1)→ℝ) :
    (slotInteriorCorrections a ha hlen φ).length ≤ 3 := by
  cases h : a.letter.kind <;> simp [slotInteriorCorrections,h]

theorem slotInteriorCorrections_sign {n : ℕ} (a : WordSlot) (ha : a.letter.kind.intervalCount=1)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1) (φ : Times (n+1)→ℝ)
    (z : SignedIntegratedWord) (hz : z∈slotInteriorCorrections a ha hlen φ) : UnitRealSign z.1 := by
  cases h : a.letter.kind <;> cases hs : a.letter.side <;>
    simp [slotInteriorCorrections,h,hs,List.mem_cons] at hz
  all_goals first
    | subst z; norm_num [UnitRealSign]
    | rcases hz with rfl|rfl <;> norm_num [UnitRealSign]
    | rcases hz with rfl|rfl|rfl <;> norm_num [UnitRealSign]

theorem slotFace_word {n : ℕ} (a : WordSlot) (ha : a.letter.kind.intervalCount=1)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1) (φ : Times (n+1)→ℝ) :
    (faceWord (slotIntervalTerm a ha hlen .K φ) (intervalPosition a.leftWord a.rightWord a.letter ha hlen)).word =
      a.leftWord++a.rightWord := by
  change eraseInterval (a.leftWord++[⟨.K,a.letter.side⟩]++a.rightWord) (wordIntervals a.leftWord) = _
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    eraseInterval_slot a.leftWord a.rightWord ⟨.K,a.letter.side⟩ rfl

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set
open scoped NNReal ContDiff

theorem slotIntervalTerm_change {m : ℕ} (a : WordSlot) (ha : a.letter.kind.intervalCount=1)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m) (φ : Times m→ℝ)
    (k : IntervalKind) (f : Times m→ℝ) (hf : f=φ ∨ ∃ i, f=coordDeriv i φ) :
    let q := slotBracketLeft a.letter.side a hlen φ
    let z := slotIntervalTerm a ha hlen k f
    IntegratedWordChange ⟨m,q⟩ ⟨m,z⟩ ∧ integratedDifferentials z.word < integratedDifferentials q.word := by
  dsimp only
  have hD : a.letter.kind ≠ .D := by intro h; simp [h,OperatorKind.intervalCount] at ha
  let q := slotBracketLeft a.letter.side a hlen φ
  let z := slotIntervalTerm a ha hlen k f
  let b : OperatorLetter := ⟨intervalOperatorKind k,a.letter.side⟩
  have hs : intervalSides z.word=intervalSides q.word := by
    change intervalSides (a.leftWord++[b]++a.rightWord)=intervalSides (a.leftWord++[⟨.D,a.letter.side⟩,a.letter]++a.rightWord)
    simp [intervalSides_append,intervalSides,ha,b,intervalOperatorKind_count,
      show OperatorKind.D.intervalCount=0 from rfl]
  have hm : MultiplierChange ⟨m,q⟩ ⟨m,z⟩ 1 := by
    rcases hf with hf|⟨i,hf⟩
    · exact (MultiplierChange.reword q z hs hf).weaken (by decide)
    · exact MultiplierChange.derivative q z i hs hf
  refine slotCorrection_change _ a hlen φ z [b] rfl hD ?_ (by simp) ?_ ?_ le_rfl (by omega) hm
  · cases k <;> rfl
  · cases k <;> simp [b,wordWeight,intervalOperatorKind,OperatorKind.weight]
  · cases k <;> simp [b,wordExceptions,intervalOperatorKind,OperatorKind.exceptional]

theorem slotCurvatureTerm_change {m : ℕ} (a : WordSlot) (ha : a.letter.kind.intervalCount=1)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m) (φ : Times m→ℝ)
    (k : IntervalKind) (hk : k=.H ∨ k=.K) (b : Bool) (ha' : a.letter.kind=.Y ∨ a.letter.kind=.L) :
    let q := slotBracketLeft a.letter.side a hlen φ
    let z := slotCurvatureTerm a ha hlen k b φ
    IntegratedWordChange ⟨m,q⟩ ⟨m,z⟩ ∧ integratedDifferentials z.word < integratedDifferentials q.word := by
  dsimp only
  have hD : a.letter.kind ≠ .D := by intro h; simp [h,OperatorKind.intervalCount] at ha
  let q := slotBracketLeft a.letter.side a hlen φ
  let z := slotCurvatureTerm a ha hlen k b φ
  let o : OperatorLetter := ⟨.O,a.letter.side⟩
  let j : OperatorLetter := ⟨intervalOperatorKind k,a.letter.side⟩
  let v : OperatorWord := if b then [o,j] else [j,o]
  have hz : z.word=a.leftWord++v++a.rightWord := rfl
  have hs : intervalSides z.word=intervalSides q.word := by
    rw [hz]
    change _=intervalSides (a.leftWord++[⟨.D,a.letter.side⟩,a.letter]++a.rightWord)
    cases b <;> simp [v,intervalSides_append,intervalSides,ha,o,j,intervalOperatorKind_count,
      show OperatorKind.D.intervalCount=0 from rfl,show OperatorKind.O.intervalCount=0 from rfl]
  have hm := (MultiplierChange.reword q z hs rfl).weaken (by decide : 0 ≤ 1)
  refine slotCorrection_change _ a hlen φ z v hz hD ?_ ?_ ?_ ?_ le_rfl (by omega) hm
  · rcases hk with rfl|rfl <;> cases b <;> rfl
  · cases b <;> simp [v]
  · rcases ha' with hh|hh <;> rcases hk with rfl|rfl <;> cases b <;> simp [v,o,j,wordWeight,hh,intervalOperatorKind,OperatorKind.weight]
  · rcases ha' with hh|hh <;> rcases hk with rfl|rfl <;> cases b <;> simp [v,o,j,wordExceptions,hh,intervalOperatorKind,OperatorKind.exceptional]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set
open scoped NNReal ContDiff

theorem slotFace_change {n : ℕ} (a : WordSlot) (ha : a.letter.kind.intervalCount=1)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1) (φ : Times (n+1)→ℝ) :
    let q := slotBracketLeft a.letter.side a hlen φ
    let z := faceWord (slotIntervalTerm a ha hlen .K φ) (intervalPosition a.leftWord a.rightWord a.letter ha hlen)
    IntegratedWordChange ⟨n+1,q⟩ ⟨n,z⟩ ∧ integratedDifferentials z.word < integratedDifferentials q.word := by
  dsimp only
  let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
  let K := slotIntervalTerm a ha hlen .K φ
  let z := faceWord K i
  have hD : a.letter.kind ≠ .D := by intro h; simp [h,OperatorKind.intervalCount] at ha
  have hz := slotFace_word a ha hlen φ
  have hK := (slotIntervalTerm_change a ha hlen φ .K φ (Or.inl rfl)).1
  have hdiff : integratedDifferentials (slotBracketLeft a.letter.side a hlen φ).word-integratedDifferentials K.word=1 := by
    change integratedDifferentials (a.leftWord++[⟨.D,a.letter.side⟩,a.letter]++a.rightWord) -
      integratedDifferentials (a.leftWord++[⟨.K,a.letter.side⟩]++a.rightWord)=1
    simp only [integratedDifferentials_append,integratedDifferentials_cons,hD,ite_true,ite_false,
      show OperatorKind.K ≠ OperatorKind.D from by decide,zero_add,show integratedDifferentials []=0 from rfl]
    omega
  have hm := hK.multiplier
  rw [hdiff] at hm
  refine slotCorrection_change _ a hlen φ z [] (by simpa only [List.append_nil] using hz)
    hD rfl (by decide) ?_ ?_ (Nat.le_succ _) le_rfl (hm.trans (MultiplierChange.face K i))
  · simp [wordWeight]
  · simp [wordExceptions]

theorem slotInteriorCorrections_change {n : ℕ} (a : WordSlot) (ha : a.letter.kind.intervalCount=1)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1) (φ : Times (n+1)→ℝ)
    (z : SignedIntegratedWord) (hz : z∈slotInteriorCorrections a ha hlen φ) :
    let q := slotBracketLeft a.letter.side a hlen φ
    IntegratedWordChange ⟨n+1,q⟩ z.2 ∧
      integratedDifferentials z.2.2.word < integratedDifferentials q.word := by
  dsimp only
  cases hk : a.letter.kind <;> simp only [slotInteriorCorrections,hk,List.mem_cons,List.mem_nil_iff,or_false] at hz
  · rcases hz with rfl|rfl|rfl
    · exact slotIntervalTerm_change a ha hlen φ .Y φ (Or.inl rfl)
    · exact slotFace_change a ha hlen φ
    · exact slotIntervalTerm_change a ha hlen φ .K _ (Or.inr ⟨_,rfl⟩)
  · rcases hz with rfl|rfl|rfl
    · exact slotCurvatureTerm_change a ha hlen φ .H (Or.inl rfl) true (Or.inl hk)
    · exact slotCurvatureTerm_change a ha hlen φ .H (Or.inl rfl) false (Or.inl hk)
    · exact slotIntervalTerm_change a ha hlen φ .L _ (Or.inr ⟨_,rfl⟩)
  · subst z
    exact slotIntervalTerm_change a ha hlen φ .L φ (Or.inl rfl)
  · rcases hz with rfl|rfl
    · exact slotCurvatureTerm_change a ha hlen φ .K (Or.inr rfl) true (Or.inr hk)
    · exact slotCurvatureTerm_change a ha hlen φ .K (Or.inr rfl) false (Or.inr hk)

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set
open scoped NNReal ContDiff

def evalSignedWords {A : Type*} [AddMonoid A] [SMul ℝ A] (F : GradedWord→A) (L : List SignedIntegratedWord) : A :=
  (L.map fun q=>q.1•F q.2).sum

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instRealIntegratedReduction : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def evalGradedWord (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) (q : GradedWord) : A :=
  evaluateIntegratedWord C α p q.2 x y h

private theorem integratedWord_eq {m : ℕ} {q z : IntegratedWord m}
    (hw : q.word=z.word) (hm : q.multiplier=z.multiplier) : q=z := by
  cases q
  cases z
  cases hw
  cases hm
  rfl

theorem integratedSlotBracket_corrections {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (a : WordSlot) (ha : a.letter.kind.intervalCount=1)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1) (φ : Times (n+1)→ℝ)
    (T : ℝ) (hT : 0≤T) (hφ : ContDiffOn ℝ ∞ φ (orthant (n+1)))
    (hSup : ∀ u∈orthant (n+1),T<totalTime u→φ u=0) (x y : ChartTestValue G) (h : G) :
    let F := evalGradedWord (R.connection τ) α p x y h
    F ⟨n+1,slotBracketLeft a.letter.side a hlen φ⟩ -
      Novikov.IntegratedWords.paritySign a.letter • F ⟨n+1,slotBracketRight a.letter.side a hlen φ⟩ =
      evalSignedWords F (slotInteriorCorrections a ha hlen φ) := by
  dsimp only
  let F := evalGradedWord (R.connection τ) α p x y h
  cases hk : a.letter.kind with
  | H =>
    have he := integratedSlotBracket_H R τ α p hp a hk hlen φ T hT hφ hSup x y h
    dsimp only at he
    let i := intervalPosition a.leftWord a.rightWord a.letter ha hlen
    let E : IntegratedWord n := ⟨a.leftWord++a.rightWord,by
      simp only [wordIntervals_append] at hlen ⊢
      rw [show wordIntervals [a.letter]=1 from ha] at hlen
      omega,fun v=>φ (i.insertNth 0 v)⟩
    have hE : faceWord (slotIntervalTerm a ha hlen .K φ)
        (intervalPosition a.leftWord a.rightWord a.letter ha hlen)=E :=
      integratedWord_eq (slotFace_word a ha hlen φ) rfl
    change F ⟨n+1,slotBracketLeft a.letter.side a hlen φ⟩ -
      Novikov.IntegratedWords.paritySign a.letter • F ⟨n+1,slotBracketRight a.letter.side a hlen φ⟩ =
      F ⟨n+1,slotIntervalTerm a ha hlen .Y φ⟩-F ⟨n,E⟩-
      F ⟨n+1,slotIntervalTerm a ha hlen .K (coordDeriv i φ)⟩ at he
    change F ⟨n+1,slotBracketLeft a.letter.side a hlen φ⟩ -
      Novikov.IntegratedWords.paritySign a.letter • F ⟨n+1,slotBracketRight a.letter.side a hlen φ⟩ = evalSignedWords F (slotInteriorCorrections a ha hlen φ)
    simp only [slotInteriorCorrections,hk,evalSignedWords,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      one_smul,neg_smul,add_zero,hE]
    rw [he]
    abel
  | Y =>
    have he := integratedSlotBracket_Y R τ α p a hk hlen φ T hT hφ hSup x y h
    simpa [slotInteriorCorrections,hk,evalSignedWords,evalGradedWord,slotIntervalTerm,slotCurvatureTerm,
      slotCurvatureIntervalWord,slotCurvatureWord,intervalOperatorKind,sub_eq_add_neg,add_assoc] using he
  | K =>
    have he := integratedSlotBracket_K R τ α p a hk hlen φ T hT hφ.continuousOn hSup x y h
    cases hs : a.letter.side <;> simpa [slotInteriorCorrections,hk,hs,evalSignedWords,evalGradedWord,slotIntervalTerm] using he
  | L =>
    have he := integratedSlotBracket_L R τ α p a hk hlen φ T hT hφ.continuousOn hSup x y h
    cases hs : a.letter.side <;> simpa [slotInteriorCorrections,hk,hs,evalSignedWords,evalGradedWord,slotCurvatureTerm,sub_eq_add_neg] using he
  | D | O => simp [hk,OperatorKind.intervalCount] at ha

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set
open scoped NNReal ContDiff

def integratedSlotCorrections {m : ℕ} (s : Side) (a : WordSlot)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m) (φ : Times m→ℝ) : List SignedIntegratedWord :=
  match m with
  | 0 => []
  | _n+1 => if _hs : s=a.letter.side then
      if ha : a.letter.kind.intervalCount=1 then slotInteriorCorrections a ha hlen φ else []
    else []

theorem integratedSlotCorrections_bound {m : ℕ} (s : Side) (a : WordSlot)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m) (φ : Times m→ℝ) :
    (integratedSlotCorrections s a hlen φ).length ≤ 3 ∧
      ∀ z∈integratedSlotCorrections s a hlen φ, UnitRealSign z.1 ∧
        IntegratedWordChange ⟨m,slotBracketLeft s a hlen φ⟩ z.2 ∧
        integratedDifferentials z.2.2.word < integratedDifferentials (slotBracketLeft s a hlen φ).word := by
  cases m with
  | zero => simp [integratedSlotCorrections]
  | succ n =>
    by_cases hs : s=a.letter.side
    ·
      subst s
      by_cases ha : a.letter.kind.intervalCount=1
      · simp only [integratedSlotCorrections,dite_eq_left,ha]
        exact ⟨slotInteriorCorrections_length a ha hlen φ,fun z hz=>
          ⟨slotInteriorCorrections_sign a ha hlen φ z hz,slotInteriorCorrections_change a ha hlen φ z hz⟩⟩
      · simp [integratedSlotCorrections,ha]
    · simp [integratedSlotCorrections,hs]

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
local instance instRealIntegratedSlotCorrections : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem integratedSlotCorrections_eval {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (s : Side) (a : WordSlot) (ha : a.letter.kind=.D → s≠a.letter.side)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m) (φ : Times m→ℝ)
    (T : ℝ) (hT : 0≤T) (hφ : ContDiffOn ℝ ∞ φ (orthant m))
    (hSup : ∀ u∈orthant m,T<totalTime u→φ u=0) (x y : ChartTestValue G) (h : G) :
    let F := evalGradedWord (R.connection τ) α p x y h
    F ⟨m,slotBracketLeft s a hlen φ⟩ - Novikov.IntegratedWords.paritySign a.letter • F ⟨m,slotBracketRight s a hlen φ⟩ =
      evalSignedWords F (integratedSlotCorrections s a hlen φ) := by
  dsimp only
  have hzero (hw : a.letter.kind=.O ∨ s≠a.letter.side) :=
    integratedSlotBracket_zero R τ α p s a hlen φ T hT hφ.continuousOn hSup x y h hw
  cases m with
  | zero =>
    have hi : a.letter.kind.intervalCount=0 := by
      simp only [wordIntervals_append] at hlen
      change wordIntervals a.leftWord+a.letter.kind.intervalCount+wordIntervals a.rightWord=0 at hlen
      omega
    have hw : a.letter.kind=.O ∨ s≠a.letter.side := by
      cases hk : a.letter.kind <;> simp [hk,OperatorKind.intervalCount] at hi
      · exact Or.inr (ha hk)
      · exact Or.inl rfl
    exact hzero hw
  | succ n =>
    by_cases hs : s=a.letter.side
    · by_cases hi : a.letter.kind.intervalCount=1
      · subst s
        simpa [integratedSlotCorrections,hi] using
          integratedSlotBracket_corrections R τ α p hp a hi hlen φ T hT hφ hSup x y h
      · have hw : a.letter.kind=.O ∨ s≠a.letter.side := by
          cases hk : a.letter.kind <;> simp [hk,OperatorKind.intervalCount] at hi
          · exact Or.inr (ha hk)
          · exact Or.inl rfl
        simpa [integratedSlotCorrections,hs,hi,evalSignedWords,evalGradedWord] using hzero hw
    · simpa [integratedSlotCorrections,hs,evalSignedWords,evalGradedWord] using hzero (Or.inr hs)

end Novikov.PathCalculus
