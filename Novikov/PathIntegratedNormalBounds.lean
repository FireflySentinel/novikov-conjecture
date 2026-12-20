module

public import Novikov.PathIntegratedAlgebra

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory Filter
open scoped NNReal ContDiff BigOperators Topology

abbrev GradedWord := Σ m : ℕ, IntegratedWord m

def wordAtoms (w : OperatorWord) : AtomWord := w.map fun a=>⟨timedOf a 0,0⟩

def integratedDifferentials (w : OperatorWord) : ℕ := dCount (wordAtoms w)

def integratedInversions (w : OperatorWord) : ℕ := inversions (wordAtoms w)

def IntegratedNormal (w : OperatorWord) : Prop := IsNormal (wordAtoms w)

@[simp] theorem wordAtoms_append (w v : OperatorWord) :
    wordAtoms (w++v)=wordAtoms w++wordAtoms v := List.map_append

@[simp] theorem integratedDifferentials_append (w v : OperatorWord) :
    integratedDifferentials (w++v)=integratedDifferentials w+integratedDifferentials v := by
  simp [integratedDifferentials]

theorem integratedDifferentials_cons (a : OperatorLetter) (w : OperatorWord) :
    integratedDifferentials (a::w) = (if a.kind=.D then 1 else 0)+integratedDifferentials w := by
  rcases a with ⟨k,s⟩
  cases k <;> cases s <;> simp [integratedDifferentials,wordAtoms,dCount,Atom.dCount,Atom.rank,timedOf]

theorem integratedDifferentials_le (w : OperatorWord) :
    integratedDifferentials w ≤ wordExceptions w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [integratedDifferentials_cons]
    have he : (if a.kind=.D then 1 else 0) ≤ a.kind.exceptional := by cases a.kind <;> decide
    exact Nat.add_le_add he ih

structure MultiplierChange (q z : GradedWord) (c : ℕ) : Prop where
  smooth : ContDiffOn ℝ ∞ q.2.multiplier (orthant q.1) → ContDiffOn ℝ ∞ z.2.multiplier (orthant z.1)
  coordinates : ∀ (l : List (Fin z.1)) (u : Times z.1), u∈orthant z.1 →
    ∃ k : List (Fin q.1), ∃ v : Times q.1, v∈orthant q.1 ∧ k.length ≤ l.length+c ∧
      (∀ s,sideTime z.2 s u=sideTime q.2 s v) ∧ coordDerivs l z.2.multiplier u=coordDerivs k q.2.multiplier v

theorem MultiplierChange.refl (q : GradedWord) : MultiplierChange q q 0 :=
  ⟨id,fun l u hu=>⟨l,u,hu,by simp,fun _=>rfl,rfl⟩⟩

theorem MultiplierChange.trans {q z w : GradedWord} {c d : ℕ}
    (h : MultiplierChange q z c) (h' : MultiplierChange z w d) : MultiplierChange q w (d+c) := by
  refine ⟨h'.smooth ∘ h.smooth,?_⟩
  intro l u hu
  obtain ⟨j,v,hv,hj,ht,hd⟩ := h'.coordinates l u hu
  obtain ⟨k,w,hw,hk,hs,he⟩ := h.coordinates j v hv
  exact ⟨k,w,hw,by omega,fun s=>(ht s).trans (hs s),hd.trans he⟩

theorem MultiplierChange.totalSupport {q z : GradedWord} {c : ℕ} (h : MultiplierChange q z c)
    (T : ℝ) (hT : ∀ u∈orthant q.1,T < totalTime u→q.2.multiplier u=0) :
    ∀ u∈orthant z.1,T < totalTime u→z.2.multiplier u=0 := by
  intro u hu ht
  obtain ⟨k,v,hv,_,hs,he⟩ := h.coordinates [] u hu
  have hsum : totalTime u=totalTime v := by rw [← sideTime_add z.2,← sideTime_add q.2,hs .x,hs .y]
  exact he.trans (coordDerivs_support _ T hT k v hv (hsum ▸ ht))

theorem coordDeriv_sideSupport {m : ℕ} (q : IntegratedWord m) (f : Times m→ℝ)
    (s : Side) (T : ℝ) (hf : ∀ u∈orthant m,sideTime q s u < T→f u=0)
    (i : Fin m) (u : Times m) (hu : u∈orthant m) (ht : sideTime q s u < T) :
    coordDeriv i f u=0 := by
  have hc : Continuous (fun r : ℝ=>sideTime q s (Function.update u i r)) := by
    unfold sideTime
    apply continuous_finsetSum
    intro j _
    by_cases hj : j=i
    · subst j
      by_cases hs : q.intervalSide i=s
      · simp only [hs,ite_true,Function.update_self]
        fun_prop
      · simpa [hs] using (continuous_const : Continuous (fun _ : ℝ=>(0:ℝ)))
    · by_cases hs : q.intervalSide j=s
      · simpa [hs,Function.update_of_ne hj] using
          (continuous_const : Continuous (fun _ : ℝ=>u j))
      · simpa [hs] using (continuous_const : Continuous (fun _ : ℝ=>(0:ℝ)))
  have ht' : sideTime q s (Function.update u i (u i)) < T := by simpa using ht
  have hh := (hc.tendsto (u i)).eventually (gt_mem_nhds ht')
  have hE : (fun r=>f (Function.update u i r)) =ᶠ[𝓝[Ici (0:ℝ)] (u i)] (fun _=>(0:ℝ)) := by
    filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with r hr hs
    apply hf _ _ hs
    intro j
    by_cases hj : j=i
    · subst j; simpa using hr
    · simpa [Function.update_of_ne hj] using hu j
  unfold coordDeriv
  rw [hE.derivWithin_eq_of_mem (hu i)]
  simp

theorem coordDerivs_sideSupport {m : ℕ} (q : IntegratedWord m) (f : Times m→ℝ)
    (s : Side) (T : ℝ) (hf : ∀ u∈orthant m,sideTime q s u < T→f u=0)
    (l : List (Fin m)) (u : Times m) (hu : u∈orthant m) (ht : sideTime q s u < T) :
    coordDerivs l f u=0 := by
  induction l generalizing u with
  | nil => exact hf u hu ht
  | cons i l ih => exact coordDeriv_sideSupport q _ s T ih i u hu ht

theorem MultiplierChange.sideSupport {q z : GradedWord} {c : ℕ} (h : MultiplierChange q z c)
    (s : Side) (T : ℝ) (hT : ∀ u∈orthant q.1,sideTime q.2 s u < T→q.2.multiplier u=0) :
    ∀ u∈orthant z.1,sideTime z.2 s u < T→z.2.multiplier u=0 := by
  intro u hu ht
  obtain ⟨k,v,hv,_,hs,he⟩ := h.coordinates [] u hu
  exact he.trans (coordDerivs_sideSupport q.2 _ s T hT k v hv (hs s ▸ ht))

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory
open scoped NNReal ContDiff BigOperators

theorem sideTime_eq_of_intervalSides {m : ℕ} (q z : IntegratedWord m)
    (he : intervalSides q.word=intervalSides z.word) (s : Side) (u : Times m) :
    sideTime q s u=sideTime z s u := by
  unfold sideTime
  apply Finset.sum_congr rfl
  intro i _
  have hs : q.intervalSide i=z.intervalSide i := by
    unfold IntegratedWord.intervalSide
    have hq : i.val < (intervalSides q.word).length := by rw [intervalSides_length,q.length_eq]; exact i.isLt
    have hz : i.val < (intervalSides z.word).length := by rw [intervalSides_length,z.length_eq]; exact i.isLt
    have hopt := congrArg (fun l : List Side=>l[i.val]?) he
    simpa only [List.getElem?_eq_getElem hq,List.getElem?_eq_getElem hz,Option.some.injEq] using hopt
  rw [hs]

theorem MultiplierChange.reword {m : ℕ} (q z : IntegratedWord m)
    (hs : intervalSides z.word=intervalSides q.word) (h : z.multiplier=q.multiplier) :
    MultiplierChange ⟨m,q⟩ ⟨m,z⟩ 0 := by
  refine ⟨fun hq=>h.symm ▸ hq,fun l u hu=>⟨l,u,hu,by simp,(sideTime_eq_of_intervalSides z q hs · u),?_⟩⟩
  exact congrArg (fun f=>coordDerivs l f u) h

theorem MultiplierChange.derivative {m : ℕ} (q z : IntegratedWord m) (i : Fin m)
    (hs : intervalSides z.word=intervalSides q.word) (h : z.multiplier=coordDeriv i q.multiplier) :
    MultiplierChange ⟨m,q⟩ ⟨m,z⟩ 1 := by
  refine ⟨fun hq=>h.symm ▸ coordDeriv_smooth _ hq i,fun l u hu=>⟨l++[i],u,hu,by simp,(sideTime_eq_of_intervalSides z q hs · u),?_⟩⟩
  change coordDerivs l z.multiplier u=_
  rw [h,← coordDerivs_append]
  rfl

theorem MultiplierChange.face {m : ℕ} (q : IntegratedWord (m+1)) (i : Fin (m+1)) :
    MultiplierChange ⟨m+1,q⟩ ⟨m,faceWord q i⟩ 0 := by
  refine ⟨fun hq=>hq.comp (faceMap_smooth i).contDiffOn (faceMap_orthant i),
    fun l u hu=>⟨l.map i.succAbove,i.insertNth 0 u,faceMap_orthant i u hu,by simp,
      (faceWord_sideTime q i · u),coordDerivs_face i q.multiplier l u⟩⟩

theorem eraseInterval_slot (l r : OperatorWord) (a : OperatorLetter) (ha : a.kind.intervalCount=1) :
    eraseInterval (l++a::r) (wordIntervals l)=l++r := by
  induction l with
  | nil => simp [eraseInterval,wordIntervals,ha]
  | cons b l ih =>
    have he : wordIntervals (b::l)=b.kind.intervalCount+wordIntervals l := rfl
    by_cases hb : b.kind.intervalCount=1
    · simp [he,hb,eraseInterval,Nat.one_add,ih]
    · have hc : b.kind.intervalCount=0 := by cases h : b.kind <;> simp_all [OperatorKind.intervalCount]
      simp [he,hc,eraseInterval,ih]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set
open scoped NNReal ContDiff

structure IntegratedWordChange (q z : GradedWord) : Prop where
  length_le : z.2.word.length ≤ q.2.word.length
  weight_le : wordWeight z.2.word ≤ wordWeight q.2.word
  exceptions_le : wordExceptions z.2.word ≤ wordExceptions q.2.word
  intervals_le : z.1 ≤ q.1
  differential_le : integratedDifferentials z.2.word ≤ integratedDifferentials q.2.word
  face_budget : q.1+integratedDifferentials z.2.word ≤ z.1+integratedDifferentials q.2.word
  multiplier : MultiplierChange q z (integratedDifferentials q.2.word - integratedDifferentials z.2.word)

theorem IntegratedWordChange.refl (q : GradedWord) : IntegratedWordChange q q :=
  ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,by simpa using MultiplierChange.refl q⟩

theorem IntegratedWordChange.trans {q z r : GradedWord} (h : IntegratedWordChange q z)
    (h' : IntegratedWordChange z r) : IntegratedWordChange q r := by
  refine ⟨h'.length_le.trans h.length_le,h'.weight_le.trans h.weight_le,
    h'.exceptions_le.trans h.exceptions_le,h'.intervals_le.trans h.intervals_le,
    h'.differential_le.trans h.differential_le,?_,?_⟩
  · have := h.face_budget
    have := h'.face_budget
    omega
  · have he : (integratedDifferentials z.2.word-integratedDifferentials r.2.word)+
      (integratedDifferentials q.2.word-integratedDifferentials z.2.word) =
      integratedDifferentials q.2.word-integratedDifferentials r.2.word := by
      have := h.differential_le
      have := h'.differential_le
      omega
    rw [← he]
    exact h.multiplier.trans h'.multiplier

theorem integratedSwap_change {m : ℕ} (q z : IntegratedWord m) (l r : OperatorWord)
    (a b : OperatorLetter) (hq : q.word=l++[a,b]++r) (hz : z.word=l++[b,a]++r)
    (hd : a.kind=.D ∨ b.kind=.D) (hm : z.multiplier=q.multiplier) :
    IntegratedWordChange ⟨m,q⟩ ⟨m,z⟩ := by
  have hde : integratedDifferentials z.word=integratedDifferentials q.word := by
    simp only [hq,hz,List.append_assoc,List.cons_append,List.nil_append,integratedDifferentials_append,integratedDifferentials_cons]
    omega
  refine ⟨?_,?_,?_,le_rfl,hde.le,by rw [hde],?_⟩
  · simp [hq,hz]
  · simp only [hq,hz,wordWeight_append]
    have he : wordWeight [a,b]=a.kind.weight+b.kind.weight := rfl
    have he' : wordWeight [b,a]=b.kind.weight+a.kind.weight := rfl
    rw [he,he',Nat.add_comm a.kind.weight b.kind.weight]
  · simp only [hq,hz,wordExceptions_append]
    have he : wordExceptions [a,b]=a.kind.exceptional+b.kind.exceptional := rfl
    have he' : wordExceptions [b,a]=b.kind.exceptional+a.kind.exceptional := rfl
    rw [he,he',Nat.add_comm a.kind.exceptional b.kind.exceptional]
  · simp only [hde,Nat.sub_self]
    apply MultiplierChange.reword q z _ hm
    simp only [hq,hz,intervalSides_append]
    rcases a with ⟨a,s⟩
    rcases b with ⟨b,t⟩
    cases a <;> cases b <;> simp_all [intervalSides,OperatorKind.intervalCount]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set
open scoped NNReal ContDiff

theorem slotCorrection_change {m k : ℕ} (s : Side) (a : WordSlot)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m) (φ : Times m→ℝ)
    (z : IntegratedWord k) (v : OperatorWord) (hz : z.word=a.leftWord++v++a.rightWord)
    (hd : a.letter.kind ≠ .D) (hD : integratedDifferentials v=0)
    (hL : v.length ≤ 2) (hW : wordWeight v ≤ 1+a.letter.kind.weight)
    (hE : wordExceptions v ≤ 1+a.letter.kind.exceptional)
    (hK : k ≤ m) (hK' : m ≤ k+1)
    (hφ : MultiplierChange ⟨m,slotBracketLeft s a hlen φ⟩ ⟨k,z⟩ 1) :
    IntegratedWordChange ⟨m,slotBracketLeft s a hlen φ⟩ ⟨k,z⟩ ∧
      integratedDifferentials z.word < integratedDifferentials (slotBracketLeft s a hlen φ).word := by
  have hdiff : integratedDifferentials (slotBracketLeft s a hlen φ).word=integratedDifferentials z.word+1 := by
    rw [hz]
    change integratedDifferentials (a.leftWord++[⟨.D,s⟩,a.letter]++a.rightWord) =
      integratedDifferentials (a.leftWord++v++a.rightWord)+1
    simp only [integratedDifferentials_append,integratedDifferentials_cons,hd,
      ite_true,ite_false,hD,zero_add,show integratedDifferentials []=0 from rfl]
    omega
  have hlt : integratedDifferentials z.word < integratedDifferentials (slotBracketLeft s a hlen φ).word := by omega
  refine ⟨⟨?_,?_,?_,hK,hlt.le,?_,?_⟩,hlt⟩
  · simp only [slotBracketLeft,hz,List.length_append,List.length_cons,List.length_nil]
    omega
  · simp only [slotBracketLeft,hz,wordWeight_append]
    have he : wordWeight [⟨.D,s⟩,a.letter] = 1+a.letter.kind.weight := rfl
    rw [he]
    omega
  · simp only [slotBracketLeft,hz,wordExceptions_append]
    have he : wordExceptions [⟨.D,s⟩,a.letter] = 1+a.letter.kind.exceptional := rfl
    rw [he]
    omega
  · change m+integratedDifferentials z.word ≤ k+integratedDifferentials (slotBracketLeft s a hlen φ).word
    omega
  · change MultiplierChange _ _ (integratedDifferentials (slotBracketLeft s a hlen φ).word - integratedDifferentials z.word)
    rw [hdiff,add_tsub_cancel_left]
    exact hφ

theorem MultiplierChange.weaken {q z : GradedWord} {c d : ℕ} (h : MultiplierChange q z c) (hc : c ≤ d) :
    MultiplierChange q z d := by
  refine ⟨h.smooth,?_⟩
  intro l u hu
  obtain ⟨k,v,hv,hk,hs,he⟩ := h.coordinates l u hu
  exact ⟨k,v,hv,hk.trans (Nat.add_le_add_left hc _),hs,he⟩

end Novikov.PathCalculus
