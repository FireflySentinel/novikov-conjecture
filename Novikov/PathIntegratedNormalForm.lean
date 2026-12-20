module

public import Novikov.PathIntegratedReduction

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords Set
open scoped NNReal ContDiff

def OperatorLetter.normalRank (a : OperatorLetter) : ℕ := (Atom.mk (timedOf a 0) 0).rank

theorem integratedNormal_pairwise (w : OperatorWord) :
    IntegratedNormal w ↔ w.Pairwise (fun a b=>a.normalRank≤b.normalRank) := by
  rw [IntegratedNormal,IsNormal,wordAtoms,List.pairwise_map]
  rfl

theorem integratedNormal_inversion (w : OperatorWord) (hn : ¬ IntegratedNormal w) :
    ∃ l a b r, w=l++[a,b]++r ∧ b.normalRank < a.normalRank := by
  rw [integratedNormal_pairwise] at hn
  induction w with
  | nil => simp at hn
  | cons a w ih =>
    by_cases hw : w.Pairwise (fun a b=>a.normalRank≤b.normalRank)
    · cases w with
      | nil => simp at hn
      | cons b r =>
        have hab : b.normalRank < a.normalRank := by
          by_contra! hab
          apply hn
          rw [List.pairwise_cons]
          refine ⟨?_,hw⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl|hc
          · exact hab
          · exact hab.trans ((List.pairwise_cons.mp hw).1 _ hc)
        exact ⟨[],a,b,r,rfl,hab⟩
    · obtain ⟨l,b,c,r,he,hc⟩ := ih hw
      exact ⟨a::l,b,c,r,by simp [he],hc⟩

theorem integratedInversions_swap (l r : OperatorWord) (a b : OperatorLetter)
    (h : b.normalRank < a.normalRank) :
    integratedInversions (l++[b,a]++r) < integratedInversions (l++[a,b]++r) := by
  simpa [integratedInversions,wordAtoms,List.map_append] using
    inversions_swap (wordAtoms l) (wordAtoms r) ⟨timedOf a 0,0⟩ ⟨timedOf b 0,0⟩ h

theorem integratedInversions_bound (w : OperatorWord) : integratedInversions w≤w.length^2 := by
  suffices H : ∀ w : AtomWord, inversions w≤w.length^2 by simpa [integratedInversions,wordAtoms] using H (wordAtoms w)
  intro w
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [inversions,List.length_cons]
    have := List.countP_le_length (p:=fun b : Atom=>b.rank < a.rank) (l:=w)
    nlinarith

private theorem normalRank_cases (a b : OperatorLetter) (hi : b.normalRank < a.normalRank) :
    b=⟨.D,.x⟩ ∨ a=⟨.D,.y⟩ := by
  rcases a with ⟨a,s⟩
  rcases b with ⟨b,t⟩
  cases a <;> cases b <;> cases s <;> cases t <;>
    simp [OperatorLetter.normalRank,timedOf,Atom.rank] at hi ⊢

theorem evalSignedWords_append {A : Type*} [AddMonoid A] [SMul ℝ A]
    (F : GradedWord→A) (l r : List SignedIntegratedWord) :
    evalSignedWords F (l++r)=evalSignedWords F l+evalSignedWords F r := by
  simp [evalSignedWords]

def signedScale (a : ℝ) (L : List SignedIntegratedWord) : List SignedIntegratedWord :=
  L.map fun q=>(a*q.1,q.2)

theorem evalSignedWords_scale {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (F : GradedWord→A) (a : ℝ) (L : List SignedIntegratedWord) :
    evalSignedWords F (signedScale a L)=a•evalSignedWords F L := by
  induction L with
  | nil => simp [evalSignedWords,signedScale]
  | cons q L ih =>
    change (a*q.1)•F q.2+evalSignedWords F (signedScale a L) = a • (q.1•F q.2+evalSignedWords F L)
    rw [ih,smul_add,mul_smul]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set
open scoped NNReal ContDiff

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
local instance instRealIntegratedNormal : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def SameIntegratedEvaluation (q : GradedWord) (L : List SignedIntegratedWord) (G A : Type*)
    [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] : Prop :=
  ∀ (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α), p*p=p →
    ∀ (x y : ChartTestValue G) (h : G),
      let F := evalGradedWord (R.connection τ) α p x y h
      F q=evalSignedWords F L

private theorem word_eq_from_fields {m : ℕ} {q z : IntegratedWord m}
    (hw : q.word=z.word) (hm : q.multiplier=z.multiplier) : q=z := by
  cases q
  cases z
  cases hw
  cases hm
  rfl

private theorem interval_swap_eq (l r : OperatorWord) (a b : OperatorLetter) :
    wordIntervals (l++[a,b]++r)=wordIntervals (l++[b,a]++r) := by
  simp only [wordIntervals_append,show wordIntervals [a,b]=a.kind.intervalCount+b.kind.intervalCount from rfl,
    show wordIntervals [b,a]=b.kind.intervalCount+a.kind.intervalCount from rfl]
  omega

theorem integrated_local_reduction {m : ℕ} (q : IntegratedWord m) (l r : OperatorWord) (a b : OperatorLetter)
    (hq : q.word=l++[a,b]++r) (hi : b.normalRank < a.normalRank) (T : ℝ) (hT : 0≤T)
    (hφ : ContDiffOn ℝ ∞ q.multiplier (orthant m))
    (hSup : ∀ u∈orthant m,T<totalTime u→q.multiplier u=0) :
    ∃ (z : IntegratedWord m) (s : ℝ) (L : List SignedIntegratedWord),
      z.word=l++[b,a]++r ∧ UnitRealSign s ∧
      IntegratedWordChange ⟨m,q⟩ ⟨m,z⟩ ∧ integratedDifferentials z.word=integratedDifferentials q.word ∧
      L.length≤3 ∧ (∀ v∈L, UnitRealSign v.1 ∧ IntegratedWordChange ⟨m,q⟩ v.2 ∧
        integratedDifferentials v.2.2.word < integratedDifferentials q.word) ∧
      SameIntegratedEvaluation ⟨m,q⟩ ((s,⟨m,z⟩)::L) G A := by
  let z : IntegratedWord m := ⟨l++[b,a]++r,(interval_swap_eq l r a b).symm.trans (hq ▸ q.length_eq),q.multiplier⟩
  have hdc : integratedDifferentials z.word=integratedDifferentials q.word := by
    simp only [z,hq,integratedDifferentials_append,integratedDifferentials_cons,show integratedDifferentials []=0 from rfl]
    omega
  by_cases hb : b=⟨.D,.x⟩
  · subst b
    let S : WordSlot := ⟨l,a,r,1⟩
    have hn : wordIntervals (S.leftWord++[S.letter]++S.rightWord)=m := by
      simpa only [hq,wordIntervals_append,show wordIntervals [a,⟨.D,.x⟩]=wordIntervals [a] from rfl] using q.length_eq
    have hQ : q=slotBracketRight .x S hn q.multiplier := word_eq_from_fields hq rfl
    have hZ : z=slotBracketLeft .x S hn q.multiplier := word_eq_from_fields rfl rfl
    have hz := integratedSwap_change q z l r a ⟨.D,.x⟩ hq rfl (Or.inr rfl) rfl
    have ha : S.letter.kind=.D → Side.x≠S.letter.side := by
      intro ha hs
      have he : a=⟨.D,.x⟩ := by
        cases a with
        | mk k t =>
          change k=.D at ha
          change Side.x=t at hs
          cases ha
          cases hs
          rfl
      simp [he] at hi
    let C := integratedSlotCorrections .x S hn q.multiplier
    let σ := Novikov.IntegratedWords.paritySign a
    have hσ : UnitRealSign σ := paritySign_unit a
    obtain ⟨hC,hC'⟩ := integratedSlotCorrections_bound .x S hn q.multiplier
    refine ⟨z,σ,signedScale (-σ) C,rfl,hσ,hz,hdc,by simpa [signedScale] using hC,?_,?_⟩
    · intro v hv
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      obtain ⟨hs,hu,hd⟩ := hC' w hw
      change IntegratedWordChange ⟨m,slotBracketLeft .x S hn q.multiplier⟩ w.2 at hu
      rw [← hZ] at hu hd
      exact ⟨hσ.neg.mul hs,hz.trans hu,hd.trans_eq hdc⟩
    · intro R τ α p hp x y h
      let F := evalGradedWord (R.connection τ) α p x y h
      have he := integratedSlotCorrections_eval R τ α p hp .x S ha hn q.multiplier T hT hφ hSup x y h
      change F ⟨m,slotBracketLeft .x S hn q.multiplier⟩-
        σ•F ⟨m,slotBracketRight .x S hn q.multiplier⟩=evalSignedWords F C at he
      rw [← hZ,← hQ] at he
      change F ⟨m,q⟩=σ•F ⟨m,z⟩+evalSignedWords F (signedScale (-σ) C)
      rw [evalSignedWords_scale,← he]
      rcases hσ with hσ|hσ <;> rw [hσ] <;> simp
  · have he := (normalRank_cases a b hi).resolve_left hb
    subst a
    let S : WordSlot := ⟨l,b,r,1⟩
    have hn : wordIntervals (S.leftWord++[S.letter]++S.rightWord)=m := by
      simpa only [hq,wordIntervals_append,show wordIntervals [⟨.D,.y⟩,b]=wordIntervals [b] from
        by simp [wordIntervals,OperatorKind.intervalCount]] using q.length_eq
    have hQ : q=slotBracketLeft .y S hn q.multiplier := word_eq_from_fields hq rfl
    have hZ : z=slotBracketRight .y S hn q.multiplier := word_eq_from_fields rfl rfl
    have hz := integratedSwap_change q z l r ⟨.D,.y⟩ b hq rfl (Or.inl rfl) rfl
    have ha : S.letter.kind=.D → Side.y≠S.letter.side := by
      intro ha hs
      have he : b=⟨.D,.y⟩ := by
        cases b with
        | mk k t =>
          change k=.D at ha
          change Side.y=t at hs
          cases ha
          cases hs
          rfl
      simp [he] at hi
    let C := integratedSlotCorrections .y S hn q.multiplier
    let σ := Novikov.IntegratedWords.paritySign b
    obtain ⟨hC,hC'⟩ := integratedSlotCorrections_bound .y S hn q.multiplier
    refine ⟨z,σ,C,rfl,paritySign_unit b,hz,hdc,hC,?_,?_⟩
    · simpa only [← hQ] using hC'
    · intro R τ α p hp x y h
      let F := evalGradedWord (R.connection τ) α p x y h
      have he := integratedSlotCorrections_eval R τ α p hp .y S ha hn q.multiplier T hT hφ hSup x y h
      change F ⟨m,slotBracketLeft .y S hn q.multiplier⟩ -
        σ•F ⟨m,slotBracketRight .y S hn q.multiplier⟩=evalSignedWords F C at he
      rw [← hQ,← hZ] at he
      change F ⟨m,q⟩=σ•F ⟨m,z⟩+evalSignedWords F C
      rw [← he]
      abel

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set
open scoped NNReal ContDiff

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
local instance instRealIntegratedNormalInduction : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def IsIntegratedExpansion (q : GradedWord) (L : List SignedIntegratedWord) : Prop :=
  ∀ r∈L, UnitRealSign r.1 ∧ IntegratedNormal r.2.2.word ∧ IntegratedWordChange q r.2

theorem IsIntegratedExpansion.scale {q : GradedWord} {L : List SignedIntegratedWord} {s : ℝ}
    (h : IsIntegratedExpansion q L) (hs : UnitRealSign s) : IsIntegratedExpansion q (signedScale s L) := by
  intro r hr
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  obtain ⟨h₁,h₂,h₃⟩ := h z hz
  exact ⟨hs.mul h₁,h₂,h₃⟩

theorem IsIntegratedExpansion.trans {q z : GradedWord} {L : List SignedIntegratedWord}
    (h : IntegratedWordChange q z) (hL : IsIntegratedExpansion z L) : IsIntegratedExpansion q L :=
  fun r hr=>let he := hL r hr; ⟨he.1,he.2.1,h.trans he.2.2⟩

private theorem normalize_corrections (q : GradedWord) (L : List SignedIntegratedWord) (N : ℕ)
    (hL : ∀ r∈L, UnitRealSign r.1 ∧ ∃ M : List SignedIntegratedWord,
      IsIntegratedExpansion q M ∧ SameIntegratedEvaluation r.2 M G A ∧ M.length≤N) :
    ∃ M : List SignedIntegratedWord, IsIntegratedExpansion q M ∧ M.length≤L.length*N ∧
      ∀ (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
        (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α), p*p=p →
        ∀ (x y : ChartTestValue G) (h : G),
          let F := evalGradedWord (R.connection τ) α p x y h
          evalSignedWords F L=evalSignedWords F M := by
  induction L with
  | nil => exact ⟨[],by simp [IsIntegratedExpansion],by simp,fun _ _ _ _ _ _ _ _=>rfl⟩
  | cons r L ih =>
    obtain ⟨hs,M,hM,hMe,hMn⟩ := hL r (List.mem_cons_self ..)
    obtain ⟨Q,hQ,hQn,hQe⟩ := ih (fun r hr=>hL r (List.mem_cons_of_mem _ hr))
    refine ⟨signedScale r.1 M++Q,?_,?_,?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with hw|hw
      · exact hM.scale hs w hw
      · exact hQ w hw
    · simp only [List.length_append,signedScale,List.length_map,List.length_cons,Nat.add_mul,one_mul]
      omega
    · intro R τ α p hp x y h
      let F := evalGradedWord (R.connection τ) α p x y h
      change r.1•F r.2+evalSignedWords F L=evalSignedWords F (signedScale r.1 M++Q)
      have he : F r.2=evalSignedWords F M := hMe R τ α p hp x y h
      have hE : evalSignedWords F L=evalSignedWords F Q := hQe R τ α p hp x y h
      rw [evalSignedWords_append,evalSignedWords_scale,he,hE]

theorem quantitative_integrated_normal_form (q : GradedWord) (T : ℝ) (hT : 0≤T)
    (hφ : ContDiffOn ℝ ∞ q.2.multiplier (orthant q.1))
    (hSup : ∀ u∈orthant q.1,T<totalTime u→q.2.multiplier u=0) :
    ∃ L : List SignedIntegratedWord, IsIntegratedExpansion q L ∧ SameIntegratedEvaluation q L G A ∧
      L.length≤(1+3*q.2.word.length^2)^(integratedDifferentials q.2.word+1) := by
  let V (r : GradedWord) :=
    ContDiffOn ℝ ∞ r.2.multiplier (orthant r.1) ∧
      ∀ u ∈ orthant r.1, T < totalTime u → r.2.multiplier u=0
  have hV {q r : GradedWord} (h : IntegratedWordChange q r) (hq : V q) : V r :=
    ⟨h.multiplier.smooth hq.1,h.multiplier.totalSupport T hq.2⟩
  have H (N d : ℕ) : ∀ r : GradedWord, r.2.word.length≤N →
      integratedDifferentials r.2.word=d → V r →
      ∃ L : List SignedIntegratedWord, IsIntegratedExpansion r L ∧ SameIntegratedEvaluation r L G A ∧
        L.length≤(1+3*integratedInversions r.2.word)*(1+3*N^2)^d := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      suffices J : ∀ j, ∀ r : GradedWord, r.2.word.length≤N → integratedDifferentials r.2.word=d →
          integratedInversions r.2.word=j → V r →
          ∃ L : List SignedIntegratedWord, IsIntegratedExpansion r L ∧ SameIntegratedEvaluation r L G A ∧
            L.length≤(1+3*j)*(1+3*N^2)^d by
        exact fun r hn hd hv=>J _ r hn hd rfl hv
      intro j
      induction j using Nat.strong_induction_on with
      | h j ij =>
        intro r hn hd hj hv
        by_cases hnormal : IntegratedNormal r.2.word
        · refine ⟨[(1,r)],?_,?_,?_⟩
          · intro z hz
            rcases List.mem_singleton.mp hz with rfl
            exact ⟨Or.inl rfl,hnormal,IntegratedWordChange.refl r⟩
          · intro R τ α p hp x y h
            simp [evalSignedWords]
          · change 1≤_
            exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
        obtain ⟨l,a,b,w,hr,hi⟩ := integratedNormal_inversion r.2.word hnormal
        obtain ⟨z,σ,C,hz,hσ,hB,hD,hC,hC',he⟩ := integrated_local_reduction (G:=G) (A:=A)
          r.2 l w a b hr hi T hT hv.1 hv.2
        let Z : GradedWord := ⟨r.1,z⟩
        have hzj : integratedInversions z.word < j := by
          rw [← hj,hr,hz]
          exact integratedInversions_swap l w a b hi
        obtain ⟨L,hL,hLe,hLn⟩ := ij _ hzj Z (hB.length_le.trans hn) (hD.trans hd) rfl (hV hB hv)
        have hc (u : SignedIntegratedWord) (hu : u∈C) :
            UnitRealSign u.1 ∧ ∃ M : List SignedIntegratedWord,
              IsIntegratedExpansion r M ∧ SameIntegratedEvaluation u.2 M G A ∧ M.length≤(1+3*N^2)^d := by
          obtain ⟨hs,hb,hd'⟩ := hC' u hu
          rw [hd] at hd'
          obtain ⟨M,hM,hMe,hMn⟩ := ih _ hd' u.2 (hb.length_le.trans hn) rfl (hV hb hv)
          have hlen : integratedInversions u.2.2.word≤N^2 :=
            (integratedInversions_bound _).trans (Nat.pow_le_pow_left (hb.length_le.trans hn) _)
          refine ⟨hs,M,IsIntegratedExpansion.trans hb hM,hMe,?_⟩
          calc
            M.length≤(1+3*integratedInversions u.2.2.word)*(1+3*N^2)^integratedDifferentials u.2.2.word := hMn
            _ ≤ (1+3*N^2)*(1+3*N^2)^integratedDifferentials u.2.2.word := Nat.mul_le_mul_right _ (by omega)
            _ = (1+3*N^2)^(integratedDifferentials u.2.2.word+1) := (pow_succ' _ _).symm
            _ ≤ (1+3*N^2)^d := Nat.pow_le_pow_right (by omega) (by omega)
        obtain ⟨M,hM,hMn,hMe⟩ := normalize_corrections (G:=G) (A:=A) r C _ hc
        refine ⟨signedScale σ L++M,?_,?_,?_⟩
        · intro v hv'
          rcases List.mem_append.mp hv' with hv'|hv'
          · exact (IsIntegratedExpansion.trans hB hL).scale hσ v hv'
          · exact hM v hv'
        · intro R τ α p hp x y h
          let F := evalGradedWord (R.connection τ) α p x y h
          have hEq := he R τ α p hp x y h
          change F r=σ•F Z+evalSignedWords F C at hEq
          change F r=evalSignedWords F (signedScale σ L++M)
          have hl : F Z=evalSignedWords F L := hLe R τ α p hp x y h
          have hm : evalSignedWords F C=evalSignedWords F M := hMe R τ α p hp x y h
          rw [hEq,evalSignedWords_append,evalSignedWords_scale,hl,hm]
        · simp only [List.length_append,signedScale,List.length_map]
          have hbound := hMn.trans (Nat.mul_le_mul_right _ hC)
          have hL' := hLn.trans (Nat.mul_le_mul_right _ (show 1+3*integratedInversions z.word≤1+3*(j-1) by omega))
          calc
            _ ≤ (1+3*(j-1))*(1+3*N^2)^d+3*(1+3*N^2)^d := Nat.add_le_add hL' hbound
            _ = _ := by rw [← Nat.add_mul]; congr 1; omega
  obtain ⟨L,hL,hLe,hLn⟩ := H q.2.word.length (integratedDifferentials q.2.word) q le_rfl rfl ⟨hφ,hSup⟩
  refine ⟨L,hL,hLe,?_⟩
  exact hLn.trans (by
    rw [pow_succ' (1+3*q.2.word.length^2) (integratedDifferentials q.2.word)]
    apply Nat.mul_le_mul_right
    have := integratedInversions_bound q.2.word
    omega)

end Novikov.PathCalculus

namespace Novikov.PathCalculus

private theorem normalRank_zero (a : OperatorLetter) : a.normalRank=0 ↔ a=⟨.D,.x⟩ := by
  rcases a with ⟨k,s⟩
  cases k <;> cases s <;> simp [OperatorLetter.normalRank,timedOf,Atom.rank]

private theorem normalRank_two (a : OperatorLetter) : a.normalRank=2 ↔ a=⟨.D,.y⟩ := by
  rcases a with ⟨k,s⟩
  cases k <;> cases s <;> simp [OperatorLetter.normalRank,timedOf,Atom.rank]

private theorem normalRank_atMostTwo (a : OperatorLetter) : a.normalRank≤2 := by
  rcases a with ⟨k,s⟩
  cases k <;> cases s <;> simp [OperatorLetter.normalRank,timedOf,Atom.rank]

theorem integratedNormal_iff_blocks (w : OperatorWord) :
    IntegratedNormal w ↔ ∃ l m r : OperatorWord, w=l++m++r ∧
      (∀ a∈l,a=⟨.D,.x⟩) ∧ (∀ a∈m,a.kind≠.D) ∧ (∀ a∈r,a=⟨.D,.y⟩) := by
  rw [integratedNormal_pairwise]
  constructor
  · intro hw
    induction w with
    | nil => exact ⟨[],[],[],rfl,by simp,by simp,by simp⟩
    | cons a w ih =>
      obtain ⟨hA,hW⟩ := List.pairwise_cons.mp hw
      by_cases hx : a=⟨.D,.x⟩
      · obtain ⟨l,m,r,he,hl,hm,hr⟩ := ih hW
        exact ⟨a::l,m,r,congrArg (a::·) he,by simpa [hx] using hl,hm,hr⟩
      by_cases hy : a=⟨.D,.y⟩
      · have hR (b : OperatorLetter) (hb : b∈w) : b=⟨.D,.y⟩ :=
          (normalRank_two b).mp (le_antisymm (normalRank_atMostTwo b) (((normalRank_two a).mpr hy) ▸ hA b hb))
        exact ⟨[],[],a::w,rfl,by simp,by simp,by simpa [hy] using hR⟩
      · have hD : a.kind≠.D := by rcases a with ⟨k,s⟩; cases s <;> simp_all
        obtain ⟨l,m,r,he,hl,hm,hr⟩ := ih hW
        have hL : l=[] := by
          cases l with
          | nil => rfl
          | cons b l =>
            have hh := hl b (List.mem_cons_self ..)
            have hb : b∈w := by rw [he]; simp
            have hK := hA b hb
            rw [(normalRank_zero b).mpr hh] at hK
            exact False.elim (hx ((normalRank_zero a).mp (Nat.le_zero.mp hK)))
        subst l
        exact ⟨[],a::m,r,by simpa using congrArg (a::·) he,by simp,by simpa [hD] using hm,hr⟩
  · rintro ⟨l,m,r,rfl,hl,hm,hr⟩
    have L (a : OperatorLetter) (ha : a∈l) : a.normalRank=0 := (normalRank_zero a).mpr (hl a ha)
    have M (a : OperatorLetter) (ha : a∈m) : a.normalRank=1 := by
      have h0 : a.normalRank≠0 := by intro h; simpa [(normalRank_zero a).mp h] using hm a ha
      have h2 : a.normalRank≠2 := by intro h; simpa [(normalRank_two a).mp h] using hm a ha
      have := normalRank_atMostTwo a
      omega
    have R (a : OperatorLetter) (ha : a∈r) : a.normalRank=2 := (normalRank_two a).mpr (hr a ha)
    rw [List.pairwise_append,List.pairwise_append]
    refine ⟨⟨List.pairwise_of_forall_mem_list ?_,List.pairwise_of_forall_mem_list ?_,?_⟩,
      List.pairwise_of_forall_mem_list ?_,?_⟩
    · intro a ha b hb; rw [L a ha,L b hb]
    · intro a ha b hb; rw [M a ha,M b hb]
    · intro a ha b hb; rw [L a ha,M b hb]; decide
    · intro a ha b hb; rw [R a ha,R b hb]
    · intro a ha b hb; exact (R b hb) ▸ normalRank_atMostTwo a

end Novikov.PathCalculus
