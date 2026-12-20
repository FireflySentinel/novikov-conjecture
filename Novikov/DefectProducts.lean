module

public import Novikov.DefectZeroTime

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.PathCalculus

def sideDifferentialRaw (s : Side) : RawSeries := zeroTimeRaw [differentialLetters s]

theorem flatMap_unique_support {X Y : Type*} [DecidableEq X] (L : List X) (f : X→List Y) (a : X)
    (hn : L.Nodup) (ha : a∈L) (hf : ∀ b∈L,b≠a→f b=[]) :
    L.flatMap f=f a := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases h : b=a
    · subst b
      have hL : L.flatMap f=[] := List.flatMap_eq_nil_iff.mpr (fun y hy=>hf y (by simp [hy]) (fun e=>hn'.1 (e▸hy)))
      rw [List.flatMap_cons,hL,List.append_nil]
    · have ha' : a∈L := by
        rcases List.mem_cons.mp ha with he|he
        · exact (h he.symm).elim
        · exact he
      rw [List.flatMap_cons,hf b (by simp) h,List.nil_append]
      exact ih hn'.2 ha' (fun y hy hne=>hf y (by simp [hy]) hne)

theorem IntegratedWord.cast_multiplier {m n : ℕ} (e : m=n) (q : IntegratedWord m) (u : Times n) :
    (q.cast e).multiplier u = q.multiplier (fun i=>u (Fin.cast e i)) := by
  subst n
  rfl

theorem IntegratedWord.eq_of_word_multiplier {m : ℕ} (q r : IntegratedWord m)
    (hw : q.word=r.word) (hm : q.multiplier=r.multiplier) : q=r := by
  cases q
  cases r
  cases hw
  cases hm
  rfl

theorem endpointRaw_leftMul (a : RawSeries) (s : Side) :
    mulRaw (sideDifferentialRaw s) a = endpointRaw a s true := by
  classical
  funext m
  unfold mulRaw
  let L := (Finset.HasAntidiagonal.antidiagonal m).toList.attach
  let r : {p : ℕ×ℕ // p∈(Finset.HasAntidiagonal.antidiagonal m).toList} :=
    ⟨(0,m),Finset.mem_toList.mpr (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _))⟩
  let f := fun (p : {p : ℕ×ℕ // p∈(Finset.HasAntidiagonal.antidiagonal m).toList})=>
    (sideDifferentialRaw s p.1.1).flatMap fun x=>(a p.1.2).map fun y=>
      (concatWord x y).cast (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp p.2))
  change L.flatMap f=_
  rw [flatMap_unique_support L f r (List.nodup_attach.mpr (Finset.nodup_toList _)) (by simp [L])]
  · dsimp only [r,f]
    simp only [sideDifferentialRaw,zeroTimeRaw,dite_true,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,endpointRaw]
    apply List.map_congr_left
    intro q hq
    have he : (concatWord (⟨(differentialLetters s).1,(differentialLetters s).2,fun _=>1⟩ : IntegratedWord 0) q).cast (zero_add m) = endpointWord q s true := by
      apply IntegratedWord.eq_of_word_multiplier
      · rw [IntegratedWord.cast_word]
        rfl
      · funext u
        rw [IntegratedWord.cast_multiplier]
        change 1*q.multiplier (backTimes (fun i=>u (Fin.cast (zero_add m) i)))=q.multiplier u
        rw [one_mul]
        congr 1
        funext i
        change u (Fin.cast (zero_add m) (Fin.natAdd 0 i))=u i
        exact congrArg u (Fin.ext (by simp))
    exact he
  · intro p hp hne
    have hzero : p.1.1≠0 := by
      intro h0
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp p.2)
      apply hne
      apply Subtype.ext
      apply Prod.ext
      · exact h0
      · change p.1.2=m
        omega
    simp [f,sideDifferentialRaw,zeroTimeRaw,hzero]

theorem endpointRaw_rightMul (a : RawSeries) (s : Side) :
    mulRaw a (sideDifferentialRaw s) = endpointRaw a s false := by
  classical
  funext m
  unfold mulRaw
  let L := (Finset.HasAntidiagonal.antidiagonal m).toList.attach
  let r : {p : ℕ×ℕ // p∈(Finset.HasAntidiagonal.antidiagonal m).toList} :=
    ⟨(m,0),Finset.mem_toList.mpr (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero _))⟩
  let f := fun (p : {p : ℕ×ℕ // p∈(Finset.HasAntidiagonal.antidiagonal m).toList})=>
    (a p.1.1).flatMap fun x=>(sideDifferentialRaw s p.1.2).map fun y=>
      (concatWord x y).cast (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp p.2))
  change L.flatMap f=_
  rw [flatMap_unique_support L f r (List.nodup_attach.mpr (Finset.nodup_toList _)) (by simp [L])]
  · dsimp only [r,f]
    simp only [sideDifferentialRaw,zeroTimeRaw,dite_true,List.map_cons,List.map_nil,endpointRaw]
    induction a m with
    | nil => rfl
    | cons q J ih =>
      rw [List.flatMap_cons,List.map_cons,← ih]
      have he : (concatWord q (⟨(differentialLetters s).1,(differentialLetters s).2,fun _=>1⟩ : IntegratedWord 0)).cast (add_zero m) = endpointWord q s false := by
        apply IntegratedWord.eq_of_word_multiplier
        · rw [IntegratedWord.cast_word]
          rfl
        · funext u
          rw [IntegratedWord.cast_multiplier]
          change q.multiplier (frontTimes (fun i=>u (Fin.cast (add_zero m) i)))*1=q.multiplier u
          rw [mul_one]
          congr 1
      simp only [he,List.singleton_append]
  · intro p hp hne
    have hzero : p.1.2≠0 := by
      intro h0
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp p.2)
      apply hne
      apply Subtype.ext
      apply Prod.ext
      · change p.1.1=m
        omega
      · exact h0
    simp [f,sideDifferentialRaw,zeroTimeRaw,hzero]

theorem differentialRaw_eq :
    differentialRaw=sumRaw (sideDifferentialRaw .x) (sideDifferentialRaw .y) := by
  funext m
  by_cases hm : m=0 <;> simp [differentialRaw,sideDifferentialRaw,zeroTimeRaw,sumRaw,hm]

theorem differentialSquareRaw_eq :
    differentialSquareRaw=mulRaw differentialRaw differentialRaw := by
  classical
  funext m
  by_cases hm : m=0
  · subst m
    simp [differentialSquareRaw,differentialRaw,zeroTimeRaw,mulRaw,concatWord,IntegratedWord.cast,doubleDifferentialLetters,differentialLetters,Finset.toList_singleton,List.attach]
  · unfold mulRaw
    have he : ∀ p : {p : ℕ×ℕ // p∈(Finset.HasAntidiagonal.antidiagonal m).toList},
        (differentialRaw p.1.1).flatMap (fun x=>(differentialRaw p.1.2).map fun y =>
          (concatWord x y).cast (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp p.2)))=[] := by
      intro p
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp p.2)
      by_cases h0 : p.1.1=0
      · have h1 : p.1.2≠0 := by omega
        simp [differentialRaw,zeroTimeRaw,h0,h1]
      · simp [differentialRaw,zeroTimeRaw,h0]
    rw [List.flatMap_eq_nil_iff.mpr (fun p _=>he p)]
    simp [differentialSquareRaw,zeroTimeRaw,hm]

end Novikov.IntegratedWords

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Countable G]

theorem actual_defect_square (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p) (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    evaluateSeries C α p (mulRaw differentialRaw differentialRaw) x y h +
      ((evaluateSeries C α p (mulRaw (sideDifferentialRaw .x) AW.1) x y h+evaluateSeries C α p (mulRaw AW.1 (sideDifferentialRaw .x)) x y h)+
        (evaluateSeries C α p (mulRaw (sideDifferentialRaw .y) AW.1) x y h+evaluateSeries C α p (mulRaw AW.1 (sideDifferentialRaw .y)) x y h)) +
      evaluateSeries C α p (mulRaw AW.1 AW.1) x y h =
      evaluateSeries C α p (squareError .x) x y h+evaluateSeries C α p (squareError .y) x y h := by
  dsimp only
  rw [← differentialSquareRaw_eq,evaluate_differentialSquareRaw,← evaluate_Achi_oo_eq R τ]
  rw [endpointRaw_leftMul,endpointRaw_rightMul,endpointRaw_leftMul,endpointRaw_rightMul]
  exact actual_squareDefect_evaluation R τ α p hp x y h

theorem actual_defect_contraction (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p) (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    ((evaluateSeries C α p (mulRaw (sideDifferentialRaw .x) Ak.1) x y h+evaluateSeries C α p (mulRaw Ak.1 (sideDifferentialRaw .x)) x y h)+
      (evaluateSeries C α p (mulRaw (sideDifferentialRaw .y) Ak.1) x y h+evaluateSeries C α p (mulRaw Ak.1 (sideDifferentialRaw .y)) x y h)) +
      evaluateSeries C α p (mulRaw AW.1 Ak.1) x y h+evaluateSeries C α p (mulRaw Ak.1 AW.1) x y h-
      evaluateSeries C α p oneRaw x y h =
      evaluateSeries C α p (contractionError .x) x y h+evaluateSeries C α p (contractionError .y) x y h := by
  dsimp only
  rw [← evaluate_Achi_one_eq R τ,endpointRaw_leftMul,endpointRaw_rightMul,endpointRaw_leftMul,endpointRaw_rightMul]
  exact actual_contractionDefect_evaluation R τ α p hp x y h

end Novikov.PathCalculus
