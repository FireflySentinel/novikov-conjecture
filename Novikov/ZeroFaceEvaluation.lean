module

public import Novikov.FaceAssignment
public import Novikov.WordFullIBP
public import Novikov.DefectConvergence

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Function
open scoped BigOperators
open scoped NNReal

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem evaluateTerm_eq_expanded {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (u : Times m) (g : Fin (m+1)→G)
    (x y : ChartTestValue G) (h : G) :
    evaluateTerm C α p q u g x y h =
      evaluateExpandedCoefficient C α p (expandWord (timeAssignment q.word u) g) (List.ofFn g) x y h := rfl

theorem evaluate_K_zeroFace_groupInner {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (l r : OperatorWord) (hl : ∀ a∈l,a.kind≠.D) (hr : ∀ a∈r,a.kind≠.D)
    (hlen : wordIntervals l+wordIntervals r=n)
    (v : Times n) (g : Fin (n+1)→G) (x y : ChartTestValue G) (h : G) :
    let Q : IntegratedWord (n+1) := ⟨l++[⟨.K,s⟩]++r,by simp only [wordIntervals_append]; rw [show wordIntervals [⟨.K,s⟩]=1 from rfl]; omega,fun _=>0⟩
    let E : IntegratedWord n := ⟨l++r,by simpa only [wordIntervals_append] using hlen,fun _=>0⟩
    let i : Fin (n+1) := ⟨wordIntervals l,by omega⟩
    Summable (fun a : G => evaluateTerm (R.connection τ) α p Q (i.insertNth 0 v) (splitTuple i g a) x y h) ∧
      (∑' a : G, evaluateTerm (R.connection τ) α p Q (i.insertNth 0 v) (splitTuple i g a) x y h) =
        evaluateTerm (R.connection τ) α p E v g x y h := by
  dsimp only
  let C := R.connection τ
  let i : Fin (n+1) := ⟨wordIntervals l,by omega⟩
  let Q : IntegratedWord (n+1) := ⟨l++[⟨.K,s⟩]++r,by simp only [wordIntervals_append]; rw [show wordIntervals [⟨.K,s⟩]=1 from rfl]; omega,fun _=>0⟩
  let E : IntegratedWord n := ⟨l++r,by simpa only [wordIntervals_append] using hlen,fun _=>0⟩
  let b := incrementFunction g
  let u := timeFunction v
  obtain ⟨P,o,hP,hprefix⟩ := expandedLeading_lastTranslation u b l 0 0 hl
  let S := expandAssignedAux u b r i.val (1+i.val)
  have hS := expandAssignedAux_noDifferential u b r i.val (1+i.val) hr
  have hpos : intervalPosition l r ⟨.K,s⟩ rfl Q.length_eq = i := Fin.ext rfl
  have hsplit (a : G) : expandWord (timeAssignment Q.word (i.insertNth 0 v)) (splitTuple i g a) =
      P++[.translation a]++curvatureWord o++[.letter (.interval .K s 0),.translation (a⁻¹*g i)]++S := by
    have he := expandedWord_insert_split l r ⟨.K,s⟩ rfl Q.length_eq v (splitTuple i g a) 0
    dsimp only at he
    rw [hpos,firstContext_splitTuple l i rfl,lastContext_splitTuple l r i rfl hlen] at he
    have hpre := hprefix a
    rw [Nat.zero_add] at hpre
    change expandedLeading u (update b i.val a) l 0 0 = _ at hpre
    rw [hpre] at he
    simp only [timedOf,Real.toNNReal_zero,List.append_assoc,List.cons_append,List.nil_append,Q,S,u,b] at he ⊢
    exact he
  have hmerge : expandWord (timeAssignment E.word v) g = P++[.translation (g i)]++curvatureWord o++S := by
    have hval : b (0+wordIntervals l)=g i := by
      rw [Nat.zero_add]
      change incrementFunction g i.val = g i
      simp [incrementFunction,i.isLt]
    have hpre := hprefix (g i)
    rw [← hval,update_eq_self] at hpre
    change expandWord (timeAssignment (l++r) v) g = _
    rw [expandedWord_eq]
    change expandedLeading u b (l++r) 0 0 = _
    rw [expandedLeading_append,hpre,hval]
    simp only [Nat.zero_add,i,S]
  have he (a : G) : evaluateTerm C α p Q (i.insertNth 0 v) (splitTuple i g a) x y h =
      evaluateExpandedCoefficient C α p
        (P++[.translation a]++curvatureWord o++[.letter (.interval .K s 0),.translation (a⁻¹*g i)]++S)
        (tuplePrefix i g++[a,a⁻¹*g i]++tupleSuffix i g) x y h := by
    rw [evaluateTerm_eq_expanded,hsplit,ofFn_splitTuple]
  change Summable (fun a => evaluateTerm C α p Q (i.insertNth 0 v) (splitTuple i g a) x y h) ∧
    (∑' a, evaluateTerm C α p Q (i.insertNth 0 v) (splitTuple i g a) x y h) = evaluateTerm C α p E v g x y h
  simp_rw [he]
  rw [evaluateTerm_eq_expanded,hmerge,evaluateExpandedCoefficient_moveCurvatureWord R τ α p (g i) P S o (List.ofFn g) x y h,ofFn_tuple_split]
  exact evaluateExpandedCoefficient_K_zero_compress_curvatureWord R τ s α p hp P S hP hS o (tuplePrefix i g) (tupleSuffix i g) (g i) h x y

theorem evaluate_K_zeroFace_groupSum {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (l r : OperatorWord) (hl : ∀ a∈l,a.kind≠.D) (hr : ∀ a∈r,a.kind≠.D)
    (hlen : wordIntervals l+wordIntervals r=n)
    (v : Times n) (hv : v∈orthant n) (x y : ChartTestValue G) (h : G) :
    let Q : IntegratedWord (n+1) := ⟨l++[⟨.K,s⟩]++r,by simp only [wordIntervals_append]; rw [show wordIntervals [⟨.K,s⟩]=1 from rfl]; omega,fun _=>0⟩
    let E : IntegratedWord n := ⟨l++r,by simpa only [wordIntervals_append] using hlen,fun _=>0⟩
    let i : Fin (n+1) := ⟨wordIntervals l,by omega⟩
    (∑' g : Fin (n+2)→G, evaluateTerm (R.connection τ) α p Q (i.insertNth 0 v) g x y h) =
      ∑' g : Fin (n+1)→G, evaluateTerm (R.connection τ) α p E v g x y h := by
  dsimp only
  let C := R.connection τ
  let i : Fin (n+1) := ⟨wordIntervals l,by omega⟩
  let Q : IntegratedWord (n+1) := ⟨l++[⟨.K,s⟩]++r,by simp only [wordIntervals_append]; rw [show wordIntervals [⟨.K,s⟩]=1 from rfl]; omega,fun _=>0⟩
  let E : IntegratedWord n := ⟨l++r,by simpa only [wordIntervals_append] using hlen,fun _=>0⟩
  let c := wordWeight Q.word+wordExceptions Q.word
  have hc : SyntaxBound c Q.word := by unfold SyntaxBound c; omega
  have hd : noDifferentialWord Q.word := noDifferential_append (noDifferential_append hl (by simp [noDifferentialWord])) hr
  have hT : 0≤totalTime v := Finset.sum_nonneg (fun j _=>hv j)
  obtain ⟨L,hL,hbound⟩ := regular_noDifferential_fixedCoefficient_bound R x y (totalTime v) hT c
  have hu : i.insertNth 0 v∈timeSimplex (n+1) (totalTime v) := by
    refine ⟨faceMap_orthant i v hv,?_⟩
    change totalTime (i.insertNth 0 v)≤totalTime v
    rw [totalTime_insert,add_zero]
  let F := fun g : Fin (n+2)→G => evaluateTerm C α p Q (i.insertNth 0 v) g x y h
  have hs := (evaluateTerm_summable C α p Q x y h (i.insertNth 0 v) _
    (fixedCoefficientMajorant_nonneg L (by linarith) _ _ _) (hbound τ _ Q hc hd _ hu)).1.of_norm
  let e := tupleCompressionEquiv G i
  have he : Summable (fun z : (Fin (n+1)→G)×G => F (e z)) := e.summable_iff.mpr hs
  change (∑' g, F g) = _
  rw [← e.tsum_eq F,he.tsum_prod]
  apply tsum_congr
  intro g
  exact (evaluate_K_zeroFace_groupInner R τ s α p hp l r hl hr hlen v g x y h).2

end Novikov.PathCalculus
