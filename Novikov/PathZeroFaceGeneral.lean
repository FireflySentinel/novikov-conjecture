module

public import Novikov.ZeroFaceEvaluation
public import Novikov.PathGeneralConvergence
public import Novikov.ChartFaceDifferential

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Function IntegratedWords
open scoped NNReal

variable {G : Type*} [Group G]

def instantWord {G : Type*} (w : List OperatorLetter) : List (ExpandedOperator G) :=
  w.map fun a=>.letter (timedOf a 0)

omit [Group G] in
theorem expandedLeading_lastTranslation_all (u : ℕ→ℝ≥0) (b : ℕ→G) (w : OperatorWord) (i j : ℕ)
    :
    ∃ (P : List (ExpandedOperator G)) (o : List OperatorLetter), (∀ q∈o,q.kind.intervalCount=0) ∧
      ∀ a : G, expandedLeading u (update b (j+wordIntervals w) a) w i j =
        P++[.translation a]++instantWord o := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨[],[],by simp,by intro a; simp [expandedLeading,wordIntervals,expandAssignedAux,timeAssignmentAux,expandWordAux,instantWord]⟩
  | append_singleton w q ih =>
    obtain ⟨P,o,hP,hEq⟩ := ih
    by_cases ho : q.kind.intervalCount=0
    · refine ⟨P,o++[q],?_,?_⟩
      · intro b hb
        rcases List.mem_append.mp hb with hb|hb
        · exact hP b hb
        · rcases List.mem_singleton.mp hb with rfl; exact ho
      ·
        intro a
        have he : wordIntervals (w++[q])=wordIntervals w := by
          rw [wordIntervals_append]
          simp [wordIntervals,ho]
        rw [he,expandedLeading_append,hEq]
        have hq' : expandAssignedAux u (update b (j+wordIntervals w) a) [q] (i+wordIntervals w) (j+1+wordIntervals w) = instantWord [q] := by
          rcases q with ⟨k,s⟩
          cases k <;> simp [OperatorKind.intervalCount] at ho <;> rfl
        rw [hq']
        simp [instantWord,List.append_assoc]
    · have hq' : q.kind.intervalCount=1 := by
        rcases q with ⟨k,s⟩
        cases k <;> first | rfl | exact False.elim (ho rfl)
      let P' := expandedLeading u b w i j ++ [.letter (timedOf q (u (i+wordIntervals w)))]
      have hd (a : G) : expandedLeading u (update b (j+wordIntervals (w++[q])) a) w i j = expandedLeading u b w i j := by
        unfold expandedLeading
        have hn : j ≠ j+wordIntervals (w++[q]) := by
          rw [wordIntervals_append,show wordIntervals [q]=1 from hq']; omega
        rw [update_of_ne hn]
        congr 1
        apply expandAssignedAux_congr
        · intros; rfl
        · intro k hk hk'
          apply update_of_ne
          rw [wordIntervals_append,show wordIntervals [q]=1 from hq']
          omega
      refine ⟨P',[],by simp,?_⟩
      intro a
      rw [expandedLeading_append,hd,expandAssignedAux_cons,expandedOf_eq]
      have he' : j+wordIntervals (w++[q])=j+1+wordIntervals w := by
        rw [wordIntervals_append,show wordIntervals [q]=1 from hq']; omega
      rw [← he',update_self]
      simp [P',afterLetter,hq',expandAssignedAux,timeAssignmentAux,expandWordAux,instantWord,List.append_assoc]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Function IntegratedWords
open scoped NNReal

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem actual_translationInstantWord (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (a : G)
    (l r : List (ExpandedOperator G)) (w : List OperatorLetter) (hw : ∀ b∈w,b.kind.intervalCount=0)
    (x y : ChartTestValue G) (f g : SmoothChart G) :
    expandedPairValue (R.connection τ) (l++[.translation a]++instantWord w++r) x y f g =
      expandedPairValue (R.connection τ) (l++instantWord w++[.translation a]++r) x y f g := by
  induction w generalizing l with
  | nil => simp [instantWord]
  | cons b w ih =>
    have hb := hw b (by simp)
    have he :
      expandedPairValue (R.connection τ) (l++[.translation a,.letter (timedOf b 0)]++(instantWord w++r)) x y f g =
      expandedPairValue (R.connection τ) (l++[.letter (timedOf b 0),.translation a]++(instantWord w++r)) x y f g := by
      rcases b with ⟨k,s⟩
      cases k <;> simp [OperatorKind.intervalCount] at hb
      · exact (actual_translationBracket R τ s l (instantWord w++r) a x y f g).symm
      · exact actual_translationCurvature R τ s l (instantWord w++r) a x y f g
    have hrest := ih (l++[.letter (timedOf b 0)]) (fun b hb=>hw b (by simp [hb]))
    simp only [instantWord,List.map_cons,List.append_assoc,List.cons_append,List.nil_append] at he hrest ⊢
    exact he.trans hrest

omit [CompleteSpace A] in
theorem evaluateExpandedCoefficient_moveInstantWord (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (a : G)
    (l r : List (ExpandedOperator G)) (w : List OperatorLetter) (hw : ∀ b∈w,b.kind.intervalCount=0)
    (g : List G) (x y : ChartTestValue G) (h : G) :
    evaluateExpandedCoefficient (R.connection τ) α p (l++[.translation a]++instantWord w++r) g x y h =
      evaluateExpandedCoefficient (R.connection τ) α p (l++instantWord w++[.translation a]++r) g x y h := by
  change ((expandedPairValue (R.connection τ) (l++[.translation a]++instantWord w++r) x y
    ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ : ℝ) : ℂ) • coefficientAt α p g h =
    ((expandedPairValue (R.connection τ) (l++instantWord w++[.translation a]++r) x y
    ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ : ℝ) : ℂ) • coefficientAt α p g h
  rw [actual_translationInstantWord R τ a l r w hw x y]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Function IntegratedWords
open scoped NNReal

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem expandedPairValue_K_zero_all (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (l r : List (ExpandedOperator G))
    (x y : ChartTestValue G) :
    expandedPairValue (R.connection τ) (l++[.letter (.interval .K s 0)]++r) x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ =
      expandedPairValue (R.connection τ) (l++r) x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ := by
  simpa [smoothContextPairValue,expandedPairValue] using actual_contextK_zero_all R τ s l r x y

omit [CompleteSpace A] in
theorem evaluateExpandedCoefficient_K_zero_all (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (l r : List (ExpandedOperator G))
    (g : List G) (x y : ChartTestValue G) (h : G) :
    evaluateExpandedCoefficient (R.connection τ) α p (l++[.letter (.interval .K s 0)]++r) g x y h =
      evaluateExpandedCoefficient (R.connection τ) α p (l++r) g x y h := by
  change ((expandedPairValue (R.connection τ) (l++[.letter (.interval .K s 0)]++r) x y
    ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ : ℝ) : ℂ) • coefficientAt α p g h =
    ((expandedPairValue (R.connection τ) (l++r) x y ⟨x.form.charts,x.form.smooth⟩ ⟨y.form.charts,y.form.smooth⟩ : ℝ) : ℂ) • coefficientAt α p g h
  rw [expandedPairValue_K_zero_all R τ s l r x y]

theorem evaluateExpandedCoefficient_K_zero_compress_all (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (l r : List (ExpandedOperator G))
    (L T : List G) (k h : G) (x y : ChartTestValue G) :
    Summable (fun a : G => evaluateExpandedCoefficient (R.connection τ) α p
        (l++[.translation a,.letter (.interval .K s 0),.translation (a⁻¹*k)]++r)
        (L++[a,a⁻¹*k]++T) x y h) ∧
      (∑' a : G, evaluateExpandedCoefficient (R.connection τ) α p
        (l++[.translation a,.letter (.interval .K s 0),.translation (a⁻¹*k)]++r)
        (L++[a,a⁻¹*k]++T) x y h) =
      evaluateExpandedCoefficient (R.connection τ) α p (l++[.translation k]++r) (L++[k]++T) x y h := by
  have he (a : G) : evaluateExpandedCoefficient (R.connection τ) α p
      (l++[.translation a,.letter (.interval .K s 0),.translation (a⁻¹*k)]++r) (L++[a,a⁻¹*k]++T) x y h =
      evaluateExpandedCoefficient (R.connection τ) α p (l++[.translation a,.translation (a⁻¹*k)]++r)
      (L++[a,a⁻¹*k]++T) x y h := by
    have ht := evaluateExpandedCoefficient_K_zero_all R τ s α p (l++[.translation a]) (.translation (a⁻¹*k)::r)
      (L++[a,a⁻¹*k]++T) x y h
    simpa [List.append_assoc] using ht
  simp_rw [he]
  exact evaluateExpandedCoefficient_compress _ α p hp l r L T k h x y

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Function IntegratedWords
open scoped NNReal

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem evaluateExpandedCoefficient_K_zero_compress_instantWord
    (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (l r : List (ExpandedOperator G))
    (w : List OperatorLetter) (hw : ∀ b∈w,b.kind.intervalCount=0) (L T : List G) (k h : G) (x y : ChartTestValue G) :
    Summable (fun a : G => evaluateExpandedCoefficient (R.connection τ) α p
        (l++[.translation a]++instantWord w++[.letter (.interval .K s 0),.translation (a⁻¹*k)]++r)
        (L++[a,a⁻¹*k]++T) x y h) ∧
      (∑' a : G, evaluateExpandedCoefficient (R.connection τ) α p
        (l++[.translation a]++instantWord w++[.letter (.interval .K s 0),.translation (a⁻¹*k)]++r)
        (L++[a,a⁻¹*k]++T) x y h) =
      evaluateExpandedCoefficient (R.connection τ) α p (l++instantWord w++[.translation k]++r) (L++[k]++T) x y h := by
  have he (a : G) : evaluateExpandedCoefficient (R.connection τ) α p
      (l++[.translation a]++instantWord w++[.letter (.interval .K s 0),.translation (a⁻¹*k)]++r)
      (L++[a,a⁻¹*k]++T) x y h =
      evaluateExpandedCoefficient (R.connection τ) α p
      (l++instantWord w++[.translation a,.letter (.interval .K s 0),.translation (a⁻¹*k)]++r)
      (L++[a,a⁻¹*k]++T) x y h := by
    have hh := evaluateExpandedCoefficient_moveInstantWord R τ α p a l
      ([.letter (.interval .K s 0),.translation (a⁻¹*k)]++r) w hw (L++[a,a⁻¹*k]++T) x y h
    simp only [List.append_assoc,List.cons_append,List.nil_append] at hh ⊢
    exact hh
  simp_rw [he]
  exact evaluateExpandedCoefficient_K_zero_compress_all R τ s α p hp (l++instantWord w) r
    L T k h x y

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Function IntegratedWords MeasureTheory Set
open scoped NNReal

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem evaluate_K_zeroFace_groupInner_all {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (l r : OperatorWord)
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
  obtain ⟨P,o,hP,hprefix⟩ := expandedLeading_lastTranslation_all u b l 0 0
  let S := expandAssignedAux u b r i.val (1+i.val)
  have hpos : intervalPosition l r ⟨.K,s⟩ rfl Q.length_eq = i := Fin.ext rfl
  have hsplit (a : G) : expandWord (timeAssignment Q.word (i.insertNth 0 v)) (splitTuple i g a) =
      P++[.translation a]++instantWord o++[.letter (.interval .K s 0),.translation (a⁻¹*g i)]++S := by
    have he := expandedWord_insert_split l r ⟨.K,s⟩ rfl Q.length_eq v (splitTuple i g a) 0
    dsimp only at he
    rw [hpos,firstContext_splitTuple l i rfl,lastContext_splitTuple l r i rfl hlen] at he
    have hpre := hprefix a
    rw [Nat.zero_add] at hpre
    change expandedLeading u (update b i.val a) l 0 0 = _ at hpre
    rw [hpre] at he
    simp only [timedOf,Real.toNNReal_zero,List.append_assoc,List.cons_append,List.nil_append,Q,S,u,b] at he ⊢
    exact he
  have hmerge : expandWord (timeAssignment E.word v) g = P++[.translation (g i)]++instantWord o++S := by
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
        (P++[.translation a]++instantWord o++[.letter (.interval .K s 0),.translation (a⁻¹*g i)]++S)
        (tuplePrefix i g++[a,a⁻¹*g i]++tupleSuffix i g) x y h := by
    rw [evaluateTerm_eq_expanded,hsplit,ofFn_splitTuple]
  change Summable (fun a => evaluateTerm C α p Q (i.insertNth 0 v) (splitTuple i g a) x y h) ∧
    (∑' a, evaluateTerm C α p Q (i.insertNth 0 v) (splitTuple i g a) x y h) = evaluateTerm C α p E v g x y h
  simp_rw [he]
  rw [evaluateTerm_eq_expanded,hmerge,evaluateExpandedCoefficient_moveInstantWord R τ α p (g i) P S o hP (List.ofFn g) x y h,ofFn_tuple_split]
  exact evaluateExpandedCoefficient_K_zero_compress_instantWord R τ s α p hp P S o hP (tuplePrefix i g) (tupleSuffix i g) (g i) h x y

theorem evaluate_K_zeroFace_groupSum_all {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (l r : OperatorWord)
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
  have hT : 0≤totalTime v := Finset.sum_nonneg (fun j _=>hv j)
  obtain ⟨L,hL,hbound⟩ := regular_general_fixedCoefficient_bound R x y (totalTime v) hT c
  have hu : i.insertNth 0 v∈timeSimplex (n+1) (totalTime v) := by
    refine ⟨faceMap_orthant i v hv,?_⟩
    change totalTime (i.insertNth 0 v)≤totalTime v
    rw [totalTime_insert,add_zero]
  let F := fun g : Fin (n+2)→G => evaluateTerm C α p Q (i.insertNth 0 v) g x y h
  have hs := (evaluateTerm_summable C α p Q x y h (i.insertNth 0 v) _
    (fixedCoefficientMajorant_nonneg L (by linarith) _ _ _) (hbound τ _ Q hc _ hu)).1.of_norm
  let e := tupleCompressionEquiv G i
  have he : Summable (fun z : (Fin (n+1)→G)×G => F (e z)) := e.summable_iff.mpr hs
  change (∑' g, F g) = _
  rw [← e.tsum_eq F,he.tsum_prod]
  apply tsum_congr
  intro g
  exact (evaluate_K_zeroFace_groupInner_all R τ s α p hp l r hlen v g x y h).2

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Function IntegratedWords MeasureTheory Set
open scoped NNReal BigOperators

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem zeroFaceInterchange_summable_all {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (q : IntegratedWord (n+1)) (i : Fin (n+1)) (x y : ChartTestValue G) (h : G)
    (ψ : Times n→ℝ) (T : ℝ) (hT : 0≤T) (hψ : ContinuousOn ψ (orthant n))
    (hSup : ∀ v∈orthant n,T<totalTime v→ψ v=0) :
    Summable (fun g : Fin (n+2)→G => ‖∫ v in orthant n, ((ψ v:ℝ):ℂ) • evaluateTerm (R.connection τ) α p q (i.insertNth 0 v) g x y h‖) ∧
    (∫ v in orthant n, ((ψ v:ℝ):ℂ) •
      (∑' g : Fin (n+2)→G, evaluateTerm (R.connection τ) α p q (i.insertNth 0 v) g x y h)) =
      ∑' g : Fin (n+2)→G, ∫ v in orthant n, ((ψ v:ℝ):ℂ) • evaluateTerm (R.connection τ) α p q (i.insertNth 0 v) g x y h := by
  let C := R.connection τ
  let c := wordWeight q.word+wordExceptions q.word
  have hc : SyntaxBound c q.word := by unfold SyntaxBound c; omega
  obtain ⟨L,hL,hbound⟩ := regular_general_fixedCoefficient_bound R x y T hT c
  let B := fixedCoefficientMajorant L (x.n+y.n) (13*c+4) (n+1)
  have hB : 0≤B := fixedCoefficientMajorant_nonneg _ (by linarith) _ _ _
  let S := timeSimplex n T
  let μ := (volume : Measure (Times n)).restrict S
  let F := fun (g : Fin (n+2)→G) v =>
    ((ψ v:ℝ):ℂ) • evaluateTerm C α p q (i.insertNth 0 v) g x y h
  have hb (v : Times n) (hv : v∈S) (g : Fin (n+2)→G) :
      |evaluatedScalar C q (i.insertNth 0 v) g x y| ≤ B := by
    apply hbound τ (n+1) q hc _ _ g
    refine ⟨faceMap_orthant i v hv.1,?_⟩
    change totalTime (i.insertNth 0 v)≤T
    rw [totalTime_insert,add_zero]
    exact hv.2
  obtain ⟨K,hK⟩ := (timeSimplex_isCompact n T).exists_bound_of_continuousOn (hψ.mono inter_subset_left)
  let K' := max K 0
  have hK' : 0≤K' := le_max_right _ _
  have hF (g : Fin (n+2)→G) : Integrable (F g) μ := by
    have he := (evaluateTerm_continuousOn C α p q g x y h).comp (faceMap_smooth i).continuous.continuousOn
      (fun v hv => faceMap_orthant i v hv)
    exact ((Complex.continuous_ofReal.comp_continuousOn hψ).smul he).mono inter_subset_left |>.integrableOn_compact (timeSimplex_isCompact n T)
  let : IsFiniteMeasure μ := ⟨by simpa [μ,Measure.restrict_apply_univ] using
      (lt_top_iff_ne_top.mpr (timeSimplex_measure_ne_top n T))⟩
  have hnorm (g : Fin (n+2)→G) : ∫ v, ‖F g v‖ ∂μ ≤ (K'*B*∏ j, ‖p (g j)‖)*μ.real univ := by
    have hle : ∀ᵐ v ∂μ, ‖F g v‖ ≤ K'*B*∏ j, ‖p (g j)‖ := by
      filter_upwards [ae_restrict_mem (measurableSet_timeSimplex n T)] with v hv
      rw [show ‖F g v‖ = |ψ v| * ‖evaluateTerm C α p q (i.insertNth 0 v) g x y h‖ by simp [F,norm_smul,Real.norm_eq_abs]]
      calc _ ≤ K'*(B*∏ j, ‖p (g j)‖) := by
             apply mul_le_mul
             · exact (by simpa [Real.norm_eq_abs] using hK v hv : |ψ v| ≤ K).trans (le_max_left _ _)
             · exact (evaluateTerm_norm_le C α p q x y h _ g).trans
                 (mul_le_mul_of_nonneg_right (hb v hv g) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
             · positivity
             · positivity
           _ = _ := by ring
    have hle' : ∀ᵐ v ∂μ, ‖‖F g v‖‖ ≤ K'*B*∏ j, ‖p (g j)‖ := hle.mono (fun v hv => by simpa using hv)
    have hh := norm_integral_le_of_norm_le_const hle'
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hh
    exact hh
  have hsum : Summable (fun g => ∫ u, ‖F g u‖ ∂μ) := by
    obtain ⟨hs,ht⟩ := summable_tuple_prod (fun g:G => ‖p g‖) p.summable_norm (fun _=>norm_nonneg _) (n+2)
    exact Summable.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) hnorm ((hs.mul_left (K'*B)).mul_right (μ.real univ))
  have hI := integral_tsum_of_summable_integral_norm hF hsum
  have hS (g : Fin (n+2)→G) : (∫ v in orthant n, F g v) = ∫ v, F g v ∂μ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (orthant_measurable n) inter_subset_left
    intro v hv
    have ht : T<totalTime v := lt_of_not_ge (fun ht=>hv.2 ⟨hv.1,ht⟩)
    simp [F,hSup v hv.1 ht]
  constructor
  · apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hsum
    intro g
    change ‖∫ v in orthant n,F g v‖ ≤ _
    rw [hS g]
    exact norm_integral_le_integral_norm _
  calc
    _ = ∫ v, ((ψ v:ℝ):ℂ) •
        (∑' g : Fin (n+2)→G, evaluateTerm C α p q (i.insertNth 0 v) g x y h) ∂μ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (orthant_measurable n) inter_subset_left
      intro v hv
      have ht : T<totalTime v := lt_of_not_ge (fun ht=>hv.2 ⟨hv.1,ht⟩)
      simp [hSup v hv.1 ht]
    _ = ∫ v, (∑' g : Fin (n+2)→G, F g v) ∂μ := by
      apply setIntegral_congr_fun (measurableSet_timeSimplex n T)
      intro v hv
      change _ = ∑' g : Fin (n+2)→G, ((ψ v:ℝ):ℂ) • evaluateTerm C α p q (i.insertNth 0 v) g x y h
      rw [(evaluateTerm_summable C α p q x y h (i.insertNth 0 v) B hB (hb v hv)).1.of_norm.tsum_const_smul]
    _ = _ := by
      rw [← hI]
      apply tsum_congr
      intro g
      exact (hS g).symm

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Function IntegratedWords MeasureTheory Set
open scoped NNReal BigOperators

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem general_zeroFace_multiplier_sum {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (s : Side)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (l r : OperatorWord) (hlen : wordIntervals l+wordIntervals r=n)
    (ψ : Times n→ℝ) (T : ℝ) (hT : 0≤T) (hψ : ContinuousOn ψ (orthant n))
    (hSup : ∀ v∈orthant n,T<totalTime v→ψ v=0) (x y : ChartTestValue G) (h : G) :
    let Q : IntegratedWord (n+1) := ⟨l++[⟨.K,s⟩]++r,by simp only [wordIntervals_append]; rw [show wordIntervals [⟨.K,s⟩]=1 from rfl]; omega,fun _=>0⟩
    let E : IntegratedWord n := ⟨l++r,by simpa only [wordIntervals_append] using hlen,ψ⟩
    let i : Fin (n+1) := ⟨wordIntervals l,by omega⟩
    (Summable (fun g : Fin (n+2)→G => ∫ v in orthant n, ((ψ v:ℝ):ℂ) • evaluateTerm (R.connection τ) α p Q (i.insertNth 0 v) g x y h)) ∧
    (∑' g : Fin (n+2)→G, ∫ v in orthant n, ((ψ v:ℝ):ℂ) • evaluateTerm (R.connection τ) α p Q (i.insertNth 0 v) g x y h) =
      evaluateIntegratedWord (R.connection τ) α p E x y h := by
  dsimp only
  let C := R.connection τ
  let Q : IntegratedWord (n+1) := ⟨l++[⟨.K,s⟩]++r,by simp only [wordIntervals_append]; rw [show wordIntervals [⟨.K,s⟩]=1 from rfl]; omega,fun _=>0⟩
  let E : IntegratedWord n := ⟨l++r,by simpa only [wordIntervals_append] using hlen,ψ⟩
  let i : Fin (n+1) := ⟨wordIntervals l,by omega⟩
  obtain ⟨hs,he⟩ := zeroFaceInterchange_summable_all R τ α p Q i x y h ψ T hT hψ hSup
  refine ⟨hs.of_norm,?_⟩
  rw [← he]
  unfold evaluateIntegratedWord
  apply setIntegral_congr_fun (orthant_measurable n)
  intro v hv
  change ((ψ v:ℝ):ℂ) • (∑' g : Fin (n+2)→G,evaluateTerm C α p Q (i.insertNth 0 v) g x y h) =
    ((ψ v:ℝ):ℂ) • (∑' g : Fin (n+1)→G,evaluateTerm C α p E v g x y h)
  congr 1
  exact evaluate_K_zeroFace_groupSum_all R τ s α p hp l r hlen v hv x y h

end Novikov.PathCalculus
