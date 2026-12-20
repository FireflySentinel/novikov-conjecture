module

public import NovikovDefinitions.ProjectionWords

public import Novikov.OperatorAlgebra

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.PathCalculus Novikov.Formal Set Filter
open scoped Topology

theorem iteratedDeriv_cutoff_zero (j : ℕ) (t : ℝ) (ht : 7 < t) :
    iteratedDeriv j cutoff t = 0 := by
  induction j generalizing t with
  | zero => simpa using cutoff_zero ht.le
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv j cutoff =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using ih s hs
    rw [he.deriv_eq,deriv_const]

theorem intervalCutoffRaw_admissible (k : OperatorKind) (hk : k.intervalCount = 1)
    (s : Side) (a : ℝ) (j : ℕ) : IsAdmissible (intervalCutoffRaw k hk s a j) := by
  apply PolyCertificate.admissible (T:=7) (c:=1) (K:=1) (J:=j) (C:=max 1 |a|)
  refine ⟨by norm_num,le_max_left _ _,?_,?_⟩
  · intro m
    by_cases hm : m=1
    · simp only [intervalCutoffRaw,hm,dite_true,List.length_singleton,Nat.cast_one]
      exact one_le_pow₀ (le_max_left _ _)
    · rw [intervalCutoffRaw,dite_eq_right hm]
      simp only [List.length_nil,Nat.cast_zero]
      positivity
  · intro m q hq
    by_cases hm : m=1
    · subst m
      simp only [intervalCutoffRaw,dite_true,List.mem_singleton] at hq
      subst q
      refine ⟨?_,?_,[(a,[cutoffFactor Finset.univ j])],?_,?_,?_⟩
      · cases k <;> try contradiction
        all_goals simp [OperatorKind.intervalCount,OperatorKind.weight,OperatorKind.exceptional,
          SyntaxBound,wordExceptions,wordWeight,wordIntervals]
      · intro u hu ht
        simp [iteratedDeriv_cutoff_zero j _ ht]
      · funext u
        simp [evalPoly,evalFactors,Factor.eval,cutoffFactor,Profile.fn,maskSum,totalTime]
      · simp [PolyShape,cutoffFactor]
      · simp only [polyCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by decide))
    · simp [intervalCutoffRaw,hm] at hq

theorem homotopySideRaw_admissible (s : Side) : IsAdmissible (homotopySideRaw s) :=
  intervalCutoffRaw_admissible _ _ _ _ _

theorem remainderSideRaw_admissible (s : Side) : IsAdmissible (remainderSideRaw s) :=
  intervalCutoffRaw_admissible _ _ _ _ _

theorem remainderRaw_admissible : IsAdmissible remainderRaw :=
  mulRaw_admissible (remainderSideRaw_admissible .y) (remainderSideRaw_admissible .x)

theorem remainderSideRaw_support (s : Side) : HasSideSupport (remainderSideRaw s) s 2 := by
  intro m q hq u hu ht
  by_cases hm : m=1
  · subst m
    simp only [remainderSideRaw,intervalCutoffRaw,dite_true,List.mem_singleton] at hq
    subst q
    have he : totalTime u = sideTime (⟨[⟨.K,s⟩],rfl,
        fun u => (-1:ℝ)*iteratedDeriv 1 cutoff (totalTime u)⟩ : IntegratedWord 1) s u := by
      unfold sideTime totalTime
      apply Finset.sum_congr rfl
      intro i _
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      cases s <;> rfl
    change (-1:ℝ)*iteratedDeriv 1 cutoff (totalTime u) = 0
    rw [iteratedDeriv_one,cutoff_deriv_zero_of_lt (by linarith [he,ht]),mul_zero]
  · simp [remainderSideRaw,intervalCutoffRaw,hm] at hq

theorem remainderRaw_support (s : Side) : HasSideSupport remainderRaw s 2 := by
  cases s
  · exact mulRaw_sideSupport_right _ _ _ _ (remainderSideRaw_support .x)
  · exact mulRaw_sideSupport_left _ _ _ _ (remainderSideRaw_support .y)

theorem starRaw_intervalCutoffRaw (k : OperatorKind) (hk : k.intervalCount = 1)
    (s : Side) (a : ℝ) (j : ℕ) :
    starRaw (intervalCutoffRaw k hk s a j) = intervalCutoffRaw k hk s.other a j := by
  funext m
  by_cases hm : m=1
  · subst m
    simp only [intervalCutoffRaw,dite_true,starRaw,List.map_cons,List.map_nil,List.cons.injEq,
      and_true]
    apply IntegratedWord.eq_of_word_multiplier
    · rfl
    · funext u
      simp [starWord,totalTime_reverse]
  · simp [intervalCutoffRaw,starRaw,hm]

theorem starRaw_homotopySide (s : Side) :
    starRaw (homotopySideRaw s) = homotopySideRaw s.other :=
  starRaw_intervalCutoffRaw _ _ _ _ _

theorem starRaw_remainderSide (s : Side) :
    starRaw (remainderSideRaw s) = remainderSideRaw s.other :=
  starRaw_intervalCutoffRaw _ _ _ _ _

end Novikov.IntegratedWords

namespace Novikov.IntegratedWords

open Novikov.PathCalculus

def AdmissibleSeries.sub (a b : AdmissibleSeries) : AdmissibleSeries := a.add b.neg

abbrev SideSeries (s : Side) := {a : AdmissibleSeries // HasSideSupport a.1 s 2}

def SideSeries.add {s : Side} (a b : SideSeries s) : SideSeries s :=
  ⟨a.1.add b.1,sumRaw_sideSupport _ _ _ _ a.2 b.2⟩

def SideSeries.neg {s : Side} (a : SideSeries s) : SideSeries s :=
  ⟨a.1.neg,negRaw_sideSupport _ _ _ a.2⟩

def SideSeries.sub {s : Side} (a b : SideSeries s) : SideSeries s := a.add b.neg

def SideSeries.scale {s : Side} (r : ℝ) (a : SideSeries s) : SideSeries s :=
  ⟨a.1.smul r,smulRaw_sideSupport r _ _ _ a.2⟩

def SideSeries.mulLeft {s : Side} (a : AdmissibleSeries) (b : SideSeries s) : SideSeries s :=
  ⟨a.mul b.1,mulRaw_sideSupport_right _ _ _ _ b.2⟩

def SideSeries.mulRight {s : Side} (a : SideSeries s) (b : AdmissibleSeries) : SideSeries s :=
  ⟨a.1.mul b,mulRaw_sideSupport_left _ _ _ _ a.2⟩

def projectionSideRemainder (s : Side) : SideSeries s :=
  ⟨⟨remainderSideRaw s,remainderSideRaw_admissible s⟩,remainderSideRaw_support s⟩

def projectionSideHomotopy (s : Side) : AdmissibleSeries :=
  ⟨homotopySideRaw s,homotopySideRaw_admissible s⟩

def projectionRemainder : AdmissibleSeries := ⟨remainderRaw,remainderRaw_admissible⟩

def projectionDifferential : AdmissibleSeries := ⟨DefectDifferential,DefectDifferential_admissible⟩

def projectionMiddleX : SideSeries .x :=
  ((projectionSideRemainder .x).mulLeft (projectionSideHomotopy .y)).scale (1/2)

def projectionMiddleY : SideSeries .y :=
  ((projectionSideRemainder .y).mulRight (projectionSideHomotopy .x)).scale (1/2)

def projectionMiddle : AdmissibleSeries := Ak.add (projectionMiddleY.1.add projectionMiddleX.1)

def projectionCorner : AdmissibleSeries := AdmissibleSeries.one.sub projectionRemainder

def projectionHomotopy : AdmissibleSeries := (projectionCorner.mul projectionMiddle).mul projectionCorner

def projectionQ : AdmissibleSeries :=
  projectionDifferential.add ((projectionHomotopy.mul projectionDifferential).mul projectionHomotopy)

def projectionHomotopyChangeX : SideSeries .x :=
  let rx : SideSeries .x := ⟨projectionRemainder,remainderRaw_support .x⟩
  projectionMiddleX.sub ((rx.mulRight projectionMiddle).add
    (rx.mulLeft (projectionCorner.mul projectionMiddle)))

def projectionHomotopyChangeY : SideSeries .y := projectionMiddleY

def projectionSquareError (s : Side) : SideSeries s :=
  ⟨⟨squareError s,(squareError_representative s).1⟩,(squareError_representative s).2⟩

def projectionContractionError (s : Side) : SideSeries s :=
  let b : SideSeries s := match s with
    | .x => projectionHomotopyChangeX
    | .y => projectionHomotopyChangeY
  let c : SideSeries s :=
    ⟨⟨contractionError s,(contractionError_representative s).1⟩,(contractionError_representative s).2⟩
  c.add ((b.mulLeft projectionDifferential).add (b.mulRight projectionDifferential))

def projectionDefectSide (s : Side) : SideSeries s :=
  let d := projectionDifferential
  let h := projectionHomotopy
  let u := projectionSquareError s
  let c := projectionContractionError s
  let l := (c.mulRight d).sub (u.mulLeft h)
  let z := ((c.mulRight h).mulRight d).sub (l.mulLeft h)
  (c.add (u.add ((l.mulRight h).add ((l.mulLeft h).add ((z.mulLeft h).mulRight h))))).neg

end Novikov.IntegratedWords

namespace Novikov.IntegratedWords

open PathCalculus

theorem differentialRaw_star : RawPerm (starRaw differentialRaw) differentialRaw := by
  intro m
  by_cases hm : m=0
  · subst m
    simp only [starRaw,differentialRaw,zeroTimeRaw,dite_true,List.map_cons,List.map_nil]
    exact List.Perm.swap _ _ _
  · simp [starRaw,differentialRaw,zeroTimeRaw,hm]

theorem differentialRaw_parity : parityRaw differentialRaw = negRaw differentialRaw := by
  funext m
  by_cases hm : m=0
  · subst m
    simp [parityRaw,differentialRaw,zeroTimeRaw,negRaw,operatorWordSign,operatorSign,differentialLetters]
  · simp [parityRaw,differentialRaw,zeroTimeRaw,negRaw,hm]

theorem parityRaw_intervalCutoffRaw (k : OperatorKind) (hk : k.intervalCount=1)
    (s : Side) (a : ℝ) (j : ℕ) :
    parityRaw (intervalCutoffRaw k hk s a j) =
      intervalCutoffRaw k hk s (operatorSign ⟨k,s⟩ * a) j := by
  funext m
  by_cases hm : m=1
  · subst m
    simp only [parityRaw,intervalCutoffRaw,dite_true,List.map_cons,List.map_nil,List.cons.injEq,and_true]
    apply IntegratedWord.eq_of_word_multiplier
    · rfl
    · funext u
      simp [operatorWordSign,mul_assoc]
  · simp [parityRaw,intervalCutoffRaw,hm]

theorem parityRaw_homotopySide (s : Side) : parityRaw (homotopySideRaw s) = negRaw (homotopySideRaw s) := by
  funext m
  by_cases hm : m=1
  · subst m
    simp [homotopySideRaw,parityRaw,intervalCutoffRaw,negRaw,operatorWordSign,operatorSign]
  · simp [homotopySideRaw,parityRaw,intervalCutoffRaw,negRaw,hm]

theorem parityRaw_remainderSide (s : Side) : parityRaw (remainderSideRaw s) = remainderSideRaw s := by
  simpa [remainderSideRaw,operatorSign] using parityRaw_intervalCutoffRaw .K rfl s (-1) 1

end Novikov.IntegratedWords

namespace Novikov.IntegratedWords

open PathCalculus

theorem projectionDefectSide_family (s : Side) :
    let F := constantFamily (Set.Icc (0:ℝ) 1) (projectionDefectSide s).1.1
    IsAdmissibleFamily F ∧ ∀ τ, familyAt F τ=(projectionDefectSide s).1.1 ∧
      HasSideSupport (familyAt F τ) s 2 := by
  intro F
  refine ⟨constantFamily_admissible _ (projectionDefectSide s).1.2,fun τ => ?_⟩
  have h : familyAt F τ=(projectionDefectSide s).1.1 := by
    funext m
    simp only [F,familyAt,constantFamily,List.map_map,Function.comp_def,FamilyWord.atParam]
    exact List.map_id _
  exact ⟨h,h.symm ▸ (projectionDefectSide s).2⟩

end Novikov.IntegratedWords
