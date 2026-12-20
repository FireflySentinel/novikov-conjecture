module

public import NovikovDefinitions.ProjectionWeightedProduct

public import Novikov.FlatEndpoint
public import Novikov.OperatorTestMul
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords SkewMonoidAlgebra
open scoped ContinuousMap

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

private theorem projectionPath_zero {B : Type*} [Ring B] [Algebra ℝ B] [StarRing B]
    (d : ProjectionOperatorTerms B) (r : B) :
    projectionPath d.P d.Q d.grading d.parityX d.defectX d.defectY r 0=d.matrix := by
  simp [projectionPath,ProjectionOperatorTerms.matrix,projectionConstruct]

private theorem projectionPath_fromRelations {B : Type*} [Ring B] [Algebra ℝ B] [StarRing B]
    [StarModule ℝ B] {d : ProjectionOperatorTerms B} {Ix Iy : Ideal B}
    [Ix.IsTwoSided] [Iy.IsTwoSided] (hd : ProjectionOperatorRelations d Ix Iy) (r : B)
    (hr : r=d.P-d.Q*d.Q) (hRJ : r∈projectionIdeal Ix Iy) (hQr : d.Q*r=0)
    (hru : r*d.parityX=d.parityX*r) :
    let E := projectionPath d.P d.Q d.grading d.parityX d.defectX d.defectY (d.grading*r)
    E 0=d.matrix ∧ E 1=projectionFlatParity d.grading r ∧
      (∀ t, isProjection (E t) ∧ projectionCongruent (projectionIdeal Ix Iy) (E t)) ∧
      ∀ i j, ProjectionPolynomial (fun t=>E t i j) :=
  projectionPath_parity_valid Ix Iy hd.swap d.P d.Q d.grading d.parityX d.defectX d.defectY r
    hd.projection hd.corner hd.grading_square hd.projection_star hd.corrected_star hd.grading_star
    hd.grading_commute hd.grading_odd hd.parity_square hd.parity_gram hd.defectX_mem hd.defectY_mem
    hd.defect hr hRJ hQr hru

private theorem projectionFlatParity_test {B E : Type*} [Ring B] [Algebra ℝ B] [SMul ℝ E]
    (test : B→E) (hscale : ∀ b, test ((2:ℝ)⁻¹ • b)=(2:ℝ)⁻¹ • test b)
    (g r : B) (hr : test (g*r)=test r) (i j : Fin 4) :
    test (projectionFlatParity g r i j)=test (projectionFlat r i j) := by
  fin_cases i <;> fin_cases j <;> simp [projectionFlatParity,projectionFlat]
  all_goals rw [hscale,hscale,hr]

private theorem scale_mul_scale {B : Type*} [Ring B] [Algebra ℝ B]
    (r s : ℝ) (a b : B) : (r • a)*(s • b)=(r*s) • (a*b) := by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]

section Endpoint

variable [Countable G]

theorem operatorSideParity_flatRemainder (s : Side) :
    operatorSideParity s (ofSeries R flatParameter α p projectionRemainder) =
      ofSeries R flatParameter α p projectionRemainder := by
  apply Subtype.ext
  funext x y h
  change parityProbeSign s x y • evaluateSeries (R.connection flatParameter) α p remainderRaw
      (parityProbeLeft s x) (parityProbeRight s y) h =
    evaluateSeries (R.connection flatParameter) α p remainderRaw x y h
  rw [evaluateFlatRemainder_parity_right,evaluateFlatRemainder_parity_left]

def actualFlatProjection (hc : TestMulCongruence R flatParameter α p) :
    Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R flatParameter α p) := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let instAction := projectionOperatorAction hc
  let instSMulComm := projectionOperator_smulComm hc
  exact projectionFlat (parityCorner (ofSeries R flatParameter α p projectionRemainder))

def actualFlatProjectionPath (hc : TestMulCongruence R flatParameter α p)
    (hs : TestStarCongruence R flatParameter α p) (t : ℝ) :
    Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R flatParameter α p) := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let instStar := operatorStarRing hc hs
  let instAction := projectionOperatorAction hc
  let instSMulComm := projectionOperator_smulComm hc
  let instStarModule := projectionOperator_starModule hc hs
  let instOuterStar := parityExtensionStarRing (projectionOperator_starCompatible hc hs)
  let d := actualProjectionTerms hc
  let r : ProjectionOperatorAlgebra R flatParameter α p :=
    parityCorner (ofSeries R flatParameter α p projectionRemainder)
  exact projectionPath d.P d.Q d.grading d.parityX d.defectX d.defectY (d.grading*r) (1-t)

omit [Countable G] in
theorem actualFlatProjectionPath_end (hc : TestMulCongruence R flatParameter α p)
    (hs : TestStarCongruence R flatParameter α p) :
    actualFlatProjectionPath hc hs 1=actualProjection hc hs := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let instStar := operatorStarRing hc hs
  let instAction := projectionOperatorAction hc
  let instSMulComm := projectionOperator_smulComm hc
  let instStarModule := projectionOperator_starModule hc hs
  let instOuterStar := parityExtensionStarRing (projectionOperator_starCompatible hc hs)
  let d := actualProjectionTerms hc
  change projectionPath d.P d.Q d.grading d.parityX d.defectX d.defectY _ (1-1) = d.matrix
  rw [sub_self,projectionPath_zero]

theorem evaluateParityOperator_flatRemainder_total (hc : TestMulCongruence R flatParameter α p)
    (x y : ChartTestValue G) (h : G) :
    letI := operatorRing hc
    letI := projectionOperatorAction hc
    let r : ProjectionOperatorAlgebra R flatParameter α p :=
      parityCorner (ofSeries R flatParameter α p projectionRemainder)
    evaluateParityOperator (outerParity (A := OperatorAlgebra R flatParameter α p) (parityX*parityY)*r)
      x y h = evaluateParityOperator r x y h := by
  classical
  let instRing := operatorRing hc
  let instAction := projectionOperatorAction hc
  let a := ofSeries R flatParameter α p projectionRemainder
  let r : ProjectionOperatorAlgebra R flatParameter α p := parityCorner a
  have ha : operatorTotalParity a=a := by
    simp [operatorTotalParity,a,operatorSideParity_flatRemainder]
  change evaluateParityOperator (outerParity (parityX*parityY)*r) x y h = evaluateParityOperator r x y h
  unfold r
  rw [outerParity_corner,projectionOperatorAction_total hc,ha]
  rw [evaluateParityOperator_single,evaluateParityOperator_corner]
  have hright : rightParityInput (parityX*parityY) x=parityProbeLeft .x x := by
    simp [rightParityInput,parityProbeLeft,parityX,parityY]
  have hleft : rightParityOutput (parityX*parityY) y=parityProbeSign .y x y := by
    simp [rightParityOutput,parityProbeSign,parityX,parityY]
  have hx : evaluateSeries (R.connection flatParameter) α p remainderRaw (parityProbeLeft .x x) y h =
      evaluateSeries (R.connection flatParameter) α p remainderRaw x y h := by
    simpa [parityProbeRight] using
      evaluateFlatRemainder_parity_right R α p .x x y h
  rw [hright,hleft]
  change parityProbeSign .y x y • evaluateSeries (R.connection flatParameter) α p remainderRaw
    (parityProbeLeft .x x) y h = evaluateSeries (R.connection flatParameter) α p remainderRaw x y h
  rw [hx,evaluateFlatRemainder_parity_left]

private structure FlatRemainderRelations {B : Type*} [Ring B] (d : ProjectionOperatorTerms B)
    (Ix Iy : Ideal B) (r : B) : Prop where
  defect : r=d.P-d.Q*d.Q
  annihilated : d.Q*r=0
  support : r∈projectionIdeal Ix Iy
  parity_commute : r*d.parityX=d.parityX*r

private theorem actualFlatRemainderRelations (hc : TestMulCongruence R flatParameter α p)
    (hp : p*p=p) :
    letI := projectionOperatorRing hc
    FlatRemainderRelations (actualProjectionTerms hc) (projectionOperatorIdeal hc {.x})
      (projectionOperatorIdeal hc {.y}) (parityCorner (ofSeries R flatParameter α p projectionRemainder)) := by
  let instRing := operatorRing hc
  let instAction := projectionOperatorAction hc
  let B := ProjectionOperatorAlgebra R flatParameter α p
  let F := ofSeries R flatParameter α p
  let d := actualProjectionTerms hc
  let P : B := d.P
  let Q : B := d.Q
  let u : B := d.parityX
  let r : B := parityCorner (F projectionRemainder)
  obtain ⟨hQ2,hQr⟩ := projectionQ_flat_endpoint R α p hp hc
  have hr : r=P-Q*Q := by
    change parityCorner (F projectionRemainder)=parityCorner (1 : OperatorAlgebra R flatParameter α p)-
      parityCorner (F projectionQ)*parityCorner (F projectionQ)
    rw [←parityCorner_mul,hQ2,←parityCorner_sub,sub_sub_cancel]
  have hQr' : Q*r=0 := by
    change parityCorner (F projectionQ)*parityCorner (F projectionRemainder)=0
    rw [←parityCorner_mul,hQr]
    change single 1 (0 : ℝ × OperatorAlgebra R flatParameter α p)=0
    exact single_zero _
  have hri (s : Side) : (parityCorner (F (projectionSideRemainder s).1) : B)∈projectionOperatorIdeal hc {s} :=
    parityCorner_mem_projectionOperatorIdeal hc _ ((mem_timeIdeal_singleton hc _ _).2
      ⟨_,(projectionSideRemainder s).2,rfl⟩)
  have hmul : r=(parityCorner (F (projectionSideRemainder .y).1) : B)*
      parityCorner (F (projectionSideRemainder .x).1) := by
    unfold r F
    rw [←parityCorner_mul]
    exact congrArg parityCorner (ofSeries_mul hc (projectionSideRemainder .y).1 (projectionSideRemainder .x).1)
  have hRJ : r∈projectionIdeal (projectionOperatorIdeal hc {.x}) (projectionOperatorIdeal hc {.y}) := by
    rw [hmul]
    exact Submodule.mem_sup_right (Ideal.mul_mem_mul (hri .y) (hri .x))
  have hru : r*u=u*r := by
    change (parityCorner (F projectionRemainder) : B)*outerParity parityX=
      outerParity parityX*parityCorner (F projectionRemainder)
    rw [outerParity_corner,parityCorner_outerParity]
    change single parityX (0,ofSeries R flatParameter α p projectionRemainder) =
      single parityX (parityApply _ _ parityX (0,ofSeries R flatParameter α p projectionRemainder))
    rw [parityApply_x]
    change single parityX (0,ofSeries R flatParameter α p projectionRemainder) =
      single parityX (0,operatorSideParity .x (ofSeries R flatParameter α p projectionRemainder))
    rw [operatorSideParity_flatRemainder]
  exact ⟨hr,hQr',hRJ,hru⟩

theorem actualFlatProjectionPath_valid (hc : TestMulCongruence R flatParameter α p)
    (hs : TestStarCongruence R flatParameter α p) (hp : p*p=p) :
    letI := projectionOperatorRing hc
    letI := projectionOperatorAlgebra hc
    letI := projectionOperatorStar hc hs
    let r := (parityCorner (ofSeries R flatParameter α p projectionRemainder) :
      ProjectionOperatorAlgebra R flatParameter α p)
    actualFlatProjectionPath hc hs 0=projectionFlatParity (actualProjectionTerms hc).grading r ∧
      (∀ t : ℝ, isProjection (actualFlatProjectionPath hc hs t) ∧
        projectionCongruent (projectionIdeal (projectionOperatorIdeal hc {.x}) (projectionOperatorIdeal hc {.y}))
          (actualFlatProjectionPath hc hs t)) ∧
      (∀ i j, ProjectionPolynomial (fun t => actualFlatProjectionPath hc hs (1-t) i j)) := by
  let instRing := projectionOperatorRing hc
  let instAlgebra := projectionOperatorAlgebra hc
  let instStar := projectionOperatorStar hc hs
  let instStarModule := projectionOperatorStarModule hc hs
  let d := actualProjectionTerms hc
  let r : ProjectionOperatorAlgebra R flatParameter α p :=
    parityCorner (ofSeries R flatParameter α p projectionRemainder)
  have hd := actualProjection_relations hc hs hp
  have hr := actualFlatRemainderRelations hc hp
  have H := projectionPath_fromRelations hd r hr.defect hr.support hr.annihilated hr.parity_commute
  change projectionPath d.P d.Q d.grading d.parityX d.defectX d.defectY (d.grading*r) (1-0)=
    projectionFlatParity d.grading r ∧ _
  refine ⟨by simpa only [sub_zero] using H.2.1,?_,?_⟩
  · intro t
    exact H.2.2.1 (1-t)
  · intro i j
    change ProjectionPolynomial (fun t=>projectionPath d.P d.Q d.grading d.parityX d.defectX d.defectY
      (d.grading*r) (1-(1-t)) i j)
    simpa only [sub_sub_cancel] using H.2.2.2 i j

theorem actualFlatProjectionPath_start_test (hc : TestMulCongruence R flatParameter α p)
    (hs : TestStarCongruence R flatParameter α p) (hp : p*p=p)
    (i j : Fin 4) (x y : ChartTestValue G) (h : G) :
    evaluateParityOperator (actualFlatProjectionPath hc hs 0 i j) x y h =
      evaluateParityOperator (actualFlatProjection hc i j) x y h := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let instStar := operatorStarRing hc hs
  let instAction := projectionOperatorAction hc
  let instSMulComm := projectionOperator_smulComm hc
  let instOuterStar := parityExtensionStarRing (projectionOperator_starCompatible hc hs)
  rw [(actualFlatProjectionPath_valid hc hs hp).1]
  let B := ProjectionOperatorAlgebra R flatParameter α p
  let test (b : B) := evaluateParityOperator b x y h
  let g : B := (actualProjectionTerms hc).grading
  let r : B := parityCorner (ofSeries R flatParameter α p projectionRemainder)
  have hscale (b : B) : test ((2:ℝ)⁻¹ • b)=(2:ℝ)⁻¹ • test b :=
    evaluateParityOperator_smul b (2:ℝ)⁻¹ x y h
  have hr : test (g*r)=test r := evaluateParityOperator_flatRemainder_total hc x y h
  change test (projectionFlatParity g r i j)=test (projectionFlat r i j)
  exact @projectionFlatParity_test B A (projectionOperatorRing hc) (projectionOperatorAlgebra hc)
    inferInstance test hscale g r hr i j

theorem projectionConnectionTime_flat (t : ProjectionPathTime) (ht : (t:ℝ)≤1) :
    projectionConnectionTime t=flatParameter :=
  Subtype.ext (max_eq_left (sub_nonpos.mpr ht))

theorem projectionConnectionTime_continuous : Continuous projectionConnectionTime := by
  exact (continuous_const.max (continuous_subtype_val.sub continuous_const)).subtype_mk _

def actualProjectionPath
    (hc : ∀ τ,TestMulCongruence R τ α p) (hs : ∀ τ,TestStarCongruence R τ α p)
    (t : ProjectionPathTime) :
    Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R (projectionConnectionTime t) α p) :=
  if ht : (t:ℝ)≤1 then
    (projectionConnectionTime_flat t ht).symm ▸ actualFlatProjectionPath (hc flatParameter) (hs flatParameter) t
  else actualProjection (hc (projectionConnectionTime t)) (hs (projectionConnectionTime t))

omit [Countable G] in
private theorem evaluateProjection_transport {τ σ : Set.Icc (0:ℝ) 1} (he : τ=σ)
    (M : Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ α p))
    (i j : Fin 4) (x y : ChartTestValue G) (h : G) :
    evaluateParityOperator ((he ▸ M : Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R σ α p)) i j) x y h =
      evaluateParityOperator (M i j) x y h := by
  subst σ
  rfl

omit [Countable G] in
theorem actualProjectionPath_test_left
    (hc : ∀ τ,TestMulCongruence R τ α p) (hs : ∀ τ,TestStarCongruence R τ α p)
    (t : ProjectionPathTime) (ht : (t:ℝ)≤1) (i j : Fin 4) (x y : ChartTestValue G) (h : G) :
    evaluateParityOperator (actualProjectionPath hc hs t i j) x y h =
      evaluateParityOperator (actualFlatProjectionPath (hc flatParameter) (hs flatParameter) t i j) x y h := by
  rw [actualProjectionPath,dite_eq_left ht]
  exact evaluateProjection_transport (projectionConnectionTime_flat t ht).symm _ i j x y h

omit [Countable G] in
theorem actualProjectionPath_test_right
    (hc : ∀ τ,TestMulCongruence R τ α p) (hs : ∀ τ,TestStarCongruence R τ α p)
    (t : ProjectionPathTime) (ht : 1≤(t:ℝ)) (i j : Fin 4) (x y : ChartTestValue G) (h : G) :
    evaluateParityOperator (actualProjectionPath hc hs t i j) x y h =
      evaluateParityOperator (actualProjection (hc (projectionConnectionTime t))
        (hs (projectionConnectionTime t)) i j) x y h := by
  by_cases ht' : (t:ℝ)≤1
  · rw [actualProjectionPath_test_left hc hs t ht']
    have ht1 : (t:ℝ)=1 := ht'.antisymm ht
    rw [ht1,actualFlatProjectionPath_end,projectionConnectionTime_flat t ht']
  · rw [actualProjectionPath,dite_eq_right ht']

private def ValidProjectionState
    (hc : ∀ τ,TestMulCongruence R τ α p) (hs : ∀ τ,TestStarCongruence R τ α p)
    (τ : Set.Icc (0:ℝ) 1) (M : Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ α p)) : Prop := by
  let instRing := operatorRing (hc τ)
  let instStar := operatorStarRing (hc τ) (hs τ)
  let instAction := projectionOperatorAction (hc τ)
  let instOuterStar := parityExtensionStarRing (projectionOperator_starCompatible (hc τ) (hs τ))
  exact isProjection M ∧
    projectionCongruent (projectionIdeal (projectionOperatorIdeal (hc τ) {.x})
      (projectionOperatorIdeal (hc τ) {.y})) M

omit [Countable G] in
private theorem validProjection_transport
    (hc : ∀ τ,TestMulCongruence R τ α p) (hs : ∀ τ,TestStarCongruence R τ α p)
    {τ σ : Set.Icc (0:ℝ) 1} (he : τ=σ)
    (M : Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ α p)) :
    ValidProjectionState hc hs τ M → ValidProjectionState hc hs σ (he ▸ M) := by
  subst σ
  exact id

theorem actualProjectionPath_valid
    (hc : ∀ τ,TestMulCongruence R τ α p) (hs : ∀ τ,TestStarCongruence R τ α p)
    (hp : p*p=p) (t : ProjectionPathTime) :
    let τ := projectionConnectionTime t
    letI := operatorRing (hc τ)
    letI := operatorStarRing (hc τ) (hs τ)
    letI := projectionOperatorAction (hc τ)
    letI := parityExtensionStarRing (projectionOperator_starCompatible (hc τ) (hs τ))
    isProjection (actualProjectionPath hc hs t) ∧
      projectionCongruent (projectionIdeal (projectionOperatorIdeal (hc τ) {.x})
        (projectionOperatorIdeal (hc τ) {.y})) (actualProjectionPath hc hs t) := by
  let τ := projectionConnectionTime t
  let instRing := operatorRing (hc τ)
  let instStar := operatorStarRing (hc τ) (hs τ)
  let instAction := projectionOperatorAction (hc τ)
  let instOuterStar := parityExtensionStarRing (projectionOperator_starCompatible (hc τ) (hs τ))
  by_cases ht : (t:ℝ)≤1
  · change ValidProjectionState hc hs τ (actualProjectionPath hc hs t)
    rw [actualProjectionPath,dite_eq_left ht]
    exact validProjection_transport hc hs (projectionConnectionTime_flat t ht).symm _
      ((actualFlatProjectionPath_valid (hc flatParameter) (hs flatParameter) hp).2.1 t)
  · rw [actualProjectionPath,dite_eq_right ht]
    exact actualProjection_productIdeal (hc τ) (hs τ) hp

theorem actualProjectionPath_start_test
    (hc : ∀ τ,TestMulCongruence R τ α p) (hs : ∀ τ,TestStarCongruence R τ α p)
    (hp : p*p=p) (i j : Fin 4) (x y : ChartTestValue G) (h : G) :
    evaluateParityOperator (actualProjectionPath hc hs ⟨0,by norm_num⟩ i j) x y h =
      evaluateParityOperator (actualFlatProjection (hc flatParameter) i j) x y h := by
  rw [actualProjectionPath_test_left hc hs _ (by norm_num)]
  exact actualFlatProjectionPath_start_test (hc flatParameter) (hs flatParameter) hp i j x y h

omit [Countable G] in
theorem actualProjectionPath_end_test
    (hc : ∀ τ,TestMulCongruence R τ α p) (hs : ∀ τ,TestStarCongruence R τ α p)
    (i j : Fin 4) (x y : ChartTestValue G) (h : G) :
    evaluateParityOperator (actualProjectionPath hc hs ⟨2,by norm_num⟩ i j) x y h =
      evaluateParityOperator (actualProjection (hc ⟨1,by norm_num⟩) (hs ⟨1,by norm_num⟩) i j) x y h := by
  rw [actualProjectionPath_test_right hc hs _ (by norm_num)]
  have he : projectionConnectionTime ⟨2,by norm_num⟩=(⟨1,by norm_num⟩ : Set.Icc (0:ℝ) 1) := by
    apply Subtype.ext
    norm_num [projectionConnectionTime]
  rw [he]

end Endpoint

private structure ParityTerm where
  grade : ParityIndex
  scalar : ℝ
  series : AdmissibleSeries
  weight : C(ProjectionPathTime,ℝ)

private abbrev ParityExpression := List ParityTerm

def parityTransform (g : ParityIndex) (a : AdmissibleSeries) : AdmissibleSeries :=
  let b := if g.toAdd.2=0 then a else AdmissibleSeries.sideParity .y a
  if g.toAdd.1=0 then b else AdmissibleSeries.sideParity .x b

private def ParityTerm.mul (a b : ParityTerm) : ParityTerm :=
  ⟨a.grade*b.grade,a.scalar*b.scalar,a.series.mul (parityTransform a.grade b.series),a.weight*b.weight⟩

private def ParityTerm.adjoint (a : ParityTerm) : ParityTerm :=
  ⟨paritySwap a.grade,a.scalar,parityTransform (paritySwap a.grade) a.series.star,a.weight⟩

private def ParityTerm.scale (r : C(ProjectionPathTime,ℝ)) (a : ParityTerm) : ParityTerm :=
  { a with weight := r*a.weight }

private def ParityExpression.corner (a : AdmissibleSeries) : ParityExpression := [⟨1,0,a,1⟩]

private def ParityExpression.outer (g : ParityIndex) : ParityExpression := [⟨g,1,AdmissibleSeries.one,1⟩]

private def ParityExpression.mul (a b : ParityExpression) : ParityExpression :=
  a.flatMap fun t=>b.map (t.mul ·)

private def ParityExpression.adjoint (a : ParityExpression) : ParityExpression := a.map ParityTerm.adjoint

private def ParityExpression.scale (r : C(ProjectionPathTime,ℝ)) (a : ParityExpression) : ParityExpression :=
  a.map (ParityTerm.scale r)

private def ParityExpression.sub (a b : ParityExpression) : ParityExpression := a++b.scale (-1)

private def ParityExpression.supports (a : ParityExpression) (S : Set Side) : Prop :=
  ∀ t∈a,t.scalar=0 ∧ ∀ s∈S,HasSideSupport t.series.1 s 2

theorem parityTransform_support (g : ParityIndex) (a : AdmissibleSeries) (s : Side) {T : ℝ}
    (ha : HasSideSupport a.1 s T) : HasSideSupport (parityTransform g a).1 s T := by
  unfold parityTransform
  split_ifs <;> solve
    | exact ha
    | exact sideParityRaw_support _ _ _ _ ha
    | exact sideParityRaw_support _ _ _ _ (sideParityRaw_support _ _ _ _ ha)

private theorem ParityExpression.corner_support {a : AdmissibleSeries} {S : Set Side}
    (ha : ∀ s∈S,HasSideSupport a.1 s 2) : (ParityExpression.corner a).supports S := by
  intro t ht
  have he : t=⟨1,0,a,1⟩ := List.mem_singleton.mp ht
  exact he ▸ ⟨rfl,ha⟩

private theorem ParityExpression.append_support {a b : ParityExpression} {S : Set Side}
    (ha : a.supports S) (hb : b.supports S) : (a++b).supports S := by
  intro t ht
  exact (List.mem_append.mp ht).elim (ha t) (hb t)

private theorem ParityExpression.scale_support {a : ParityExpression} {S : Set Side}
    (ha : a.supports S) (r : C(ProjectionPathTime,ℝ)) : (a.scale r).supports S := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hz,hs⟩ := ha u hu
  exact ⟨hz,hs⟩

private theorem ParityExpression.mul_support_left {a : ParityExpression} {S : Set Side}
    (ha : a.supports S) (b : ParityExpression) : (a.mul b).supports S := by
  intro t ht
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨hz,hs⟩ := ha u hu
  exact ⟨by simp [ParityTerm.mul,hz],fun s sh=>mulRaw_sideSupport_left _ _ _ _ (hs s sh)⟩

private theorem ParityExpression.mul_support_right {b : ParityExpression} {S : Set Side}
    (hb : b.supports S) (a : ParityExpression) : (a.mul b).supports S := by
  intro t ht
  obtain ⟨u,_,h⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  obtain ⟨hz,hs⟩ := hb v hv
  exact ⟨by simp [ParityTerm.mul,hz],fun s sh=>mulRaw_sideSupport_right _ _ _ _
    (parityTransform_support _ _ _ (hs s sh))⟩

private theorem ParityExpression.mul_support_both {a b : ParityExpression} {S T : Set Side}
    (ha : a.supports S) (hb : b.supports T) : (a.mul b).supports (S∪T) := by
  intro t ht
  obtain ⟨hza,hsa⟩ := ParityExpression.mul_support_left ha b t ht
  obtain ⟨_,hsb⟩ := ParityExpression.mul_support_right hb a t ht
  exact ⟨hza,fun s hs => hs.elim (hsa s) (hsb s)⟩

private theorem ParityExpression.adjoint_support {a : ParityExpression} {S : Set Side}
    (ha : a.supports S) : a.adjoint.supports {s | s.other ∈ S} := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hz,hs⟩ := ha u hu
  refine ⟨hz,fun s h=>parityTransform_support _ _ _ ?_⟩
  change HasSideSupport (starRaw u.series.1) s 2
  simpa only [Side.other_other] using starRaw_sideSupport _ _ _ (hs s.other h)

private def ParityTerm.eval (τ : Set.Icc (0:ℝ) 1) (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (v : ProjectionPathTime) (a : ParityTerm) :
    ProjectionOperatorAlgebra R τ α p := a.weight v • single a.grade (a.scalar,ofSeries R τ α p a.series)

private def ParityExpression.eval (τ : Set.Icc (0:ℝ) 1) (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (v : ProjectionPathTime) (l : ParityExpression) :
    ProjectionOperatorAlgebra R τ α p := (l.map (ParityTerm.eval τ R α p v)).sum

section RepresentationLaws

variable {τ : Set.Icc (0:ℝ) 1} (hc : TestMulCongruence R τ α p) (v : ProjectionPathTime)

theorem parityTransform_eval (g : ParityIndex) (a : AdmissibleSeries) (r : ℝ) :
    letI := operatorRing hc
    letI := projectionOperatorAction hc
    g • ((r,ofSeries R τ α p a) : ℝ × OperatorAlgebra R τ α p)=
      (r,ofSeries R τ α p (parityTransform g a)) := by
  let instRing := operatorRing hc
  let instAction := projectionOperatorAction hc
  rcases g with ⟨i,j⟩
  change parityApply _ _ (Multiplicative.ofAdd (i,j)) (r,ofSeries R τ α p a)=_
  simp only [parityApply_pair]
  change (if i=0 then RingHom.id _ else parityProductHom (operatorSideParityRing hc .x))
      ((if j=0 then RingHom.id _ else parityProductHom (operatorSideParityRing hc .y)) (r,ofSeries R τ α p a)) =
    (r,ofSeries R τ α p (if i=0 then (if j=0 then a else AdmissibleSeries.sideParity .y a)
      else AdmissibleSeries.sideParity .x (if j=0 then a else AdmissibleSeries.sideParity .y a)))
  split_ifs <;> simp only [parityProductHom,RingHom.id_apply]
  all_goals
    first
    | exact Prod.ext rfl (ofSeries_sideParity .y a).symm
    | exact Prod.ext rfl (ofSeries_sideParity .x a).symm
    | exact Prod.ext rfl ((congrArg (operatorSideParity .x)
        (ofSeries_sideParity .y a).symm).trans
          (ofSeries_sideParity .x (AdmissibleSeries.sideParity .y a)).symm)

private theorem ParityTerm.eval_mul (a b : ParityTerm) :
    letI := operatorRing hc
    letI := operatorRealAlgebra hc
    letI := projectionOperatorAction hc
    letI := projectionOperator_smulComm hc
    (a.mul b).eval τ R α p v=a.eval τ R α p v*b.eval τ R α p v := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let instAction := projectionOperatorAction hc
  let instSMulComm := projectionOperator_smulComm hc
  let instProjectionRing := projectionOperatorRing hc
  let instProjectionAlgebra := projectionOperatorAlgebra hc
  unfold ParityTerm.eval ParityTerm.mul
  simp only [ContinuousMap.mul_apply]
  rw [scale_mul_scale,single_mul_single,
    parityTransform_eval hc,Prod.mk_mul_mk,ofSeries_mul hc]

private theorem ParityTerm.eval_star (hs : TestStarCongruence R τ α p) (a : ParityTerm) :
    letI := operatorRing hc
    letI := operatorRealAlgebra hc
    letI := operatorStarRing hc hs
    letI := projectionOperatorAction hc
    letI := projectionOperator_smulComm hc
    letI := parityExtensionStarRing (projectionOperator_starCompatible hc hs)
    a.adjoint.eval τ R α p v=star (a.eval τ R α p v) := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let instStar := operatorStarRing hc hs
  let instAction := projectionOperatorAction hc
  let instSMulComm := projectionOperator_smulComm hc
  let instOuterStar := parityExtensionStarRing (projectionOperator_starCompatible hc hs)
  let instStarModule := projectionOperator_starModule hc hs
  let instStarProd : StarModule ℝ (ℝ × OperatorAlgebra R τ α p) :=
    ⟨fun r a => Prod.ext (star_smul _ _) (star_smul _ _)⟩
  let instOuterStarModule := parityExtensionStarModule (projectionOperator_starCompatible hc hs)
  unfold ParityTerm.eval ParityTerm.adjoint
  rw [star_smul,star_trivial]
  congr 1
  change _ = parityExtensionStar (single a.grade (a.scalar,ofSeries R τ α p a.series))
  rw [parityExtensionStar_single]
  change single (paritySwap a.grade)
    (a.scalar,ofSeries R τ α p (parityTransform (paritySwap a.grade) a.series.star)) =
    single (paritySwap a.grade) (paritySwap a.grade •
      ((a.scalar,star (ofSeries R τ α p a.series)) : ℝ × OperatorAlgebra R τ α p))
  rw [←ofSeries_star hs,parityTransform_eval hc]

private theorem ParityTerm.eval_scale (r : C(ProjectionPathTime,ℝ)) (a : ParityTerm) :
    (a.scale r).eval τ R α p v=r v • a.eval τ R α p v := by
  simp only [ParityTerm.eval,ParityTerm.scale,ContinuousMap.mul_apply,mul_smul]

private theorem ParityExpression.eval_append (a b : ParityExpression) :
    (a++b : ParityExpression).eval τ R α p v=a.eval τ R α p v+b.eval τ R α p v := by
  simp [ParityExpression.eval,List.sum_append]

private theorem ParityExpression.eval_mul (a b : ParityExpression) :
    letI := operatorRing hc
    letI := operatorRealAlgebra hc
    letI := projectionOperatorAction hc
    letI := projectionOperator_smulComm hc
    (a.mul b).eval τ R α p v=a.eval τ R α p v*b.eval τ R α p v := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let instAction := projectionOperatorAction hc
  let instSMulComm := projectionOperator_smulComm hc
  have he (t : ParityTerm) : ParityExpression.eval τ R α p v (b.map (t.mul ·)) =
      t.eval τ R α p v*b.eval τ R α p v := by
    induction b with
    | nil => simp [ParityExpression.eval]
    | cons s L ih =>
      simp only [ParityExpression.eval,List.map_cons,List.sum_cons] at ih ⊢
      rw [ParityTerm.eval_mul hc v,ih,mul_add]
  induction a with
  | nil => simp [ParityExpression.mul,ParityExpression.eval]
  | cons t L ih =>
    change ParityExpression.eval τ R α p v ((b.map (t.mul ·))++ParityExpression.mul L b) = _
    rw [ParityExpression.eval_append,he,ih]
    simp [ParityExpression.eval,add_mul]

private theorem ParityExpression.eval_star (hs : TestStarCongruence R τ α p) (a : ParityExpression) :
    letI := operatorRing hc
    letI := operatorRealAlgebra hc
    letI := operatorStarRing hc hs
    letI := projectionOperatorAction hc
    letI := projectionOperator_smulComm hc
    letI := parityExtensionStarRing (projectionOperator_starCompatible hc hs)
    a.adjoint.eval τ R α p v=star (a.eval τ R α p v) := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let instStar := operatorStarRing hc hs
  let instAction := projectionOperatorAction hc
  let instSMulComm := projectionOperator_smulComm hc
  let instOuterStar := parityExtensionStarRing (projectionOperator_starCompatible hc hs)
  let instStarModule := projectionOperator_starModule hc hs
  let instStarProd : StarModule ℝ (ℝ × OperatorAlgebra R τ α p) :=
    ⟨fun r a => Prod.ext (star_smul _ _) (star_smul _ _)⟩
  let instOuterStarModule := parityExtensionStarModule (projectionOperator_starCompatible hc hs)
  induction a with
  | nil => simp [ParityExpression.adjoint,ParityExpression.eval]
  | cons t L ih =>
    change t.adjoint.eval τ R α p v+ParityExpression.eval τ R α p v (ParityExpression.adjoint L)=star (t.eval τ R α p v+ParityExpression.eval τ R α p v L)
    rw [star_add,ParityTerm.eval_star hc v hs,ih]

private theorem ParityExpression.eval_scale (r : C(ProjectionPathTime,ℝ)) (a : ParityExpression) :
    (a.scale r).eval τ R α p v=r v • a.eval τ R α p v := by
  induction a with
  | nil => simp [ParityExpression.scale,ParityExpression.eval]
  | cons t L ih =>
    change (t.scale r).eval τ R α p v+ParityExpression.eval τ R α p v (ParityExpression.scale r L)=r v • (t.eval τ R α p v+ParityExpression.eval τ R α p v L)
    rw [smul_add,ParityTerm.eval_scale,ih]

private theorem ParityExpression.eval_sub (a b : ParityExpression) :
    (a.sub b).eval τ R α p v=a.eval τ R α p v-b.eval τ R α p v := by
  unfold ParityExpression.sub
  rw [ParityExpression.eval_append,ParityExpression.eval_scale,ContinuousMap.neg_apply,ContinuousMap.one_apply]
  exact (congrArg (fun a' : ProjectionOperatorAlgebra R τ α p=>a.eval τ R α p v+a')
    (neg_one_smul ℝ (b.eval τ R α p v))).trans (sub_eq_add_neg _ _).symm

private theorem ParityExpression.eval_corner (a : AdmissibleSeries) :
    (ParityExpression.corner a).eval τ R α p v=single 1 (0,ofSeries R τ α p a) := by
  simp [ParityExpression.corner,ParityExpression.eval,ParityTerm.eval]

private theorem ParityExpression.eval_outer (g : ParityIndex) :
    (ParityExpression.outer g).eval τ R α p v=single g (1,(1 : OperatorAlgebra R τ α p)) := by
  simp [ParityExpression.outer,ParityExpression.eval,ParityTerm.eval,ofSeries_one]

end RepresentationLaws

theorem weightedProjectionSingle_mul {τ : Set.Icc (0:ℝ) 1}
    (hc : TestMulCongruence R τ α p) (g h : ParityIndex) (r s : ℝ) (a b : AdmissibleSeries) :
    letI := projectionOperatorRing hc
    (r • single g ((0:ℝ),ofSeries R τ α p a)) * (s • single h ((0:ℝ),ofSeries R τ α p b)) =
      (r*s) • single (g*h) ((0:ℝ),ofSeries R τ α p (a.mul (parityTransform g b))) := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let instAction := projectionOperatorAction hc
  let instSMulComm := projectionOperator_smulComm hc
  let instProjectionRing := projectionOperatorRing hc
  let instProjectionAlgebra := projectionOperatorAlgebra hc
  rw [scale_mul_scale,single_mul_single,parityTransform_eval hc,Prod.mk_mul_mk,ofSeries_mul hc,zero_mul]

section ProjectionRepresentatives

@[instance_reducible] private def exprZero : Zero ParityExpression := ⟨[]⟩
@[instance_reducible] private def exprOne : One ParityExpression := ⟨ParityExpression.outer 1⟩
@[instance_reducible] private def exprAdd : Add ParityExpression := ⟨List.append⟩
@[instance_reducible] private def exprSub : Sub ParityExpression := ⟨ParityExpression.sub⟩
@[instance_reducible] private def exprMul : Mul ParityExpression := ⟨ParityExpression.mul⟩
@[instance_reducible] private def exprStar : Star ParityExpression := ⟨ParityExpression.adjoint⟩
@[instance_reducible] private def exprSMul : SMul C(ProjectionPathTime,ℝ) ParityExpression := ⟨ParityExpression.scale⟩

attribute [local instance] exprZero exprOne exprAdd exprSub exprMul exprStar exprSMul

private def pathScalar (a : ℝ) : C(ProjectionPathTime,ℝ) := ContinuousMap.const _ a

private def pathXWeight : C(ProjectionPathTime,ℝ) :=
  ⟨fun t=>min (t:ℝ) 1,continuous_subtype_val.min continuous_const⟩

private def termP : ParityExpression := ParityExpression.corner AdmissibleSeries.one
private def termQ : ParityExpression := ParityExpression.corner projectionQ
private def termG : ParityExpression := ParityExpression.outer (parityX*parityY)
private def termU : ParityExpression := ParityExpression.outer parityX
private def termZ (s : Side) : ParityExpression := ParityExpression.corner (projectionDefectSide s).1
private def termR : ParityExpression := ParityExpression.corner projectionRemainder

private def termB : ParityExpression := termG*(termP+termP-1)
private def termEven : ParityExpression := pathScalar (1/2) • (1+termG)
private def termOdd : ParityExpression := pathScalar (1/2) • (1-termG)
private def termS : ParityExpression := (1+termEven*termQ)*(1-termOdd*termQ)*(1+termEven*termQ)
private def termT : ParityExpression := (1-termEven*termQ)*(1+termOdd*termQ)*(1-termEven*termQ)
private def termC : ParityExpression := star termS*(0-termG)*termS
private def termCi : ParityExpression := termT*(0-termG)*star termT

private def termApart (x y : ParityExpression) : ParityExpression :=
  termG*x + star ((1+termEven*termQ)*y)*termG*termS +
    star (1-termP+termG*termQ)*termG*((1+termEven*termQ)*x)

private def termX : ParityExpression := pathScalar (1/2) • (termApart (termZ .x) (termZ .y)+
  star (termApart (termZ .y) (termZ .x)))

private def termAffineX : ParityExpression :=
  pathXWeight • termX+(1-pathXWeight) • (termG*termR)

private def termA : ParityExpression := termU*termS*(1+termCi*termAffineX)

private def termAinverse : ParityExpression :=
  (1+termCi*star termAffineX)*termB*termC*termT*termU

private def termRDefect : ParityExpression :=
  pathScalar (-1) • (termB*star termAffineX*termCi*termAffineX)

private def termRightError : ParityExpression :=
  pathScalar (-1) • (termU*termS*termCi*termAffineX*termCi*star termAffineX*termB*termC*termT*termU)

private def termTDefect : ParityExpression :=
  (1+termA*termB*star termA)*termRightError+termA*termRDefect*termAinverse

private def termBase (i : Fin 4) : ParityExpression := if i=3 then termA else 0

private def termCorrection (i : Fin 4) : ParityExpression :=
  ![pathScalar projectionHalfRoot • termRDefect,
    pathScalar projectionHalfRoot • (termB*termRDefect),
    pathScalar (1/2) • (termA*termRDefect),pathScalar (1/2) • (termA*termRDefect)] i

private def termProjectionDifference (i j : Fin 4) : ParityExpression :=
  let k := projectionPairIndex j
  pathScalar (projectionPairSign j) •
    (termCorrection i*termB*star (termBase k+termCorrection k)+termBase i*termB*star (termCorrection k)) -
    (if i=3 ∧ j=3 then termTDefect else 0)

private theorem ParityExpression.zero_support (S : Set Side) : (0 : ParityExpression).supports S := by
  intro t ht
  exact False.elim (List.not_mem_nil ht)

private theorem ParityExpression.sub_support {a b : ParityExpression} {S : Set Side}
    (ha : a.supports S) (hb : b.supports S) : (a-b).supports S :=
  ParityExpression.append_support ha (ParityExpression.scale_support hb (-1))

private theorem ParityExpression.adjoint_singleton_support {a : ParityExpression} {s : Side}
    (ha : a.supports {s}) : (star a).supports {s.other} := by
  have h := ParityExpression.adjoint_support ha
  have he : {t : Side | t.other ∈ ({s} : Set Side)}={s.other} := by
    ext t
    cases s <;> cases t <;> decide
  rw [he] at h
  exact h

private theorem ParityExpression.adjoint_both_support {a : ParityExpression}
    (ha : a.supports Set.univ) : (star a).supports Set.univ := by
  change a.adjoint.supports Set.univ
  simpa only [Set.mem_univ,Set.ofPred_true] using ParityExpression.adjoint_support ha

private theorem termZ_support (s : Side) : (termZ s).supports {s} :=
  ParityExpression.corner_support (fun _ ht=>(Set.mem_singleton_iff.mp ht).symm ▸ (projectionDefectSide s).2)

private theorem termApart_support (s : Side) : (termApart (termZ s) (termZ s.other)).supports {s} := by
  unfold termApart
  have hx := termZ_support s
  have hy := termZ_support s.other
  have hfirst := ParityExpression.mul_support_right hx termG
  have hsecond := ParityExpression.mul_support_right hy (1+termEven*termQ)
  have hsecond' : (star ((1+termEven*termQ)*termZ s.other)).supports {s} := by
    have he := ParityExpression.adjoint_singleton_support hsecond
    rw [Side.other_other] at he
    exact he
  have hthird := ParityExpression.mul_support_right hx (1+termEven*termQ)
  exact ParityExpression.append_support
    (ParityExpression.append_support hfirst
      (ParityExpression.mul_support_left (ParityExpression.mul_support_left hsecond' termG) termS))
    (ParityExpression.mul_support_right hthird (star (1-termP+termG*termQ)*termG))

private theorem termAffineX_support : termAffineX.supports {.x} := by
  have hx : termX.supports {.x} := by
    apply ParityExpression.scale_support
    have hy : (termApart (termZ .y) (termZ .x)).supports {.y} := termApart_support .y
    exact ParityExpression.append_support (termApart_support .x)
      (ParityExpression.adjoint_singleton_support hy)
  have hr : termR.supports {.x} := ParityExpression.corner_support
    (fun s _=>remainderRaw_support s)
  exact ParityExpression.append_support (ParityExpression.scale_support hx _)
    (ParityExpression.scale_support (ParityExpression.mul_support_right hr termG) _)

private theorem termRDefect_support : termRDefect.supports Set.univ := by
  have hx := termAffineX_support
  have hy := ParityExpression.adjoint_singleton_support hx
  have h := ParityExpression.mul_support_both
    (ParityExpression.mul_support_left (ParityExpression.mul_support_right hy termB) termCi) hx
  have he : ({Side.x.other}∪{Side.x} : Set Side)=Set.univ := by
    ext s
    cases s <;> decide
  rw [he] at h
  exact ParityExpression.scale_support h _

private theorem termRightError_support : termRightError.supports Set.univ := by
  have hx := termAffineX_support
  have hy := ParityExpression.adjoint_singleton_support hx
  have h := ParityExpression.mul_support_both
    (ParityExpression.mul_support_left (ParityExpression.mul_support_right hx (termU*termS*termCi)) termCi) hy
  have he : ({Side.x}∪{Side.x.other} : Set Side)=Set.univ := by
    ext s
    cases s <;> decide
  rw [he] at h
  exact ParityExpression.scale_support
    (ParityExpression.mul_support_left (ParityExpression.mul_support_left
      (ParityExpression.mul_support_left (ParityExpression.mul_support_left h termB) termC) termT) termU) _

private theorem termTDefect_support : termTDefect.supports Set.univ :=
  ParityExpression.append_support (ParityExpression.mul_support_right termRightError_support _)
    (ParityExpression.mul_support_left (ParityExpression.mul_support_right termRDefect_support _) _)

private theorem termCorrection_support (i : Fin 4) : (termCorrection i).supports Set.univ := by
  fin_cases i
  · exact ParityExpression.scale_support termRDefect_support _
  · exact ParityExpression.scale_support (ParityExpression.mul_support_right termRDefect_support _) _
  · exact ParityExpression.scale_support (ParityExpression.mul_support_right termRDefect_support _) _
  · exact ParityExpression.scale_support (ParityExpression.mul_support_right termRDefect_support _) _

private theorem termProjectionDifference_support (i j : Fin 4) :
    (termProjectionDifference i j).supports Set.univ := by
  unfold termProjectionDifference
  apply ParityExpression.sub_support
  · apply ParityExpression.scale_support
    exact ParityExpression.append_support
      (ParityExpression.mul_support_left (ParityExpression.mul_support_left (termCorrection_support i) _) _)
      (ParityExpression.mul_support_right (ParityExpression.adjoint_both_support (termCorrection_support _)) _)
  · split_ifs
    · exact termTDefect_support
    · exact ParityExpression.zero_support _

private structure ProjectionExpressionInterpretation (v : ProjectionPathTime) (B : Type*)
    [Ring B] [Algebra ℝ B] [StarRing B] where
  eval : ParityExpression→B
  data : ProjectionOperatorTerms B
  remainder : B
  zero_eq : eval 0=0
  one_eq : eval 1=1
  add_eq (a b) : eval (a+b)=eval a+eval b
  sub_eq (a b) : eval (a-b)=eval a-eval b
  mul_eq (a b) : eval (a*b)=eval a*eval b
  adjoint_eq (a) : eval (star a)=star (eval a)
  scale_eq (s : C(ProjectionPathTime,ℝ)) (a) : eval (s • a)=s v • eval a
  P_eq : eval termP=data.P
  Q_eq : eval termQ=data.Q
  G_eq : eval termG=data.grading
  U_eq : eval termU=data.parityX
  ZX_eq : eval (termZ .x)=data.defectX
  ZY_eq : eval (termZ .y)=data.defectY
  R_eq : eval termR=remainder

private noncomputable def projectionInterpolatedX {B : Type*} [Ring B] [Algebra ℝ B] [StarRing B]
    (d : ProjectionOperatorTerms B) (r : B) (v : ProjectionPathTime) : B :=
  pathXWeight v • projectionX d.P d.Q d.grading d.defectX d.defectY +
    (1-pathXWeight v) • (d.grading*r)

private theorem ProjectionExpressionInterpretation.eval_difference {B : Type*} [Ring B]
    [Algebra ℝ B] [StarRing B] [StarModule ℝ B] {v : ProjectionPathTime}
    (F : ProjectionExpressionInterpretation v B) {Ix Iy : Ideal B}
    (hd : ProjectionOperatorRelations F.data Ix Iy)
    (hBC : projectionB F.data.P F.data.grading-projectionC F.data.Q F.data.grading =
      projectionInterpolatedX F.data F.remainder v+star (projectionInterpolatedX F.data F.remainder v))
    (i j : Fin 4) :
    F.eval (termProjectionDifference i j) =
      ((projectionFromA (projectionB F.data.P F.data.grading)
        (projectionA F.data.Q F.data.grading F.data.parityX (projectionInterpolatedX F.data F.remainder v))) -
          (projectionZero : Matrix (Fin 4) (Fin 4) B)) i j := by
  let d := F.data
  let q := d.Q
  let g := d.grading
  let u := d.parityX
  let b := projectionB d.P g
  let s := projectionS q g
  let t := projectionSinv q g
  let c := projectionC q g
  let ci := projectionCinv q g
  let X := projectionInterpolatedX d F.remainder v
  let a := projectionA q g u X
  let ainv := (1+ci*star X)*b*c*t*u
  have hpq : d.P*q=q := by
    calc
      _ = d.P*(d.P*q*d.P) := congrArg (d.P*·) hd.corner
      _ = q := by rw [←mul_assoc,←mul_assoc,hd.projection,←hd.corner]
  have hqp : q*d.P=q := by
    calc
      _ = (d.P*q*d.P)*d.P := congrArg (·*d.P) hd.corner
      _ = q := by rw [mul_assoc (d.P*q),hd.projection,←hd.corner]
  obtain ⟨_,hb⟩ := projection_B d.P g hd.projection hd.grading_square hd.projection_star
    hd.grading_star hd.grading_commute
  obtain ⟨hst,hts⟩ := projection_shear_inverse d.P q g hpq hqp hd.grading_square hd.grading_odd
  obtain ⟨_,hcis,hcci,hcic⟩ := projection_Cinv s t g hst hts hd.grading_square hd.grading_star
  have H := projectionDefectEquations b c ci s t u X g hb hcis hcic hcci hst hd.parity_square
    hd.parity_gram rfl hBC
  change projectionR b a=-(b*star X*ci*X) ∧
    a*ainv-1=u*s*ci*X*ci*star X*b*c*t*u ∧
    projectionT b a=projectionT b a*(1-a*ainv)+a*projectionR b a*ainv at H
  have heB : F.eval termB=b := by
    simp only [termB,F.mul_eq,F.sub_eq,F.add_eq,F.G_eq,F.P_eq,F.one_eq,b,projectionB,d,g]
  have heE : F.eval termEven=projectionEven g := by
    simp only [termEven,F.scale_eq,F.add_eq,F.one_eq,F.G_eq,pathScalar,ContinuousMap.const_apply,
      projectionEven,g,d]
  have heO : F.eval termOdd=projectionOdd g := by
    simp only [termOdd,F.scale_eq,F.sub_eq,F.one_eq,F.G_eq,pathScalar,ContinuousMap.const_apply,
      projectionOdd,g,d]
  have heS : F.eval termS=s := by
    simp only [termS,F.mul_eq,F.add_eq,F.sub_eq,F.one_eq,F.Q_eq,heE,heO,s,projectionS,d,q]
  have heT : F.eval termT=t := by
    simp only [termT,F.mul_eq,F.add_eq,F.sub_eq,F.one_eq,F.Q_eq,heE,heO,t,projectionSinv,d,q]
  have heC : F.eval termC=c := by
    simp only [termC,F.mul_eq,F.adjoint_eq,F.sub_eq,F.zero_eq,F.G_eq,zero_sub,heS,c,projectionC,g]
    rfl
  have heCi : F.eval termCi=ci := by
    simp only [termCi,F.mul_eq,F.adjoint_eq,F.sub_eq,F.zero_eq,F.G_eq,zero_sub,heT,ci,projectionCinv,g]
    rfl
  have heApart (x y : ParityExpression) :
      F.eval (termApart x y)=projectionApart d.P q g (F.eval x) (F.eval y) := by
    simp only [termApart,F.mul_eq,F.adjoint_eq,F.add_eq,F.sub_eq,F.one_eq,F.P_eq,F.Q_eq,F.G_eq,
      heE,heS,projectionApart,projectionSzero,d,q,g,s]
  have heX : F.eval termAffineX=X := by
    simp only [termAffineX,termX,F.add_eq,F.scale_eq,F.adjoint_eq,F.mul_eq,F.G_eq,F.R_eq,
      F.ZX_eq,F.ZY_eq,heApart,pathScalar,ContinuousMap.const_apply,ContinuousMap.sub_apply,
      ContinuousMap.one_apply,X,projectionInterpolatedX,projectionX,d,q,g]
  have heA : F.eval termA=a := by
    simp only [termA,F.mul_eq,F.add_eq,F.one_eq,F.U_eq,heS,heCi,heX,a,projectionA,u]
    rfl
  have heInv : F.eval termAinverse=ainv := by
    simp only [termAinverse,F.mul_eq,F.add_eq,F.one_eq,F.U_eq,F.adjoint_eq,heT,heB,heC,
      heCi,heX,ainv,u,d]
  have her : F.eval termRDefect=projectionR b a := by
    simp only [termRDefect,F.scale_eq,F.mul_eq,F.adjoint_eq,heB,heX,heCi,pathScalar,
      ContinuousMap.const_apply,neg_one_smul,H.1]
  have heRight : F.eval termRightError=1-a*ainv := by
    simp only [termRightError,F.scale_eq,F.mul_eq,F.adjoint_eq,F.U_eq,heS,heT,heB,heC,
      heCi,heX,pathScalar,ContinuousMap.const_apply,neg_one_smul]
    change -(u*s*ci*X*ci*star X*b*c*t*u)=1-a*ainv
    rw [←H.2.1,neg_sub]
  have hes : F.eval termTDefect=projectionT b a := by
    simp only [termTDefect,F.add_eq,F.mul_eq,F.one_eq,F.adjoint_eq,heA,heB,heInv,her,heRight]
    exact H.2.2.symm
  have heBase (i : Fin 4) : F.eval (termBase i)=projectionBaseCoefficient a i := by
    by_cases hi : i=3 <;> simp [termBase,projectionBaseCoefficient,hi,heA,F.zero_eq]
  have heCorrection (i : Fin 4) :
      F.eval (termCorrection i)=projectionCorrectionCoefficient b a (projectionR b a) i := by
    fin_cases i <;> simp [termCorrection,projectionCorrectionCoefficient,F.scale_eq,F.mul_eq,
      heB,heA,her,pathScalar]
  rw [projectionFromA_difference_entry]
  change F.eval (termProjectionDifference i j) = _
  simp only [termProjectionDifference,F.sub_eq,F.scale_eq,F.add_eq,F.mul_eq,F.adjoint_eq,pathScalar,
    ContinuousMap.const_apply,heBase,heCorrection,heB]
  congr 1
  split_ifs
  · exact hes
  · exact F.zero_eq

private def actualProjectionInterpretation {τ : Set.Icc (0:ℝ) 1}
    (hc : TestMulCongruence R τ α p) (hs : TestStarCongruence R τ α p) (v : ProjectionPathTime) :
    letI := projectionOperatorRing hc
    letI := projectionOperatorAlgebra hc
    letI := projectionOperatorStar hc hs
    ProjectionExpressionInterpretation v (ProjectionOperatorAlgebra R τ α p) := by
  let instRing := projectionOperatorRing hc
  let instAlgebra := projectionOperatorAlgebra hc
  let instStar := projectionOperatorStar hc hs
  exact {
    eval := ParityExpression.eval τ R α p v
    data := actualProjectionTerms hc
    remainder := parityCorner (ofSeries R τ α p projectionRemainder)
    zero_eq := rfl
    one_eq := ParityExpression.eval_outer v 1
    add_eq := ParityExpression.eval_append v
    sub_eq := ParityExpression.eval_sub v
    mul_eq := ParityExpression.eval_mul hc v
    adjoint_eq := ParityExpression.eval_star hc v hs
    scale_eq := ParityExpression.eval_scale v
    P_eq := (ParityExpression.eval_corner v _).trans
      (congrArg (fun a : OperatorAlgebra R τ α p=>single 1 (0,a)) (ofSeries_one R τ α p))
    Q_eq := ParityExpression.eval_corner v _
    G_eq := ParityExpression.eval_outer v _
    U_eq := ParityExpression.eval_outer v _
    ZX_eq := ParityExpression.eval_corner v _
    ZY_eq := ParityExpression.eval_corner v _
    R_eq := ParityExpression.eval_corner v _ }

private theorem projectionInterpolatedX_defect {B : Type*} [Ring B] [Algebra ℝ B] [StarRing B]
    [StarModule ℝ B] {d : ProjectionOperatorTerms B} {Ix Iy : Ideal B}
    (hd : ProjectionOperatorRelations d Ix Iy) (r : B) (v : ProjectionPathTime)
    (hflat : (v:ℝ)≤1→FlatRemainderRelations d Ix Iy r) :
    projectionB d.P d.grading-projectionC d.Q d.grading =
      projectionInterpolatedX d r v+star (projectionInterpolatedX d r v) := by
  let g := d.grading
  let q := d.Q
  let X := projectionX d.P d.Q d.grading d.defectX d.defectY
  let w := pathXWeight v
  have hpq : d.P*q=q := by
    calc
      _ = d.P*(d.P*q*d.P) := congrArg (d.P*·) hd.corner
      _ = q := by rw [←mul_assoc,←mul_assoc,hd.projection,←hd.corner]
  have hqp : q*d.P=q := by
    calc
      _ = (d.P*q*d.P)*d.P := congrArg (·*d.P) hd.corner
      _ = q := by rw [mul_assoc (d.P*q),hd.projection,←hd.corner]
  have hX := projection_X_eq d.P q g d.defectX d.defectY hd.projection hpq hqp hd.grading_square
    hd.corrected_star hd.projection_star hd.grading_star hd.grading_commute hd.grading_odd hd.defect
  change _=w • X+(1-w) • (g*r)+star (w • X+(1-w) • (g*r))
  by_cases hv : (v:ℝ)≤1
  · have hr := hflat hv
    obtain ⟨hF,_⟩ := projection_flat_parity_algebra d.P q g d.parityX r hd.projection hpq hqp
      hd.grading_square hd.projection_star hd.corrected_star hd.grading_star hd.grading_commute
      hd.grading_odd hd.parity_square hd.parity_gram hr.defect hr.annihilated hr.parity_commute
    have hqq : g*(q*q)=(q*q)*g := by
      calc
        _ = -((q*g)*q) := by rw [←mul_assoc,hd.grading_odd,neg_mul]
        _ = _ := by rw [mul_assoc,hd.grading_odd,mul_neg,neg_neg,←mul_assoc]
    have hgr : g*r=r*g := by rw [hr.defect,mul_sub,sub_mul,hd.grading_commute,hqq]
    have hsr : star r=r := by rw [hr.defect,star_sub,star_mul,hd.projection_star,hd.corrected_star]
    have hsgr : star (g*r)=g*r := by rw [star_mul,hsr,hd.grading_star,←hgr]
    rw [star_add,star_smul,star_smul,star_trivial w,star_trivial (1-w),hsgr]
    calc
      _ = (w+(1-w)) • (projectionB d.P g-projectionC q g) := by
        rw [show w+(1-w)=1 by ring,one_smul]
      _ = w • (X+star X)+(1-w) • (g*r+g*r) := by
        rw [add_smul]
        exact congrArg₂ (·+·) (congrArg (w • ·) hX.symm) (congrArg ((1-w) • ·) hF)
      _ = _ := by rw [smul_add,smul_add]; abel
  · have hw : w=1 := min_eq_right (le_of_not_ge hv)
    rw [hw,sub_self,one_smul,zero_smul,add_zero]
    exact hX.symm

private theorem flatRemainderRelations_transport
    (hc : ∀ τ,TestMulCongruence R τ α p) [Countable G] (hp : p*p=p)
    {τ : Set.Icc (0:ℝ) 1} (e : τ=flatParameter) :
    letI := projectionOperatorRing (hc τ)
    FlatRemainderRelations (actualProjectionTerms (hc τ)) (projectionOperatorIdeal (hc τ) {.x})
      (projectionOperatorIdeal (hc τ) {.y}) (parityCorner (ofSeries R τ α p projectionRemainder)) := by
  subst τ
  exact actualFlatRemainderRelations (hc flatParameter) hp

private theorem projectionInterpretation_defect
    (hc : ∀ τ,TestMulCongruence R τ α p) (hs : ∀ τ,TestStarCongruence R τ α p)
    [Countable G] (hp : p*p=p) (v : ProjectionPathTime) :
    let τ := projectionConnectionTime v
    letI := projectionOperatorRing (hc τ)
    letI := projectionOperatorAlgebra (hc τ)
    letI := projectionOperatorStar (hc τ) (hs τ)
    let d := actualProjectionTerms (hc τ)
    let r : ProjectionOperatorAlgebra R τ α p := parityCorner (ofSeries R τ α p projectionRemainder)
    projectionB d.P d.grading-projectionC d.Q d.grading =
      projectionInterpolatedX d r v+star (projectionInterpolatedX d r v) := by
  let τ := projectionConnectionTime v
  let instRing := projectionOperatorRing (hc τ)
  let instAlgebra := projectionOperatorAlgebra (hc τ)
  let instStar := projectionOperatorStar (hc τ) (hs τ)
  let instStarModule := projectionOperatorStarModule (hc τ) (hs τ)
  let d := actualProjectionTerms (hc τ)
  let r : ProjectionOperatorAlgebra R τ α p := parityCorner (ofSeries R τ α p projectionRemainder)
  have hd : ProjectionOperatorRelations d (projectionOperatorIdeal (hc τ) {.x})
      (projectionOperatorIdeal (hc τ) {.y}) := actualProjection_relations (hc τ) (hs τ) hp
  exact projectionInterpolatedX_defect hd r v fun ht=>
    flatRemainderRelations_transport hc hp (projectionConnectionTime_flat v ht)

private def projectionPathFormula (hc : ∀ τ,TestMulCongruence R τ α p)
    (hs : ∀ τ,TestStarCongruence R τ α p) (τ : Set.Icc (0:ℝ) 1) (v : ProjectionPathTime) :
    Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ α p) := by
  let instRing := projectionOperatorRing (hc τ)
  let instAlgebra := projectionOperatorAlgebra (hc τ)
  let instStar := projectionOperatorStar (hc τ) (hs τ)
  let d := actualProjectionTerms (hc τ)
  let r : ProjectionOperatorAlgebra R τ α p := parityCorner (ofSeries R τ α p projectionRemainder)
  exact projectionFromA (projectionB d.P d.grading)
    (projectionA d.Q d.grading d.parityX (projectionInterpolatedX d r v))

private theorem projectionPathFormula_flat (hc : ∀ τ,TestMulCongruence R τ α p)
    (hs : ∀ τ,TestStarCongruence R τ α p) {τ : Set.Icc (0:ℝ) 1} (e : τ=flatParameter)
    (v : ProjectionPathTime) (hv : (v:ℝ)≤1) :
    projectionPathFormula hc hs τ v=e.symm ▸ actualFlatProjectionPath (hc flatParameter) (hs flatParameter) v := by
  subst τ
  let instRing := projectionOperatorRing (hc flatParameter)
  let instAlgebra := projectionOperatorAlgebra (hc flatParameter)
  let instStar := projectionOperatorStar (hc flatParameter) (hs flatParameter)
  let d := actualProjectionTerms (hc flatParameter)
  let r : ProjectionOperatorAlgebra R flatParameter α p :=
    parityCorner (ofSeries R flatParameter α p projectionRemainder)
  change projectionFromA (projectionB d.P d.grading)
      (projectionA d.Q d.grading d.parityX (projectionInterpolatedX d r v)) =
    projectionPath d.P d.Q d.grading d.parityX d.defectX d.defectY (d.grading*r) (1-(v:ℝ))
  rw [projectionInterpolatedX,projectionPath,sub_sub_cancel]
  have hw : pathXWeight v=(v:ℝ) := min_eq_left hv
  rw [hw]

private theorem projectionPathFormula_after_flat (hc : ∀ τ,TestMulCongruence R τ α p)
    (hs : ∀ τ,TestStarCongruence R τ α p) (τ : Set.Icc (0:ℝ) 1) (v : ProjectionPathTime)
    (hv : 1≤(v:ℝ)) : projectionPathFormula hc hs τ v=actualProjection (hc τ) (hs τ) := by
  let instRing := projectionOperatorRing (hc τ)
  let instAlgebra := projectionOperatorAlgebra (hc τ)
  let instStar := projectionOperatorStar (hc τ) (hs τ)
  let d := actualProjectionTerms (hc τ)
  let r : ProjectionOperatorAlgebra R τ α p := parityCorner (ofSeries R τ α p projectionRemainder)
  change projectionFromA (projectionB d.P d.grading)
      (projectionA d.Q d.grading d.parityX (projectionInterpolatedX d r v)) = d.matrix
  have hw : pathXWeight v=1 := min_eq_right hv
  rw [projectionInterpolatedX,hw,sub_self,one_smul,zero_smul,add_zero,
    ProjectionOperatorTerms.matrix,projectionConstruct]

private theorem projectionPathFormula_eq (hc : ∀ τ,TestMulCongruence R τ α p)
    (hs : ∀ τ,TestStarCongruence R τ α p) (v : ProjectionPathTime) :
    projectionPathFormula hc hs (projectionConnectionTime v) v=actualProjectionPath hc hs v := by
  unfold actualProjectionPath
  by_cases h : (v:ℝ)≤1
  · rw [dite_eq_left h]
    exact projectionPathFormula_flat hc hs (projectionConnectionTime_flat v h) v h
  · rw [dite_eq_right h]
    exact projectionPathFormula_after_flat hc hs _ v (le_of_not_ge h)

theorem actualProjectionPath_formula (hc : ∀ τ,TestMulCongruence R τ α p)
    (hs : ∀ τ,TestStarCongruence R τ α p) (v : ProjectionPathTime) :
    let τ := projectionConnectionTime v
    letI := projectionOperatorRing (hc τ)
    letI := projectionOperatorAlgebra (hc τ)
    letI := projectionOperatorStar (hc τ) (hs τ)
    let d := actualProjectionTerms (hc τ)
    let r : ProjectionOperatorAlgebra R τ α p := parityCorner (ofSeries R τ α p projectionRemainder)
    actualProjectionPath hc hs v =
      projectionPath d.P d.Q d.grading d.parityX d.defectX d.defectY (d.grading*r)
        (1 - min (v : ℝ) 1) := by
  dsimp only
  let τ := projectionConnectionTime v
  let instRing := projectionOperatorRing (hc τ)
  let instAlgebra := projectionOperatorAlgebra (hc τ)
  let instStar := projectionOperatorStar (hc τ) (hs τ)
  rw [← projectionPathFormula_eq,projectionPath,sub_sub_cancel]
  rfl

def actualProjectionPathDifference (hc : ∀ τ,TestMulCongruence R τ α p)
    (hs : ∀ τ,TestStarCongruence R τ α p) (v : ProjectionPathTime) :
    Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R (projectionConnectionTime v) α p) := by
  let instRing := projectionOperatorRing (hc (projectionConnectionTime v))
  let instAlgebra := projectionOperatorAlgebra (hc (projectionConnectionTime v))
  let instStar := projectionOperatorStar (hc (projectionConnectionTime v)) (hs (projectionConnectionTime v))
  exact actualProjectionPath hc hs v-(projectionZero : Matrix (Fin 4) (Fin 4)
    (ProjectionOperatorAlgebra R (projectionConnectionTime v) α p))

private theorem termProjectionDifference_eval (hc : ∀ τ,TestMulCongruence R τ α p)
    (hs : ∀ τ,TestStarCongruence R τ α p) [Countable G] (hp : p*p=p)
    (v : ProjectionPathTime) (i j : Fin 4) :
    (termProjectionDifference i j).eval (projectionConnectionTime v) R α p v =
      actualProjectionPathDifference hc hs v i j := by
  let τ := projectionConnectionTime v
  let instRing := projectionOperatorRing (hc τ)
  let instAlgebra := projectionOperatorAlgebra (hc τ)
  let instStar := projectionOperatorStar (hc τ) (hs τ)
  let instStarModule := projectionOperatorStarModule (hc τ) (hs τ)
  let F := actualProjectionInterpretation (hc τ) (hs τ) v
  have hd : ProjectionOperatorRelations F.data (projectionOperatorIdeal (hc τ) {.x})
      (projectionOperatorIdeal (hc τ) {.y}) := actualProjection_relations (hc τ) (hs τ) hp
  have hh := ProjectionExpressionInterpretation.eval_difference F hd
    (projectionInterpretation_defect hc hs hp v) i j
  change _ = (projectionPathFormula hc hs τ v-(projectionZero : Matrix (Fin 4) (Fin 4)
    (ProjectionOperatorAlgebra R τ α p))) i j at hh
  rw [projectionPathFormula_eq hc hs v] at hh
  exact hh

private def ParityTerm.family (a : ParityTerm) : RawFamily ProjectionPathTime := fun m =>
  (a.series.1 m).map fun q=>⟨q.word,q.length_eq,fun v u=>a.weight v*q.multiplier u⟩

private theorem ParityTerm.family_at (a : ParityTerm) (v : ProjectionPathTime) :
    familyAt a.family v=smulRaw (a.weight v) a.series.1 := by
  funext m
  simp [ParityTerm.family,familyAt,smulRaw,FamilyWord.atParam,List.map_map,Function.comp_def]

private theorem ParityTerm.family_admissible (a : ParityTerm) : IsAdmissibleFamily a.family := by
  obtain ⟨T,c,C,hT,hC,hcount,hword⟩ := a.series.2
  let M := max (1:ℝ) ‖a.weight‖
  let D (j : ℕ) := M*C j
  have hM : 1≤M := le_max_left _ _
  have hM0 : 0≤M := zero_le_one.trans hM
  have hC' (j : ℕ) : C j≤D j := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hM (hC j)
  refine ⟨T,c,D,hT,(fun j=>mul_nonneg hM0 (hC j)),?_,?_⟩
  · intro m j
    rw [ParityTerm.family,List.length_map]
    exact (hcount m j).trans (pow_le_pow_left₀ (hC j) (hC' j) _)
  · intro m q hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hs,hsmooth,hsupport,hbounds⟩ := hword m b hb
    refine ⟨hs,fun v=>(contDiffOn_const.mul hsmooth),?_,?_,?_⟩
    · intro v u hu ht
      simp [hsupport u hu ht]
    · intro v l u hu
      change |coordDerivs l (fun u=>a.weight v*b.multiplier u) u|≤D l.length^(m+1)
      rw [coordDerivs_const_mul,abs_mul,mul_pow]
      have hweight : |a.weight v|≤M :=
        (ContinuousMap.norm_coe_le_norm a.weight v).trans (le_max_right _ _)
      exact mul_le_mul (hweight.trans (le_self_pow₀ hM (Nat.succ_ne_zero _)))
        (hbounds l u hu) (abs_nonneg _) (pow_nonneg hM0 _)
    · intro l u _
      change Continuous fun v=>coordDerivs l (fun u=>a.weight v*b.multiplier u) u
      simp_rw [coordDerivs_const_mul]
      exact a.weight.continuous.mul continuous_const

private theorem evaluateParityOperator_add {τ : Set.Icc (0:ℝ) 1}
    (a b : ProjectionOperatorAlgebra R τ α p) (x y : ChartTestValue G) (h : G) :
    evaluateParityOperator (a+b) x y h=evaluateParityOperator a x y h+evaluateParityOperator b x y h := by
  unfold evaluateParityOperator
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [coeff_add,Finsupp.add_apply,Prod.fst_add,Prod.snd_add,Submodule.coe_add,Pi.add_apply,
    add_smul,←smul_add]
  congr 1
  abel

private theorem evaluateParityOperator_zero {τ : Set.Icc (0:ℝ) 1}
    (x y : ChartTestValue G) (h : G) :
    evaluateParityOperator (0 : ProjectionOperatorAlgebra R τ α p) x y h=0 := by
  simp [evaluateParityOperator]

private theorem ParityExpression.eval_family {τ : Set.Icc (0:ℝ) 1} (a : ParityExpression)
    (ha : a.supports Set.univ) (v : ProjectionPathTime) (x y : ChartTestValue G) (h : G) :
    evaluateParityOperator (a.eval τ R α p v) x y h=
      (a.map (fun b=>rightParityOutput b.grade y • evaluateSeries (R.connection τ) α p
        (familyAt b.family v) (rightParityInput b.grade x) y h)).sum := by
  induction a with
  | nil => exact evaluateParityOperator_zero x y h
  | cons b L ih =>
    have hb : b.scalar=0 := (ha b (List.mem_cons_self)).1
    have hL : ParityExpression.supports L Set.univ := fun w hw=>ha w (List.mem_cons_of_mem _ hw)
    change evaluateParityOperator (b.eval τ R α p v+ParityExpression.eval τ R α p v L) x y h = _
    rw [evaluateParityOperator_add,ih hL]
    simp only [List.map_cons,List.sum_cons]
    congr 1
    rw [ParityTerm.eval,hb,evaluateParityOperator_smul,evaluateParityOperator_single,
      ParityTerm.family_at,evaluateSeries_smulRaw]
    exact smul_comm _ _ _

theorem actualProjectionPath_fixedExpansion [Countable G] (hp : p*p=p) (i j : Fin 4) :
    ∃ L : List (ParityIndex × C(ProjectionPathTime,ℝ) × AdmissibleSeries),
      (∀ b∈L, ∀ s, HasSideSupport b.2.2.1 s 2) ∧
      ∀ (R : RegularPathConnection G) (hc : ∀ τ,TestMulCongruence R τ α p)
        (hs : ∀ τ,TestStarCongruence R τ α p) (v : ProjectionPathTime),
        actualProjectionPathDifference hc hs v i j =
        (L.map fun b => b.2.1 v • single b.1
          ((0:ℝ),ofSeries R (projectionConnectionTime v) α p b.2.2)).sum := by
  let a := termProjectionDifference i j
  have ha : a.supports Set.univ := termProjectionDifference_support i j
  refine ⟨a.map (fun b => (b.grade,b.weight,b.series)),?_,?_⟩
  · intro b hb s
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hb
    exact (ha c hc').2 s (Set.mem_univ _)
  · intro R hc hs v
    rw [← termProjectionDifference_eval hc hs hp v i j]
    change (a.map (ParityTerm.eval (projectionConnectionTime v) R α p v)).sum = _
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    simp only [ParityTerm.eval,(ha b hb).1,Function.comp_apply]

theorem actualProjectionPath_weightedRepresentatives
    (hc : ∀ τ,TestMulCongruence R τ α p) (hs : ∀ τ,TestStarCongruence R τ α p)
    [Countable G] (hp : p*p=p) (i j : Fin 4) :
    ∃ L : List (ParityIndex × C(ProjectionPathTime,ℝ) × AdmissibleSeries),
      (∀ b∈L, ∀ s, HasSideSupport b.2.2.1 s 2) ∧
      ∀ v, actualProjectionPathDifference hc hs v i j =
        (L.map fun b => b.2.1 v • single b.1
          ((0:ℝ),ofSeries R (projectionConnectionTime v) α p b.2.2)).sum := by
  obtain ⟨L,hL,hE⟩ := actualProjectionPath_fixedExpansion hp i j
  exact ⟨L,hL,hE R hc hs⟩

theorem evaluateParityOperator_weightedSeries {τ : Set.Icc (0:ℝ) 1} {B : Type*}
    [TopologicalSpace B] (L : List (ParityIndex × C(B,ℝ) × AdmissibleSeries))
    (v : B) (x y : ChartTestValue G) (h : G) :
    evaluateParityOperator ((L.map fun b => b.2.1 v • single b.1
      ((0:ℝ),ofSeries R τ α p b.2.2)).sum) x y h =
        (L.map fun b => b.2.1 v • (rightParityOutput b.1 y •
          evaluateSeries (R.connection τ) α p b.2.2.1 (rightParityInput b.1 x) y h)).sum := by
  induction L with
  | nil => exact evaluateParityOperator_zero x y h
  | cons b L ih =>
    simp only [List.map_cons,List.sum_cons,evaluateParityOperator_add,ih,
      evaluateParityOperator_smul,evaluateParityOperator_single]
    rfl

theorem actualProjectionPath_uniformRepresentatives
    (hc : ∀ τ,TestMulCongruence R τ α p) (hs : ∀ τ,TestStarCongruence R τ α p)
    [Countable G] (hp : p*p=p) (i j : Fin 4) :
    ∃ L : List (ParityIndex × RawFamily ProjectionPathTime),
      (∀ b∈L,IsAdmissibleFamily b.2 ∧ ∀ v s,HasSideSupport (familyAt b.2 v) s 2) ∧
      ∀ v x y h,
        evaluateParityOperator (actualProjectionPathDifference hc hs v i j) x y h =
          (L.map (fun b=>rightParityOutput b.1 y • evaluateSeries (R.connection (projectionConnectionTime v)) α p
            (familyAt b.2 v) (rightParityInput b.1 x) y h)).sum := by
  let a := termProjectionDifference i j
  have ha : a.supports Set.univ := termProjectionDifference_support i j
  refine ⟨a.map fun b=>(b.grade,b.family),?_,?_⟩
  · intro b hb
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hb
    refine ⟨c.family_admissible,fun v s=>?_⟩
    rw [c.family_at]
    exact smulRaw_sideSupport _ _ _ _ ((ha c hc').2 s (Set.mem_univ _))
  · intro v x y h
    rw [←termProjectionDifference_eval hc hs hp v i j]
    rw [ParityExpression.eval_family a ha]
    simp [List.map_map,Function.comp_def]

end ProjectionRepresentatives

end Novikov.PathCalculus

namespace Novikov.Cut

open Bost PathCalculus IntegratedWords
open scoped Matrix Matrix.Norms.Operator

variable {G A : Type*} [Group G] [Countable G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} [α.PreservesStar] {d : Type} [Fintype d] [DecidableEq d]

def actualProjectionPath (R : RegularPathConnection G) (p : Matrix d d (CutAlgebra α))
    (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hidem : p*p=p)
    (v : ProjectionPathTime) : Matrix (Fin 4) (Fin 4)
      (ProjectionOperatorAlgebra R (projectionConnectionTime v) (wordAction α d) (coefficientLift α d p)) :=
  PathCalculus.actualProjectionPath (operator_test_mul p J hJ hJJ hp hidem R)
    (operator_test_star p J hJ hJJ hp R) v

theorem actualProjectionPath_valid (R : RegularPathConnection G) (p : Matrix d d (CutAlgebra α))
    (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hidem : p*p=p)
    (v : ProjectionPathTime) :
    let τ := projectionConnectionTime v
    let hc := operator_test_mul p J hJ hJJ hp hidem R τ
    let hs := operator_test_star p J hJ hJJ hp R τ
    letI := projectionOperatorRing hc
    letI := projectionOperatorStar hc hs
    isProjection (actualProjectionPath R p J hJ hJJ hp hidem v) ∧
      projectionCongruent (projectionIdeal (projectionOperatorIdeal hc {.x}) (projectionOperatorIdeal hc {.y}))
        (actualProjectionPath R p J hJ hJJ hp hidem v) := by
  have hlift : coefficientLift α d p*coefficientLift α d p=coefficientLift α d p := by
    rw [←map_mul,hidem]
  exact PathCalculus.actualProjectionPath_valid (operator_test_mul p J hJ hJJ hp hidem R)
    (operator_test_star p J hJ hJJ hp R) hlift v

theorem actualProjectionPath_uniformRepresentatives (R : RegularPathConnection G)
    (p : Matrix d d (CutAlgebra α)) (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hidem : p*p=p)
    (i j : Fin 4) :
    ∃ L : List (ParityIndex × RawFamily ProjectionPathTime),
      (∀ b∈L,IsAdmissibleFamily b.2 ∧ ∀ v s,HasSideSupport (familyAt b.2 v) s 2) ∧
      ∀ v x y h,
        evaluateParityOperator (actualProjectionPathDifference (operator_test_mul p J hJ hJJ hp hidem R)
          (operator_test_star p J hJ hJJ hp R) v i j) x y h =
          (L.map (fun b=>rightParityOutput b.1 y • evaluateSeries (R.connection (projectionConnectionTime v))
            (wordAction α d) (coefficientLift α d p) (familyAt b.2 v) (rightParityInput b.1 x) y h)).sum := by
  have hlift : coefficientLift α d p*coefficientLift α d p=coefficientLift α d p := by
    rw [←map_mul,hidem]
  exact PathCalculus.actualProjectionPath_uniformRepresentatives
    (operator_test_mul p J hJ hJJ hp hidem R) (operator_test_star p J hJ hJJ hp R) hlift i j

end Novikov.Cut
