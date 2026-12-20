module

public import NovikovDefinitions.GradedProduct

public import NovikovDefinitions.ParityTests

public import Novikov.OperatorProducts
public import Novikov.PathTestParity
public import Mathlib.RingTheory.Ideal.Prod
public import Novikov.OperatorTimeIdeal
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.SkewMonoidAlgebra.Basic

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords
open scoped BigOperators NNReal

variable {G : Type*} [Group G]

def expandedSideSign (s : Side) : ExpandedOperator G → ℤ
  | .translation _ => 1
  | .letter a => if a.side = s ∧ a.odd = true then -1 else 1

theorem smoothParity_translation_apply (g : G) (f : SmoothChart G) :
    smoothParity (smoothTranslation g f) = smoothTranslation g (smoothParity f) := rfl

theorem smoothParity_first (C : ChartConnection G) (a : ExpandedOperator G) (f : SmoothChart G) :
    smoothParity (smoothFirst C a f) =
      expandedSideSign .x a • smoothFirst C a (smoothParity f) := by
  cases a with
  | translation g => simpa [smoothFirst,expandedSideSign] using smoothParity_translation_apply g f
  | letter a =>
    by_cases h : a.side = .x
    · rw [show smoothFirst C (.letter a) = smoothApply C a by simp [smoothFirst,h]]
      rw [smoothParity_applyTimed]
      cases ha : a.odd <;> simp [expandedSideSign,h,ha]
    · cases ha : a.odd <;> simp [smoothFirst,expandedSideSign,h,ha]

theorem smoothParity_second (C : ChartConnection G) (a : ExpandedOperator G) (f : SmoothChart G) :
    smoothParity (smoothSecond C a f) =
      expandedSideSign .y a • smoothSecond C a (smoothParity f) := by
  cases a with
  | translation g => simpa [smoothSecond,expandedSideSign] using smoothParity_translation_apply g⁻¹ f
  | letter a =>
    by_cases h : a.side = .y
    · rw [show smoothSecond C (.letter a) = smoothApply C a by simp [smoothSecond,h]]
      rw [smoothParity_applyTimed]
      cases ha : a.odd <;> simp [expandedSideSign,h,ha]
    · simp [smoothSecond,expandedSideSign,h]

theorem smoothParity_firstWord (C : ChartConnection G) (w : List (ExpandedOperator G)) (f : SmoothChart G) :
    smoothParity (smoothFirstWord C w f) =
      (w.map (expandedSideSign .x)).prod • smoothFirstWord C w (smoothParity f) := by
  induction w generalizing f with
  | nil => simp [smoothFirstWord]
  | cons a w ih =>
    simp only [smoothFirstWord,AddMonoidHom.comp_apply,smoothParity_first,ih,map_zsmul,
      List.map_cons,List.prod_cons,mul_smul]

theorem smoothParity_secondWord (C : ChartConnection G) (w : List (ExpandedOperator G)) (f : SmoothChart G) :
    smoothParity (smoothSecondWord C w f) =
      (w.map (expandedSideSign .y)).prod • smoothSecondWord C w (smoothParity f) := by
  induction w generalizing f with
  | nil => simp [smoothSecondWord]
  | cons a w ih =>
    simp only [smoothSecondWord,AddMonoidHom.comp_apply,ih,smoothParity_second,map_zsmul,
      List.map_cons,List.prod_cons,mul_smul]
    rw [smul_comm]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords MeasureTheory
open scoped NNReal

variable {G : Type*} [Group G]

omit [Group G] in
theorem expandedSideSign_expandAux (s : Side) (g : ℕ → G) (w : TimedWord) (k : ℕ) :
    ((expandWordAux g w k).map (expandedSideSign s)).prod =
      (w.map fun a => expandedSideSign s (.letter a : ExpandedOperator G)).prod := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [expandWordAux,List.map_cons,List.prod_cons,ih,show
      expandedSideSign s (.translation (g k)) = 1 from rfl,one_mul]

omit [Group G] in
theorem expandedSideSign_assigned (s : Side) (u : ℕ → ℝ≥0) (w : OperatorWord) (k : ℕ) :
    ((timeAssignmentAux u w k).map fun a => expandedSideSign s (.letter a : ExpandedOperator G)).prod =
      sideWordSign s w := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨j,t⟩
    cases j <;> simp only [timeAssignmentAux,List.map_cons,List.prod_cons,ih] <;>
      simp [sideWordSign,sideLetterSign,expandedSideSign,TimedOperator.side,TimedOperator.odd]

theorem expandedSideSign_expand {m : ℕ} (s : Side) (u : Times m) (w : OperatorWord) (g : Fin (m+1) → G) :
    ((expandWord (timeAssignment w u) g).map (expandedSideSign s)).prod = sideWordSign s w := by
  unfold expandWord timeAssignment
  simp only [List.map_cons,List.prod_cons,expandedSideSign_expandAux,show
    expandedSideSign s (.translation (g 0)) = 1 from rfl,one_mul]
  exact expandedSideSign_assigned s _ _ _

theorem smoothProbe_parity (x : ChartTestValue G) (f : SmoothChart G) :
    smoothProbe x (smoothParity f) = (-1:ℤ)^x.monomial.card • smoothProbe x f := rfl

theorem evaluatedScalar_sideParity {m : ℕ} (C : ChartConnection G) (q : IntegratedWord m)
    (u : Times m) (g : Fin (m+1) → G) (x y : ChartTestValue G) (s : Side) :
    (sideWordSign s q.word : ℝ) * evaluatedScalar C q u g x y =
      match s with
      | .x => (-1:ℝ)^x.monomial.card * evaluatedScalar C q u g x.parity y
      | .y => (-1:ℝ)^y.monomial.card * evaluatedScalar C q u g x y.parity := by
  let w := expandWord (timeAssignment q.word u) g
  let f : SmoothChart G := ⟨x.form.charts,x.form.smooth⟩
  let b : SmoothChart G := ⟨y.form.charts,y.form.smooth⟩
  cases s
  · have he := congrArg (smoothProbe x) (smoothParity_firstWord C w (smoothParity f))
    simp only [smoothProbe_parity,smoothParity_square,map_zsmul,w,expandedSideSign_expand,zsmul_eq_mul,
      Int.cast_pow,Int.cast_neg,Int.cast_one] at he
    unfold evaluatedScalar
    change (sideWordSign .x q.word : ℝ) * (_ * _) = (-1:ℝ)^x.monomial.card * (_ * _)
    have hw := congrArg (· * smoothProbe y (smoothSecondWord C w b)) he.symm
    change _ = (-1:ℝ)^x.monomial.card *
      (x.evaluate (evaluateFirst C w (parityOperator x.form.charts)) *
       y.evaluate (evaluateSecond C w y.form.charts))
    simpa only [mul_assoc,smoothProbe,AddMonoidHom.coe_mk,ZeroHom.coe_mk,smoothFirstWord_eval,
      smoothSecondWord_eval,smoothParity,f,b,w] using hw
  · have he := congrArg (smoothProbe y) (smoothParity_secondWord C w (smoothParity b))
    simp only [smoothProbe_parity,smoothParity_square,map_zsmul,w,expandedSideSign_expand,zsmul_eq_mul,
      Int.cast_pow,Int.cast_neg,Int.cast_one] at he
    unfold evaluatedScalar
    change (sideWordSign .y q.word : ℝ) * (_ * _) = (-1:ℝ)^y.monomial.card * (_ * _)
    have hw := congrArg (· * smoothProbe x (smoothFirstWord C w f)) he.symm
    change _ = (-1:ℝ)^y.monomial.card *
      (x.evaluate (evaluateFirst C w x.form.charts) *
       y.evaluate (evaluateSecond C w (parityOperator y.form.charts)))
    rw [mul_comm (x.evaluate (evaluateFirst C w x.form.charts)),
        mul_comm (x.evaluate (evaluateFirst C w x.form.charts))]
    simpa only [mul_assoc,smoothProbe,AddMonoidHom.coe_mk,ZeroHom.coe_mk,smoothFirstWord_eval,
      smoothSecondWord_eval,smoothParity,f,b,w] using hw

end Novikov.PathCalculus

namespace Novikov.IntegratedWords

open PathCalculus

theorem sideWordSign_cases (s : Side) (w : OperatorWord) :
    sideWordSign s w = 1 ∨ sideWordSign s w = -1 := by
  induction w with
  | nil => left; rfl
  | cons a w ih =>
    change sideLetterSign s a * sideWordSign s w = 1 ∨ sideLetterSign s a * sideWordSign s w = -1
    unfold sideLetterSign
    split_ifs <;> rcases ih with h|h <;> simp [h]

theorem sideParityRaw_admissible (s : Side) {a : RawSeries} (ha : IsAdmissible a) :
    IsAdmissible (sideParityRaw s a) := by
  obtain ⟨T,c,C,hT,hC,hCount,hWord⟩ := ha
  refine ⟨T,c,C,hT,hC,by simpa [sideParityRaw] using hCount,?_⟩
  intro m q hq
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hs,hf,ht,hd⟩ := hWord m w hw
  refine ⟨hs,contDiffOn_const.mul hf,?_,?_⟩
  · intro u hu h
    simp only [ht u hu h,mul_zero]
  · intro l u hu
    change |coordDerivs l (fun v => (sideWordSign s w.word : ℝ)*w.multiplier v) u| ≤ _
    rw [coordDerivs_const_mul,abs_mul]
    rcases sideWordSign_cases s w.word with h|h <;> simpa [h] using hd l u hu

theorem sideParityRaw_support (s t : Side) (a : RawSeries) (T : ℝ)
    (ha : HasSideSupport a t T) : HasSideSupport (sideParityRaw s a) t T := by
  intro m q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  intro u hu ht
  exact mul_eq_zero_of_right _ (ha m r hr u hu ht)

end Novikov.IntegratedWords

namespace Novikov.PathCalculus

open IntegratedWords MeasureTheory
open scoped NNReal

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def parityProbeSign (s : Side) (x y : ChartTestValue G) : ℝ :=
  (-1)^(if s = .x then x.monomial.card else y.monomial.card)

def parityProbeLeft (s : Side) (x : ChartTestValue G) : ChartTestValue G :=
  if s = .x then x.parity else x

def parityProbeRight (s : Side) (y : ChartTestValue G) : ChartTestValue G :=
  if s = .y then y.parity else y

omit [CompleteSpace A] in
theorem evaluateTerm_sideParity {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G)
    (x y : ChartTestValue G) (t : G) (s : Side) :
    (sideWordSign s q.word : ℝ) • evaluateTerm C α p q u g x y t =
      parityProbeSign s x y • evaluateTerm C α p q u g (parityProbeLeft s x) (parityProbeRight s y) t := by
  let c := coefficientAt α p (List.ofFn g) t
  change (sideWordSign s q.word : ℝ) • (evaluatedScalar C q u g x y • c) =
    parityProbeSign s x y • (evaluatedScalar C q u g (parityProbeLeft s x) (parityProbeRight s y) • c)
  rw [smul_smul,smul_smul]
  congr 1
  cases s
  · simpa [parityProbeSign,parityProbeLeft,parityProbeRight] using evaluatedScalar_sideParity C q u g x y .x
  · simpa [parityProbeSign,parityProbeLeft,parityProbeRight] using evaluatedScalar_sideParity C q u g x y .y

omit [CompleteSpace A] in
theorem evaluateIntegratedWord_sideParity {m : ℕ} (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (q : IntegratedWord m) (x y : ChartTestValue G) (t : G) (s : Side) :
    evaluateIntegratedWord C α p {q with multiplier := fun u => (sideWordSign s q.word : ℝ)*q.multiplier u} x y t =
      parityProbeSign s x y • evaluateIntegratedWord C α p q (parityProbeLeft s x) (parityProbeRight s y) t := by
  rw [evaluateIntegratedWord_eq,evaluateIntegratedWord_eq,← integral_smul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  simp only
  rw [wordKernel_eq,wordKernel_eq,mul_comm (sideWordSign s q.word : ℝ),mul_smul,← tsum_const_smul'',
    tsum_congr (fun g => evaluateTerm_sideParity C α p q u g x y t s),tsum_const_smul'',smul_comm]

omit [CompleteSpace A] in
theorem evaluateSeries_sideParity (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (a : RawSeries) (x y : ChartTestValue G) (t : G) (s : Side) :
    evaluateSeries C α p (sideParityRaw s a) x y t =
      parityProbeSign s x y • evaluateSeries C α p a (parityProbeLeft s x) (parityProbeRight s y) t := by
  unfold evaluateSeries sideParityRaw
  rw [← tsum_const_smul'']
  apply tsum_congr
  intro m
  simp only [List.map_map,Function.comp_def,evaluateIntegratedWord_sideParity]
  induction a m with
  | nil => simp
  | cons q l ih => simp only [List.map_cons,List.sum_cons,ih,smul_add]

omit [CompleteSpace A] in
theorem TestEq.sideParity (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) {a b : RawSeries} (h : TestEq R τ α p a b)
    (s : Side) : TestEq R τ α p (sideParityRaw s a) (sideParityRaw s b) := by
  intro x y t
  rw [evaluateSeries_sideParity,evaluateSeries_sideParity,h]

end Novikov.PathCalculus

namespace Novikov.IntegratedWords

open PathCalculus

def sideParityWord (s : Side) {m : ℕ} (q : IntegratedWord m) : IntegratedWord m :=
  {q with multiplier := fun u => (sideWordSign s q.word : ℝ) * q.multiplier u}

theorem sideWordSign_append (s : Side) (w v : OperatorWord) :
    sideWordSign s (w++v) = sideWordSign s w * sideWordSign s v := by
  simp [sideWordSign]

theorem sideLetterSign_adjoint (s : Side) (a : OperatorLetter) :
    sideLetterSign s (adjointLetter a) = sideLetterSign s.other a := by
  rcases a with ⟨k,t⟩
  cases s <;> cases t <;> cases k <;> decide

theorem sideWordSign_adjoint (s : Side) (w : OperatorWord) :
    sideWordSign s (adjointWord w) = sideWordSign s.other w := by
  unfold sideWordSign adjointWord
  rw [List.map_map,List.map_congr_left (f := sideLetterSign s ∘ adjointLetter)
    (g := sideLetterSign s.other) (fun a _ => sideLetterSign_adjoint s a),
    List.map_reverse,List.prod_reverse]

theorem sideParityRaw_add (s : Side) (a b : RawSeries) :
    sideParityRaw s (sumRaw a b) = sumRaw (sideParityRaw s a) (sideParityRaw s b) := by
  funext m
  exact List.map_append

theorem sideParityRaw_zero (s : Side) : sideParityRaw s zeroRaw = zeroRaw := rfl

theorem sideParityRaw_one (s : Side) : sideParityRaw s oneRaw = oneRaw := by
  funext m
  by_cases hm : m=0
  · subst m; simp [sideParityRaw,oneRaw,sideWordSign]
  · simp [sideParityRaw,oneRaw,hm]

theorem sideParityRaw_smul (s : Side) (a : RawSeries) (r : ℝ) :
    sideParityRaw s (smulRaw r a) = smulRaw r (sideParityRaw s a) := by
  funext m
  simp only [sideParityRaw,smulRaw,List.map_map,Function.comp_def]
  congr 1
  funext q
  apply IntegratedWord.eq_of_word_multiplier
  · rfl
  · funext u
    exact mul_left_comm _ _ _

theorem sideParityRaw_comm (s t : Side) (a : RawSeries) :
    sideParityRaw s (sideParityRaw t a) = sideParityRaw t (sideParityRaw s a) := by
  funext m
  simp only [sideParityRaw,List.map_map,Function.comp_def]
  congr 1
  funext q
  apply IntegratedWord.eq_of_word_multiplier
  · rfl
  · funext u
    exact mul_left_comm _ _ _

theorem sideParityRaw_square (s : Side) (a : RawSeries) :
    sideParityRaw s (sideParityRaw s a) = a := by
  funext m
  simp only [sideParityRaw,List.map_map,Function.comp_def]
  conv_rhs => rw [← List.map_id (a m)]
  congr 1
  funext q
  apply IntegratedWord.eq_of_word_multiplier
  · rfl
  · funext u
    rcases sideWordSign_cases s q.word with h|h <;> simp [h]

theorem sideParityRaw_star (s : Side) (a : RawSeries) :
    sideParityRaw s (starRaw a) = starRaw (sideParityRaw s.other a) := by
  funext m
  simp only [sideParityRaw,starRaw,List.map_map,Function.comp_def]
  congr 1
  funext q
  apply IntegratedWord.eq_of_word_multiplier
  · rfl
  · funext u
    exact congrArg (fun b : ℤ => (b:ℝ)*q.multiplier (reverseTimes u)) (sideWordSign_adjoint s q.word)

theorem sideParityWord_cast (s : Side) {m n : ℕ} (q : IntegratedWord m) (e : m=n) :
    sideParityWord s (q.cast e) = (sideParityWord s q).cast e := by
  subst n
  rfl

theorem sideParityWord_concat (s : Side) {m n : ℕ} (q : IntegratedWord m) (w : IntegratedWord n) :
    sideParityWord s (concatWord q w) = concatWord (sideParityWord s q) (sideParityWord s w) := by
  apply IntegratedWord.eq_of_word_multiplier
  · rfl
  · funext u
    simp only [sideParityWord,concatWord,sideWordSign_append,Int.cast_mul]
    ring

theorem sideParityRaw_mul (s : Side) (a b : RawSeries) :
    sideParityRaw s (mulRaw a b) = mulRaw (sideParityRaw s a) (sideParityRaw s b) := by
  funext m
  unfold sideParityRaw mulRaw
  simp only [List.map_flatMap,List.map_map,Function.comp_def,List.flatMap_map]
  congr 1
  funext z
  congr 1
  funext q
  congr 1
  funext r
  change sideParityWord s ((concatWord q r).cast _) = (concatWord (sideParityWord s q) (sideParityWord s r)).cast _
  rw [sideParityWord_cast,sideParityWord_concat]

end Novikov.IntegratedWords

namespace Novikov.PathCalculus

@[simp] theorem paritySwap_swap (g : ParityIndex) : paritySwap (paritySwap g)=g := rfl

@[simp] theorem paritySwap_x : paritySwap parityX = parityY := rfl

@[simp] theorem paritySwap_y : paritySwap parityY = parityX := rfl

@[simp] theorem parityIndex_square (g : ParityIndex) : g*g=1 := by
  change Multiplicative.ofAdd (g.toAdd+g.toAdd)=Multiplicative.ofAdd 0
  congr 1
  have h (a : ZMod 2) : a+a=0 := by fin_cases a <;> decide
  exact Prod.ext (h _) (h _)

variable {A : Type*} [Ring A] [StarRing A] [MulSemiringAction ParityIndex A]

abbrev ParityExtension (A : Type*) [Zero A] := SkewMonoidAlgebra A ParityIndex

def parityExtensionStar (f : ParityExtension A) : ParityExtension A :=
  ⟨Finsupp.equivFunOnFinite.symm (fun g => g • star (f.coeff (paritySwap g)))⟩

@[simp] theorem parityExtensionStar_coeff (f : ParityExtension A) (g : ParityIndex) :
    (parityExtensionStar f).coeff g = g • star (f.coeff (paritySwap g)) := by
  change Finsupp.equivFunOnFinite.symm _ g = _
  simp

theorem parityExtensionStar_zero : parityExtensionStar (0 : ParityExtension A)=0 := by ext g; simp

theorem parityExtensionStar_add (a b : ParityExtension A) :
    parityExtensionStar (a+b)=parityExtensionStar a+parityExtensionStar b := by
  ext g
  simp [smul_add]

theorem parityExtensionStar_single (g : ParityIndex) (a : A) :
    parityExtensionStar (SkewMonoidAlgebra.single g a) =
      SkewMonoidAlgebra.single (paritySwap g) (paritySwap g • star a) := by
  classical
  ext j
  simp only [parityExtensionStar_coeff,SkewMonoidAlgebra.coeff_single,Finsupp.single_apply]
  by_cases h : j = paritySwap g
  · subst j
    simp only [paritySwap_swap,ite_true]
  · have h' : g ≠ paritySwap j := by
      intro he
      apply h
      simpa using (congrArg paritySwap he).symm
    simp [h',Ne.symm h]

def ParityStarCompatible : Prop :=
  ∀ (g : ParityIndex) (a : A), star (g • a) = paritySwap g • star a

theorem parityExtensionStar_involutive (h : ParityStarCompatible (A:=A)) :
    Function.Involutive (parityExtensionStar (A:=A)) := by
  intro f
  ext g
  simp only [parityExtensionStar_coeff,paritySwap_swap]
  rw [h (paritySwap g),paritySwap_swap,star_star,← mul_smul,parityIndex_square,one_smul]

theorem parityExtensionStar_mul (h : ParityStarCompatible (A:=A)) (a b : ParityExtension A) :
    parityExtensionStar (a*b)=parityExtensionStar b*parityExtensionStar a := by
  induction a using SkewMonoidAlgebra.induction_on' with
  | add a₁ a₂ ih₁ ih₂ =>
    rw [add_mul,parityExtensionStar_add,ih₁,ih₂,parityExtensionStar_add,mul_add]
  | single g a =>
    induction b using SkewMonoidAlgebra.induction_on' with
    | add b₁ b₂ ih₁ ih₂ =>
      rw [mul_add,parityExtensionStar_add,ih₁,ih₂,parityExtensionStar_add,add_mul]
    | single j b =>
      simp only [SkewMonoidAlgebra.single_mul_single,parityExtensionStar_single,map_mul,
        star_mul,h g,MulSemiringAction.smul_mul,← mul_smul]
      rw [mul_comm (paritySwap g) (paritySwap j)]
      simp [mul_assoc,parityIndex_square]

@[instance_reducible] def parityExtensionStarRing (h : ParityStarCompatible (A:=A)) : StarRing (ParityExtension A) where
  star := parityExtensionStar
  star_involutive := parityExtensionStar_involutive h
  star_mul := parityExtensionStar_mul h
  star_add := parityExtensionStar_add

variable [Algebra ℝ A] [StarModule ℝ A] [SMulCommClass ParityIndex ℝ A]

theorem parityExtensionStarModule (h : ParityStarCompatible (A:=A)) :
    letI := parityExtensionStarRing h
    StarModule ℝ (ParityExtension A) := by
  let inst := parityExtensionStarRing h
  constructor
  intro r f
  change parityExtensionStar (r • f)=r • parityExtensionStar f
  ext g
  simp [star_smul,star_trivial,smul_comm (M:=ParityIndex)]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

section Action

variable {A : Type*} [Ring A]

def parityApply (x y : A →+* A) (g : ParityIndex) : A →+* A :=
  (if g.toAdd.1 = 0 then RingHom.id A else x).comp
    (if g.toAdd.2 = 0 then RingHom.id A else y)

theorem parityApply_pair (x y : A →+* A) (g₁ g₂ : ZMod 2) (a : A) :
    parityApply x y (Multiplicative.ofAdd (g₁,g₂)) a =
      (if g₁ = 0 then RingHom.id A else x) ((if g₂ = 0 then RingHom.id A else y) a) := rfl

@[simp] theorem parityApply_one (x y : A →+* A) (a : A) : parityApply x y 1 a = a := by
  change parityApply x y (Multiplicative.ofAdd (0,0)) a = a
  simp [parityApply]

@[simp] theorem parityApply_x (x y : A →+* A) (a : A) : parityApply x y parityX a = x a := by
  simp [parityApply,parityX]

@[simp] theorem parityApply_y (x y : A →+* A) (a : A) : parityApply x y parityY a = y a := by
  simp [parityApply,parityY]

theorem zmodTwo_cases (a : ZMod 2) : a=0 ∨ a=1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem parityApply_mul (x y : A →+* A) (hx : Function.Involutive x) (hy : Function.Involutive y)
    (hxy : Function.Commute x y) (g j : ParityIndex) (a : A) :
    parityApply x y (g*j) a = parityApply x y g (parityApply x y j a) := by
  rcases g with ⟨g₁,g₂⟩
  rcases j with ⟨j₁,j₂⟩
  change parityApply x y (Multiplicative.ofAdd (g₁+j₁,g₂+j₂)) a =
    parityApply x y (Multiplicative.ofAdd (g₁,g₂)) (parityApply x y (Multiplicative.ofAdd (j₁,j₂)) a)
  have he (a : A) : y (x a) = x (y a) := (hxy a).symm
  simp only [parityApply_pair]
  have h11 : (1:ZMod 2)+1=0 := by decide
  have hx' (a : A) : x (x a)=a := hx a
  have hy' (a : A) : y (y a)=a := hy a
  rcases zmodTwo_cases g₁ with rfl|rfl <;> rcases zmodTwo_cases g₂ with rfl|rfl <;>
    rcases zmodTwo_cases j₁ with rfl|rfl <;> rcases zmodTwo_cases j₂ with rfl|rfl <;>
    simp [hx',hy',he,h11]

@[instance_reducible] def parityAction (x y : A →+* A)
    (hx : Function.Involutive x) (hy : Function.Involutive y) (hxy : Function.Commute x y) :
    MulSemiringAction ParityIndex A where
  smul g a := parityApply x y g a
  one_smul := parityApply_one x y
  mul_smul := parityApply_mul x y hx hy hxy
  smul_zero g := (parityApply x y g).map_zero
  smul_add g := (parityApply x y g).map_add
  smul_one g := (parityApply x y g).map_one
  smul_mul g := (parityApply x y g).map_mul

variable [StarRing A]

theorem parityApply_star (x y : A →+* A)
    (hxy : Function.Commute x y)
    (hsx : ∀ a, star (x a)=y (star a)) (hsy : ∀ a, star (y a)=x (star a))
    (g : ParityIndex) (a : A) :
    star (parityApply x y g a)=parityApply x y (paritySwap g) (star a) := by
  rcases g with ⟨g₁,g₂⟩
  have he (a : A) : y (x a) = x (y a) := (hxy a).symm
  change star (parityApply x y (Multiplicative.ofAdd (g₁,g₂)) a) =
    parityApply x y (Multiplicative.ofAdd (g₂,g₁)) (star a)
  simp only [parityApply_pair]
  rcases zmodTwo_cases g₁ with rfl|rfl <;> rcases zmodTwo_cases g₂ with rfl|rfl <;> simp [hsx,hsy,he]

end Action

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def AdmissibleSeries.sideParity (s : Side) (a : AdmissibleSeries) : AdmissibleSeries :=
  ⟨sideParityRaw s a.1,sideParityRaw_admissible s a.2⟩

def operatorSideParity (s : Side) (a : OperatorAlgebra R τ α p) : OperatorAlgebra R τ α p :=
  ⟨fun x y g => parityProbeSign s x y • a.1 (parityProbeLeft s x) (parityProbeRight s y) g,by
    obtain ⟨b,hb⟩ := a.2
    refine ⟨AdmissibleSeries.sideParity s b,?_⟩
    funext x y g
    change evaluateSeries (R.connection τ) α p (sideParityRaw s b.1) x y g = _
    rw [evaluateSeries_sideParity]
    exact congrArg (parityProbeSign s x y • ·) (congrFun (congrFun
      (congrFun hb (parityProbeLeft s x)) (parityProbeRight s y)) g)⟩

theorem ofSeries_sideParity (s : Side) (a : AdmissibleSeries) :
    ofSeries R τ α p (AdmissibleSeries.sideParity s a) = operatorSideParity s (ofSeries R τ α p a) :=
  Subtype.ext (funext fun x => funext fun y => funext fun g => evaluateSeries_sideParity _ _ _ _ x y g s)

theorem operatorSideParity_add (s : Side) (a b : OperatorAlgebra R τ α p) :
    operatorSideParity s (a+b) = operatorSideParity s a+operatorSideParity s b := by
  apply Subtype.ext
  funext x y g
  exact smul_add _ _ _

theorem operatorSideParity_zero (s : Side) :
    operatorSideParity s (0 : OperatorAlgebra R τ α p)=0 := by
  apply Subtype.ext
  funext x y g
  exact smul_zero _

theorem operatorSideParity_scale (s : Side) (r : ℝ) (a : OperatorAlgebra R τ α p) :
    operatorSideParity s (r • a) = r • operatorSideParity s a := by
  apply Subtype.ext
  funext x y g
  exact smul_comm _ _ _

theorem operatorSideParity_square (s : Side) :
    Function.Involutive (operatorSideParity (R:=R) (τ:=τ) (α:=α) (p:=p) s) := by
  intro a
  obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p a
  rw [← ofSeries_sideParity,← ofSeries_sideParity]
  exact congrArg (ofSeries R τ α p) (Subtype.ext (sideParityRaw_square _ _))

theorem operatorSideParity_comm (s t : Side) :
    Function.Commute (operatorSideParity (R:=R) (τ:=τ) (α:=α) (p:=p) s) (operatorSideParity t) := by
  intro a
  obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p a
  rw [← ofSeries_sideParity,← ofSeries_sideParity,← ofSeries_sideParity,← ofSeries_sideParity]
  exact congrArg (ofSeries R τ α p) (Subtype.ext (sideParityRaw_comm _ _ _))

end Novikov.PathCalculus

namespace Novikov.PathCalculus

section Lift

variable {A : Type*} [Ring A] [Algebra ℝ A]

def parityProductHom (f : A →+* A) : ℝ × A →+* ℝ × A :=
  (RingHom.id ℝ).prodMap f

omit [Algebra ℝ A] in
theorem parityProductHom_involutive (f : A →+* A) (hf : Function.Involutive f) :
    Function.Involutive (parityProductHom f) := fun a => Prod.ext rfl (hf a.2)

omit [Algebra ℝ A] in
theorem parityProductHom_comm (f g : A →+* A) (h : Function.Commute f g) :
    Function.Commute (parityProductHom f) (parityProductHom g) :=
  fun a => Prod.ext rfl (h a.2)

theorem parityProductHom_smul (f : A →+* A) (hf : ∀ (r : ℝ) (a : A), f (r • a)=r • f a)
    (r : ℝ) (a : ℝ × A) :
    parityProductHom f (r • a) = r • parityProductHom f a := Prod.ext rfl (hf r a.2)

theorem parityApply_smul (x y : A →+* A)
    (hx : ∀ (r : ℝ) (a : A), x (r • a)=r • x a) (hy : ∀ (r : ℝ) (a : A), y (r • a)=r • y a)
    (g : ParityIndex) (r : ℝ) (a : A) :
    parityApply x y g (r • a) = r • parityApply x y g a := by
  rcases g with ⟨i,j⟩
  change parityApply x y (Multiplicative.ofAdd (i,j)) (r • a) =
    r • parityApply x y (Multiplicative.ofAdd (i,j)) a
  simp only [parityApply_pair]
  split_ifs <;> simp [hx,hy]

theorem parityAction_smulComm (x y : A →+* A)
    (hx : Function.Involutive x) (hy : Function.Involutive y) (hxy : Function.Commute x y)
    (hx' : ∀ (r : ℝ) (a : A), x (r • a)=r • x a) (hy' : ∀ (r : ℝ) (a : A), y (r • a)=r • y a) :
    letI := parityAction x y hx hy hxy
    SMulCommClass ParityIndex ℝ A := by
  let inst := parityAction x y hx hy hxy
  constructor
  exact parityApply_smul x y hx' hy'

end Lift

section SkewIdeal

open SkewMonoidAlgebra

variable {A : Type*} [Ring A] [MulSemiringAction ParityIndex A]

def parityIdeal (I : Ideal A) (hI : ∀ (g : ParityIndex) (a : A), a ∈ I → g • a ∈ I) :
    Ideal (ParityExtension A) where
  carrier := {f | ∀ g, f.coeff g ∈ I}
  zero_mem' := by intro g; simp
  add_mem' := fun ha hb g => by rw [coeff_add]; exact I.add_mem (ha g) (hb g)
  smul_mem' := by
    classical
    intro a b hb g
    change (a*b).coeff g ∈ I
    rw [coeff_mul]
    exact I.sum_mem fun i _ => I.sum_mem fun j _ => by
      dsimp only
      split_ifs
      · exact I.mul_mem_left _ (hI i _ (hb j))
      · exact I.zero_mem

instance parityIdeal_twoSided (I : Ideal A) [I.IsTwoSided]
    (hI : ∀ (g : ParityIndex) (a : A), a ∈ I → g • a ∈ I) :
    (parityIdeal I hI).IsTwoSided where
  mul_mem_of_left := by
    classical
    intro f a ha g
    change (f*a).coeff g ∈ I
    rw [coeff_mul]
    exact I.sum_mem fun i _ => I.sum_mem fun j _ => by
      dsimp only
      split_ifs
      · exact I.mul_mem_right _ (ha i)
      · exact I.zero_mem

theorem single_mem_parityIdeal (I : Ideal A) (hI : ∀ (g : ParityIndex) (a : A), a ∈ I → g • a ∈ I)
    (g : ParityIndex) {a : A} (ha : a∈I) : single g a ∈ parityIdeal I hI := by
  classical
  intro j
  simp only [coeff_single,Finsupp.single_apply]
  split_ifs
  · exact ha
  · exact I.zero_mem

theorem parityIdeal_product_le (I J K : Ideal A) [J.IsTwoSided]
    (hI : ∀ (g : ParityIndex) (a : A), a ∈ I → g • a ∈ I)
    (hJ : ∀ (g : ParityIndex) (a : A), a ∈ J → g • a ∈ J)
    (hK : ∀ (g : ParityIndex) (a : A), a ∈ K → g • a ∈ K)
    (h : I*J ≤ K) : parityIdeal I hI * parityIdeal J hJ ≤ parityIdeal K hK := by
  classical
  apply Ideal.mul_le.mpr
  intro f hf a ha g
  change (f*a).coeff g ∈ K
  rw [coeff_mul]
  exact K.sum_mem fun i _ => K.sum_mem fun j _ => by
    dsimp only
    split_ifs
    · exact h (Ideal.mul_mem_mul (hf i) (hJ i _ (ha j)))
    · exact K.zero_mem

end SkewIdeal

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def operatorSideParityRing (hc : TestMulCongruence R τ α p) (s : Side) :
    letI := operatorRing hc
    OperatorAlgebra R τ α p →+* OperatorAlgebra R τ α p := by
  letI := operatorRing hc
  exact {
    toFun := operatorSideParity s
    map_one' := by
      rw [← ofSeries_one R τ α p,← ofSeries_sideParity]
      exact congrArg (ofSeries R τ α p) (Subtype.ext (sideParityRaw_one s))
    map_mul' := by
      intro a b
      obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p a
      obtain ⟨b,rfl⟩ := ofSeries_surjective R τ α p b
      rw [← ofSeries_mul hc,← ofSeries_sideParity,← ofSeries_sideParity,← ofSeries_sideParity,← ofSeries_mul hc]
      exact congrArg (ofSeries R τ α p) (Subtype.ext (sideParityRaw_mul _ _ _))
    map_zero' := operatorSideParity_zero s
    map_add' := operatorSideParity_add s }

theorem operatorSideParity_star (hs : TestStarCongruence R τ α p) (s : Side) (a : OperatorAlgebra R τ α p) :
    star (operatorSideParity s a)=operatorSideParity s.other (star a) := by
  obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p a
  rw [← ofSeries_sideParity,← ofSeries_star hs,← ofSeries_star hs,← ofSeries_sideParity]
  apply congrArg (ofSeries R τ α p)
  apply Subtype.ext
  change starRaw (sideParityRaw s a.1)=sideParityRaw s.other (starRaw a.1)
  simpa only [Side.other_other] using (sideParityRaw_star s.other a.1).symm

theorem operatorSideParity_mem_timeIdeal (hc : TestMulCongruence R τ α p)
    (s : Side) (S : Set Side) {a : OperatorAlgebra R τ α p} (ha : a∈timeIdeal hc S) :
    operatorSideParity s a ∈ timeIdeal hc S := by
  obtain ⟨b,hb,rfl⟩ := ha
  exact ⟨AdmissibleSeries.sideParity s b,fun t ht => sideParityRaw_support _ _ _ _ (hb t ht),
    ofSeries_sideParity _ _⟩

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open SkewMonoidAlgebra

section Corner

variable {A : Type*} [Ring A] [MulSemiringAction ParityIndex (ℝ × A)]

def parityCorner {B : Type*} [AddMonoid B] (a : B) : ParityExtension (ℝ × B) := single (1 : ParityIndex) ((0 : ℝ),a)

def outerParity (g : ParityIndex) : ParityExtension (ℝ × A) := single g 1

omit [MulSemiringAction ParityIndex (ℝ × A)] in
theorem parityCorner_add (a b : A) : parityCorner (a+b) = parityCorner a+parityCorner b := by
  unfold parityCorner
  rw [← single_add]
  simp only [Prod.mk_add_mk,zero_add]

omit [MulSemiringAction ParityIndex (ℝ × A)] in
theorem parityCorner_neg (a : A) : parityCorner (-a) = -parityCorner a := by
  unfold parityCorner
  rw [← single_neg]
  simp only [Prod.neg_mk,neg_zero]

omit [MulSemiringAction ParityIndex (ℝ × A)] in
theorem parityCorner_sub (a b : A) : parityCorner (a-b) = parityCorner a-parityCorner b := by
  rw [sub_eq_add_neg,sub_eq_add_neg,parityCorner_add,parityCorner_neg]

theorem parityCorner_mul (a b : A) : parityCorner (a*b) = parityCorner a*parityCorner b := by
  unfold parityCorner
  rw [single_mul_single,one_smul,mul_one]
  simp only [Prod.mk_mul_mk,zero_mul]

theorem outerParity_mul (g j : ParityIndex) :
    (outerParity g : ParityExtension (ℝ × A))*outerParity j = outerParity (g*j) := by
  unfold outerParity
  rw [single_mul_single,MulSemiringAction.smul_one,mul_one]

theorem outerParity_square (g : ParityIndex) : outerParity g*outerParity g = (1:ParityExtension (ℝ × A)) := by
  rw [outerParity_mul,parityIndex_square]
  rfl

theorem outerParity_corner (g : ParityIndex) (a : A) :
    outerParity g*parityCorner a = single g (g • (0,a)) := by
  unfold outerParity parityCorner
  rw [single_mul_single,mul_one,one_mul]

theorem parityCorner_outerParity (g : ParityIndex) (a : A) :
    parityCorner a*outerParity g = single g (0,a) := by
  unfold outerParity parityCorner
  rw [single_mul_single,one_smul,one_mul,mul_one]

theorem parityCorner_star [StarRing A] (a : A) :
    parityExtensionStar (parityCorner a) = parityCorner (star a) := by
  unfold parityCorner
  rw [parityExtensionStar_single,map_one,one_smul]
  simp only [Prod.star_def,star_zero]

theorem outerParity_star [StarRing A] (g : ParityIndex) :
    parityExtensionStar (outerParity g : ParityExtension (ℝ × A)) = outerParity (paritySwap g) := by
  unfold outerParity
  rw [parityExtensionStar_single,star_one,MulSemiringAction.smul_one]

variable [Algebra ℝ A]

omit [MulSemiringAction ParityIndex (ℝ × A)] in
theorem parityCorner_smul (r : ℝ) (a : A) :
    parityCorner (r • a) = r • parityCorner a := by
  unfold parityCorner
  rw [smul_single]
  simp only [Prod.smul_mk,smul_zero]

end Corner

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

abbrev ProjectionOperatorAlgebra (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) :=
  ParityExtension (ℝ × OperatorAlgebra R τ α p)

@[instance_reducible] def projectionOperatorAction (hc : TestMulCongruence R τ α p) :
    letI := operatorRing hc
    MulSemiringAction ParityIndex (ℝ × OperatorAlgebra R τ α p) := by
  letI := operatorRing hc
  exact parityAction (parityProductHom (operatorSideParityRing hc .x))
    (parityProductHom (operatorSideParityRing hc .y))
    (parityProductHom_involutive _ (operatorSideParity_square .x))
    (parityProductHom_involutive _ (operatorSideParity_square .y))
    (parityProductHom_comm _ _ (operatorSideParity_comm .x .y))

theorem projectionOperator_smulComm (hc : TestMulCongruence R τ α p) :
    letI := operatorRing hc
    letI := operatorRealAlgebra hc
    letI := projectionOperatorAction hc
    SMulCommClass ParityIndex ℝ (ℝ × OperatorAlgebra R τ α p) := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  exact parityAction_smulComm _ _ (parityProductHom_involutive _ (operatorSideParity_square .x))
    (parityProductHom_involutive _ (operatorSideParity_square .y))
    (parityProductHom_comm _ _ (operatorSideParity_comm .x .y))
    (parityProductHom_smul _ (operatorSideParity_scale .x))
    (parityProductHom_smul _ (operatorSideParity_scale .y))

theorem projectionOperator_starCompatible (hc : TestMulCongruence R τ α p) (hs : TestStarCongruence R τ α p) :
    letI := operatorRing hc
    letI := operatorStarRing hc hs
    letI := projectionOperatorAction hc
    ParityStarCompatible (A:=ℝ × OperatorAlgebra R τ α p) := by
  let instRing := operatorRing hc
  let instStar := operatorStarRing hc hs
  exact parityApply_star _ _ (parityProductHom_comm _ _ (operatorSideParity_comm .x .y))
    (fun a => Prod.ext rfl (operatorSideParity_star hs .x a.2))
    (fun a => Prod.ext rfl (operatorSideParity_star hs .y a.2))

theorem projectionOperator_starModule (hc : TestMulCongruence R τ α p) (hs : TestStarCongruence R τ α p) :
    letI := operatorRing hc
    letI := operatorRealAlgebra hc
    letI := operatorStarRing hc hs
    StarModule ℝ (OperatorAlgebra R τ α p) := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let instStar := operatorStarRing hc hs
  constructor
  intro r a
  obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p a
  have hr : star r = r := star_trivial r
  rw [hr,← ofSeries_smul,← ofSeries_star hs,← ofSeries_star hs,← ofSeries_smul]
  apply congrArg (ofSeries R τ α p)
  apply Subtype.ext
  funext m
  simp only [AdmissibleSeries.smul,AdmissibleSeries.star,starRaw,smulRaw,List.map_map,Function.comp_def]
  rfl

end Novikov.PathCalculus

namespace Novikov.IntegratedWords

open Novikov.PathCalculus

theorem sideWordSign_total (w : OperatorWord) :
    (sideWordSign .x w : ℝ)*(sideWordSign .y w : ℝ)=operatorWordSign w := by
  induction w with
  | nil => simp [sideWordSign,operatorWordSign]
  | cons a w ih =>
    have he : (sideLetterSign .x a : ℝ)*(sideLetterSign .y a : ℝ)=operatorSign a := by
      rcases a with ⟨k,s⟩
      cases k <;> cases s <;> norm_num [sideLetterSign,operatorSign]
    simp only [sideWordSign,operatorWordSign,List.map_cons,List.prod_cons,Int.cast_mul] at *
    rw [mul_mul_mul_comm,he,ih]

theorem rawSideParity_total (a : RawSeries) :
    sideParityRaw .x (sideParityRaw .y a) = parityRaw a := by
  funext m
  simp only [sideParityRaw,parityRaw,List.map_map,Function.comp_def]
  congr 1
  funext q
  apply IntegratedWord.eq_of_word_multiplier
  · rfl
  · funext u
    change (sideWordSign .x q.word : ℝ)*((sideWordSign .y q.word : ℝ)*q.multiplier u) =
      operatorWordSign q.word*q.multiplier u
    rw [← mul_assoc,sideWordSign_total]

end Novikov.IntegratedWords

namespace Novikov.PathCalculus

open IntegratedWords

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

instance projectionIdeal_prod_twoSided {B C : Type*} [Ring B] [Ring C]
    (I : Ideal B) (J : Ideal C) [I.IsTwoSided] [J.IsTwoSided] : (I.prod J).IsTwoSided := by
  constructor
  intro a b ha
  obtain ⟨ha₁,ha₂⟩ := (Ideal.mem_prod I J).mp ha
  exact (Ideal.mem_prod I J).mpr ⟨I.mul_mem_right b.1 ha₁,J.mul_mem_right b.2 ha₂⟩

theorem projectionOperator_productIdeal_invariant (hc : TestMulCongruence R τ α p) (S : Set Side) :
    letI := operatorRing hc
    letI := projectionOperatorAction hc
    ∀ (g : ParityIndex) (a : ℝ × OperatorAlgebra R τ α p),
      a∈(⊥ : Ideal ℝ).prod (timeIdeal hc S) → g • a∈(⊥ : Ideal ℝ).prod (timeIdeal hc S) := by
  let instRing := operatorRing hc
  let instAction := projectionOperatorAction hc
  intro g a ha
  rw [Ideal.mem_prod] at ha ⊢
  rcases g with ⟨i,j⟩
  change (parityApply _ _ (Multiplicative.ofAdd (i,j)) a).1 ∈ (⊥ : Ideal ℝ) ∧
    (parityApply _ _ (Multiplicative.ofAdd (i,j)) a).2 ∈ timeIdeal hc S
  simp only [parityApply_pair]
  split_ifs
  · exact ha
  · exact ⟨ha.1,operatorSideParity_mem_timeIdeal hc .y S ha.2⟩
  · exact ⟨ha.1,operatorSideParity_mem_timeIdeal hc .x S ha.2⟩
  · exact ⟨ha.1,operatorSideParity_mem_timeIdeal hc .x S
      (operatorSideParity_mem_timeIdeal hc .y S ha.2)⟩

def projectionOperatorIdeal (hc : TestMulCongruence R τ α p) (S : Set Side) :
    letI := operatorRing hc
    letI := projectionOperatorAction hc
    Ideal (ProjectionOperatorAlgebra R τ α p) := by
  letI := operatorRing hc
  letI := projectionOperatorAction hc
  exact parityIdeal ((⊥ : Ideal ℝ).prod (timeIdeal hc S)) (projectionOperator_productIdeal_invariant hc S)

instance projectionOperatorIdeal_isTwoSided (hc : TestMulCongruence R τ α p) (S : Set Side) :
    letI := operatorRing hc
    letI := projectionOperatorAction hc
    (projectionOperatorIdeal hc S).IsTwoSided := by
  let instRing := operatorRing hc
  let instAction := projectionOperatorAction hc
  let instI := timeIdeal_isTwoSided hc S
  let instP := projectionIdeal_prod_twoSided (⊥ : Ideal ℝ) (timeIdeal hc S)
  exact parityIdeal_twoSided ((⊥ : Ideal ℝ).prod (timeIdeal hc S))
    (projectionOperator_productIdeal_invariant hc S)

theorem parityCorner_mem_projectionOperatorIdeal (hc : TestMulCongruence R τ α p) (S : Set Side)
    {a : OperatorAlgebra R τ α p} (ha : a∈timeIdeal hc S) :
    letI := operatorRing hc
    letI := projectionOperatorAction hc
    parityCorner a ∈ projectionOperatorIdeal hc S := by
  let instRing := operatorRing hc
  let instAction := projectionOperatorAction hc
  have he : ((0,a) : ℝ × OperatorAlgebra R τ α p) ∈ (⊥ : Ideal ℝ).prod (timeIdeal hc S) :=
    (Ideal.mem_prod _ _).mpr ⟨Ideal.zero_mem _,ha⟩
  exact single_mem_parityIdeal _ _ 1 he

theorem projectionOperatorIdeal_star_mem (hc : TestMulCongruence R τ α p) (hs : TestStarCongruence R τ α p)
    (s : Side) {a : ProjectionOperatorAlgebra R τ α p} (ha : a∈projectionOperatorIdeal hc {s}) :
    letI := operatorRing hc
    letI := operatorStarRing hc hs
    letI := projectionOperatorAction hc
    parityExtensionStar a∈projectionOperatorIdeal hc {s.other} := by
  let instRing := operatorRing hc
  let instStar := operatorStarRing hc hs
  let instAction := projectionOperatorAction hc
  change ∀ g : ParityIndex, (parityExtensionStar a).coeff g∈(⊥ : Ideal ℝ).prod (timeIdeal hc {s.other})
  intro g
  rw [parityExtensionStar_coeff]
  apply projectionOperator_productIdeal_invariant hc _
  exact ⟨by simpa [Ideal.mem_bot] using (ha (paritySwap g)).1,
    timeIdeal_star_mem hc hs s (ha (paritySwap g)).2⟩

theorem projectionOperatorIdeal_star_iff (hc : TestMulCongruence R τ α p) (hs : TestStarCongruence R τ α p)
    (a : ProjectionOperatorAlgebra R τ α p) :
    letI := operatorRing hc
    letI := operatorStarRing hc hs
    letI := projectionOperatorAction hc
    parityExtensionStar a∈projectionOperatorIdeal hc {.x} ↔ a∈projectionOperatorIdeal hc {.y} := by
  let instRing := operatorRing hc
  let instStar := operatorStarRing hc hs
  let instAction := projectionOperatorAction hc
  constructor
  · intro h
    have h' := projectionOperatorIdeal_star_mem hc hs .x h
    rw [parityExtensionStar_involutive (projectionOperator_starCompatible hc hs) a] at h'
    exact h'
  · exact projectionOperatorIdeal_star_mem hc hs .y

theorem projectionOperatorIdeal_both (hc : TestMulCongruence R τ α p) :
    letI := operatorRing hc
    letI := projectionOperatorAction hc
    projectionIdeal (projectionOperatorIdeal hc {.x}) (projectionOperatorIdeal hc {.y}) ≤
      projectionOperatorIdeal hc Set.univ := by
  let instRing := operatorRing hc
  let instAction := projectionOperatorAction hc
  let I := (⊥ : Ideal ℝ).prod (timeIdeal hc {.x})
  let J := (⊥ : Ideal ℝ).prod (timeIdeal hc {.y})
  let K := (⊥ : Ideal ℝ).prod (timeIdeal hc Set.univ)
  let instX := timeIdeal_isTwoSided hc ({.x} : Set Side)
  let instY := timeIdeal_isTwoSided hc ({.y} : Set Side)
  let instI : I.IsTwoSided := projectionIdeal_prod_twoSided (⊥ : Ideal ℝ) (timeIdeal hc {.x})
  let instJ : J.IsTwoSided := projectionIdeal_prod_twoSided (⊥ : Ideal ℝ) (timeIdeal hc {.y})
  have hx : I*J≤K := by
    apply Ideal.mul_le.mpr
    intro a ha b hb
    have ha0 : a.1 = 0 := Ideal.mem_bot.mp ((Ideal.mem_prod _ _).mp ha).1
    exact (Ideal.mem_prod _ _).mpr ⟨Ideal.mem_bot.mpr (show a.1*b.1=0 by rw [ha0,zero_mul]),
      projectionIdeal_le_both hc (Submodule.mem_sup_left
        (Ideal.mul_mem_mul ((Ideal.mem_prod _ _).mp ha).2 ((Ideal.mem_prod _ _).mp hb).2))⟩
  have hy : J*I≤K := by
    apply Ideal.mul_le.mpr
    intro a ha b hb
    have ha0 : a.1 = 0 := Ideal.mem_bot.mp ((Ideal.mem_prod _ _).mp ha).1
    exact (Ideal.mem_prod _ _).mpr ⟨Ideal.mem_bot.mpr (show a.1*b.1=0 by rw [ha0,zero_mul]),
      projectionIdeal_le_both hc (Submodule.mem_sup_right
        (Ideal.mul_mem_mul ((Ideal.mem_prod _ _).mp ha).2 ((Ideal.mem_prod _ _).mp hb).2))⟩
  exact sup_le (parityIdeal_product_le I J K _ _ _ hx) (parityIdeal_product_le J I K _ _ _ hy)

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def rightParityInput (g : ParityIndex) (x : ChartTestValue G) : ChartTestValue G :=
  if g.toAdd.1 = 0 then x else x.parity

def evaluateParityOperator (f : ProjectionOperatorAlgebra R τ α p)
    (x y : ChartTestValue G) (t : G) : A :=
  ∑ g : ParityIndex,
    let x' := rightParityInput g x
    let c := f.coeff g
    rightParityOutput g y •
      (c.2.1 x' y t+c.1 •
        (identityTestValue x' y t-evaluateSeries (R.connection τ) α p oneRaw x' y t))

theorem evaluateParityOperator_timeRepresentative (hc : TestMulCongruence R τ α p)
    {f : ProjectionOperatorAlgebra R τ α p} (hf : letI := operatorRing hc; letI := projectionOperatorAction hc;
      f∈projectionOperatorIdeal hc Set.univ) :
    ∃ a : ParityIndex → AdmissibleSeries, (∀ g s, HasSideSupport (a g).1 s 2) ∧
      ∀ x y : ChartTestValue G, ∀ t : G,
        evaluateParityOperator f x y t =
          ∑ g : ParityIndex, rightParityOutput g y •
            evaluateSeries (R.connection τ) α p (a g).1 (rightParityInput g x) y t := by
  let instRing := operatorRing hc
  let instAction := projectionOperatorAction hc
  have h (g : ParityIndex) : (f.coeff g).1=0 ∧
      ∃ a : AdmissibleSeries, (∀ s, HasSideSupport a.1 s 2) ∧ ofSeries R τ α p a=(f.coeff g).2 := by
    have hg : (f.coeff g).1∈(⊥ : Ideal ℝ) ∧ (f.coeff g).2∈timeIdeal hc Set.univ := hf g
    obtain ⟨a,ha,he⟩ := hg.2
    exact ⟨Ideal.mem_bot.mp hg.1,a,fun s => ha s (Set.mem_univ _),he⟩
  choose a ha he using fun g => (h g).2
  refine ⟨a,ha,?_⟩
  intro x y t
  unfold evaluateParityOperator
  apply Finset.sum_congr rfl
  intro g _
  dsimp only
  rw [(h g).1,zero_smul,add_zero,← he g]
  rfl

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords SkewMonoidAlgebra

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem evaluateParityOperator_single (a : OperatorAlgebra R τ α p) (g : ParityIndex)
    (x y : ChartTestValue G) (t : G) :
    evaluateParityOperator (single g (0,a)) x y t =
      rightParityOutput g y • a.1 (rightParityInput g x) y t := by
  classical
  unfold evaluateParityOperator
  rw [Finset.sum_eq_single g]
  · simp [coeff_single]
  · intro j _ hj
    simp [coeff_single,Ne.symm hj]
  · simp

theorem evaluateParityOperator_corner (a : OperatorAlgebra R τ α p)
    (x y : ChartTestValue G) (t : G) : evaluateParityOperator (parityCorner a) x y t=a.1 x y t := by
  rw [parityCorner,evaluateParityOperator_single]
  simp [rightParityInput,rightParityOutput]

theorem evaluateParityOperator_smul (f : ProjectionOperatorAlgebra R τ α p) (r : ℝ)
    (x y : ChartTestValue G) (t : G) :
    evaluateParityOperator (r • f) x y t=r • evaluateParityOperator f x y t := by
  unfold evaluateParityOperator
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  let x' := rightParityInput g x
  let c := f.coeff g
  let v := identityTestValue x' y t-evaluateSeries (R.connection τ) α p oneRaw x' y t
  let w := c.2.1 x' y t
  change rightParityOutput g y • (r • w+(r*c.1) • v) =
    r • (rightParityOutput g y • (w+c.1 • v))
  module

end Novikov.PathCalculus

namespace Novikov.PathCalculus

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

@[instance_reducible] def projectionOperatorRing (hc : TestMulCongruence R τ α p) :
    Ring (ProjectionOperatorAlgebra R τ α p) := by
  letI := operatorRing hc
  letI := projectionOperatorAction hc
  infer_instance

@[instance_reducible] def projectionOperatorAlgebra (hc : TestMulCongruence R τ α p) :
    letI := projectionOperatorRing hc
    Algebra ℝ (ProjectionOperatorAlgebra R τ α p) := by
  letI := operatorRing hc
  letI := operatorRealAlgebra hc
  letI := projectionOperatorAction hc
  letI := projectionOperator_smulComm hc
  infer_instance

@[instance_reducible] def projectionOperatorStar (hc : TestMulCongruence R τ α p)
    (hs : TestStarCongruence R τ α p) :
    letI := projectionOperatorRing hc
    StarRing (ProjectionOperatorAlgebra R τ α p) := by
  letI := operatorRing hc
  letI := operatorStarRing hc hs
  letI := projectionOperatorAction hc
  exact parityExtensionStarRing (projectionOperator_starCompatible hc hs)

theorem projectionOperatorStarModule (hc : TestMulCongruence R τ α p) (hs : TestStarCongruence R τ α p) :
    letI := projectionOperatorRing hc
    letI := projectionOperatorAlgebra hc
    letI := projectionOperatorStar hc hs
    StarModule ℝ (ProjectionOperatorAlgebra R τ α p) := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let instStar := operatorStarRing hc hs
  let instStarModule := projectionOperator_starModule hc hs
  let instAction := projectionOperatorAction hc
  let instSMulComm := projectionOperator_smulComm hc
  let instStarProd : StarModule ℝ (ℝ × OperatorAlgebra R τ α p) :=
    ⟨fun r a => Prod.ext (star_smul _ _) (star_smul _ _)⟩
  exact parityExtensionStarModule (projectionOperator_starCompatible hc hs)

end Novikov.PathCalculus

namespace Novikov.PathCalculus

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

theorem mem_projectionOperatorIdeal (hc : TestMulCongruence R τ α p) (S : Set Side)
    (f : ProjectionOperatorAlgebra R τ α p) :
    letI := projectionOperatorRing hc
    f∈projectionOperatorIdeal hc S ↔
      ∀ g : ParityIndex, (f.coeff g).1=0 ∧ (f.coeff g).2∈timeIdeal hc S := by
  constructor
  · intro h g
    exact ⟨Ideal.mem_bot.mp (h g).1,(h g).2⟩
  · intro h g
    exact ⟨Ideal.mem_bot.mpr (h g).1,(h g).2⟩

end Novikov.PathCalculus
