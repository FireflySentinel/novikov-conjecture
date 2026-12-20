module

public import Novikov.FormalDerivativeWords
public import Novikov.PathNoDifferentialConvergence

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.Formal Novikov.Formal.Ser Novikov.PathCalculus

def NoDifferentialSeries (s : RawSeries) : Prop :=
  ∀ m q, q ∈ s m → noDifferentialWord q.word

theorem noDifferential_of_exceptionZero (w : OperatorWord) (h : wordExceptions w=0) : noDifferentialWord w := by
  intro a ha hD
  induction w with
  | nil => simp at ha
  | cons b w ih =>
    change b.kind.exceptional+wordExceptions w=0 at h
    rcases List.mem_cons.mp ha with rfl|ha
    · simp [hD,OperatorKind.exceptional] at h
    · exact ih (by omega) ha

theorem Achi_noDifferential (a : Ser) (ha : SeriesBound a 2) : NoDifferentialSeries (Achi a ha) := by
  intro m q hq
  obtain ⟨u,hu,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact noDifferential_of_exceptionZero r.1.2 (substitute_spec _ _ r.property).2.2.1

theorem NoDifferentialSeries.sum {a b : RawSeries} (ha : NoDifferentialSeries a) (hb : NoDifferentialSeries b) :
    NoDifferentialSeries (sumRaw a b) := by
  intro m q hq
  rcases List.mem_append.mp hq with hq|hq
  · exact ha m q hq
  · exact hb m q hq

theorem NoDifferentialSeries.neg {a : RawSeries} (ha : NoDifferentialSeries a) :
    NoDifferentialSeries (negRaw a) := by
  intro m q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact ha m r hr

theorem IntegratedWord.cast_word {m n : ℕ} (h : m=n) (q : IntegratedWord m) :
    (q.cast h).word = q.word := by subst n; rfl

theorem noDifferential_append {a b : OperatorWord} (ha : noDifferentialWord a) (hb : noDifferentialWord b) :
    noDifferentialWord (a++b) := by
  intro q hq
  rcases List.mem_append.mp hq with hq|hq
  · exact ha q hq
  · exact hb q hq

theorem NoDifferentialSeries.mul {a b : RawSeries} (ha : NoDifferentialSeries a) (hb : NoDifferentialSeries b) :
    NoDifferentialSeries (mulRaw a b) := by
  intro m q hq
  obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
  rw [IntegratedWord.cast_word]
  exact noDifferential_append (ha _ r hr) (hb _ s hs)

theorem NoDifferentialSeries.productError {a b : RawSeries} (ha : NoDifferentialSeries a) (hb : NoDifferentialSeries b) :
    NoDifferentialSeries (productErrors a b) := by
  intro m q hq
  obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
  rw [IntegratedWord.cast_word]
  exact noDifferential_append (ha _ r hr) (hb _ s hs)

theorem NoDifferentialSeries.split {a : RawSeries} (ha : NoDifferentialSeries a) (s : Side) :
    NoDifferentialSeries (splitSeries a s) := by
  intro m q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact ha _ r hr

theorem replacement_noDifferential (a : OperatorLetter) (b : ℝ×OperatorLetter) (hb : b∈replacement a) :
    b.2.kind ≠ .D := by
  rcases a with ⟨k,s⟩; cases k <;> simp [replacement] at hb <;> subst b <;> cases s <;> decide

theorem replacements_noDifferential (w : OperatorWord) (hw : noDifferentialWord w)
    (b : ℝ×OperatorWord) (hb : b∈replacements w) : noDifferentialWord b.2 := by
  induction w generalizing b with
  | nil => simp [replacements] at hb
  | cons a w ih =>
    rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact replacement_noDifferential a q hq
      · exact hw r (by simp [hr])
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact hw r (by simp)
      · exact ih (fun r hr => hw r (by simp [hr])) q hq r hr

theorem NoDifferentialSeries.derivativeError {a : RawSeries} (ha : NoDifferentialSeries a) :
    NoDifferentialSeries (derivativeErrors a) := by
  intro m q hq
  obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
  exact replacements_noDifferential r.word (ha _ r hr) s.1 s.property

theorem signedReplacements_noDifferential (r : OperatorLetter→List (ℝ×OperatorWord))
    (hr : ∀ a q,q∈r a → noDifferentialWord q.2) (w : OperatorWord) (hw : noDifferentialWord w)
    (q : ℝ×OperatorWord) (hq : q∈signedReplacements r w) :
    noDifferentialWord q.2 := by
  induction w generalizing q with
  | nil => simp [signedReplacements] at hq
  | cons a w ih =>
    rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
      exact noDifferential_append (hr a b hb) (fun r hr => hw r (by simp [hr]))
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
      intro r hr'
      rcases List.mem_cons.mp hr' with rfl|hr'
      · exact hw r (by simp)
      · exact ih (fun r hr => hw r (by simp [hr])) b hb r hr'

theorem d0Replacement_noDifferential (a : OperatorLetter) (q : ℝ×OperatorWord) (hq : q∈d0Replacement a) :
    noDifferentialWord q.2 := by
  rcases a with ⟨k,s⟩
  cases k <;> simp [d0Replacement] at hq <;> rcases hq with rfl|rfl|rfl|rfl <;>
    simp [noDifferentialWord]

theorem d1Replacement_noDifferential (a : OperatorLetter) (q : ℝ×OperatorWord) (hq : q∈d1Replacement a) :
    noDifferentialWord q.2 := by
  rcases a with ⟨k,s⟩
  cases k <;> simp [d1Replacement] at hq
  subst q
  simp [noDifferentialWord]

theorem NoDifferentialSeries.d0Derivative {a : RawSeries} (ha : NoDifferentialSeries a) :
    NoDifferentialSeries (d0DerivativeRaw a) := by
  intro m q hq
  obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
  exact signedReplacements_noDifferential _ d0Replacement_noDifferential r.word (ha _ r hr) s.1 s.property

theorem NoDifferentialSeries.d1Derivative {a : RawSeries} (ha : NoDifferentialSeries a) :
    NoDifferentialSeries (d1DerivativeRaw a) := by
  intro m q hq
  obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
  exact signedReplacements_noDifferential _ d1Replacement_noDifferential r.word (ha _ r hr) s.1 s.property

end Novikov.IntegratedWords

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem actual_Achi_productError (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G)
    (a b : Ser) (ha : SeriesBound a 2) (hb : SeriesBound b 2) (hab : SeriesBound (a*b) 2) :
    evaluateSeries (R.connection τ) α p (mulRaw (Achi a ha) (Achi b hb)) x y h -
      evaluateSeries (R.connection τ) α p (Achi (a*b) hab) x y h =
      evaluateSeries (R.connection τ) α p (productErrors (Achi a ha) (Achi b hb)) x y h := by
  let C := R.connection τ
  have hd₁ := (Achi_noDifferential a ha).mul (Achi_noDifferential b hb)
  have hd₂ := (Achi_noDifferential a ha).productError (Achi_noDifferential b hb)
  have hd₃ := Achi_noDifferential (a*b) hab
  let S₁ : AdmissibleSeries := ⟨_,mulRaw_admissible (Achi_admissible a ha) (Achi_admissible b hb)⟩
  let S₂ : AdmissibleSeries := ⟨_,(productErrors_certificate _ _ (Achi_controlled a ha) (Achi_controlled b hb)).admissible⟩
  let S₃ : AdmissibleSeries := ⟨_,Achi_admissible (a*b) hab⟩
  have he := evaluateSeries_productError C α p x y h a b ha hb hab
    (regular_noDifferential_series_integrable R τ α p x y h S₁ hd₁)
    (regular_noDifferential_series_integrable R τ α p x y h S₂ hd₂)
    (regular_noDifferential_series_integrable R τ α p x y h S₃ hd₃)
    (regular_noDifferential_series_summable R τ α p x y h S₁ hd₁)
    (regular_noDifferential_series_summable R τ α p x y h S₂ hd₂)
  change evaluateSeries C α p _ x y h - evaluateSeries C α p _ x y h = _
  rw [← he]
  abel

theorem actual_Achi_derivativeCoefficients (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G)
    (a : Ser) (ha : SeriesBound a 2) (hD : SeriesBound (D a) 2) :
    evaluateSeries (R.connection τ) α p (sumRaw (d0DerivativeRaw (Achi a ha)) (d1DerivativeRaw (Achi a ha))) x y h =
      evaluateSeries (R.connection τ) α p (Achi (D a) hD) x y h := by
  let S : AdmissibleSeries := ⟨_,sumRaw_admissible
    (d0DerivativeRaw_certificate _ (Achi_controlled a ha)).admissible
    (d1DerivativeRaw_certificate _ (Achi_controlled a ha)).admissible⟩
  let T : AdmissibleSeries := ⟨_,Achi_admissible (D a) hD⟩
  have hs := (Achi_noDifferential a ha).d0Derivative.sum (Achi_noDifferential a ha).d1Derivative
  exact evaluateSeries_coeff_eq _ α p x y h _ _ (fun m u _ => coeffEval_Achi_derivative a ha hD m u)
    (regular_noDifferential_series_integrable R τ α p x y h S hs)
    (regular_noDifferential_series_integrable R τ α p x y h T (Achi_noDifferential _ hD))

end Novikov.PathCalculus

namespace Novikov.IntegratedWords

open Novikov.Formal Novikov.Formal.Ser Novikov.PathCalculus

def derivativeRepresentative (s : RawSeries) : RawSeries :=
  sumRaw (sumRaw (d0DerivativeRaw s) (d1DerivativeRaw s)) (derivativeErrors s)

theorem derivativeRepresentative_admissible (s : RawSeries) (hs : Controlled s) : IsAdmissible (derivativeRepresentative s) :=
  sumRaw_admissible (sumRaw_admissible (d0DerivativeRaw_certificate s hs).admissible
    (d1DerivativeRaw_certificate s hs).admissible) (derivativeErrors_certificate s hs).admissible

theorem derivativeRepresentative_noDifferential {s : RawSeries} (hs : NoDifferentialSeries s) :
    NoDifferentialSeries (derivativeRepresentative s) :=
  hs.d0Derivative.sum hs.d1Derivative |>.sum hs.derivativeError

def squareRepresentative : RawSeries :=
  sumRaw (Achi oo bound_const_oo) (sumRaw (derivativeRepresentative AW.1) (mulRaw AW.1 AW.1))

def contractionRepresentative : RawSeries :=
  sumRaw (derivativeRepresentative Ak.1) (sumRaw (mulRaw AW.1 Ak.1) (mulRaw Ak.1 AW.1))

theorem squareRepresentative_admissible : IsAdmissible squareRepresentative :=
  sumRaw_admissible (Achi_admissible _ _) (sumRaw_admissible (derivativeRepresentative_admissible _ AW_controlled)
    (mulRaw_admissible AW.2 AW.2))

theorem contractionRepresentative_admissible : IsAdmissible contractionRepresentative :=
  sumRaw_admissible (derivativeRepresentative_admissible _ Ak_controlled)
    (sumRaw_admissible (mulRaw_admissible AW.2 Ak.2) (mulRaw_admissible Ak.2 AW.2))

theorem AW_noDifferential : NoDifferentialSeries AW.1 := Achi_noDifferential W (SeriesBound_weaken W_bound (by decide))
theorem Ak_noDifferential : NoDifferentialSeries Ak.1 := Achi_noDifferential k (SeriesBound_weaken k_bound (by decide))

theorem squareRepresentative_noDifferential : NoDifferentialSeries squareRepresentative :=
  (Achi_noDifferential _ _).sum ((derivativeRepresentative_noDifferential AW_noDifferential).sum (AW_noDifferential.mul AW_noDifferential))

theorem contractionRepresentative_noDifferential : NoDifferentialSeries contractionRepresentative :=
  (derivativeRepresentative_noDifferential Ak_noDifferential).sum
    ((AW_noDifferential.mul Ak_noDifferential).sum (Ak_noDifferential.mul AW_noDifferential))

theorem squareError_noDifferential (s : Side) : NoDifferentialSeries (squareError s) :=
  (AW_noDifferential.derivativeError.split s).sum ((AW_noDifferential.productError AW_noDifferential).split s)

theorem contractionError_noDifferential (s : Side) : NoDifferentialSeries (contractionError s) :=
  ((Ak_noDifferential.derivativeError.split s).sum ((AW_noDifferential.productError Ak_noDifferential).split s)).sum
    ((Ak_noDifferential.productError AW_noDifferential).split s)

theorem coeffEval_squareRepresentative (m : ℕ) (u : Times m) :
    coeffEval (squareRepresentative m) u = coeffEval (sumRaw (squareError .x) (squareError .y) m) u := by
  unfold squareRepresentative derivativeRepresentative squareError
  simp only [sumRaw,coeffEval_append]
  have hsplitD := coeffEval_split (derivativeErrors AW.1 m) u
  have hsplitP := coeffEval_split (productErrors AW.1 AW.1 m) u
  have hd := coeffEval_Achi_derivative W (SeriesBound_weaken W_bound (by decide)) DW_bound m u
  have hp := coeffEval_Achi_product W W (SeriesBound_weaken W_bound (by decide))
    (SeriesBound_weaken W_bound (by decide)) W_mul_W_bound m u
  have hf := coeffEval_square_formal m u
  change coeffEval ((d0DerivativeRaw AW.1 m)++(d1DerivativeRaw AW.1 m)) u = coeffEval (ADW.1 m) u at hd
  rw [coeffEval_append] at hd
  change coeffEval (mulRaw AW.1 AW.1 m) u - coeffEval (productErrors AW.1 AW.1 m) u = coeffEval (AW_mulW.1 m) u at hp
  change coeffEval (derivativeErrors AW.1 m) u =
    coeffEval (splitSeries (derivativeErrors AW.1) .x m) u+coeffEval (splitSeries (derivativeErrors AW.1) .y m) u at hsplitD
  change coeffEval (productErrors AW.1 AW.1 m) u =
    coeffEval (splitSeries (productErrors AW.1 AW.1) .x m) u+coeffEval (splitSeries (productErrors AW.1 AW.1) .y m) u at hsplitP
  rw [hd,sub_eq_iff_eq_add.mp hp,hsplitD,hsplitP]
  linear_combination (norm := abel) hf

theorem coeffEval_contractionRepresentative (m : ℕ) (u : Times m) :
    coeffEval (contractionRepresentative m) u =
      coeffEval (sumRaw (Achi 1 (SeriesBound_weaken bound_const_one (by decide)))
        (sumRaw (contractionError .x) (contractionError .y)) m) u := by
  unfold contractionRepresentative derivativeRepresentative contractionError
  simp only [sumRaw,coeffEval_append]
  have hsplitD := coeffEval_split (derivativeErrors Ak.1 m) u
  have hsplitP := coeffEval_split (productErrors AW.1 Ak.1 m) u
  have hsplitQ := coeffEval_split (productErrors Ak.1 AW.1 m) u
  have hd := coeffEval_Achi_derivative k (SeriesBound_weaken k_bound (by decide)) (SeriesBound_weaken Dk_bound (by decide)) m u
  have hp := coeffEval_Achi_product W k (SeriesBound_weaken W_bound (by decide))
    (SeriesBound_weaken k_bound (by decide)) (SeriesBound_weaken W_mul_k_bound (by decide)) m u
  have hq := coeffEval_Achi_product k W (SeriesBound_weaken k_bound (by decide))
    (SeriesBound_weaken W_bound (by decide)) (SeriesBound_weaken k_mul_W_bound (by decide)) m u
  have hf := coeffEval_contraction_formal m u
  change coeffEval ((d0DerivativeRaw Ak.1 m)++(d1DerivativeRaw Ak.1 m)) u = coeffEval (ADk.1 m) u at hd
  rw [coeffEval_append] at hd
  change coeffEval (mulRaw AW.1 Ak.1 m) u - coeffEval (productErrors AW.1 Ak.1 m) u = coeffEval (AW_mulk.1 m) u at hp
  change coeffEval (mulRaw Ak.1 AW.1 m) u - coeffEval (productErrors Ak.1 AW.1 m) u = coeffEval (Ak_mulW.1 m) u at hq
  change coeffEval (derivativeErrors Ak.1 m) u =
    coeffEval (splitSeries (derivativeErrors Ak.1) .x m) u+coeffEval (splitSeries (derivativeErrors Ak.1) .y m) u at hsplitD
  change coeffEval (productErrors AW.1 Ak.1 m) u =
    coeffEval (splitSeries (productErrors AW.1 Ak.1) .x m) u+coeffEval (splitSeries (productErrors AW.1 Ak.1) .y m) u at hsplitP
  change coeffEval (productErrors Ak.1 AW.1 m) u =
    coeffEval (splitSeries (productErrors Ak.1 AW.1) .x m) u+coeffEval (splitSeries (productErrors Ak.1 AW.1) .y m) u at hsplitQ
  rw [hd,sub_eq_iff_eq_add.mp hp,sub_eq_iff_eq_add.mp hq,hsplitD,hsplitP,hsplitQ]
  linear_combination (norm := abel) hf

end Novikov.IntegratedWords

namespace Novikov.PathCalculus

open Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem evaluate_squareRepresentative (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection τ) α p squareRepresentative x y h =
      evaluateSeries (R.connection τ) α p (sumRaw (squareError .x) (squareError .y)) x y h := by
  let S : AdmissibleSeries := ⟨_,squareRepresentative_admissible⟩
  let T : AdmissibleSeries := ⟨_,sumRaw_admissible (squareError_representative .x).1 (squareError_representative .y).1⟩
  exact evaluateSeries_coeff_eq _ α p x y h _ _ (fun m u _ => coeffEval_squareRepresentative m u)
    (regular_noDifferential_series_integrable R τ α p x y h S squareRepresentative_noDifferential)
    (regular_noDifferential_series_integrable R τ α p x y h T ((squareError_noDifferential .x).sum (squareError_noDifferential .y)))

theorem evaluate_contractionRepresentative (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection τ) α p contractionRepresentative x y h =
      evaluateSeries (R.connection τ) α p (sumRaw (Achi 1 (SeriesBound_weaken bound_const_one (by decide)))
        (sumRaw (contractionError .x) (contractionError .y))) x y h := by
  let S : AdmissibleSeries := ⟨_,contractionRepresentative_admissible⟩
  let T : AdmissibleSeries := ⟨_,sumRaw_admissible (Achi_admissible 1 (SeriesBound_weaken bound_const_one (by decide)))
    (sumRaw_admissible (contractionError_representative .x).1 (contractionError_representative .y).1)⟩
  exact evaluateSeries_coeff_eq _ α p x y h _ _ (fun m u _ => coeffEval_contractionRepresentative m u)
    (regular_noDifferential_series_integrable R τ α p x y h S contractionRepresentative_noDifferential)
    (regular_noDifferential_series_integrable R τ α p x y h T ((Achi_noDifferential _ _).sum
       ((contractionError_noDifferential .x).sum (contractionError_noDifferential .y))))

end Novikov.PathCalculus
