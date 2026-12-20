module

public import Novikov.TerminalCoefficient
public import Novikov.PathAugmentedDerivativeBound
public import Novikov.PathOuterDifferentialBound
public import Novikov.BumpForm

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

variable {G : Type*} [Group G]

def traceAtInput (p : TraceChart G) (l : List (SingleLetter G)) (v : Fin p.n → ℝ) : ℤ → ℝ :=
  shearCoordinates (cumulativeShears p.n (intervalNumber l))
    (extractionCuts (traceExtractions p.n l) (cutCoordinates v))

def absoluteTraceForm (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) : LocalForm :=
  absoluteTimeForm p.n (intervalNumber l) (bodyFactors (deferredBodies (compileTrace C p l))).prod

def TraceJetBound (C : ChartConnection G) (w : SmoothedWord G) (i : RowIndex G) (s : ℕ) (A : ℝ) : Prop :=
  let p : TraceChart G := ⟨i.full.1,i.full.2.labels⟩
  ∀ r : List ℤ, r.length ≤ s → (∀ j∈r,j∈chartAxes p.n) → ∀ K : Finset ℤ,
    |localDerivs r (absoluteTraceForm C p w.letters) (traceAtInput p w.letters i.full.2.cuts) K| ≤ A

theorem SmoothedWord.outputColumn_initial_derivs_bound (w : SmoothedWord G) (i : RowIndex G)
    (J : w.Monomial) (hw : w.valid) (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (s : ℕ) (A : ℝ) (hA : 0 ≤ A) (h : TraceJetBound (R.connection τ) w i s A)
    (I : Finset ℤ) (hI : I ⊆ i.monomial) (r : List ℤ) (hr : r.length ≤ s)
    (hrI : ∀ j∈r,j∈i.monomial) :
    |localDerivs r (w.outputColumn (R.connection τ) i J i.full.1 i.full.2.labels)
      (cutCoordinates i.full.2.cuts) I| ≤ (2:ℝ)^(s+i.monomial.card+2*intervalNumber w.letters+1)*A := by
  let p : TraceChart G := ⟨i.full.1,i.full.2.labels⟩
  let n := p.n
  let v := i.full.2.cuts
  let l := w.letters
  let m := intervalNumber l
  let C := R.connection τ
  let steps := compileTrace C p l
  let factors := (bodyFactors (deferredBodies steps)).prod
  let terminal := terminalTrace p l
  let F := w.basisInput i J terminal.n terminal.labels
  let terminalForm := bodyPullbackList (deferredBodies steps) F
  let absFactors := absoluteTimeForm n m factors
  let absTerminal := absoluteTimeForm n m terminalForm
  have hfin : FiniteConnection C := ⟨R.finiteAxes τ,R.finiteDependence τ⟩
  have hrAxes (j : ℤ) (hj : j∈r) : j ∈ chartAxes n := i.monomial_axes (hrI j hj)
  change |localDerivs r (applySingleWord C l (w.basisInput i J) p.n p.labels) (cutCoordinates v) I| ≤ _
  rw [compileTrace_product_formula C hfin p l (w.basisInput i J)]
  change |localDerivs r (extractList (wordExtractions steps) (factors*terminalForm)) (cutCoordinates v) I| ≤ _
  rw [localDerivs_extractList]
  · apply extracted_coefficient_bound _ _ _ _ _ (by positivity)
    intro z hz
    let y := shearCoordinates (cumulativeShears n m) z.cuts
    have hy : y = traceAtInput p l v := by
      have he := extractQuery_cuts _ _ _ _ hz
      unfold steps at he
      rw [traceExtractions_eq] at he
      unfold y
      rw [he]
      rfl
    let K := absoluteMotionHom n m ((i.full.terminal l).liftedBasis w.path J)
    have hconst : absTerminal = fun _ => K := by
      funext x
      unfold absTerminal terminalForm steps n m
      rw [absoluteTimeForm_terminal]
      rfl
    have hSmoothT : Gr.GCD ∞ absTerminal := by rw [hconst]; exact Gr.GCD.const _
    have hSmoothF : Gr.GCD ∞ absFactors := regular_absoluteFactors_smooth R τ p l
    have he : factors*terminalForm = shearSequence (cumulativeShears n m) (absFactors*absTerminal) := by
      change _=shearSequence _ (absoluteTimeForm n m factors*absoluteTimeForm n m terminalForm)
      rw [← absoluteTimeForm_mul,absoluteTimeForm_relative]
    rw [he,localDerivs_shearSequence_other r (cumulativeShears n m) (by
      intro j hj a ha
      have ha' := cumulativeShears_axes n m a ha
      have hj' := (Finset.mem_Ico.mp (hrAxes j hj)).2
      exact ⟨by omega,by omega⟩) (absFactors*absTerminal) (hSmoothF.mul hSmoothT)]
    have hTerminal (q : List ℤ) (U : Finset ℤ) : |localDerivs q absTerminal y U| ≤ 2 := by
      by_cases hq : q = []
      · subst q
        exact w.basisInput_absolute i J hw C y U
      rw [hconst,localDerivs_coeff,Novikov.Sampling.formCoordinateDerivs_const]
      simp [hq]
    let M := (2:ℝ)^z.monomial.card*(2:ℝ)^s*A*2
    have hM : 0 ≤ M := by unfold M; positivity
    have hmono : monomialSupBound (localDerivs r (absFactors*absTerminal) y) z.monomial.card M := by
      intro U hU
      have hh := localDerivs_mul_bound_subset r absFactors absTerminal hSmoothF hSmoothT
        (chartAxes n) hrAxes y U A 2 hA (by norm_num)
        (fun q hq hs L _ => by rw [hy]; exact h q (hq.trans hr) hs L)
        (fun q _ _ L _ => hTerminal q L)
      exact hh.trans (by unfold M; rw [hU]; gcongr; norm_num)
    have hshear := shearSequence_coefficient_bound (cumulativeShears n m)
      (localDerivs r (absFactors*absTerminal)) z.cuts z.monomial.card M hM hmono
    have hsize := (extractQuery_properties _ _ _ _ hz).2
    have hmcount : verticalCount (wordExtractions steps) ≤ m := by
      unfold steps
      rw [traceExtractions_eq]
      change verticalCount (traceExtractions p.n l) ≤ intervalNumber l
      rw [← traceExtractions_length p.n l]
      exact List.countP_le_length
    have hcard := Finset.card_le_card hI
    rw [cumulativeShears_factor] at hshear
    calc
      _ ≤ (2:ℝ)^(m-1)*M := hshear _ rfl
      _ = (2:ℝ)^(m-1+z.monomial.card+s+1)*A := by unfold M; rw [pow_succ,pow_add,pow_add]; ring
      _ ≤ (2:ℝ)^(s+i.monomial.card+2*m+1)*A := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega)) hA
  · intro j hj e he
    rw [traceExtractions_eq] at he
    exact ne_of_lt (((Finset.mem_Ico.mp (hrAxes j hj)).2).trans_le (traceExtractions_axes p.n l e he))

def InputConnectionJetBound (C : ChartConnection G) (i : RowIndex G) (s : ℕ) (B : ℝ) : Prop :=
  ∀ r : List ℤ, r.length ≤ s → (∀ j∈r,j∈i.monomial) → ∀ I⊆i.monomial,
    |localDerivs r (C.form i.full.1 i.full.2.labels) (cutCoordinates i.full.2.cuts) I| ≤ B

theorem SmoothedWord.rowCoefficient_of_jets (w : SmoothedWord G) (i : RowIndex G)
    (J : w.Monomial) (hw : w.valid) (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (s : ℕ) (hs : w.outer ≤ s) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : TraceJetBound (R.connection τ) w i s A)
    (hθ : InputConnectionJetBound (R.connection τ) i s B) :
    |w.rowCoefficient (R.connection τ) i J| ≤
      ((i.monomial.card:ℝ)+(2:ℝ)^(i.monomial.card+s)*B)^w.outer *
        ((2:ℝ)^(s+i.monomial.card+2*intervalNumber w.letters+1)*A) := by
  let C := R.connection τ
  let a := C.form i.full.1 i.full.2.labels
  let F := w.outputColumn C i J i.full.1 i.full.2.labels
  let M := (2:ℝ)^(s+i.monomial.card+2*intervalNumber w.letters+1)*A
  have ha : Gr.GCD ∞ a := Gr.GCD.oneForm (C.smooth _ _)
  have hf : Gr.GCD ∞ F := w.outputColumn_smooth C i J _ _
  have hb := covariant_iterate_derivative_bound a F ha hf i.monomial s
    (cutCoordinates i.full.2.cuts) B M hB (by unfold M; positivity) hθ
    (fun r hr hrI I hI => w.outputColumn_initial_derivs_bound i J hw R τ s A hA h I hI r hr hrI)
    w.outer [] (by simpa using hs) (by simp) i.monomial (Finset.Subset.refl _)
  have hsign : |w.sign i| = 1 := by unfold sign; split <;> simp
  rw [rowCoefficient,abs_mul,hsign,one_mul,RowIndex.eval,chartD_iterate_local]
  exact hb

end Novikov.PathCalculus
