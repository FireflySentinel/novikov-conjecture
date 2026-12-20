module

public import Novikov.PathTraceFactorBounds
public import Novikov.PathTraceCoordinates

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped BigOperators NNReal

variable {G : Type*} [Group G]

omit [Group G] in
theorem traceExtractions_sum (n : ℕ) (l : List (SingleLetter G)) (v : ℤ→ℝ) :
    (∑ r ∈ Finset.range (intervalNumber l), extractionCuts (traceExtractions n l) v (n+r:ℕ)) = elapsed l := by
  induction l generalizing n v with
  | nil => simp [intervalNumber,elapsed]
  | cons a l ih =>
    cases a with
    | translate g => simpa [intervalNumber,traceExtractions,elapsed,SingleLetter.duration] using ih n v
    | curvature => simpa [intervalNumber,traceExtractions,elapsed,SingleLetter.duration] using ih n v
    | interval k u =>
      simp only [intervalNumber,traceExtractions,extractionCuts,List.foldl_cons]
      change (∑ r ∈ Finset.range (intervalNumber l+1),
        extractionCuts (traceExtractions (n+1) l) (update v n (u:ℝ)) (n+r:ℕ)) = _
      rw [Finset.sum_range_succ']
      have hfirst := traceExtractions_oldCuts (n+1) l (update v n (u:ℝ)) (n:ℤ) (by omega)
      simp only [Nat.add_zero]
      rw [hfirst,update_self]
      have he : (∑ r ∈ Finset.range (intervalNumber l), extractionCuts (traceExtractions (n+1) l)
          (update v n (u:ℝ)) (n+(r+1):ℕ)) =
        ∑ r ∈ Finset.range (intervalNumber l), extractionCuts (traceExtractions (n+1) l)
          (update v n (u:ℝ)) (n+1+r:ℕ) := by
        apply Finset.sum_congr rfl
        intro r _
        congr 2
        omega
      rw [he,ih (n+1) (update v n (u:ℝ))]
      simp [elapsed,SingleLetter.duration,add_comm]

omit [Group G] in
theorem extractedCoordinates_absoluteTimeLimit (n : ℕ) (l : List (SingleLetter G)) (v : ℤ→ℝ) (T : ℝ)
    (hT : elapsed l ≤ T) :
    AbsoluteTimeLimit n (intervalNumber l)
      (shearCoordinates (cumulativeShears n (intervalNumber l)) (extractionCuts (traceExtractions n l) v)) T := by
  intro i hi hi'
  rw [cumulativeShears_coordinates,ite_eq_left ⟨hi,by omega⟩]
  have hsum : (∑ r ∈ Finset.range ((i-(n:ℤ)).toNat+1), extractionCuts (traceExtractions n l) v ((n:ℤ)+(r:ℤ)))  ≤ 
    ∑ r ∈ Finset.range (intervalNumber l), extractionCuts (traceExtractions n l) v (n+r:ℕ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by omega)
    · intro r hr _
      have hr' := Finset.mem_range.mp hr
      exact traceExtractions_newCuts n l v _ (by omega) (by omega)
  exact hsum.trans ((traceExtractions_sum n l v ▸ hT))

theorem extractQuery_absoluteTimeLimit (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G))
    (v : ℤ→ℝ) (I : Finset ℤ) (q : ExtractionValue) (T : ℝ) (hT : elapsed l ≤ T)
    (h : extractQuery (wordExtractions (compileTrace C p l)) v I = some q) :
    AbsoluteTimeLimit p.n (intervalNumber l) (shearCoordinates (cumulativeShears p.n (intervalNumber l)) q.cuts) T := by
  rw [traceExtractions_eq] at h
  rw [extractQuery_cuts _ _ _ _ h]
  exact extractedCoordinates_absoluteTimeLimit _ _ _ _ hT

theorem terminalTrace_n (p : TraceChart G) (l : List (SingleLetter G)) :
    (terminalTrace p l).n = p.n+intervalNumber l := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    rw [show terminalTrace p (a::l) = terminalTrace (p.next a) l from rfl,ih]
    cases a <;> simp [TraceChart.next,intervalNumber]
    all_goals omega

theorem abs_mul_coeff_le (f g : Gr ℝ) (I : Finset ℤ) (B D : ℝ) (hB : 0 ≤ B) (_hD : 0 ≤ D)
    (hf : ∀ J, |f J| ≤ B) (hg : ∀ J, |g J| ≤ D) :
    |(f*g : Gr ℝ) I|  ≤  (2:ℝ)^I.card*B*D := by
  rw [Gr.mul_apply]
  calc
    _  ≤  ∑ J ∈ I.powerset, |(-1:ℤ)^Gr.inv J (I\J) • (f J*g (I\J))| := Finset.abs_sum_le_sum_abs _ _
    _  ≤  ∑ J ∈ I.powerset, B*D := by
      apply Finset.sum_le_sum
      intro J hJ
      rw [abs_zsmul,abs_pow,abs_neg,abs_one,one_pow,one_smul,abs_mul]
      exact mul_le_mul (hf J) (hg _) (abs_nonneg _) hB
    _ = _ := by simp [Finset.card_powerset,nsmul_eq_mul,mul_assoc]

theorem regular_singleWord_fixedCoefficient_bound (R : RegularPathConnection G) (f : TestForm G) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C D : ℝ, 1 ≤ C  ∧  1 ≤ D  ∧  ∀ τ (p : TraceChart G) (l : List (SingleLetter G)),
      elapsed l ≤ T → ∀ (v : Fin p.n→ℝ), validCutCoordinates v → ∀ I⊆chartAxes p.n,
      |applySingleWord (R.connection τ) l f.charts p.n p.labels (cutCoordinates v) I|  ≤ 
        (2:ℝ)^(p.n+2*intervalNumber l) * D^(l.length+traceFactorWeight l) *
        (1+(traceFactorWeight l:ℝ))^((3/4:ℝ)*traceFactorWeight l) *
        (1+(p.n:ℝ)+intervalNumber l)*C^(p.n+intervalNumber l+1) := by
  obtain ⟨C,hC,h₁⟩ := testForm_absoluteTerminal_bound_all f
  obtain ⟨D,hD,hD'⟩ := regular_trace_absolute_factors_bound R T hT
  refine ⟨C,D,hC,hD,?_⟩
  intro τ p l htime v hv I hI
  let n := p.n
  let m := intervalNumber l
  let k := traceFactorWeight l
  let Cx := R.connection τ
  let steps := compileTrace Cx p l
  let factors := (bodyFactors (deferredBodies steps)).prod
  let terminal := terminalTrace p l
  let F := f.charts terminal.n terminal.labels
  have hfin : FiniteConnection Cx := ⟨R.finiteAxes τ,R.finiteDependence τ⟩
  rw [compileTrace_product_formula Cx hfin p l f.charts]
  change |extractList (wordExtractions steps) (factors * bodyPullbackList (deferredBodies steps) F) (cutCoordinates v) I|  ≤  _
  apply extracted_coefficient_bound _ _ _ _ _ (by positivity)
  intro q hq
  let w := shearCoordinates (cumulativeShears n m) q.cuts
  have hw : absoluteChronological n m w := extractQuery_absoluteChronological Cx p l v hv I q hq
  have hwT : AbsoluteTimeLimit n m w T := extractQuery_absoluteTimeLimit Cx p l (cutCoordinates v) I q T htime hq
  let A := D^(l.length+k) * (1+(k:ℝ))^((3/4:ℝ)*k)
  let B := (1+(n:ℝ)+m)*C^(n+m+1)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hfactor : ∀ J, |absoluteTimeForm n m factors w J|  ≤  A := fun J =>
    traceGradedFactors_absolute_uniform_bound Cx p l w J D hD (hD' τ p l w hw hwT)
  have hterminal : ∀ J, |absoluteTimeForm n m (bodyPullbackList (deferredBodies steps) F) w J| ≤ B := by
    intro J
    rw [bodyPullbackList_compileTrace]
    have he : terminal.n=n+m := terminalTrace_n p l
    have hh (t : TraceChart G) (ht : t.n=n+m) :
        |absoluteTimeForm n m (concatMotionPullback n m (f.charts t.n t.labels)) w J| ≤ B := by
      rcases t with ⟨s,labels⟩
      change s=n+m at ht
      subst s
      exact h₁ n m labels w hw J
    exact hh terminal he
  let M := (2:ℝ)^q.monomial.card*A*B
  have hM : 0 ≤ M := by unfold M; positivity
  have hb : monomialSupBound (absoluteTimeForm n m (factors * bodyPullbackList (deferredBodies steps) F) w) q.monomial.card M := by
    intro J hJ
    rw [absoluteTimeForm_mul]
    exact (abs_mul_coeff_le _ _ J A B hA hB hfactor hterminal).trans_eq (by unfold M; rw [hJ])
  have hrel := relativeTime_coefficient_bound n m q.monomial.card q.cuts (factors * bodyPullbackList (deferredBodies steps) F) M hM hb
  have hsize := (extractQuery_properties _ _ _ _ hq).2
  have hmcount : verticalCount (wordExtractions steps)  ≤  m := by
    change verticalCount (wordExtractions (compileTrace Cx p l)) ≤ _
    rw [traceExtractions_eq]
    change verticalCount (traceExtractions p.n l) ≤ intervalNumber l
    rw [← traceExtractions_length p.n l]
    exact List.countP_le_length
  have hcard : I.card ≤ n := by simpa [chartAxes_card] using Finset.card_le_card hI
  calc
    _  ≤  (2:ℝ)^(m-1)*M := hrel _ rfl
    _ = (2:ℝ)^(m-1+q.monomial.card)*A*B := by unfold M; rw [pow_add]; ring
    _  ≤  _ := by
      have hh : m-1+q.monomial.card ≤ n+2*m := by omega
      unfold A B n m k
      calc
        _  ≤  (2:ℝ)^(p.n+2*intervalNumber l) * (D^(l.length+traceFactorWeight l) *
          (1+(traceFactorWeight l:ℝ))^((3/4:ℝ)*traceFactorWeight l)) *
          ((1+(p.n:ℝ)+intervalNumber l)*C^(p.n+intervalNumber l+1)) := by
          gcongr
          norm_num
        _ = _ := by ring

end Novikov.PathCalculus
