module

public import Novikov.PathJetExtraction
public import Novikov.PathOuterDifferentialBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff NNReal BigOperators

variable {G : Type*} [Group G]

theorem jetDerivativeAxes_length (l : List JetExtraction) :
    (jetDerivativeAxes l).length=(l.map JetExtraction.order).sum := by
  simp [jetDerivativeAxes]

theorem jetTrace_order_bound (C : ChartConnection G) (p : TraceChart G) (l : List (JetSingleLetter G)) :
    (jetDerivativeAxes (wordJetExtractions (compileJetTrace C p l))).length ≤ (l.map Prod.snd).sum := by
  induction l generalizing p with
  | nil => simp [compileJetTrace,wordJetExtractions,jetDerivativeAxes]
  | cons a l ih =>
    rcases a with ⟨a,r⟩
    cases a with
    | translate g =>
      change (jetDerivativeAxes (wordJetExtractions (compileJetTrace C (p.next (.translate g)) l))).length ≤ r+_
      exact (ih _).trans (Nat.le_add_left _ _)
    | curvature =>
      change (jetDerivativeAxes (wordJetExtractions (compileJetTrace C p l))).length ≤ r+_
      exact (ih _).trans (Nat.le_add_left _ _)
    | interval k u =>
      simp [compileJetTrace,TraceChart.compileStep,wordJetExtractions,JetStep.extraction,weightedStep,jetDerivativeAxes]
      simpa [jetDerivativeAxes,wordJetExtractions] using ih (p.next (.interval k u))

theorem regular_singleJetWord_mixed_bound (R : RegularPathConnection G) (f : TestForm G) (T : ℝ) (hT : 0≤T) (s : ℕ) :
    ∃ C D : ℝ, 1≤C ∧ 1≤D ∧ ∀ τ (p : TraceChart G) (l : List (JetSingleLetter G)),
      elapsed (l.map Prod.fst)≤T →
      ∀ (v : Fin p.n→ℝ), validCutCoordinates v → ∀ I⊆chartAxes p.n,
      ∀ q : List ℤ, (l.map Prod.snd).sum+q.length ≤ s → (∀ i∈q,i<(p.n:ℤ)) →
      |localDerivs q (applySingleJetWord (R.connection τ) l f.charts p.n p.labels) (cutCoordinates v) I| ≤
        let w := l.map Prod.fst
        (2:ℝ)^(s+p.n+2*intervalNumber w)*(1+(w.length:ℝ))^s*(1+((p.n+intervalNumber w:ℕ):ℝ))^(4*s+1)*
        D^(w.length+traceFactorWeight w)*(1+(traceFactorWeight w:ℝ))^((3/4:ℝ)*traceFactorWeight w)*C^(p.n+intervalNumber w+1) := by
  obtain ⟨C,D,hC,hD,h⟩ := regular_singleWord_augmentedDerivative_bound R f T hT s
  refine ⟨C,D,hC,hD,?_⟩
  intro τ p l ht v hv I hI q horder hAxes
  rw [compileJetTrace_mixedTimeCoordinateFormula R τ p l f.charts f.smooth _ _ _ hAxes]
  let w := l.map Prod.fst
  let u := extractionCuts (traceExtractions p.n w) (cutCoordinates v)
  let m := intervalNumber w
  let z := shearCoordinates (cumulativeShears p.n m) u
  have hu : absoluteChronological p.n m z := by
    exact extractedCoordinates_absoluteChronological p.n w v hv
  have ht' : AbsoluteTimeLimit p.n m z T := by
    exact extractedCoordinates_absoluteTimeLimit p.n w (cutCoordinates v) T ht
  have hj := jetTrace_order_bound (R.connection τ) p l
  exact h τ p w u hu ht' I hI _ (by rw [List.length_append]; omega)

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff NNReal BigOperators

variable {G : Type*} [Group G]

theorem timeJets_supportedOn (S : Finset ℤ) (j : ℤ) (r : ℕ) (f : LocalForm)
    (h : ∀ v,supportedOn S (f v)) : ∀ v,supportedOn S (timeJets j r f v) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    intro v I hI
    rw [timeJets_succ,Gr.gpd_apply,show (fun w=>timeJets j r f w I)=fun _=>0 from funext fun w=>ih w I hI,Gr.pd_const]

theorem timeJets_dependsOn (S : Finset ℤ) (j : ℤ) (r : ℕ) (f : LocalForm)
    (h : DependsOnAxes S f) : DependsOnAxes S (timeJets j r f) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    intro v w hv
    rw [timeJets_succ]
    ext I
    exact (DependsOnAxes.pd (fun x y he=>congrArg (fun q : Gr ℝ=>q I) (ih x y he)) j) v w hv

theorem FiniteChartFamily.intervalJet (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (f : ChartFamily G)
    (hf : FiniteChartFamily f) (k : IntervalKind) (u : ℝ≥0) (r : ℕ) :
    FiniteChartFamily ((R.connection τ).intervalJet k u r f) := by
  have h (n : ℕ) (labels : Fin (n+1)→G) :
      (∀ v,supportedOn (chartAxes n) ((R.connection τ).intervalJet k u r f n labels v)) ∧
      DependsOnAxes (chartAxes n) ((R.connection τ).intervalJet k u r f n labels) := by
    let c := (R.connection τ).coeff (n+1) (Fin.snoc labels 1)
    let S := chartAxes n
    let j : ℤ := n
    let a := (weightedBody S j c k).coefficient
    let F := f (n+1) (Fin.snoc labels 1)
    let b := (weightedBody S j c k).apply F
    have ha := regular_weightedBody_support_depends R τ n labels k
    have hf0 : ∀ v,supportedOn (chartAxes (n+1)) (F v) := hf.1 _ _
    have hf1 : DependsOnAxes (chartAxes (n+1)) F := hf.2 _ _
    have hm : ∀ v,supportedOn (insert j S) (motionPullback S j F v) := motionPullback_supportedOn S j F (by simpa [S,j,← chartAxes_succ] using hf0)
    have hd : DependsOnAxes (insert j S) (motionPullback S j F) := motionPullback_dependsOnAxes S j F (by simpa [S,j,← chartAxes_succ] using hf1)
    have hb (v : ℤ→ℝ) : supportedOn (insert j S) (b v) := supportedOn.mul
      (fun I hI=>ha.1 v I (fun hsub=>hI (hsub.trans (Finset.subset_insert _ _)))) (hm v)
    have hdep : DependsOnAxes (insert j S) b := by
      intro v w he
      change a v*motionPullback S j F v=a w*motionPullback S j F w
      have he' : a v=a w := ha.2 v w (by simpa [S,j,chartAxes_succ] using he)
      rw [hd v w he,he']
    have hx := timeJets_supportedOn (insert j S) j r b hb
    have hxd := timeJets_dependsOn (insert j S) j r b hdep
    let e : AxisExtraction := ⟨j,u,match k with | .H | .Y=>true | _=>false⟩
    have he : (R.connection τ).intervalJet k u r f n labels = e.apply (timeJets j r b) := by
      have h' := compiled_jet_single (R.connection τ) ⟨n,labels⟩ (.interval k u,r) f
      cases k <;> exact h'
    rw [he]
    constructor
    · intro v
      cases k
      · exact supportedOn_remove_ins (hx (update v j u))
      · exact supportedOn_remove_ins (hx (update v j u))
      · exact supportedOn_remove_omit (hx (update v j u))
      · exact supportedOn_remove_omit (hx (update v j u))
    · intro v w hv
      have hg : timeJets j r b (update v j u)=timeJets j r b (update w j u) := by
        apply hxd
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi'
        · simp
        · by_cases hij : i=j
          · subst i; simp
          · rw [update_of_ne hij,update_of_ne hij,hv i hi']
      cases k
      · exact congrArg (Gr.ins j) hg
      · exact congrArg (Gr.ins j) hg
      · exact congrArg (Gr.omitAxis j) hg
      · exact congrArg (Gr.omitAxis j) hg
  exact ⟨fun n labels=> (h n labels).1,fun n labels=>(h n labels).2⟩

theorem FiniteChartFamily.singleJetWord (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (l : List (JetSingleLetter G)) (f : ChartFamily G) (hf : FiniteChartFamily f) :
    FiniteChartFamily (applySingleJetWord (R.connection τ) l f) := by
  induction l with
  | nil => exact hf
  | cons a l ih =>
    rcases a with ⟨a,r⟩
    cases a with
    | translate g => exact ih.translation _ g
    | curvature => exact ih.curvature R τ _
    | interval k u => exact ih.intervalJet R τ _ k u r

theorem applySingleJetWord_smooth (C : ChartConnection G) (l : List (JetSingleLetter G)) (f : ChartFamily G)
    (hf : chartSmooth f) : chartSmooth (applySingleJetWord C l f) := by
  induction l with
  | nil => exact hf
  | cons a l ih =>
    rcases a with ⟨a,r⟩
    cases a with
    | translate g => exact fun n labels=>ih n _
    | curvature => exact C.O_smooth _ ih
    | interval k u => exact C.intervalJet_smooth k u r _ ih

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

variable {G : Type*} [Group G]

theorem regular_singleJetWord_D_mixed_bound (R : RegularPathConnection G) (f : TestForm G) (T : ℝ) (hT : 0  ≤  T) (s : ℕ) :
    ∃ C D : ℝ, 1  ≤  C ∧ 1  ≤  D ∧ ∀ τ (p : TraceChart G) (l : List (JetSingleLetter G)),
      elapsed (l.map Prod.fst) ≤ T → ∀ (v : Fin p.n→ℝ), validCutCoordinates v → ∀ I⊆chartAxes p.n,
      ∀ t : ℕ, ∀ q : List ℤ, (l.map Prod.snd).sum+t+q.length ≤ s → (∀ i∈q,i∈chartAxes p.n) →
      |localDerivs q (((R.connection τ).D^[t] (applySingleJetWord (R.connection τ) l f.charts)) p.n p.labels) (cutCoordinates v) I|  ≤ 
        (2:ℝ)^(s+p.n+2*intervalNumber (l.map Prod.fst)) * (1+(l.length:ℝ))^s *
        (1+((p.n+intervalNumber (l.map Prod.fst):ℕ):ℝ))^(4*s+1) *
        D^(l.length+traceFactorWeight (l.map Prod.fst))*(1+(traceFactorWeight (l.map Prod.fst):ℝ))^((3/4:ℝ)*traceFactorWeight (l.map Prod.fst))*C^(p.n+intervalNumber (l.map Prod.fst)+1) := by
  obtain ⟨C,D,hC,hD,h⟩ := regular_singleJetWord_mixed_bound R f T hT s
  obtain ⟨B,hB,hΘ⟩ := regular_connectionDerivs_le R s
  let E := (2:ℝ)^(s+1)*(1+B)
  have hE : 1  ≤  E := by
    unfold E
    have h₁ : 1  ≤  (2:ℝ)^(s+1) := one_le_pow₀ (by norm_num)
    have h₂ : 1  ≤  1+B := by linarith
    nlinarith
  let C' := C*E^s
  have hC' : 1  ≤  C' := by
    unfold C'
    have h₁ : 1  ≤  E^s := one_le_pow₀ hE
    nlinarith
  refine ⟨C',D,hC',hD,?_⟩
  intro τ p l ht v hv I hI t q ht' hq
  let n := p.n
  let m := intervalNumber (l.map Prod.fst)
  let a := (R.connection τ).form n p.labels
  let g := applySingleJetWord (R.connection τ) l f.charts
  let F := g n p.labels
  let M := (2:ℝ)^(s+n+2*m)*(1+(l.length:ℝ))^s*(1+((n+m:ℕ):ℝ))^(4*s+1)*
      D^(l.length+traceFactorWeight (l.map Prod.fst))*(1+(traceFactorWeight (l.map Prod.fst):ℝ))^((3/4:ℝ)*traceFactorWeight (l.map Prod.fst))*C^(n+m+1)
  have hM : 0  ≤  M := by unfold M; positivity
  have ha : Gr.GCD ∞ a := Gr.GCD.oneForm ((R.connection τ).smooth n p.labels)
  have hSmooth : chartSmooth g := applySingleJetWord_smooth (R.connection τ) l f.charts f.smooth
  have hBound := covariant_iterate_derivative_bound a F ha (hSmooth n p.labels) (chartAxes n) (t+q.length) (cutCoordinates v) B M hB hM
    (fun r hr hrS J hJ=>hΘ τ n p.labels v hv J r (by omega))
    (fun r hr hrS J hJ=>by simpa [M,F,g,n,m] using h τ p l ht v hv J hJ r (by omega) (fun i hi=>(Finset.mem_Ico.mp (hrS i hi)).2))
  have hb := hBound t q (by omega) hq I hI
  change |localDerivs q ((covariant a)^[t] F) (cutCoordinates v) I|  ≤  _ at hb
  rw [chartAxes_card] at hb
  rw [chartD_iterate_local]
  change |localDerivs q ((covariant a)^[t] F) (cutCoordinates v) I|  ≤  _
  have hEt : ((n:ℝ)+(2:ℝ)^(n+(t+q.length))*B)^t ≤ E^(s*(n+1)) := by
    have hbase : (n:ℝ)+(2:ℝ)^(n+(t+q.length))*B ≤ (n:ℝ)+(2:ℝ)^(n+s)*B :=
      add_le_add_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : n+(t+q.length)≤n+s)) hB) _
    exact (pow_le_pow_left₀ (by positivity) hbase t).trans (outerGrowth_bound B hB n s t (by omega))
  have hCpow : E^(s*(n+1))*C^(n+m+1)  ≤  C'^(n+m+1) := by
    have he : C'^(n+m+1)=C^(n+m+1)*E^(s*(n+m+1)) := by
      change (C*E^s)^(n+m+1)=_
      rw [mul_pow,pow_mul]
    rw [he]
    calc
      _ ≤ E^(s*(n+m+1))*C^(n+m+1) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE (by nlinarith)) (by positivity)
      _ = _ := by ring
  calc
    _  ≤  E^(s*(n+1))*M := hb.trans (mul_le_mul_of_nonneg_right hEt hM)
    _ = (2:ℝ)^(s+n+2*m)*(1+(l.length:ℝ))^s*(1+((n+m:ℕ):ℝ))^(4*s+1)*
        D^(l.length+traceFactorWeight (l.map Prod.fst))*(1+(traceFactorWeight (l.map Prod.fst):ℝ))^((3/4:ℝ)*traceFactorWeight (l.map Prod.fst))*(E^(s*(n+1))*C^(n+m+1)) := by unfold M; ring
    _  ≤  _ := by gcongr

theorem regular_singleJetWord_D_bound (R : RegularPathConnection G) (f : TestForm G) (T : ℝ) (hT : 0  ≤  T) (s : ℕ) :
    ∃ C D : ℝ, 1  ≤  C ∧ 1  ≤  D ∧ ∀ τ (p : TraceChart G) (l : List (JetSingleLetter G)),
      elapsed (l.map Prod.fst) ≤ T → ∀ (v : Fin p.n→ℝ), validCutCoordinates v → ∀ I⊆chartAxes p.n,
      ∀ t : ℕ, (l.map Prod.snd).sum+t ≤ s →
      |(((R.connection τ).D^[t] (applySingleJetWord (R.connection τ) l f.charts)) p.n p.labels (cutCoordinates v)) I|  ≤ 
        (2:ℝ)^(s+p.n+2*intervalNumber (l.map Prod.fst)) * (1+(l.length:ℝ))^s *
        (1+((p.n+intervalNumber (l.map Prod.fst):ℕ):ℝ))^(4*s+1) *
        D^(l.length+traceFactorWeight (l.map Prod.fst))*(1+(traceFactorWeight (l.map Prod.fst):ℝ))^((3/4:ℝ)*traceFactorWeight (l.map Prod.fst))*C^(p.n+intervalNumber (l.map Prod.fst)+1) := by
  obtain ⟨C,D,hC,hD,h⟩ := regular_singleJetWord_D_mixed_bound R f T hT s
  exact ⟨C,D,hC,hD,fun τ p l ht v hv I hI t ht'=>h τ p l ht v hv I hI t [] (by simpa using ht') (by simp)⟩

end Novikov.PathCalculus
