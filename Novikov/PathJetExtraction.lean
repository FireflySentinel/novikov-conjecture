module

public import Novikov.PathOperatorJets

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff NNReal BigOperators

theorem gpd_motionHorizontal_other (S : Finset ℤ) {i j : ℤ} (h : i ≠ j)
    (f : LocalForm) (hf : Gr.GCD ∞ f) :
    Gr.gpd i (motionHorizontal S j f)=motionHorizontal S j (Gr.gpd i f) := by
  funext v
  unfold motionHorizontal
  rw [gpd_horizontal]
  congr 1
  ext I
  exact pd_moveCuts_other S h ((hf I).of_le (by simp)) v

theorem gpd_motionPullback_other (S : Finset ℤ) {i j : ℤ} (h : i ≠ j)
    (f : LocalForm) (hf : Gr.GCD ∞ f) :
    Gr.gpd i (motionPullback S j f)=motionPullback S j (Gr.gpd i f) := by
  funext v
  unfold motionPullback
  change Gr.gpd i (motionHorizontal S j f+(fun w=>Gr.dv j*motionVertical S j f w)) v=_
  rw [gpd_add i ((motion_horizontal_smooth S j hf).of_le (by simp))
    (((Gr.GCD.const (Gr.dv j)).mul (motion_vertical_smooth S j hf)).of_le (by simp))]
  have hz : Gr.gpd i (fun _=>Gr.dv j : LocalForm) v=0 := by ext I; exact Gr.pd_const _ _ _
  rw [Gr.gpd_mul (Gr.GCD.const _) ((motion_vertical_smooth S j hf).of_le (by simp)), hz,zero_mul,zero_add]
  rw [gpd_motionHorizontal_other S h f hf,gpd_motionVertical_other S h f hf]

theorem FreeAxis.gpd_zero {j : ℤ} {f : LocalForm} (h : FreeAxis j f) (v : ℤ→ℝ) :
    Gr.gpd j f v=0 := by
  ext I
  change Gr.pd j (fun w=>f w I) v=0
  unfold Gr.pd
  rw [show (fun t=>f (update v j t) I) = fun _ : ℝ=>f v I from funext fun t=>congrArg (fun q : Gr ℝ=>q I) (h.2 v t),deriv_const]

theorem WordBody.apply_smooth (b : WordBody) (hb : Gr.GCD ∞ b.coefficient) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    Gr.GCD ∞ (b.apply f) := by
  cases b
  · exact hb.mul (motion_pullback_smooth _ _ hf)
  · exact hb.mul hf

theorem WordBody.flip_smooth (b : WordBody) (hb : Gr.GCD ∞ b.coefficient) (v : Bool) :
    Gr.GCD ∞ (b.flip v).coefficient := by
  cases b <;> cases v <;> first | exact hb | exact hb.bar

theorem WordBody.gpd_free (b : WordBody) {k : ℤ} (h : b.free k) (hb : Gr.GCD ∞ b.coefficient)
    (f : LocalForm) (hf : Gr.GCD ∞ f) :
    Gr.gpd k (b.apply f)=b.apply (Gr.gpd k f) := by
  funext v
  cases b with
  | multiplication a =>
    change Gr.GCD ∞ a at hb
    change FreeAxis k a at h
    change Gr.gpd k (fun w=>a w*f w) v=_
    rw [Gr.gpd_mul (hb.of_le (by simp)) (hf.of_le (by simp)),FreeAxis.gpd_zero h,zero_mul,zero_add]
    rfl
  | motion S j a =>
    obtain ⟨hj,hS,ha⟩ := h
    change Gr.GCD ∞ a at hb
    change Gr.gpd k (fun w=>a w*motionPullback S j f w) v=_
    rw [Gr.gpd_mul (hb.of_le (by simp)) ((motion_pullback_smooth S j hf).of_le (by simp)),
      FreeAxis.gpd_zero ha,zero_mul,zero_add,gpd_motionPullback_other S hj f hf]
    rfl

theorem WordBody.timeJets_free (b : WordBody) {k : ℤ} (h : b.free k) (hb : Gr.GCD ∞ b.coefficient)
    (r : ℕ) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    timeJets k r (b.apply f)=b.apply (timeJets k r f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [timeJets_succ,ih,timeJets_succ,b.gpd_free h hb _ (timeJets_smooth _ _ _ hf)]

structure JetExtraction where
  extraction : AxisExtraction
  order : ℕ

def JetExtraction.apply (e : JetExtraction) (f : LocalForm) : LocalForm :=
  e.extraction.apply (timeJets e.extraction.axis e.order f)

theorem AxisExtraction.apply_smooth (e : AxisExtraction) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    Gr.GCD ∞ (e.apply f) := by
  cases h : e.vertical
  · change Gr.GCD ∞ (fun v=>if e.vertical then _ else _)
    simp only [h,Bool.false_eq_true,ite_false]
    exact gcd_horizontal _ (evalAtTime_smooth hf _ _)
  · change Gr.GCD ∞ (fun v=>if e.vertical then _ else _)
    simp only [h,ite_true]
    exact gcd_ins _ (evalAtTime_smooth hf _ _)

theorem JetExtraction.apply_smooth (e : JetExtraction) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    Gr.GCD ∞ (e.apply f) := e.extraction.apply_smooth _ (timeJets_smooth _ _ _ hf)


private theorem FreeAxis.flip {a : LocalForm} {k : ℤ} (h : FreeAxis k a) (v : Bool) : FreeAxis k (flipCoefficient v a) := by
  cases v
  · exact h
  · refine ⟨?_,?_⟩
    · intro w
      unfold flipCoefficient horizontal
      simp only [ite_true,Gr.omitAxis_bar]
      exact congrArg Gr.bar (h.1 w)
    · intro w t
      simp only [flipCoefficient,ite_true]
      rw [h.2 w t]

theorem WordBody.jet_free_flip (b : WordBody) (k : ℤ) (h : b.free k) (v : Bool) : (b.flip v).free k := by
  cases b with
  | motion S j a => exact ⟨h.1,h.2.1,FreeAxis.flip h.2.2 v⟩
  | multiplication a => exact FreeAxis.flip h v

theorem WordBody.commute_jetExtraction (b : WordBody) (e : JetExtraction) (h : b.free e.extraction.axis)
    (hb : Gr.GCD ∞ b.coefficient) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    b.apply (e.apply f)=e.apply ((b.flip e.extraction.vertical).apply f) := by
  unfold JetExtraction.apply
  rw [b.commute_extraction e.extraction h, (b.flip e.extraction.vertical).timeJets_free (b.jet_free_flip _ h _)
    (b.flip_smooth hb _) e.order f hf]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff NNReal BigOperators

def jetExtractList (l : List JetExtraction) (f : LocalForm) : LocalForm := l.foldr JetExtraction.apply f

theorem jetExtractList_smooth (l : List JetExtraction) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    Gr.GCD ∞ (jetExtractList l f) := by
  induction l with
  | nil => exact hf
  | cons e l ih => exact e.apply_smooth _ ih

theorem WordBody.commute_jetExtractList (b : WordBody) (l : List JetExtraction)
    (h : ∀ e∈l,b.free e.extraction.axis) (hb : Gr.GCD ∞ b.coefficient)
    (f : LocalForm) (hf : Gr.GCD ∞ f) :
    b.apply (jetExtractList l f)=jetExtractList l ((b.flipList (l.map JetExtraction.extraction)).apply f) := by
  induction l generalizing b with
  | nil => rfl
  | cons e l ih =>
    change b.apply (e.apply (jetExtractList l f))=e.apply (jetExtractList l ((b.flip e.extraction.vertical).flipList (l.map JetExtraction.extraction) |>.apply f))
    rw [b.commute_jetExtraction e (h e (by simp)) hb _ (jetExtractList_smooth l f hf),ih]
    · intro q hq; exact b.jet_free_flip _ (h q (by simp [hq])) _
    · exact b.flip_smooth hb _

theorem WordBody.flipList_smooth (b : WordBody) (l : List AxisExtraction) (hb : Gr.GCD ∞ b.coefficient) :
    Gr.GCD ∞ (b.flipList l).coefficient := by
  induction l generalizing b with
  | nil => exact hb
  | cons e l ih => exact ih (b.flip e.vertical) (b.flip_smooth hb _)

theorem bodyList_smooth (l : List WordBody) (h : ∀ b∈l,Gr.GCD ∞ b.coefficient) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    Gr.GCD ∞ (bodyList l f) := by
  induction l with
  | nil => exact hf
  | cons b l ih => exact b.apply_smooth (h b (by simp)) _ (ih (fun a ha=>h a (by simp [ha])))

structure JetStep where
  step : WordStep
  order : ℕ

def JetStep.extraction (p : JetStep) : Option JetExtraction :=
  p.step.extraction.map fun e=>⟨e,p.order⟩

def JetStep.apply (p : JetStep) (f : LocalForm) : LocalForm :=
  match p.extraction with
  | none => p.step.body.apply f
  | some e => e.apply (p.step.body.apply f)

def jetStepApply (l : List JetStep) (f : LocalForm) : LocalForm := l.foldr JetStep.apply f

def wordJetExtractions (l : List JetStep) : List JetExtraction := l.filterMap JetStep.extraction

theorem wordJetExtractions_map (l : List JetStep) :
    (wordJetExtractions l).map JetExtraction.extraction=wordExtractions (l.map JetStep.step) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases h : p.step.extraction <;> simp [wordJetExtractions,wordExtractions,JetStep.extraction,h] <;> simpa [wordJetExtractions,wordExtractions] using ih

theorem deferredBodies_smooth (l : List WordStep) (h : ∀ p∈l,Gr.GCD ∞ p.body.coefficient) :
    ∀ b∈deferredBodies l,Gr.GCD ∞ b.coefficient := by
  induction l with
  | nil => simp [deferredBodies]
  | cons p l ih =>
    intro b hb
    simp only [deferredBodies,List.mem_cons] at hb
    rcases hb with rfl|hb
    · exact p.body.flipList_smooth _ (h p (by simp))
    · exact ih (fun q hq=>h q (by simp [hq])) b hb

theorem defer_jetExtractions (l : List JetStep) (h : OrderedStepAxes (l.map JetStep.step))
    (hs : ∀ p∈l,Gr.GCD ∞ p.step.body.coefficient) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    jetStepApply l f=jetExtractList (wordJetExtractions l) (bodyList (deferredBodies (l.map JetStep.step)) f) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.pairwise_cons.mp h
    have hfree : ∀ e∈wordJetExtractions l,p.step.body.free e.extraction.axis := by
      intro e he
      have he' : e.extraction∈wordExtractions (l.map JetStep.step) := by
        rw [← wordJetExtractions_map]; exact List.mem_map_of_mem he
      obtain ⟨q,hq,hqe⟩ := List.mem_filterMap.mp he'
      exact hp q hq e.extraction hqe
    have hS : ∀ q∈l.map JetStep.step,Gr.GCD ∞ q.body.coefficient := by
      intro q hq; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq; exact hs t (by simp [ht])
    have hcomm := p.step.body.commute_jetExtractList (wordJetExtractions l) hfree (hs p (by simp))
      (bodyList (deferredBodies (l.map JetStep.step)) f) (bodyList_smooth _ (deferredBodies_smooth _ hS) f hf)
    change p.apply (jetStepApply l f)=_
    rw [ih hl (fun q hq=>hs q (by simp [hq]))]
    rw [wordJetExtractions_map] at hcomm
    cases h₀ : p.step.extraction <;> simp [JetStep.apply,JetStep.extraction,wordJetExtractions,h₀,deferredBodies,bodyList,jetExtractList] at hcomm ⊢
    · exact hcomm
    · rw [hcomm]

def jetDerivativeAxes (l : List JetExtraction) : List ℤ :=
    l.flatMap (fun e=>List.replicate e.order e.extraction.axis)

theorem timeJets_localDerivs (i : ℤ) (r : ℕ) (f : LocalForm) :
    timeJets i r f=localDerivs (List.replicate r i) f := by
  induction r with
  | zero => rfl
  | succ r ih => rw [timeJets_succ,ih,List.replicate_succ,localDerivs]

theorem localDerivs_append_eq (r q : List ℤ) (f : LocalForm) :
    localDerivs (r++q) f=localDerivs r (localDerivs q f) := by
  induction r with
  | nil => rfl
  | cons i r ih => simp [localDerivs,ih]

theorem jetExtractList_derivatives (l : List JetExtraction)
    (h : l.Pairwise fun e q=>e.extraction.axis≠q.extraction.axis) (f : LocalForm) :
    jetExtractList l f=extractList (l.map JetExtraction.extraction) (localDerivs (jetDerivativeAxes l) f) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨he,hl⟩ := List.pairwise_cons.mp h
    change e.apply (jetExtractList l f)=_
    rw [ih hl]
    unfold JetExtraction.apply
    rw [timeJets_localDerivs,localDerivs_extractList]
    · simp [jetDerivativeAxes,localDerivs_append_eq,extractList]
    · intro i hi q hq
      have hie : i=e.extraction.axis := by simpa using (List.eq_of_mem_replicate hi)
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
      exact hie ▸ he t ht

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff NNReal BigOperators

theorem timeJets_ins (j : ℤ) (r : ℕ) (f : LocalForm) :
    timeJets j r (fun v=>Gr.ins j (f v))=fun v=>Gr.ins j (timeJets j r f v) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [timeJets_succ,ih,timeJets_succ,gpd_ins_eq]

variable {G : Type*} [Group G]

abbrev JetSingleLetter (G : Type*) := SingleLetter G × ℕ

def compileJetTrace (C : ChartConnection G) (p : TraceChart G) : List (JetSingleLetter G)→List JetStep
  | [] => []
  | (a,r)::l => ((p.compileStep C a).map fun q=>⟨q,r⟩).toList ++ compileJetTrace C (p.next a) l

def applySingleJet (C : ChartConnection G) (a : JetSingleLetter G) (f : ChartFamily G) : ChartFamily G :=
  match a.1 with
  | .translate g => translationOperator g f
  | .curvature => C.O f
  | .interval k u => C.intervalJet k u a.2 f

def applySingleJetWord (C : ChartConnection G) (l : List (JetSingleLetter G)) (f : ChartFamily G) : ChartFamily G :=
    l.foldr (applySingleJet C) f

theorem compileJetTrace_steps (C : ChartConnection G) (p : TraceChart G) (l : List (JetSingleLetter G)) :
    (compileJetTrace C p l).map JetStep.step=compileTrace C p (l.map Prod.fst) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨a,r⟩
    cases a <;> simp [compileJetTrace,compileTrace,TraceChart.compileStep,ih]

theorem compileJetTrace_smooth (C : ChartConnection G) (p : TraceChart G) (l : List (JetSingleLetter G)) :
    ∀ q∈compileJetTrace C p l,Gr.GCD ∞ q.step.body.coefficient := by
  induction l generalizing p with
  | nil => simp [compileJetTrace]
  | cons a l ih =>
    rcases a with ⟨a,r⟩
    cases a with
    | translate g => exact ih _
    | curvature =>
      intro q hq
      simp only [compileJetTrace,TraceChart.compileStep,TraceChart.next,Option.map_some,Option.toList_some,List.singleton_append,List.mem_cons] at hq
      rcases hq with rfl|hq
      · exact (Gr.GCD.oneForm (C.smooth p.n p.labels)).d (by simp)
      · exact ih p q hq
    | interval k u =>
      intro q hq
      simp only [compileJetTrace,TraceChart.compileStep,TraceChart.next,Option.map_some,Option.toList_some,List.singleton_append,List.mem_cons] at hq
      rcases hq with rfl|hq
      · exact weightedBody_smooth C p.n p.labels k
      · exact ih _ q hq

theorem weightedBody_project (S : Finset ℤ) (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ) (k : IntervalKind) (f : LocalForm) :
    (if k=.H ∨ k=.Y then vertical j ((weightedBody S j c k).apply f)
     else horizontal j ((weightedBody S j c k).apply f)) =
      match k with
      | .H => weightedH S j c f
      | .Y => weightedY S j c f
      | .K => weightedK S j c f
      | .L => weightedL S j c f := by
  have hr (v : ℤ→ℝ) : Gr.scalar (transportWeight j (pulledConnectionCoeff S j c) v)*motionPullback S j f v=weightedPullback S j c f v := by
    ext I; rw [Gr.scalar_mul_apply]; rfl
  have hy (v : ℤ→ℝ) : Gr.omitAxis j (curvatureIntegral j (pulledConnectionCoeff S j c) v)=curvatureIntegral j (pulledConnectionCoeff S j c) v := by
    simp [curvatureIntegral,omitAxis_oneForm]
    congr 1; funext i; split_ifs <;> rfl
  have hi (v : ℤ→ℝ) : Gr.ins j (curvatureIntegral j (pulledConnectionCoeff S j c) v)=0 := by
    rw [← hy v]; exact Gr.ins_omitAxis _ _
  funext v
  cases k <;> simp [weightedBody,WordBody.apply,vertical,horizontal,hr,mul_assoc]
  · rfl
  · rw [Gr.ins_mul,hi,zero_mul,zero_add]
    change Gr.bar (Gr.oneForm _) * _ = _
    rw [Gr.bar_oneForm,neg_mul]; rfl
  · rfl
  · rw [Gr.omitAxis_mul,hy]; rfl

theorem compiled_jet_single (C : ChartConnection G) (p : TraceChart G) (a : JetSingleLetter G) (f : ChartFamily G) :
    applySingleJet C a f p.n p.labels =
      jetStepApply ((p.compileStep C a.1).map fun q=>⟨q,a.2⟩).toList (f (p.next a.1).n (p.next a.1).labels) := by
  rcases a with ⟨a,r⟩
  cases a with
  | translate g => rfl
  | curvature => rfl
  | interval k u =>
    have he := weightedBody_project (chartAxes p.n) p.n (C.coeff (p.n+1) (Fin.snoc p.labels 1)) k (f (p.n+1) (Fin.snoc p.labels 1))
    change evalAtTime p.n u (timeJets p.n r (C.localInterval k p.n p.labels f)) = _
    have he' : C.localInterval k p.n p.labels f = _ := he.symm
    rw [he']
    cases k <;> simp only [weightedStep,TraceChart.compileStep,TraceChart.next,Option.map_some,Option.toList_some,
      jetStepApply,List.foldr_cons,List.foldr_nil,JetStep.apply,JetStep.extraction,JetExtraction.apply,
      reduceCtorEq,or_false,false_or,ite_true,ite_false]
    all_goals first
     | unfold vertical; rw [timeJets_ins]; rfl
     | rw [timeJets_horizontal]; rfl

theorem compileJetTrace_identity (C : ChartConnection G) (p : TraceChart G) (l : List (JetSingleLetter G)) (f : ChartFamily G) :
    applySingleJetWord C l f p.n p.labels=
      jetStepApply (compileJetTrace C p l) (f (terminalTrace p (l.map Prod.fst)).n (terminalTrace p (l.map Prod.fst)).labels) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    change applySingleJet C a (applySingleJetWord C l f) p.n p.labels=_
    rw [compiled_jet_single,ih]
    simp only [compileJetTrace,terminalTrace,jetStepApply,List.foldr_append]
    rfl

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff NNReal BigOperators

variable {G : Type*} [Group G]

omit [Group G] in
theorem traceExtractions_pairwise (n : ℕ) (l : List (SingleLetter G)) :
    (traceExtractions n l).Pairwise fun e q=>e.axis≠q.axis := by
  induction l generalizing n with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    cases a with
    | translate g => exact ih _
    | curvature => exact ih _
    | interval k u =>
      apply List.Pairwise.cons
      · intro e he
        have h := traceExtractions_axes (n+1) l e he
        change (n:ℤ)≠e.axis
        omega
      · exact ih _

theorem compileJetTrace_derivative_formula (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (p : TraceChart G) (l : List (JetSingleLetter G)) (f : ChartFamily G) (hf : chartSmooth f) :
    applySingleJetWord (R.connection τ) l f p.n p.labels =
      let steps := compileJetTrace (R.connection τ) p l
      let r := jetDerivativeAxes (wordJetExtractions steps)
      let w := l.map Prod.fst
      extractList (traceExtractions p.n w) (localDerivs r (compiledCoefficientForm (R.connection τ) p w f)) := by
  let C := R.connection τ
  let L := compileJetTrace C p l
  let w := l.map Prod.fst
  have hL : L.map JetStep.step=compileTrace C p w := compileJetTrace_steps C p l
  have hE : (wordJetExtractions L).map JetExtraction.extraction=traceExtractions p.n w := by
    rw [wordJetExtractions_map,hL,traceExtractions_eq]
  have hpair : (wordJetExtractions L).Pairwise (fun e q=>e.extraction.axis≠q.extraction.axis) := by
    have hh : ((wordJetExtractions L).map JetExtraction.extraction).Pairwise (fun e q=>e.axis≠q.axis) := by rw [hE]; exact traceExtractions_pairwise p.n w
    have hh2 : ((wordJetExtractions L).map (fun e=>e.extraction.axis)).Pairwise Ne := by
      have hmap : ((wordJetExtractions L).map (fun e=>e.extraction.axis)) = (((wordJetExtractions L).map JetExtraction.extraction).map AxisExtraction.axis) := (List.map_map).symm
      rw [hmap]
      exact List.pairwise_map.mpr hh
    exact List.pairwise_map.mp hh2
  rw [compileJetTrace_identity]
  change jetStepApply L _=_
  have ho := compileTrace_ordered C ⟨R.finiteAxes τ,R.finiteDependence τ⟩ p w
  rw [← hL] at ho
  rw [defer_jetExtractions _ ho (compileJetTrace_smooth C p l) _ (hf _ _),
    jetExtractList_derivatives _ hpair,hE,hL,bodyList_product]
  rfl

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff NNReal BigOperators

variable {G : Type*} [Group G]

theorem compileJetTrace_mixedTimeCoordinateFormula (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (p : TraceChart G) (l : List (JetSingleLetter G)) (f : ChartFamily G) (hf : chartSmooth f)
    (v : ℤ→ℝ) (I : Finset ℤ) (q : List ℤ) (hq : ∀ i∈q,i<(p.n:ℤ)) :
    let w := l.map Prod.fst
    let r := jetDerivativeAxes (wordJetExtractions (compileJetTrace (R.connection τ) p l))
    localDerivs q (applySingleJetWord (R.connection τ) l f p.n p.labels) v I =
      localDerivs (q++r) (wordTimeCoordinateForm (R.connection τ) p w f) (extractionCuts (traceExtractions p.n w) v) I := by
  let C := R.connection τ
  let w := l.map Prod.fst
  let r := q++jetDerivativeAxes (wordJetExtractions (compileJetTrace C p l))
  let es := traceExtractions p.n w
  let z := extractionCuts es v
  change localDerivs q (applySingleJetWord C l f p.n p.labels) v I = localDerivs r (wordTimeCoordinateForm C p w f) z I
  rw [compileJetTrace_derivative_formula R τ p l f hf]
  change localDerivs q (extractList es (localDerivs _ (compiledCoefficientForm C p w f))) v I=_
  rw [localDerivs_extractList,← localDerivs_append_eq]
  swap
  · intro i hi e he
    have h := traceExtractions_axes p.n w e he
    have hq' := hq i hi
    omega
  change extractList es (localDerivs r (compiledCoefficientForm C p w f)) v I=_
  rw [extractList_evaluation,localDerivs_coeff]
  have hs := extractQuery_signature es v I
  cases hq : extractQuery es v I with
  | none =>
    rw [hq] at hs
    simp only [Option.map_none] at hs
    have he : (fun w' => wordTimeCoordinateForm C p w f w' I)=fun _=>0 := by
      funext v'; simp [wordTimeCoordinateForm,← hs,es]
    rw [he,formCoordinateDerivs_zero]
  | some q =>
    have hcuts := extractQuery_cuts es v I q hq
    rw [hq] at hs
    simp only [Option.map_some] at hs
    have he : (fun w' => wordTimeCoordinateForm C p w f w' I)=fun w' => (q.sign:ℝ)*compiledCoefficientForm C p w f w' q.monomial := by
      funext v'; simp [wordTimeCoordinateForm,← hs,es,ExtractionValue.signature,zsmul_eq_mul]
    rw [he,coordinateDerivatives_const_mul]
    change q.sign • localDerivs r (compiledCoefficientForm C p w f) q.cuts q.monomial =
      (q.sign:ℝ)*formCoordinateDerivs r (fun v=>compiledCoefficientForm C p w f v q.monomial) z
    rw [← localDerivs_coeff,hcuts,zsmul_eq_mul]


theorem compileJetTrace_timeCoordinateFormula (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (p : TraceChart G) (l : List (JetSingleLetter G)) (f : ChartFamily G) (hf : chartSmooth f)
    (v : ℤ→ℝ) (I : Finset ℤ) :
    let w := l.map Prod.fst
    let r := jetDerivativeAxes (wordJetExtractions (compileJetTrace (R.connection τ) p l))
    applySingleJetWord (R.connection τ) l f p.n p.labels v I =
      localDerivs r (wordTimeCoordinateForm (R.connection τ) p w f) (extractionCuts (traceExtractions p.n w) v) I :=
  compileJetTrace_mixedTimeCoordinateFormula R τ p l f hf v I [] (by simp)

end Novikov.PathCalculus
