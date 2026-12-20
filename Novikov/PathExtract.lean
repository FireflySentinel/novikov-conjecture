module

public import Novikov.PathCalculus

@[expose] public section

noncomputable section

namespace Novikov.Gr

variable {A : Type*} [Ring A]

theorem omitAxis_comm (i j : ℤ) (f : Gr A) : omitAxis i (omitAxis j f) = omitAxis j (omitAxis i f) := by
  ext I
  simp only [omitAxis_apply]
  split_ifs <;> rfl

theorem omitAxis_ins_comm {i j : ℤ} (hij : i ≠ j) (f : Gr A) :
    omitAxis i (ins j f) = ins j (omitAxis i f) := by
  ext I
  by_cases hj : j ∈ I
  · simp [omitAxis_apply,ins_apply,hj]
  · by_cases hi : i ∈ I
    · simp [omitAxis_apply,ins_apply,hj,hi]
    · simp [omitAxis_apply,ins_apply,hj,hi,hij]

theorem ins_ins_anticommute (i j : ℤ) (hij : i ≠ j) (f : Gr A) : ins i (ins j f) = -ins j (ins i f) := by
  ext I
  by_cases hi : i ∈ I
  · simp [ins_apply,hi]
  by_cases hj : j ∈ I
  · simp [ins_apply,hj]
  simp only [ins_apply,hi,hj,ite_false,Finset.mem_insert,hij,hij.symm,false_or,neg_apply,smul_smul,← pow_add]
  have hi' : ((insert i I).filter (· < i)).card = (I.filter (· < i)).card := by rw [Finset.filter_insert,ite_eq_right (lt_irrefl _)]
  have hj' : ((insert j I).filter (· < j)).card = (I.filter (· < j)).card := by rw [Finset.filter_insert,ite_eq_right (lt_irrefl _)]
  have hji : ((insert j (insert i I)).filter (· < j)).card = (I.filter (· < j)).card + (if i < j then 1 else 0) := by
    rw [Finset.filter_insert,ite_eq_right (lt_irrefl _)]
    by_cases h : i < j
    · rw [Finset.filter_insert,ite_eq_left h,Finset.card_insert_of_notMem]
      · simp [h]
      · exact fun hm => hi ((Finset.mem_filter.mp hm).1)
    · simp [Finset.filter_insert,h]
  have hij' : ((insert i (insert j I)).filter (· < i)).card = (I.filter (· < i)).card + (if j < i then 1 else 0) := by
    rw [Finset.filter_insert,ite_eq_right (lt_irrefl _)]
    by_cases h : j < i
    · rw [Finset.filter_insert,ite_eq_left h,Finset.card_insert_of_notMem]
      · simp [h]
      · exact fun hm => hj ((Finset.mem_filter.mp hm).1)
    · simp [Finset.filter_insert,h]
  rw [hi',hj',hji,hij',Finset.insert_comm]
  rcases lt_or_gt_of_ne hij with h|h
  · simp only [h,not_lt_of_gt h,ite_true,ite_false,add_zero]
    rw [show (I.filter (· < i)).card + ((I.filter (· < j)).card+1) =
      1 + ((I.filter (· < j)).card + (I.filter (· < i)).card) by omega,pow_add,pow_one,mul_zsmul,neg_one_zsmul]
  · simp only [h,not_lt_of_gt h,ite_true,ite_false,add_zero]
    rw [show (I.filter (· < j)).card + ((I.filter (· < i)).card+1) =
      1 + ((I.filter (· < i)).card + (I.filter (· < j)).card) by omega]
    simp [pow_add,mul_smul]

theorem ins_interior_anticommute (S : Finset ℤ) {i : ℤ} (hi : i ∉ S) (f : Gr A) :
    ins i (interior S f) = -interior S (ins i f) := by
  simp only [interior_apply,map_sum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact ins_ins_anticommute i j (fun h => hi (h ▸ hj)) f

theorem omitAxis_interior_comm (S : Finset ℤ) {i : ℤ} (hi : i ∉ S) (f : Gr A) :
    omitAxis i (interior S f) = interior S (omitAxis i f) := by
  ext I
  simp only [interior_apply,sum_apply,omitAxis_apply]
  by_cases h : i ∈ I
  · simp only [h,ite_true]
    symm; apply Finset.sum_eq_zero
    intro j hj
    have hj' : i ≠ j := fun e => hi (e ▸ hj)
    simp [ins_apply,omitAxis_apply,hj',h]
  · simp only [h,ite_false]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : i ≠ j := fun e => hi (e ▸ hj)
    simp [ins_apply,omitAxis_apply,hj',h]

end Novikov.Gr

namespace Novikov.PathCalculus

open Gr Function

theorem moveCuts_comm_update (S : Finset ℤ) {j k : ℤ} (h : k ≠ j) (hk : k ∉ S) (v : ℤ → ℝ) (t : ℝ) :
    moveCuts S j (update v k t) = update (moveCuts S j v) k t := by
  funext i
  by_cases hi : i=k
  · subst i; simp [moveCuts,h,hk]
  · simp [moveCuts,hi,Ne.symm h]

theorem motionPullback_evalAtTime_comm (S : Finset ℤ) {j k : ℤ} (h : k ≠ j) (hk : k ∉ S)
    (f : LocalForm) (u : ℝ) : motionPullback S j (fun v => f (update v k u)) =
      fun v => motionPullback S j f (update v k u) := by
  funext v
  simp [motionPullback,motionHorizontal,motionVertical,horizontal,moveCuts_comm_update S h hk]

theorem motionPullback_omitAxis_comm (S : Finset ℤ) {j k : ℤ} (h : k ≠ j) (hk : k ∉ S) (f : LocalForm) (v : ℤ → ℝ) :
    Gr.omitAxis k (motionPullback S j f v) = motionPullback S j (horizontal k f) v := by
  have hS : k ∉ insert j S := by simp [h,hk]
  have hade : Gr.omitAxis k (Gr.dv j : Gr ℝ) = Gr.dv j := by
    ext I; by_cases hi : k ∈ I
    · have hn : I ≠ {j} := fun e => h (by simpa [e] using hi)
      simp [Gr.omitAxis_apply,Gr.dv_apply,hi,hn]
    · simp [Gr.omitAxis_apply,hi]
  have hadd (a b : Gr ℝ) : Gr.omitAxis k (a+b) = Gr.omitAxis k a + Gr.omitAxis k b := by
    ext I; simp only [Gr.omitAxis_apply,Gr.add_apply]; split_ifs <;> simp
  have hneg (a : Gr ℝ) : Gr.omitAxis k (-a) = -Gr.omitAxis k a := by
    ext I; simp only [Gr.omitAxis_apply,Gr.neg_apply]; split_ifs <;> simp
  unfold motionPullback motionHorizontal motionVertical horizontal
  simp only [Function.comp_apply]
  rw [hadd,Gr.omitAxis_mul,hade,Gr.omitAxis_comm k j,Gr.omitAxis_comm k j,hneg,Gr.omitAxis_interior_comm _ hS]

theorem motionPullback_ins_comm (S : Finset ℤ) {j k : ℤ} (h : k ≠ j) (hk : k ∉ S) (f : LocalForm) (v : ℤ → ℝ) :
    Gr.ins k (motionPullback S j f v) = motionPullback S j (vertical k f) v := by
  have hS : k ∉ insert j S := by simp [h,hk]
  have hd : Gr.ins k (Gr.dv j : Gr ℝ) = 0 := by simp [Gr.ins_dv,h]
  unfold motionPullback motionHorizontal motionVertical horizontal vertical
  simp only [Function.comp_apply]
  rw [map_add,Gr.ins_mul,hd,zero_mul,zero_add,Gr.bar_dv,neg_mul,
    ← Gr.omitAxis_ins_comm (Ne.symm h), ← Gr.omitAxis_ins_comm (Ne.symm h), map_neg, Gr.ins_interior_anticommute _ hS,neg_neg]
  have hn (a : Gr ℝ) : Gr.omitAxis j (-a) = -Gr.omitAxis j a := by
    ext I; by_cases hi : j ∈ I <;> simp [Gr.omitAxis_apply,hi]
  rw [hn,mul_neg]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function

structure AxisExtraction where
  axis : ℤ
  time : ℝ
  vertical : Bool

def AxisExtraction.apply (e : AxisExtraction) (f : LocalForm) : LocalForm :=
  fun v => if e.vertical then Gr.ins e.axis (f (update v e.axis e.time))
    else Gr.omitAxis e.axis (f (update v e.axis e.time))

def FreeAxis (k : ℤ) (a : LocalForm) : Prop :=
  (∀ v, horizontal k a v = a v) ∧ (∀ v t, a (update v k t) = a v)

def flipCoefficient (v : Bool) (a : LocalForm) : LocalForm := if v then (fun w => Gr.bar (a w)) else a

private theorem freeAxis_flip {a : LocalForm} {k : ℤ} (h : FreeAxis k a) (v : Bool) : FreeAxis k (flipCoefficient v a) := by
  cases v
  · exact h
  · refine ⟨?_,?_⟩
    · intro w
      unfold flipCoefficient horizontal
      simp only [ite_true,Gr.omitAxis_bar]
      exact congrArg Gr.bar (h.1 w)
    · intro w t
      unfold flipCoefficient
      simp only [ite_true]
      rw [h.2 w t]

inductive WordBody where
  | motion (axes : Finset ℤ) (axis : ℤ) (coefficient : LocalForm)
  | multiplication (coefficient : LocalForm)

def WordBody.apply (b : WordBody) (f : LocalForm) : LocalForm :=
  match b with
  | .motion S j a => fun v => a v * motionPullback S j f v
  | .multiplication a => fun v => a v * f v

def WordBody.free (b : WordBody) (k : ℤ) : Prop :=
  match b with
  | .motion S j a => k≠j ∧ k ∉ S ∧ FreeAxis k a
  | .multiplication a => FreeAxis k a

def WordBody.flip (b : WordBody) (v : Bool) : WordBody :=
  match b with
  | .motion S j a => .motion S j (flipCoefficient v a)
  | .multiplication a => .multiplication (flipCoefficient v a)

private theorem WordBody.free_flip (b : WordBody) (k : ℤ) (h : b.free k) (v : Bool) : (b.flip v).free k := by
  cases b with
  | motion S j a => exact ⟨h.1,h.2.1,freeAxis_flip h.2.2 v⟩
  | multiplication a => exact freeAxis_flip h v

theorem WordBody.commute_extraction (b : WordBody) (e : AxisExtraction) (h : b.free e.axis) (f : LocalForm) :
    b.apply (e.apply f) = e.apply ((b.flip e.vertical).apply f) := by
  cases b with
  | multiplication a =>
    change FreeAxis e.axis a at h
    funext v
    have h₀ : Gr.omitAxis e.axis (a v) = a v := h.1 v
    have hib : Gr.ins e.axis (Gr.bar (a v)) = 0 := by
      rw [← h₀, ← Gr.omitAxis_bar]; exact Gr.ins_omitAxis _ _
    by_cases hb : e.vertical = true
    · simp only [WordBody.apply,WordBody.flip,AxisExtraction.apply,flipCoefficient,hb,ite_true]
      rw [h.2 _ _,Gr.ins_mul,hib,zero_mul,zero_add,Gr.bar_bar]
    · simp [WordBody.apply,WordBody.flip,AxisExtraction.apply,flipCoefficient,hb]
      change _ = _
      rw [h.2 _ _,Gr.omitAxis_mul,h₀]
  | motion S j a =>
    obtain ⟨hj,hS,ha⟩ := h
    funext v
    have h₀ : Gr.omitAxis e.axis (a v) = a v := ha.1 v
    have hib : Gr.ins e.axis (Gr.bar (a v)) = 0 := by
      rw [← h₀,← Gr.omitAxis_bar]; exact Gr.ins_omitAxis _ _
    by_cases hb : e.vertical = true
    · simp only [WordBody.apply,WordBody.flip,AxisExtraction.apply,flipCoefficient,hb,ite_true]
      rw [ha.2 _ _,Gr.ins_mul,hib,zero_mul,zero_add,Gr.bar_bar]
      rw [show e.apply f = vertical e.axis (fun w => f (update w e.axis e.time)) from by funext w; simp [AxisExtraction.apply,hb,vertical]]
      rw [← motionPullback_ins_comm S hj hS, motionPullback_evalAtTime_comm S hj hS]
    · simp [WordBody.apply,WordBody.flip,AxisExtraction.apply,flipCoefficient,hb]
      change _ = _
      rw [ha.2 _ _,Gr.omitAxis_mul,h₀]
      rw [show e.apply f = horizontal e.axis (fun w => f (update w e.axis e.time)) from by funext w; simp [AxisExtraction.apply,hb,horizontal]]
      rw [← motionPullback_omitAxis_comm S hj hS, motionPullback_evalAtTime_comm S hj hS]

def extractList (l : List AxisExtraction) (f : LocalForm) : LocalForm := l.foldr AxisExtraction.apply f

def bodyList (l : List WordBody) (f : LocalForm) : LocalForm := l.foldr WordBody.apply f

def WordBody.flipList (b : WordBody) (l : List AxisExtraction) : WordBody := l.foldl (fun b e => b.flip e.vertical) b

theorem WordBody.commute_extractionList (b : WordBody) (l : List AxisExtraction) (h : ∀ e ∈ l, b.free e.axis) (f : LocalForm) :
    b.apply (extractList l f) = extractList l ((b.flipList l).apply f) := by
  induction l generalizing b with
  | nil => rfl
  | cons e l ih =>
    change b.apply (e.apply (extractList l f)) = e.apply (extractList l ((b.flip e.vertical).flipList l |>.apply f))
    rw [b.commute_extraction e (h e (List.mem_cons_self ..)), ih (b.flip e.vertical)]
    exact fun q hq => b.free_flip q.axis (h q (List.mem_cons_of_mem _ hq)) e.vertical

structure WordStep where
  body : WordBody
  extraction : Option AxisExtraction

def WordStep.apply (p : WordStep) (f : LocalForm) : LocalForm :=
  match p.extraction with
  | none => p.body.apply f
  | some e => e.apply (p.body.apply f)

def wordStepApply (l : List WordStep) (f : LocalForm) : LocalForm := l.foldr WordStep.apply f

def wordExtractions (l : List WordStep) : List AxisExtraction := l.filterMap WordStep.extraction

def deferredBodies : List WordStep → List WordBody
  | [] => []
  | p::l => p.body.flipList (wordExtractions l) :: deferredBodies l

def OrderedStepAxes (l : List WordStep) : Prop := l.Pairwise fun p q => ∀ e, q.extraction = some e → p.body.free e.axis

theorem defer_extractions (l : List WordStep) (h : OrderedStepAxes l) (f : LocalForm) :
    wordStepApply l f = extractList (wordExtractions l) (bodyList (deferredBodies l) f) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.pairwise_cons.mp h
    have hfree : ∀ e ∈ wordExtractions l, p.body.free e.axis := by
      intro e he
      obtain ⟨q,hq,hqe⟩ := List.mem_filterMap.mp he
      exact hp q hq e hqe
    have hcomm := p.body.commute_extractionList (wordExtractions l) hfree (bodyList (deferredBodies l) f)
    change p.apply (wordStepApply l f) = _
    rw [ih hl]
    cases h₀ : p.extraction <;> simp [WordStep.apply,wordExtractions,h₀,deferredBodies,bodyList,extractList] at hcomm ⊢
    · exact hcomm
    · rw [hcomm]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped NNReal

def WordBody.coefficient : WordBody → LocalForm
  | .motion _ _ a => a
  | .multiplication a => a

def WordBody.pullback : WordBody → LocalForm → LocalForm
  | .motion S j _ => motionPullback S j
  | .multiplication _ => id

private theorem WordBody.apply_eq (b : WordBody) (f : LocalForm) : b.apply f = b.coefficient * b.pullback f := by cases b <;> rfl

private theorem motionPullback_one (S : Finset ℤ) (j : ℤ) : motionPullback S j (1 : LocalForm) = 1 := by
  funext v
  change Gr.omitAxis j (1 : Gr ℝ) + Gr.dv j * Gr.omitAxis j (-Gr.interior (insert j S) 1) = 1
  have hz : Gr.omitAxis j (0 : Gr ℝ) = 0 := by ext I; simp [Gr.omitAxis_apply]
  rw [Gr.interior_one,neg_zero,hz,mul_zero,add_zero]
  ext I; by_cases hi : j ∈ I
  · simp [Gr.omitAxis_apply,hi,Gr.one_apply,show I ≠ ∅ from Finset.ne_empty_of_mem hi]
  · simp [Gr.omitAxis_apply,hi]

private theorem WordBody.pullback_mul (b : WordBody) (f g : LocalForm) :
    b.pullback (f*g) = b.pullback f * b.pullback g := by
  cases b with
  | multiplication => rfl
  | motion S j a => funext v; exact motion_pullback_mul S j f g v

private theorem WordBody.pullback_one (b : WordBody) : b.pullback 1 = 1 := by
  cases b with
  | multiplication => rfl
  | motion S j a => exact motionPullback_one S j

private theorem WordBody.pullback_prod (b : WordBody) (l : List LocalForm) : b.pullback l.prod = (l.map b.pullback).prod := by
  induction l with
  | nil => exact b.pullback_one
  | cons a l ih => simp only [List.prod_cons,List.map_cons,b.pullback_mul,ih]

def bodyPullbackList (l : List WordBody) (f : LocalForm) : LocalForm := l.foldr WordBody.pullback f

def bodyFactors : List WordBody → List LocalForm
  | [] => []
  | b::l => b.coefficient :: (bodyFactors l).map b.pullback

theorem bodyList_product (l : List WordBody) (f : LocalForm) : bodyList l f = (bodyFactors l).prod * bodyPullbackList l f := by
  induction l with
  | nil => simp [bodyList,bodyFactors,bodyPullbackList]
  | cons b l ih =>
    change b.apply (bodyList l f) = (b.coefficient * ((bodyFactors l).map b.pullback).prod) * b.pullback (bodyPullbackList l f)
    rw [b.apply_eq,ih,b.pullback_mul,b.pullback_prod,mul_assoc]

def weightedBody (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) (k : IntervalKind) : WordBody :=
  let b := pulledConnectionCoeff S j c
  let r : LocalForm := fun v => Gr.scalar (transportWeight j b v)
  let y : LocalForm := curvatureIntegral j b
  .motion S j (match k with | .H | .K => r | .Y | .L => y*r)

def weightedStep (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) (k : IntervalKind) (u : ℝ≥0) : WordStep :=
  ⟨weightedBody S j c k,some ⟨j,u,match k with | .H | .Y => true | .K | .L => false⟩⟩

theorem weightedStep_apply (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) (k : IntervalKind) (u : ℝ≥0) (f : LocalForm) (v : ℤ → ℝ) :
    (weightedStep S j c k u).apply f v =
      (match k with | .H => weightedH S j c f | .K => weightedK S j c f | .Y => weightedY S j c f | .L => weightedL S j c f)
        (update v j u) := by
  have hr (v : ℤ → ℝ) : Gr.scalar (transportWeight j (pulledConnectionCoeff S j c) v) * motionPullback S j f v = weightedPullback S j c f v := by
    ext I; rw [Gr.scalar_mul_apply]; rfl
  have hy (v : ℤ → ℝ) : Gr.omitAxis j (curvatureIntegral j (pulledConnectionCoeff S j c) v) = curvatureIntegral j (pulledConnectionCoeff S j c) v := by
    simp [curvatureIntegral,omitAxis_oneForm]
    congr 1; funext i; split_ifs <;> rfl
  have hi (w : ℤ → ℝ) : Gr.ins j (curvatureIntegral j (pulledConnectionCoeff S j c) w) = 0 := by
    rw [← hy w]; exact Gr.ins_omitAxis _ _
  cases k <;> simp [weightedStep,WordStep.apply,AxisExtraction.apply,weightedBody,WordBody.apply,hr,mul_assoc]
  · rfl
  · rw [Gr.ins_mul,hi,zero_mul,zero_add]
    change Gr.bar (Gr.oneForm _) * _ = _
    rw [Gr.bar_oneForm,neg_mul]; rfl
  · rfl
  · rw [Gr.omitAxis_mul,hy]; rfl

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function

structure ExtractionValue where
  sign : ℤ
  cuts : ℤ → ℝ
  monomial : Finset ℤ

def extractQuery : List AxisExtraction → (ℤ → ℝ) → Finset ℤ → Option ExtractionValue
  | [],v,I => some ⟨1,v,I⟩
  | e::l,v,I =>
    if e.axis ∈ I then none
    else if e.vertical then
      (extractQuery l (update v e.axis e.time) (insert e.axis I)).map
        (fun r => {r with sign := (-1 : ℤ)^((insert e.axis I).filter (· < e.axis)).card * r.sign})
    else extractQuery l (update v e.axis e.time) I

def verticalCount (l : List AxisExtraction) : ℕ := l.countP (·.vertical)

theorem extractList_evaluation (l : List AxisExtraction) (f : LocalForm) (v : ℤ → ℝ) (I : Finset ℤ) :
    extractList l f v I = match extractQuery l v I with | none => 0 | some r => r.sign • f r.cuts r.monomial := by
  induction l generalizing v I with
  | nil => simp [extractList,extractQuery]
  | cons e l ih =>
    change e.apply (extractList l f) v I = _
    by_cases hi : e.axis ∈ I
    · simp only [extractQuery,hi,ite_true]
      unfold AxisExtraction.apply
      split_ifs <;> simp [Gr.omitAxis_apply,Gr.ins_apply,hi]
    · by_cases hv : e.vertical=true
      · simp only [AxisExtraction.apply,hv,ite_true,Gr.ins_apply,hi,ite_false,extractQuery]
        rw [ih]
        cases h : extractQuery l (update v e.axis e.time) (insert e.axis I) <;> simp [mul_assoc]
      · simpa [AxisExtraction.apply,hv,Gr.omitAxis_apply,hi,extractQuery] using ih (update v e.axis e.time) I

theorem extractQuery_properties (l : List AxisExtraction) (v : ℤ → ℝ) (I : Finset ℤ) (r : ExtractionValue)
    (h : extractQuery l v I = some r) : (r.sign = 1 ∨ r.sign = -1) ∧ r.monomial.card = I.card + verticalCount l := by
  induction l generalizing v I r with
  | nil => simp only [extractQuery,Option.some.injEq] at h; subst r; simp [verticalCount]
  | cons e l ih =>
    by_cases hi : e.axis ∈ I
    · simp [extractQuery,hi] at h
    · by_cases he : e.vertical=true
      · simp only [extractQuery,hi,ite_false,he,ite_true] at h
        cases hq : extractQuery l (update v e.axis e.time) (insert e.axis I) with
        | none => simp [hq] at h
        | some z =>
          simp only [hq,Option.map_some,Option.some.injEq] at h
          subst r
          obtain ⟨hz,hm⟩ := ih _ _ _ hq
          have hp : (-1 : ℤ) ^ ((insert e.axis I).filter (· < e.axis)).card = 1 ∨
              (-1 : ℤ) ^ ((insert e.axis I).filter (· < e.axis)).card = -1 := by
            exact neg_one_pow_eq_or ℤ _
          constructor
          · rcases hz with hz|hz <;> rcases hp with hp|hp <;> simp [hz,hp]
          · simp [hm,verticalCount,he,Finset.card_insert_of_notMem hi,Nat.add_assoc,Nat.add_comm]
      · simp [extractQuery,hi,he] at h
        obtain ⟨hs,hm⟩ := ih _ _ _ h
        exact ⟨hs,by simpa [verticalCount,List.countP_cons,he] using hm⟩

theorem extracted_coefficient_bound (l : List AxisExtraction) (f : LocalForm) (v : ℤ → ℝ) (I : Finset ℤ) (D : ℝ)
    (hD : 0 ≤ D) (h : ∀ r, extractQuery l v I = some r → |f r.cuts r.monomial| ≤ D) :
    |extractList l f v I| ≤ D := by
  rw [extractList_evaluation]
  cases hq : extractQuery l v I with
  | none => simpa using hD
  | some r =>
    obtain ⟨hs,_⟩ := extractQuery_properties l v I r hq
    rcases hs with hs | hs <;> simpa [hq,hs] using h r hq

end Novikov.PathCalculus
