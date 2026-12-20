module

public import Novikov.PathLinear
public import Novikov.Substitution

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Novikov.IntegratedWords Novikov.Formal Novikov.Formal.Ser
open PowerSeries
open scoped NNReal MonoidAlgebra

variable {G : Type*} [Group G]

def FlatChart (C : ChartConnection G) : Prop := ∀ n labels v i, C.coeff n labels v i = 0

theorem ChartConnection.O_flat (C : ChartConnection G) (hC : FlatChart C) (f : ChartFamily G) : C.O f = 0 := by
  funext n labels v
  have he : C.form n labels = fun _ => 0 := by
    funext w
    have hh : C.coeff n labels w = fun _ => 0 := by funext i; exact hC _ _ _ _
    simp [ChartConnection.form,hh]
  simp [ChartConnection.O,he,Gr.d_const]

theorem ChartConnection.Y_flat (C : ChartConnection G) (hC : FlatChart C) (u : ℝ≥0) (f : ChartFamily G) : C.Y u f = 0 := by
  funext n labels v
  have hc : C.coeff (n+1) (Fin.snoc labels 1) = fun _ _ => 0 := by funext w i; exact hC _ _ _ _
  simp [ChartConnection.Y,evalAtTime,weightedY,hc,curvatureIntegral,pulledConnectionCoeff,Gr.pd_const,timeIntegral]

def OperatorLetter.flatBad (a : OperatorLetter) : Prop := a.kind = .Y ∨ a.kind = .O

def TimedOperator.flatBad : TimedOperator → Prop
  | .interval .Y _ _ => True
  | .curvature _ => True
  | _ => False

def ExpandedOperator.flatBad : ExpandedOperator G → Prop
  | .letter a => a.flatBad
  | _ => False

theorem timeAssignmentAux_bad (u : ℕ→ℝ≥0) (w : OperatorWord) (i : ℕ)
    (h : ∃ a ∈ w, a.flatBad) : ∃ a ∈ timeAssignmentAux u w i, a.flatBad := by
  induction w generalizing i with
  | nil => simp at h
  | cons a w ih =>
    rcases a with ⟨k,s⟩
    cases k <;> simp [OperatorLetter.flatBad,timeAssignmentAux,TimedOperator.flatBad] at h ⊢ <;>
      exact ih _ h

omit [Group G] in
theorem expandWordAux_bad (g : ℕ→G) (w : TimedWord) (i : ℕ) (h : ∃ a ∈ w, a.flatBad) :
    ∃ a ∈ expandWordAux g w i, a.flatBad := by
  induction w generalizing i with
  | nil => simp at h
  | cons a w ih =>
    cases a with
    | differential s =>
      simp [TimedOperator.flatBad,expandWordAux,ExpandedOperator.flatBad] at h ⊢; exact ih _ h
    | curvature s =>
      simp [expandWordAux,ExpandedOperator.flatBad,TimedOperator.flatBad]
    | interval k s u =>
      cases k <;> simp [expandWordAux,ExpandedOperator.flatBad,TimedOperator.flatBad] at h ⊢ <;>
        exact ih _ h

theorem expandWord_bad {m : ℕ} (w : OperatorWord) (u : Times m) (g : Fin (m+1)→G)
    (h : ∃ a ∈ w, a.flatBad) : ∃ a ∈ expandWord (timeAssignment w u) g, a.flatBad := by
  have h₁ := timeAssignmentAux_bad (fun i => if hi : i < m then Real.toNNReal (u ⟨i,hi⟩) else 0) w 0 h
  have h₂ := expandWordAux_bad (fun i => if hi : i < m+1 then g ⟨i,hi⟩ else 1) _ 1 h₁
  simpa [expandWord,ExpandedOperator.flatBad,timeAssignment] using h₂

theorem evaluateFirst_zero (C : ChartConnection G) (w : List (ExpandedOperator G)) :
    evaluateFirst C w (0 : ChartFamily G) = 0 := by simpa using (smoothFirstWord_eval C w (0 : SmoothChart G)).symm

theorem evaluateSecond_zero (C : ChartConnection G) (w : List (ExpandedOperator G)) :
    evaluateSecond C w (0 : ChartFamily G) = 0 := by simpa using (smoothSecondWord_eval C w (0 : SmoothChart G)).symm

theorem expandedBad_zero (C : ChartConnection G) (hC : FlatChart C) (a : ExpandedOperator G) (ha : a.flatBad) :
    (∀ f, applyFirst C a f = 0) ∨ (∀ f, applySecond C a f = 0) := by
  cases a with
  | translation g => exact False.elim ha
  | letter a =>
    cases a with
    | differential s => exact False.elim ha
    | curvature s =>
      cases s
      · exact Or.inl (C.O_flat hC)
      · exact Or.inr (C.O_flat hC)
    | interval k s u =>
      cases k
      · exact False.elim ha
      · cases s
        · exact Or.inl (C.Y_flat hC u)
        · exact Or.inr (C.Y_flat hC u)
      · exact False.elim ha
      · exact False.elim ha

theorem expandedBad_word_zero (C : ChartConnection G) (hC : FlatChart C) (w : List (ExpandedOperator G))
    (hw : ∃ a ∈ w, a.flatBad) (x y : ChartTestValue G) :
    x.evaluate (evaluateFirst C w x.form.charts) * y.evaluate (evaluateSecond C w y.form.charts) = 0 := by
  obtain ⟨a,ha,hbad⟩ := hw
  obtain ⟨l,r,rfl⟩ := List.append_of_mem ha
  obtain h|h := expandedBad_zero C hC a hbad
  · have he : evaluateFirst C (a::r) x.form.charts = 0 := by simpa [evaluateFirst] using h (evaluateFirst C r x.form.charts)
    simp [evaluateFirst_append,he,evaluateFirst_zero,ChartTestValue.evaluate]
  · have he : evaluateSecond C (a::r) (evaluateSecond C l y.form.charts) = 0 := by
      change evaluateSecond C r (applySecond C a (evaluateSecond C l y.form.charts)) = 0
      rw [h,evaluateSecond_zero]
    simp [evaluateSecond_append,he,ChartTestValue.evaluate]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem evaluateTerm_flat_bad {m : ℕ} (C : ChartConnection G) (hC : FlatChart C)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (q : IntegratedWord m)
    (hq : ∃ a ∈ q.word, a.flatBad) (u : Times m) (g : Fin (m+1)→G) (x y : ChartTestValue G) (h : G) :
    evaluateTerm C α p q u g x y h = 0 := by
  unfold evaluateTerm
  dsimp only
  rw [expandedBad_word_zero C hC _ (expandWord_bad q.word u g hq)]
  simp

omit [CompleteSpace A] in
theorem evaluateIntegratedWord_flat_bad {m : ℕ} (C : ChartConnection G) (hC : FlatChart C)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (q : IntegratedWord m)
    (hq : ∃ a ∈ q.word, a.flatBad) (x y : ChartTestValue G) (h : G) :
    evaluateIntegratedWord C α p q x y h = 0 := by
  simp [evaluateIntegratedWord,evaluateTerm_flat_bad C hC α p q hq]

theorem substitute_bad (w : List Letter) (h : ∃ l ∈ w, l ≠ .h) (q : ℝ × OperatorWord) (hq : q ∈ substitute w) :
    ∃ a ∈ q.2, a.flatBad := by
  induction w generalizing q with
  | nil => simp at h
  | cons a w ih =>
    obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_cons,exists_eq_or_imp] at h
    rcases h with ha|hw
    · cases a
      · exact False.elim (ha rfl)
      · simp [localChoices] at hp
        rcases hp with rfl|rfl <;> simp [OperatorLetter.flatBad]
      · simp [localChoices] at hp
        rcases hp with rfl|rfl <;> simp [OperatorLetter.flatBad]
    · obtain ⟨b,hb,hbad⟩ := ih hw q hq'
      exact ⟨b,by simp [hb],hbad⟩

end Novikov.PathCalculus

namespace Novikov.IntegratedWords

open Novikov.Formal Novikov.Formal.Ser Novikov.PathCalculus
open PowerSeries
open scoped MonoidAlgebra

abbrev PureH (u : FreeMonoid Letter) : Prop := ∀ l ∈ u.toList, l = .h

theorem flatWord_list (w : List Letter) : flatWord (w.map Word.gen).prod =
    if (∀ l ∈ w, l = .h) then (w.map Word.gen).prod else 0 := by
  classical
  induction w with
  | nil => simp
  | cons a w ih =>
    cases a <;> simp [flatWord,Word.gen,List.map_cons,List.prod_cons] at *
    simp [ih] 

theorem flatWord_wordOf (u : FreeMonoid Letter) : flatWord (wordOf u) =
    if PureH u then wordOf u else 0 := by
  classical
  exact flatWord_list _

theorem layer_flatMap (a : Ser) (m : ℕ) (v : FreeMonoid Letter) (hv : PureH v) :
    layer (flatMap a) m v = layer a m v := by
  classical
  change (MonoidAlgebra.coeff (FreeAlgebra.equivMonoidAlgebraFreeMonoid (coeff m (flatMap a)))) v = _
  rw [coeff_flatMap]
  have he := congrArg flatWord (wordOf_layer_sum a m)
  rw [← he]
  simp only [map_sum,map_smul,flatWord_wordOf,MonoidAlgebra.coeff_sum,MonoidAlgebra.coeff_smul,Finsupp.finsetSum_apply]
  by_cases hm : v ∈ (layer a m).support
  · rw [Finset.sum_eq_single v]
    · split_ifs
      simp [equiv_wordOf,MonoidAlgebra.coeff_single]
    · intro u hu hne
      split_ifs <;> simp [equiv_wordOf,MonoidAlgebra.coeff_single,hne.symm]
    · exact fun h => (h hm).elim
  · rw [Finsupp.notMem_support_iff.mp hm]
    apply Finset.sum_eq_zero
    intro u hu
    have hne : u ≠ v := fun h => hm (h ▸ hu)
    split_ifs <;> simp [equiv_wordOf,MonoidAlgebra.coeff_single,hne.symm]

end Novikov.IntegratedWords

namespace Novikov.PathCalculus

open Novikov.Formal Novikov.Formal.Ser Novikov.IntegratedWords PowerSeries

theorem Achi_W_bad (m : ℕ) (q : IntegratedWord m) (hq : q ∈ AW.1 m) :
    ∃ a ∈ q.word, a.flatBad := by
  classical
  change q ∈ Achi W (SeriesBound_weaken W_bound (by decide)) m at hq
  unfold Achi at hq
  obtain ⟨u,hu,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  have hbad : ∃ l ∈ u.1.toList, l ≠ .h := by
    by_contra! h
    have he := layer_flatMap W m u.1 h
    rw [flat_W,layer_zero] at he
    exact (Finsupp.mem_support_iff.mp (Finset.mem_toList.mp u.property)) he.symm
  exact substitute_bad u.1.toList hbad r.1 r.property

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem evaluateAW_flat (C : ChartConnection G) (hC : FlatChart C) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G) :
    evaluateSeries C α p AW.1 x y h = 0 := by
  unfold evaluateSeries
  have hz (m : ℕ) : ((AW.1 m).map (fun q => evaluateIntegratedWord C α p q x y h)).sum = 0 := by
    have hu (q : IntegratedWord m) (hq : q ∈ AW.1 m) :
        evaluateIntegratedWord C α p q x y h = 0 :=
      evaluateIntegratedWord_flat_bad C hC α p q (Achi_W_bad m q hq) x y h
    rw [show ((AW.1 m).map (fun q => evaluateIntegratedWord C α p q x y h)) = (AW.1 m).map (fun _ => 0) from
      List.map_congr_left hu]
    simp
  simp_rw [hz,tsum_zero]


omit [CompleteSpace A] in
theorem evaluateIntegratedWord_coeff_zero (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) {m : ℕ} (q : IntegratedWord m)
    (hq : ∀ u, q.multiplier u = 0) (x y : ChartTestValue G) (h : G) :
    evaluateIntegratedWord C α p q x y h = 0 := by
  simp [evaluateIntegratedWord,hq]

def flatWordContribution (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (a : Ser) (m : ℕ) (v : FreeMonoid Letter) (x y : ChartTestValue G) (h : G) : A :=
  if hv : len v=m then
    ((substitute v.toList).attach.map fun q => evaluateIntegratedWord C α p (substituteWord a m v hv q) x y h).sum
  else 0

omit [CompleteSpace A] in
theorem flatWordContribution_zero (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (a : Ser) (m : ℕ) (v : FreeMonoid Letter) (hv : layer a m v = 0) (x y : ChartTestValue G) (h : G) :
    flatWordContribution C α p a m v x y h = 0 := by
  unfold flatWordContribution
  split_ifs with hl
  · have he (q : {q // q ∈ substitute v.toList}) :
        evaluateIntegratedWord C α p (substituteWord a m v hl q) x y h = 0 := by
      apply evaluateIntegratedWord_coeff_zero
      simp [substituteWord,cutMultiplier,hv]
    simp [he]
  · rfl

omit [CompleteSpace A] in
theorem flatWordContribution_bad (C : ChartConnection G) (hC : FlatChart C) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (a : Ser) (m : ℕ) (v : FreeMonoid Letter) (hv : ¬PureH v)
    (x y : ChartTestValue G) (h : G) : flatWordContribution C α p a m v x y h = 0 := by
  classical
  unfold flatWordContribution
  split_ifs with hl
  · have he (q : {q // q ∈ substitute v.toList}) :
        evaluateIntegratedWord C α p (substituteWord a m v hl q) x y h = 0 := by
      apply evaluateIntegratedWord_flat_bad C hC
      exact substitute_bad v.toList (by simpa [PureH] using hv) q.1 q.property
    simp [he]
  · rfl

omit [CompleteSpace A] in
theorem flatWordContribution_eq (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (a b : Ser) (m : ℕ) (v : FreeMonoid Letter)
    (hv : layer a m v = layer b m v) (x y : ChartTestValue G) (h : G) :
    flatWordContribution C α p a m v x y h = flatWordContribution C α p b m v x y h := by
  unfold flatWordContribution
  split_ifs with hl
  · congr 1
    apply List.map_congr_left
    intro q hq
    congr 1
    simp [substituteWord,hv]
  · rfl

omit [CompleteSpace A] in
theorem evaluateLayer_Achi (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (a : Ser) (ha : SeriesBound a 2) (m : ℕ) (x y : ChartTestValue G) (h : G) :
    ((Achi a ha m).map (fun q => evaluateIntegratedWord C α p q x y h)).sum =
      ∑ v ∈ (layer a m).support, flatWordContribution C α p a m v x y h := by
  classical
  unfold Achi
  let L := (layer a m).support.toList.attach
  have hL (S : List {v // v ∈ (layer a m).support.toList}) :
      ((S.flatMap fun v => (substitute v.1.toList).attach.map
        (substituteWord a m v.1 ((ha m).2 v.1 (Finset.mem_toList.mp v.2)).1)).map
          (fun q => evaluateIntegratedWord C α p q x y h)).sum =
      (S.map fun v => flatWordContribution C α p a m v.1 x y h).sum := by
    induction S with
    | nil => simp
    | cons v S ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
      congr 1
      unfold flatWordContribution
      rw [dite_eq_left (((ha m).2 v.1 (Finset.mem_toList.mp v.2)).1)]
      simp [List.map_map,Function.comp_def]
  rw [hL L]
  dsimp only [L]
  rw [List.attach_map_val (f := fun v => flatWordContribution C α p a m v x y h)]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]

omit [CompleteSpace A] in
theorem evaluateSeries_Achi_flatMap (C : ChartConnection G) (hC : FlatChart C) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (a : Ser) (ha : SeriesBound a 2) (hf : SeriesBound (flatMap a) 2)
    (x y : ChartTestValue G) (h : G) :
    evaluateSeries C α p (Achi a ha) x y h = evaluateSeries C α p (Achi (flatMap a) hf) x y h := by
  classical
  unfold evaluateSeries
  apply tsum_congr
  intro m
  rw [evaluateLayer_Achi,evaluateLayer_Achi]
  let S := (layer a m).support ∪ (layer (flatMap a) m).support
  rw [Finset.sum_subset (f := fun v => flatWordContribution C α p a m v x y h)
      (show (layer a m).support ⊆ S from Finset.subset_union_left)
      (fun v _ hv => flatWordContribution_zero C α p a m v (Finsupp.notMem_support_iff.mp hv) x y h),
    Finset.sum_subset (f := fun v => flatWordContribution C α p (flatMap a) m v x y h)
      (show (layer (flatMap a) m).support ⊆ S from Finset.subset_union_right)
      (fun v _ hv => flatWordContribution_zero C α p (flatMap a) m v (Finsupp.notMem_support_iff.mp hv) x y h)]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hp : PureH v
  · exact flatWordContribution_eq C α p a (flatMap a) m v (layer_flatMap a m v hp).symm x y h
  · rw [flatWordContribution_bad C hC α p a m v hp,flatWordContribution_bad C hC α p (flatMap a) m v hp]

theorem flatHomotopyBound : SeriesBound (-hh) 2 :=
  SeriesBound_weaken (bound_neg (Expands.gen_h.layer_bound (by norm_num))) (by decide)

omit [CompleteSpace A] in
theorem evaluateAk_flat (C : ChartConnection G) (hC : FlatChart C) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G) :
    evaluateSeries C α p Ak.1 x y h = evaluateSeries C α p (Achi (-hh) flatHomotopyBound) x y h := by
  have hf : SeriesBound (flatMap k) 2 := by rw [flat_k]; exact flatHomotopyBound
  have he := evaluateSeries_Achi_flatMap C hC α p k (SeriesBound_weaken k_bound (by decide)) hf x y h
  change evaluateSeries C α p Ak.1 x y h = _ at he
  have hcongr (a b : Ser) (hab : a=b) (ha : SeriesBound a 2) (hb : SeriesBound b 2) : Achi a ha = Achi b hb := by subst b; rfl
  rw [hcongr (flatMap k) (-hh) flat_k hf flatHomotopyBound] at he
  exact he


def flatHomotopyRaw : RawSeries := fun m =>
  if hm : m=1 then
    [⟨[⟨.H,.x⟩],by simpa [wordIntervals,OperatorKind.intervalCount] using hm.symm,
      fun u => -(1/2:ℝ)*cutoff (totalTime u)⟩,
    ⟨[⟨.H,.y⟩],by simpa [wordIntervals,OperatorKind.intervalCount] using hm.symm,
      fun u => -(1/2:ℝ)*cutoff (totalTime u)⟩]
  else []

theorem layer_neg_hh (m : ℕ) : layer (-hh) m =
    if m=1 then Finsupp.single (FreeMonoid.of Letter.h) (-1) else 0 := by
  have hterm : term (FreeMonoid.of Letter.h) = hh := by simp [term,hh,wordOf,len,cnt,X_mul]
  simpa [hterm,len,cnt] using layer_term m (-1,FreeMonoid.of Letter.h)

theorem len_h : len (FreeMonoid.of Letter.h) = 1 := by decide

theorem Achi_neg_hh_eq : Achi (-hh) flatHomotopyBound = flatHomotopyRaw := by
  classical
  funext m
  have he := layer_neg_hh m
  by_cases hm : m=1
  · subst m
    have hs : (layer (-hh) 1).support.toList = [FreeMonoid.of Letter.h] := by
      rw [he]
      simp
    let v : {u // u ∈ (layer (-hh) 1).support.toList} := ⟨FreeMonoid.of Letter.h,by rw [hs]; simp⟩
    have hL : (layer (-hh) 1).support.toList.attach = [v] := by
      have hl : ((layer (-hh) 1).support.toList.attach).length = 1 := by simp [hs]
      obtain ⟨w,hw⟩ := List.length_eq_one_iff.mp hl
      rw [hw]
      congr 1
      apply Subtype.ext
      exact List.mem_singleton.mp (hs ▸ w.property)
    unfold Achi
    rw [hL]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change ((substitute (FreeMonoid.of Letter.h).toList).attach.map (substituteWord (-hh) 1 (FreeMonoid.of Letter.h) len_h)) = _
    have hval : layer (-hh) 1 (FreeMonoid.of Letter.h) = -1 := by simp [he]
    let qx : {q // q ∈ substitute (FreeMonoid.of Letter.h).toList} :=
      ⟨(1/2,[⟨.H,.x⟩]),by simp [substitute,localChoices]⟩
    let qy : {q // q ∈ substitute (FreeMonoid.of Letter.h).toList} :=
      ⟨(1/2,[⟨.H,.y⟩]),by simp [substitute,localChoices]⟩
    have hQ : (substitute (FreeMonoid.of Letter.h).toList).attach = [qx,qy] := by
      apply List.map_injective_iff.mpr Subtype.val_injective
      rw [List.attach_map_subtype_val]
      simp [qx,qy,substitute,localChoices]
    rw [hQ,List.map_cons,List.map_cons,List.map_nil]
    simp [qx,qy,substituteWord,hval,flatHomotopyRaw]
    funext u
    simp [cutMultiplier]
  · have hs : (layer (-hh) m).support.toList = [] := by rw [he]; simp [hm]
    have hL : (layer (-hh) m).support.toList.attach = [] := by
      apply List.eq_nil_iff_length_eq_zero.mpr
      simp [hs]
    unfold Achi
    rw [hL]
    simp [flatHomotopyRaw,hm]

omit [CompleteSpace A] in
theorem evaluateAk_flat_homotopy (C : ChartConnection G) (hC : FlatChart C) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G) :
    evaluateSeries C α p Ak.1 x y h = evaluateSeries C α p flatHomotopyRaw x y h := by
  rw [← Achi_neg_hh_eq]
  exact evaluateAk_flat C hC α p x y h

end Novikov.PathCalculus
