module

public import Novikov.SeriesSample
public import Novikov.TimeProductIntegration

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Sampling Cut Bost IntegratedWords MeasureTheory Set Function
open scoped Classical ENNReal Matrix.Norms.Operator

variable {G : Type*} {l r : RawSeries}

def sumWordIndexEquiv (G : Type*) (l r : RawSeries) :
    WordIndex G l ⊕ WordIndex G r ≃ WordIndex G (sumRaw l r) :=
  (Equiv.sigmaSumDistrib (fun m => Fin (l m).length × (Fin (m+1) → G))
    (fun m => Fin (r m).length × (Fin (m+1) → G))).symm.trans <|
  Equiv.sigmaCongrRight fun m => (Equiv.sumProdDistrib _ _ _).symm.trans
    (Equiv.prodCongr (finSumFinEquiv.trans (finCongr (List.length_append (as:=l m) (bs:=r m)).symm)) (Equiv.refl _))

def sumWordPointLeft (x : WordPoint G l) : WordPoint G (sumRaw l r) :=
  ⟨sumWordIndexEquiv G l r (.inl x.1),x.2⟩

def sumWordPointRight (x : WordPoint G r) : WordPoint G (sumRaw l r) :=
  ⟨sumWordIndexEquiv G l r (.inr x.1),x.2⟩

theorem sumWordPointLeft_term (x : WordPoint G l) : (sumWordPointLeft (r:=r) x).1.term = x.1.term := by
  rcases x with ⟨⟨m,j,g⟩,u⟩
  change (l m++r m)[j.val] = (l m)[j.val]
  exact List.getElem_append_left j.isLt

theorem sumWordPointRight_term (x : WordPoint G r) : (sumWordPointRight (l:=l) x).1.term = x.1.term := by
  rcases x with ⟨⟨m,j,g⟩,u⟩
  change (l m++r m)[(l m).length+j.val] = (r m)[j.val]
  rw [List.getElem_append_right (by simp)]
  simp

theorem sumWordPointLeft_measurable : Measurable (sumWordPointLeft (G:=G) (l:=l) (r:=r)) := by
  intro E hE
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro i
  exact measurable_sigma_mk (sumWordIndexEquiv G l r (.inl i)) hE

theorem sumWordPointRight_measurable : Measurable (sumWordPointRight (G:=G) (l:=l) (r:=r)) := by
  intro E hE
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro i
  exact measurable_sigma_mk (sumWordIndexEquiv G l r (.inr i)) hE

theorem wordPoint_measurableEmbedding_of_indices {a b : RawSeries}
    (f : WordPoint G a → WordPoint G b) (g : WordIndex G a → WordIndex G b) (hg : Injective g)
    (hf : Measurable f) (hfg : ∀ x, (f x).1 = g x.1)
    (forall_fiber : ∀ (i : WordIndex G a), ∃ e : Times i.1 ≃ᵐ Times (g i).1, ∀ u, f ⟨i,u⟩ = ⟨g i,e u⟩) :
    MeasurableEmbedding f := by
  choose e he using forall_fiber
  refine ⟨?_,hf,?_⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    have hh : i=j := hg ((hfg ⟨i,u⟩).symm.trans ((congrArg Sigma.fst h).trans (hfg ⟨j,v⟩)))
    subst j
    rw [he,he] at h
    exact congrArg (Sigma.mk i) ((e i).injective (sigma_mk_injective (β:=fun j : WordIndex G b => Times j.1) h))
  · intro S hS
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro j
    change MeasurableSet ((Sigma.mk (β:=fun j : WordIndex G b => Times j.1) j) ⁻¹' (f '' S))
    by_cases h : j ∈ range g
    · obtain ⟨i,rfl⟩ := h
      have ht : (Sigma.mk (β:=fun j : WordIndex G b => Times j.1) (g i)) ⁻¹' (f '' S) =
          (e i).symm ⁻¹' ((Sigma.mk (β:=fun j : WordIndex G a => Times j.1) i) ⁻¹' S) := by
        ext u
        constructor
        · rintro ⟨⟨k,v⟩,hv,hkv⟩
          rw [he] at hkv
          have hk : k=i := hg (congrArg Sigma.fst hkv)
          subst k
          have hv' : e i v = u := sigma_mk_injective (β:=fun j : WordIndex G b => Times j.1) hkv
          simpa only [preimage,mem_ofPred,← hv',(e i).symm_apply_apply] using hv
        · intro hu
          exact ⟨⟨i,(e i).symm u⟩,hu,by rw [he,(e i).apply_symm_apply]⟩
      rw [ht]
      exact (e i).symm.measurable (measurable_sigma_mk i hS)
    · have ht : (Sigma.mk (β:=fun j : WordIndex G b => Times j.1) j) ⁻¹' (f '' S) = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro u ⟨x,_,hx⟩
        exact h ⟨x.1,(hfg x).symm.trans (congrArg Sigma.fst hx)⟩
      rw [ht]
      exact MeasurableSet.empty

theorem sumWordPointLeft_measurableEmbedding : MeasurableEmbedding (sumWordPointLeft (G:=G) (l:=l) (r:=r)) := by
  apply wordPoint_measurableEmbedding_of_indices _ (fun i=>sumWordIndexEquiv G l r (.inl i))
    ((sumWordIndexEquiv G l r).injective.comp Sum.inl_injective) sumWordPointLeft_measurable (fun _=>rfl)
  intro i
  exact ⟨MeasurableEquiv.refl _,fun _=>rfl⟩

theorem sumWordPointRight_measurableEmbedding : MeasurableEmbedding (sumWordPointRight (G:=G) (l:=l) (r:=r)) := by
  apply wordPoint_measurableEmbedding_of_indices _ (fun i=>sumWordIndexEquiv G l r (.inr i))
    ((sumWordIndexEquiv G l r).injective.comp Sum.inr_injective) sumWordPointRight_measurable (fun _=>rfl)
  intro i
  exact ⟨MeasurableEquiv.refl _,fun _=>rfl⟩

theorem wordMeasure_sumRaw : wordMeasure G (sumRaw l r) =
    (wordMeasure G l).map (sumWordPointLeft (r:=r)) + (wordMeasure G r).map (sumWordPointRight (l:=l)) := by
  let E := sumWordIndexEquiv G l r
  let F := wordFiberMeasure (G:=G) (l:=sumRaw l r)
  have hL (i : WordIndex G l) : (wordFiberMeasure i).map (sumWordPointLeft (r:=r)) = F (E (.inl i)) := by
    unfold wordFiberMeasure F
    rw [Measure.map_map sumWordPointLeft_measurable (measurable_sigma_mk i)]
    rfl
  have hR (i : WordIndex G r) : (wordFiberMeasure i).map (sumWordPointRight (l:=l)) = F (E (.inr i)) := by
    unfold wordFiberMeasure F
    rw [Measure.map_map sumWordPointRight_measurable (measurable_sigma_mk i)]
    rfl
  change Measure.sum F = (Measure.sum (wordFiberMeasure (G:=G) (l:=l))).map (sumWordPointLeft (r:=r)) +
    (Measure.sum (wordFiberMeasure (G:=G) (l:=r))).map (sumWordPointRight (l:=l))
  rw [Measure.map_sum sumWordPointLeft_measurable.aemeasurable,Measure.map_sum sumWordPointRight_measurable.aemeasurable]
  simp_rw [hL,hR]
  apply Measure.ext
  intro S hS
  rw [Measure.add_apply,Measure.sum_apply _ hS,Measure.sum_apply _ hS,Measure.sum_apply _ hS,← (E.tsum_eq (fun i=>F i S))]
  exact Summable.tsum_sum ENNReal.summable ENNReal.summable

variable {X A : Type*} [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] [Fintype X] {N : ℕ}
    (C : ChartConnection G) (weight : RowIndex G → ℝ) (p : Matrix d d (CutAlgebra α)) (s : PositionField G N)
    (cells : X→Set (RowIndex G)) (points : X→RowIndex G)

theorem kernelSide_congr_term {m : ℕ} {a b : IntegratedWord m} (hf : a=b) (u : Times m) (g : Fin (m+1)→G) (hu : u∈orthant m)
    (ha : ∀ s, 2 ≤ IntegratedWords.sideTime a s u) (hb : ∀ s, 2 ≤ IntegratedWords.sideTime b s u) (t : Side) : kernelSide a u g hu ha t = kernelSide b u g hu hb t := by
  subst b
  rfl

omit [Fintype X] in
theorem sampleTerm_sum_left (x : WordPoint G l) :
    sampleTerm (sumWordPointLeft (r:=r) x) C weight p s cells points = sampleTerm x C weight p s cells points := by
  have he := sumWordPointLeft_term (r:=r) x
  have hp : (sumWordPointLeft (r:=r) x).active ↔ x.active := by
    unfold WordPoint.active
    rw [he]
    rfl
  unfold sampleTerm
  by_cases h : x.active
  · rw [dite_eq_left (hp.mpr h),dite_eq_left h]
    unfold WordPoint.side WordPoint.scalar WordPoint.increments
    congr 1
    · exact kernelSide_congr_term he _ _ _ _ _ _
    · exact kernelSide_congr_term he _ _ _ _ _ _
    · rw [he]
      rfl
  · rw [dite_eq_right (fun hx=>h (hp.mp hx)),dite_eq_right h]

omit [Fintype X] in
theorem sampleTerm_sum_right (x : WordPoint G r) :
    sampleTerm (sumWordPointRight (l:=l) x) C weight p s cells points = sampleTerm x C weight p s cells points := by
  have he := sumWordPointRight_term (l:=l) x
  have hp : (sumWordPointRight (l:=l) x).active ↔ x.active := by
    unfold WordPoint.active
    rw [he]
    rfl
  unfold sampleTerm
  by_cases h : x.active
  · rw [dite_eq_left (hp.mpr h),dite_eq_left h]
    unfold WordPoint.side WordPoint.scalar WordPoint.increments
    congr 1
    · exact kernelSide_congr_term he _ _ _ _ _ _
    · exact kernelSide_congr_term he _ _ _ _ _ _
    · rw [he]
      rfl
  · rw [dite_eq_right (fun hx=>h (hp.mp hx)),dite_eq_right h]

attribute [local instance] transferMatrixNorm transferMatrixENorm transferMatrixComplete

theorem seriesSample_sumRaw
    (hL : Integrable (fun x : WordPoint G l => (sampleTerm x C weight p s cells points).value) (wordMeasure G l))
    (hR : Integrable (fun x : WordPoint G r => (sampleTerm x C weight p s cells points).value) (wordMeasure G r)) :
    seriesSample C weight s cells points p (sumRaw l r) = seriesSample C weight s cells points p l + seriesSample C weight s cells points p r := by
  let F := fun x : WordPoint G (sumRaw l r) => (sampleTerm x C weight p s cells points).value
  let f := sumWordPointLeft (G:=G) (l:=l) (r:=r)
  let g := sumWordPointRight (G:=G) (l:=l) (r:=r)
  have hl : F ∘ f = fun x : WordPoint G l => (sampleTerm x C weight p s cells points).value :=
    funext fun x => by
      change (sampleTerm (sumWordPointLeft (r:=r) x) C weight p s cells points).value = _
      rw [sampleTerm_sum_left]
  have hr : F ∘ g = fun x : WordPoint G r => (sampleTerm x C weight p s cells points).value :=
    funext fun x => by
      change (sampleTerm (sumWordPointRight (l:=l) x) C weight p s cells points).value = _
      rw [sampleTerm_sum_right]
  have hfi : MeasurableEmbedding f := sumWordPointLeft_measurableEmbedding
  have hgi : MeasurableEmbedding g := sumWordPointRight_measurableEmbedding
  have h₁ : Integrable F ((wordMeasure G l).map f) := hfi.integrable_map_iff.mpr (hl.symm ▸ hL)
  have h₂ : Integrable F ((wordMeasure G r).map g) := hgi.integrable_map_iff.mpr (hr.symm ▸ hR)
  change (∫ x, F x ∂wordMeasure G (sumRaw l r)) = _
  rw [wordMeasure_sumRaw,integral_add_measure h₁ h₂,hfi.integral_map,hgi.integral_map]
  exact congrArg₂ (·+·) (congrArg (fun h => ∫ x, h x ∂wordMeasure G l) hl) (congrArg (fun h => ∫ x, h x ∂wordMeasure G r) hr)

theorem seriesSample_zeroRaw : seriesSample C weight s cells points p zeroRaw = 0 := by
  have : IsEmpty (WordIndex G zeroRaw) := ⟨fun x => Fin.elim0 x.2.1⟩
  have hz : wordMeasure G zeroRaw = 0 := by
    apply Measure.ext
    intro E hE
    simp [wordMeasure]
  simp [seriesSample,hz]

end Novikov.PathCalculus
