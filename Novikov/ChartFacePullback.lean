module

public import Novikov.PathAffine
public import Novikov.PathTests

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Matrix
open scoped ContDiff Topology

def axisMinor {k : ℕ} (I : Finset ℤ) (v : Fin k → ℤ→ℝ) : ℝ :=
  if h : I.card=k then (Matrix.of fun i j : Fin k => v j (I.orderEmbOfFin h i)).det else 0

def evaluateAxes {k : ℕ} (S : Finset ℤ) (f : Gr ℝ) (v : Fin k → ℤ→ℝ) : ℝ :=
  ∑ I ∈ S.powerset, f I * axisMinor I v

theorem evaluateDifferentialForm_eq_axes {n k : ℕ} (f : Gr ℝ) (v : Fin k → Fin n →ℝ) :
    evaluateDifferentialForm f v = evaluateAxes (chartAxes n) f (fun j => cutCoordinates (v j)) := by
  unfold evaluateDifferentialForm evaluateAxes axisMinor
  apply Finset.sum_congr rfl
  intro I hI
  split_ifs
  · rfl
  · simp

theorem orderEmbOfFin_push (π : Gr.Reidx) (I : Finset ℤ) {k : ℕ} (hI : I.card=k) (hπ : Set.InjOn π I) :
    ∀ i : Fin k, (I.image π).orderEmbOfFin (by rw [Finset.card_image_iff.mpr hπ,hI]) i =
      π (I.orderEmbOfFin hI i) := by
  have hc : (I.image π).card=k := (Finset.card_image_iff.mpr hπ).trans hI
  have hm : StrictMono (fun i : Fin k => π (I.orderEmbOfFin hI i)) := by
    intro i j hij
    have hle := π.mono ((I.orderEmbOfFin hI).monotone hij.le)
    refine lt_of_le_of_ne hle ?_
    intro he
    exact (ne_of_lt hij) ((I.orderEmbOfFin hI).injective (hπ (I.orderEmbOfFin_mem hI i) (I.orderEmbOfFin_mem hI j) he))
  intro i
  exact (congrFun (Finset.orderEmbOfFin_unique hc
    (fun j => Finset.mem_image_of_mem π (I.orderEmbOfFin_mem hI j)) hm) i).symm

theorem axisMinor_push_injective {k : ℕ} (π : Gr.Reidx) (I : Finset ℤ) (hπ : Set.InjOn π I)
    (v : Fin k→ℤ→ℝ) :
    axisMinor (I.image π) v = axisMinor I (fun j i => v j (π i)) := by
  have he : (I.image π).card = I.card := Finset.card_image_iff.mpr hπ
  unfold axisMinor
  by_cases hI : I.card=k
  · rw [dite_eq_left (he.trans hI),dite_eq_left hI]
    congr 1
    ext i j
    simp [orderEmbOfFin_push π I hI hπ i]
  · rw [dite_eq_right (fun h => hI (he.symm.trans h)),dite_eq_right hI]

theorem axisMinor_push_noninjective {k : ℕ} (π : Gr.Reidx) (I : Finset ℤ) (hπ : ¬Set.InjOn π I)
    (v : Fin k→ℤ→ℝ) : axisMinor I (fun j i => v j (π i)) = 0 := by
  unfold axisMinor
  split_ifs with hI
  · have hbad : ∃ a ∈ I, ∃ b ∈ I, π a = π b ∧ a ≠ b := by
      by_contra! hh
      apply hπ
      intro a ha b hb he
      exact hh a ha b hb he
    obtain ⟨a,ha,b,hb,hab,hne⟩ := hbad
    obtain ⟨i,hi⟩ := (I.orderIsoOfFin hI).surjective ⟨a,ha⟩
    obtain ⟨j,hj⟩ := (I.orderIsoOfFin hI).surjective ⟨b,hb⟩
    have hi' : I.orderEmbOfFin hI i=a := congrArg Subtype.val hi
    have hj' : I.orderEmbOfFin hI j=b := congrArg Subtype.val hj
    have hij : i≠j := fun e => hne (hi'.symm.trans ((congrArg (I.orderEmbOfFin hI) e).trans hj'))
    apply Matrix.det_zero_of_row_eq hij
    funext s
    simp [hi',hj',hab]
  · rfl

theorem push_supportedOn (π : Gr.Reidx) (S T : Finset ℤ) (hST : S.image π ⊆ T) (f : Gr ℝ)
    (hf : supportedOn S f) : supportedOn T (Gr.push π f) := by
  intro I hI
  rw [Gr.push_apply]
  apply Finset.sum_eq_zero
  intro J hJ
  apply hf
  intro hJS
  exact hI (((Gr.Reidx.mem_lifts.mp hJ).2).symm ▸ (Finset.image_subset_image hJS).trans hST)

theorem push_coeff_on_support (π : Gr.Reidx) (S K : Finset ℤ) (f : Gr ℝ) (hf : supportedOn S f) :
    Gr.push π f K = ∑ I ∈ S.powerset, if I ∈ π.lifts K then f I else 0 := by
  classical
  rw [Gr.push_apply,← Finset.sum_filter]
  have h : (π.lifts K).filter (fun I => I ⊆ S) = S.powerset.filter (fun I => I ∈ π.lifts K) := by
    ext I
    simp [and_comm]
  rw [← h]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro I hI hnot
  exact hf I (by simpa [hI] using hnot)

theorem evaluateAxes_push {k : ℕ} (π : Gr.Reidx) (S T : Finset ℤ) (hST : S.image π ⊆ T)
    (f : Gr ℝ) (hf : supportedOn S f) (v : Fin k→ℤ→ℝ) :
    evaluateAxes T (Gr.push π f) v = evaluateAxes S f (fun j i => v j (π i)) := by
  classical
  unfold evaluateAxes
  simp only [push_coeff_on_support π S _ f hf,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases hπ : Set.InjOn π I
  · have hK : I.image π ∈ T.powerset := Finset.mem_powerset.mpr
      ((Finset.image_subset_image (Finset.mem_powerset.mp hI)).trans hST)
    rw [Finset.sum_eq_single (I.image π)]
    · have hl : I ∈ π.lifts (I.image π) := Gr.Reidx.mem_lifts.mpr ⟨(Finset.card_image_iff.mpr hπ).symm,rfl⟩
      simp [hl,axisMinor_push_injective π I hπ v]
    · intro K hK hne
      have hl : I ∉ π.lifts K := fun h => hne (Gr.Reidx.mem_lifts.mp h).2.symm
      simp [hl]
    · exact fun h => (h hK).elim
  · have hnot (K : Finset ℤ) : I ∉ π.lifts K := fun h => hπ (π.injOn_of_mem_lifts h)
    simp [hnot,axisMinor_push_noninjective π I hπ v]

def axisBasis (I : Finset ℤ) : Fin I.card→ℤ→ℝ := fun j i => if i=I.orderEmbOfFin rfl j then 1 else 0

theorem axisMinor_basis_same (I : Finset ℤ) : axisMinor I (axisBasis I) = 1 := by
  unfold axisMinor axisBasis
  rw [dite_eq_left rfl]
  have he : (Matrix.of fun i j : Fin I.card => if I.orderEmbOfFin rfl i = I.orderEmbOfFin rfl j then 1 else (0:ℝ)) = 1 := by
    ext i j
    simp [Matrix.one_apply,(I.orderEmbOfFin rfl).injective.eq_iff]
  rw [he,Matrix.det_one]

theorem axisMinor_basis_other (I J : Finset ℤ) (hIJ : J ≠ I) : axisMinor J (axisBasis I) = 0 := by
  unfold axisMinor
  split_ifs with hJ
  · obtain ⟨j,hj,hji⟩ : ∃ j ∈ J, j ∉ I := by
      by_contra! h
      exact hIJ (Finset.eq_of_subset_of_card_le h (by rw [hJ]))
    obtain ⟨i,hi⟩ := (J.orderIsoOfFin hJ).surjective ⟨j,hj⟩
    have hj' : J.orderEmbOfFin hJ i=j := congrArg Subtype.val hi
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro s
    simp only [Matrix.of_apply,axisBasis,hj']
    have hne : j ≠ I.orderEmbOfFin rfl s := fun e => hji (by rw [e]; exact I.orderEmbOfFin_mem rfl s)
    rw [ite_eq_right hne]
  · rfl

theorem evaluateAxes_basis (S I : Finset ℤ) (hI : I ⊆ S) (f : Gr ℝ) :
    evaluateAxes S f (axisBasis I) = f I := by
  unfold evaluateAxes
  rw [Finset.sum_eq_single I]
  · rw [axisMinor_basis_same,mul_one]
  · intro J hJ hne
    rw [axisMinor_basis_other I J hne,mul_zero]
  · exact fun h => (h (Finset.mem_powerset.mpr hI)).elim

theorem evaluateAxes_ext (S : Finset ℤ) (f g : Gr ℝ) (hf : supportedOn S f) (hg : supportedOn S g)
    (h : ∀ k (v : Fin k→ℤ→ℝ), evaluateAxes S f v = evaluateAxes S g v) : f = g := by
  ext I
  by_cases hI : I ⊆ S
  · simpa only [evaluateAxes_basis S I hI] using h I.card (axisBasis I)
  · rw [hf I hI,hg I hI]


theorem cutCoordinates_basis {n : ℕ} (I : Finset ℤ) (hI : I ⊆ chartAxes n) (j : Fin I.card) :
    cutCoordinates (fun i : Fin n => axisBasis I j (i:ℤ)) = axisBasis I j := by
  funext i
  unfold cutCoordinates
  split_ifs with hi
  · change axisBasis I j (i.toNat:ℤ) = axisBasis I j i
    rw [Int.toNat_of_nonneg hi.1]
  · have hne : i ≠ I.orderEmbOfFin rfl j := by
      intro h
      have h' := Finset.mem_Ico.mp (hI (h ▸ I.orderEmbOfFin_mem rfl j))
      omega
    simp [axisBasis,hne]

theorem evaluateDifferentialForm_basis {n : ℕ} (f : Gr ℝ) (I : Finset ℤ) (hI : I ⊆ chartAxes n) :
    evaluateDifferentialForm f (fun j : Fin I.card => fun i : Fin n => axisBasis I j (i:ℤ)) = f I := by
  rw [evaluateDifferentialForm_eq_axes]
  simp_rw [cutCoordinates_basis I hI]
  exact evaluateAxes_basis _ _ hI f

theorem evaluateDifferentialForm_zero_vector {n k : ℕ} (f : Gr ℝ) (v : Fin k→Fin n→ℝ) (j : Fin k)
    (hj : v j = 0) : evaluateDifferentialForm f v = 0 := by
  unfold evaluateDifferentialForm
  apply Finset.sum_eq_zero
  intro I hI
  split_ifs with h
  · have hz : Matrix.det (fun i j : Fin k => cutCoordinates (v j) (I.orderEmbOfFin h i)) = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro i
      rw [hj]
      simp [cutCoordinates]
    rw [hz,mul_zero]
  · rfl

variable {G : Type*} [Group G]

def fullLastPlot {n : ℕ} (labels : Fin (n+2)→G) : ChartPlot G (n+1) :=
  ⟨n+1,labels,id,contDiff_id⟩

def forgetLastPlot {n : ℕ} (labels : Fin (n+2)→G) : ChartPlot G (n+1) :=
  ⟨n, fun i => labels i.castSucc, fun v i => v i.castSucc,
    contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin (n+1)=>ℝ) i.castSucc⟩

omit [Group G] in
theorem fullLastPlot_fderiv {n : ℕ} (labels : Fin (n+2)→G) (w z : Fin (n+1)→ℝ) :
    fderiv ℝ (fullLastPlot labels).cutMap w z = z := by
  change fderiv ℝ id w z = z
  rw [fderiv_id]
  rfl

omit [Group G] in
theorem forgetLastPlot_fderiv {n : ℕ} (labels : Fin (n+2)→G) (w z : Fin (n+1)→ℝ) :
    fderiv ℝ (forgetLastPlot labels).cutMap w z = fun i => z i.castSucc := by
  let L : (Fin (n+1)→ℝ) →L[ℝ] (Fin n→ℝ) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc
  exact DFunLike.congr_fun L.hasFDerivAt.fderiv z

def lastRegion (n : ℕ) (b : ℝ) : Set (Fin (n+1)→ℝ) :=
  {w | StrictMono w ∧ (∀ i, w i < 0) ∧ b < w (Fin.last n)}

theorem lastRegion_open (n : ℕ) (b : ℝ) : IsOpen (lastRegion n b) := by
  have h : lastRegion n b =
      (⋂ i : Fin (n+1), ⋂ j : Fin (n+1), ⋂ (_ : i<j), {w | w i < w j}) ∩
      (⋂ i : Fin (n+1), {w | w i < 0}) ∩ {w | b < w (Fin.last n)} := by
    ext w
    simp only [lastRegion,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨⟨fun _ _ hij => h.1 hij,h.2.1⟩,h.2.2⟩
    · intro h
      exact ⟨fun i j hij => h.1.1 i j hij,h.1.2,h.2⟩
  rw [h]
  refine IsOpen.inter (IsOpen.inter ?_ ?_) ?_
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)
  · exact isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply _) continuous_const
  · exact isOpen_lt continuous_const (continuous_apply _)

omit [Group G] in
theorem fullLastPlot_valid {n : ℕ} (labels : Fin (n+2)→G) {b : ℝ} {w : Fin (n+1)→ℝ}
    (hw : w ∈ lastRegion n b) : (fullLastPlot labels).validAt w :=
  ⟨hw.1.monotone,fun i => (hw.2.1 i).le⟩

omit [Group G] in
theorem forgetLastPlot_valid {n : ℕ} (labels : Fin (n+2)→G) {b : ℝ} {w : Fin (n+1)→ℝ}
    (hw : w ∈ lastRegion n b) : (forgetLastPlot labels).validAt w :=
  ⟨fun i j hij => hw.1.monotone (by exact hij),fun i => (hw.2.1 i.castSucc).le⟩

theorem cutIndex_forgetLast {n : ℕ} (w : Fin (n+1)→ℝ) (t : ℝ) (ht : t < w (Fin.last n)) :
    Chart.cutIndex w t = (Chart.cutIndex (fun i : Fin n => w i.castSucc) t).castSucc := by
  apply Fin.ext
  change (Finset.univ.filter fun i => w i ≤ t).card =
    (Finset.univ.filter fun i : Fin n => w i.castSucc ≤ t).card
  have hw : w = Fin.snoc (fun i : Fin n => w i.castSucc) (w (Fin.last n)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  conv_lhs => rw [hw]
  rw [Chart.card_filter_snoc]
  simp [not_le_of_gt ht]

omit [Group G] in
theorem fullLastPlot_same_path {n : ℕ} (labels : Fin (n+2)→G) {b : ℝ} {w : Fin (n+1)→ℝ}
    (hw : w ∈ lastRegion n b) (hp : (fullLastPlot labels).validAt w) (hq : (forgetLastPlot labels).validAt w)
    (t : UnitTime) (ht : (t:ℝ) < b) :
    ((fullLastPlot labels).valueAt w hp).value t =
      ((forgetLastPlot labels).valueAt w hq).value t := by
  change labels (Chart.cutIndex w t) = labels ((Chart.cutIndex (fun i : Fin n => w i.castSucc) t).castSucc)
  rw [cutIndex_forgetLast w t (ht.trans hw.2.2)]

omit [Group G] in
theorem forgetLast_chart_regular {n : ℕ} (f : ChartFamily G) (hf : chartFiniteAxes f)
    {a b : ℝ} (hc : chartCompatibleOn a b f) (labels : Fin (n+2)→G) (w : Fin (n+1)→ℝ)
    (hw : w ∈ lastRegion n b) :
    f (n+1) labels (cutCoordinates w) =
      f n (fun i => labels i.castSucc) (cutCoordinates (fun i : Fin n => w i.castSucc)) := by
  have hcompat := hc (n+1) (fullLastPlot labels) (forgetLastPlot labels) (lastRegion n b) (lastRegion_open n b)
      (fun w hw => ⟨fullLastPlot_valid labels hw,forgetLastPlot_valid labels hw⟩)
      (fun w hw hp hq t _ ht => fullLastPlot_same_path labels hw hp hq t ht) w hw
  ext I
  by_cases hI : I ⊆ chartAxes (n+1)
  · let v : Fin I.card→Fin (n+1)→ℝ := fun j i => axisBasis I j (i:ℤ)
    have he := hcompat I.card v
    simp only [ChartPlot.pullbackValue,fullLastPlot_fderiv,forgetLastPlot_fderiv] at he
    change evaluateDifferentialForm (f (n+1) labels (cutCoordinates w)) v =
      evaluateDifferentialForm (f n (fun i => labels i.castSucc)
        (cutCoordinates (fun i : Fin n => w i.castSucc))) (fun j i => axisBasis I j (i:ℤ)) at he
    rw [show evaluateDifferentialForm (f (n+1) labels (cutCoordinates w)) v =
      f (n+1) labels (cutCoordinates w) I from evaluateDifferentialForm_basis _ I hI] at he
    by_cases hI' : I ⊆ chartAxes n
    · exact he.trans (evaluateDifferentialForm_basis (f n (fun i => labels i.castSucc) (cutCoordinates (fun i : Fin n => w i.castSucc))) I hI')
    · have hn : (n:ℤ) ∈ I := by
        obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp hI'
        have hp := Finset.mem_Ico.mp (hI hi)
        have hne : ¬ (0 ≤ i ∧ i < (n:ℤ)) := by simpa [chartAxes] using hn
        have heq : i=(n:ℤ) := by omega
        exact heq ▸ hi
      obtain ⟨j,hj⟩ := (I.orderIsoOfFin rfl).surjective ⟨n,hn⟩
      have hlast : I.orderEmbOfFin rfl j=(n:ℤ) := congrArg Subtype.val hj
      have hz : (fun i : Fin n => axisBasis I j (i:ℤ)) = 0 := by
        funext i
        simp [axisBasis,hlast,show (i:ℤ) ≠ (n:ℤ) by omega]
      rw [evaluateDifferentialForm_zero_vector _ _ j hz] at he
      rwa [hf n _ _ I hI']
  · have hsub : chartAxes n ⊆ chartAxes (n+1) := by
      intro i hi
      simp [chartAxes] at hi ⊢
      omega
    rw [hf (n+1) labels _ I hI,hf n _ _ I (fun h => hI (h.trans hsub))]


omit [Group G] in
theorem chartSmooth_coeff_contDiff {f : ChartFamily G} (hf : chartSmooth f) (n : ℕ) (labels : Fin (n+1)→G) (I : Finset ℤ) :
    ContDiff ℝ ∞ (fun v : Fin n→ℝ => f n labels (cutCoordinates v) I) := by
  apply (hf n labels I).contDiff_comp (γ := cutCoordinates) (chartAxes n) (fun _ => 0)
  · intro v i hi
    have h : ¬ (0 ≤ i ∧ i.toNat < n) := by
      intro h'
      apply hi
      simp [chartAxes]
      omega
    simp [cutCoordinates,h]
  · intro i hi
    have h : 0 ≤ i ∧ i.toNat < n := by
      have hp := Finset.mem_Ico.mp hi
      omega
    simpa only [cutCoordinates,dite_eq_left h] using
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) ⟨i.toNat,h.2⟩)

def strictifyCuts {n : ℕ} (v : Fin (n+1)→ℝ) (t : ℝ) : Fin (n+1)→ℝ :=
  fun i => v i - t*((n+1:ℝ)-i.val)

theorem strictifyCuts_continuous {n : ℕ} (v : Fin (n+1)→ℝ) : Continuous (strictifyCuts v) :=
  continuous_pi fun _ => continuous_const.sub (continuous_id.mul continuous_const)

@[simp] theorem strictifyCuts_zero {n : ℕ} (v : Fin (n+1)→ℝ) : strictifyCuts v 0 = v := by funext i; simp [strictifyCuts]

theorem strictifyCuts_mem_region {n : ℕ} {b : ℝ} (v : Fin (n+1)→ℝ)
    (hv : validCutCoordinates v) (t : ℝ) (ht : 0 < t) (hb : t < v (Fin.last n)-b) :
    strictifyCuts v t ∈ lastRegion n b := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    change v i - t*((n+1:ℝ)-i.val) < v j - t*((n+1:ℝ)-j.val)
    have hj : (i.val:ℝ) < j.val := by exact_mod_cast hij
    linarith [hv.1 hij.le,mul_lt_mul_of_pos_left (sub_lt_sub_left hj (n+1:ℝ)) ht]
  · intro i
    have hi : (i.val:ℝ) < n+1 := by exact_mod_cast i.isLt
    unfold strictifyCuts
    linarith [hv.2 i,mul_pos ht (sub_pos.mpr hi)]
  · simpa [strictifyCuts] using (show b < v (Fin.last n)-t by linarith)

omit [Group G] in
theorem forgetLast_chart {n : ℕ} (f : ChartFamily G) (hs : chartSmooth f) (hf : chartFiniteAxes f)
    {a b : ℝ} (hc : chartCompatibleOn a b f) (labels : Fin (n+2)→G) (w : Fin (n+1)→ℝ)
    (hw : validCutCoordinates w) (hb : b < w (Fin.last n)) :
    f (n+1) labels (cutCoordinates w) =
      f n (fun i => labels i.castSucc) (cutCoordinates (fun i : Fin n => w i.castSucc)) := by
  ext I
  let L := strictifyCuts w
  have hL : Filter.Tendsto L (𝓝[>] (0:ℝ)) (𝓝 w) := by
    simpa [L] using ((strictifyCuts_continuous w).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  let R := fun v : Fin (n+1)→ℝ => (fun i : Fin n => v i.castSucc)
  have hR : Continuous R := continuous_pi fun _ => continuous_apply _
  have h₁ := (chartSmooth_coeff_contDiff hs (n+1) labels I).continuous.continuousAt.tendsto.comp hL
  have h₂ := (chartSmooth_coeff_contDiff hs n (fun i => labels i.castSucc) I).continuous.continuousAt.tendsto.comp
    (hR.continuousAt.tendsto.comp hL)
  apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hb))] with t ht htb
  exact congrArg (fun F : Gr ℝ => F I) (forgetLast_chart_regular f hf hc labels (L t) (strictifyCuts_mem_region w hw t ht htb))

def ambientLastRegion (n : ℕ) (b : ℝ) : Set (ℤ→ℝ) :=
  {v | (fun i : Fin (n+1) => v i.val) ∈ lastRegion n b}

omit [Group G] in
theorem forgetLast_ambient_regular {n : ℕ} (f : ChartFamily G) (hf : chartFiniteAxes f) (hd : chartFiniteDependence f)
    {a b : ℝ} (hc : chartCompatibleOn a b f) (labels : Fin (n+2)→G)
    (v : ℤ→ℝ) (hv : v ∈ ambientLastRegion n b) :
    f (n+1) labels v = f n (fun i => labels i.castSucc) v := by
  let w : Fin (n+1)→ℝ := fun i => v i.val
  have h₁ : f (n+1) labels v = f (n+1) labels (cutCoordinates w) := by
    apply hd
    intro i hi
    have hi' : 0 ≤ i ∧ i.toNat < n+1 := by have := Finset.mem_Ico.mp hi; omega
    simp [w,cutCoordinates,hi',Int.toNat_of_nonneg hi'.1]
  have h₂ : f n (fun i => labels i.castSucc) v =
      f n (fun i => labels i.castSucc) (cutCoordinates (fun i : Fin n => w i.castSucc)) := by
    apply hd
    intro i hi
    have hi' : 0 ≤ i ∧ i.toNat < n := by have := Finset.mem_Ico.mp hi; omega
    simp [w,cutCoordinates,hi',Int.toNat_of_nonneg hi'.1]
  rw [h₁,h₂]
  exact forgetLast_chart_regular f hf hc labels w hv

theorem ambientLastRegion_update_eventually {n : ℕ} {b : ℝ} {v : ℤ→ℝ}
    (hv : v ∈ ambientLastRegion n b) (i : ℤ) :
    ∀ᶠ t in 𝓝 (v i), Function.update v i t ∈ ambientLastRegion n b := by
  have hc : Continuous (fun t : ℝ => (fun j : Fin (n+1) => Function.update v i t j.val)) := by
    apply continuous_pi
    intro j
    by_cases h : (j.val:ℤ)=i
    · simp only [h,Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne h]; exact continuous_const
  exact ((lastRegion_open n b).preimage hc).mem_nhds (by simpa [Function.update_eq_self,ambientLastRegion] using hv)

omit [Group G] in
theorem forgetLast_ambient_derivs {n : ℕ} (f : ChartFamily G) (hf : chartFiniteAxes f) (hd : chartFiniteDependence f)
    {a b : ℝ} (hc : chartCompatibleOn a b f) (labels : Fin (n+2)→G) (I : Finset ℤ)
    (l : List ℤ) (v : ℤ→ℝ) (hv : v ∈ ambientLastRegion n b) :
    formCoordinateDerivs l (fun w => f (n+1) labels w I) v =
      formCoordinateDerivs l (fun w => f n (fun i => labels i.castSucc) w I) v := by
  induction l generalizing v with
  | nil => exact congrArg (fun F : Gr ℝ => F I) (forgetLast_ambient_regular f hf hd hc labels v hv)
  | cons i l ih =>
    simp only [formCoordinateDerivs,Gr.pd]
    have he : (fun t => formCoordinateDerivs l (fun w => f (n+1) labels w I) (Function.update v i t)) =ᶠ[𝓝 (v i)]
        (fun t => formCoordinateDerivs l (fun w => f n (fun i => labels i.castSucc) w I) (Function.update v i t)) := by
      filter_upwards [ambientLastRegion_update_eventually hv i] with t ht
      exact ih _ ht
    exact he.deriv_eq

theorem formCoordinateDerivs_CD (l : List ℤ) {F : (ℤ→ℝ)→ℝ} (hF : Gr.CD ∞ F) :
    Gr.CD ∞ (formCoordinateDerivs l F) := by
  induction l with
  | nil => exact hF
  | cons i l ih => exact ih.pd (by simp) i

theorem ambientLastRegion_closed_eq {n : ℕ} (b : ℝ) (F H : (ℤ→ℝ)→ℝ)
    (hF : Gr.CD ∞ F) (hH : Gr.CD ∞ H) (heq : ∀ v ∈ ambientLastRegion n b, F v = H v)
    (w : Fin (n+1)→ℝ) (hw : validCutCoordinates w) (hb : b < w (Fin.last n)) :
    F (cutCoordinates w) = H (cutCoordinates w) := by
  have cont (f : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f) : Continuous fun v : Fin (n+1)→ℝ => f (cutCoordinates v) := by
    apply ContDiff.continuous (𝕜:=ℝ) (n:=∞)
    apply hf.contDiff_comp (chartAxes (n+1)) (fun _ => 0)
    · intro v i hi
      have h : ¬ (0 ≤ i ∧ i.toNat < n+1) := by
        intro h'
        apply hi
        simp [chartAxes]
        omega
      simp only [cutCoordinates,dite_eq_right h]
    · intro i hi
      have h : 0 ≤ i ∧ i.toNat < n+1 := by have hp := Finset.mem_Ico.mp hi; omega
      simpa only [cutCoordinates,dite_eq_left h] using
        (contDiff_apply ℝ (fun _ : Fin (n+1) => ℝ) ⟨i.toNat,h.2⟩)
  let L := strictifyCuts w
  have hL : Filter.Tendsto L (𝓝[>] (0:ℝ)) (𝓝 w) := by
    simpa [L] using ((strictifyCuts_continuous w).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have h₁ := (cont F hF).continuousAt.tendsto.comp hL
  have h₂ := (cont H hH).continuousAt.tendsto.comp hL
  apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂
  filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hb))] with t ht htb
  apply heq
  have hreg := strictifyCuts_mem_region w hw t ht htb
  have he : (fun i : Fin (n+1) => cutCoordinates (L t) i.val) = L t := by
    funext i
    have hh : 0 ≤ (i.val:ℤ) ∧ (i.val:ℤ).toNat < n+1 := by simpa using i.isLt
    simp only [cutCoordinates,dite_eq_left hh]
    congr 1
  simpa [ambientLastRegion,he] using hreg


omit [Group G] in
theorem forgetLast_derivs {n : ℕ} (f : ChartFamily G) (hs : chartSmooth f) (hf : chartFiniteAxes f)
    (hd : chartFiniteDependence f) {a b : ℝ} (hc : chartCompatibleOn a b f) (labels : Fin (n+2)→G)
    (I : Finset ℤ) (l : List ℤ) (w : Fin (n+1)→ℝ) (hw : validCutCoordinates w) (hb : b < w (Fin.last n)) :
    formCoordinateDerivs l (fun v => f (n+1) labels v I) (cutCoordinates w) =
      formCoordinateDerivs l (fun v => f n (fun i => labels i.castSucc) v I) (cutCoordinates w) :=
  ambientLastRegion_closed_eq b _ _ (formCoordinateDerivs_CD l (hs (n+1) labels I))
    (formCoordinateDerivs_CD l (hs n (fun i => labels i.castSucc) I))
    (fun v hv => forgetLast_ambient_derivs f hf hd hc labels I l v hv) w hw hb

theorem ambientLastRegion_derivs_eq {n : ℕ} {b : ℝ} {F H : (ℤ→ℝ)→ℝ}
    (heq : ∀ v ∈ ambientLastRegion n b, F v = H v) (l : List ℤ) (v : ℤ→ℝ) (hv : v ∈ ambientLastRegion n b) :
    formCoordinateDerivs l F v = formCoordinateDerivs l H v := by
  induction l generalizing v with
  | nil => exact heq v hv
  | cons i l ih =>
    simp only [formCoordinateDerivs,Gr.pd]
    have he : (fun t => formCoordinateDerivs l F (Function.update v i t)) =ᶠ[𝓝 (v i)]
        (fun t => formCoordinateDerivs l H (Function.update v i t)) := by
      filter_upwards [ambientLastRegion_update_eventually hv i] with t ht
      exact ih _ ht
    exact he.deriv_eq

omit [Group G] in
theorem forgetLast_d_derivs {n : ℕ} (f : ChartFamily G) (hs : chartSmooth f) (hf : chartFiniteAxes f)
    (hd : chartFiniteDependence f) {a b : ℝ} (hc : chartCompatibleOn a b f) (labels : Fin (n+2)→G)
    (I : Finset ℤ) (l : List ℤ) (w : Fin (n+1)→ℝ) (hw : validCutCoordinates w) (hb : b < w (Fin.last n)) :
    formCoordinateDerivs l (fun v => Gr.d (f (n+1) labels) v I) (cutCoordinates w) =
      formCoordinateDerivs l (fun v => Gr.d (f n (fun i => labels i.castSucc)) v I) (cutCoordinates w) := by
  have heq (v : ℤ→ℝ) (hv : v ∈ ambientLastRegion n b) :
      Gr.d (f (n+1) labels) v I = Gr.d (f n (fun i => labels i.castSucc)) v I := by
    simp only [Gr.d_apply]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    exact forgetLast_ambient_derivs f hf hd hc labels (I.erase i) [i] v hv
  exact ambientLastRegion_closed_eq b _ _
    (formCoordinateDerivs_CD l (((hs (n+1) labels).d (by simp)) I))
    (formCoordinateDerivs_CD l (((hs n (fun i => labels i.castSucc)).d (by simp)) I))
    (fun v hv => ambientLastRegion_derivs_eq heq l v hv) w hw hb

omit [Group G] in
theorem chartFiniteDependence_d {f : ChartFamily G} (hd : chartFiniteDependence f) :
    chartFiniteDependence (fun n labels => Gr.d (f n labels)) := by
  intro n labels v w hvw
  ext I
  simp only [Gr.d_apply]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  unfold Gr.pd
  by_cases hs : i ∈ chartAxes n
  · have h : v i = w i := hvw i hs
    have hf : (fun t => f n labels (Function.update v i t) (I.erase i)) =
        fun t => f n labels (Function.update w i t) (I.erase i) := by
      funext t
      apply congrArg (fun F : Gr ℝ => F (I.erase i))
      apply hd
      intro k hk
      by_cases he : k = i
      · simp [he]
      · simp [Function.update_of_ne he,hvw k hk]
    rw [hf,h]
  · have hzero (z : ℤ→ℝ) : (fun t => f n labels (Function.update z i t) (I.erase i)) = fun _ => f n labels z (I.erase i) := by
      funext t
      apply congrArg (fun F : Gr ℝ => F (I.erase i))
      apply hd
      intro k hk
      have hne : k ≠ i := fun e => hs (by rw [← e]; exact hk)
      exact Function.update_of_ne hne _ _
    rw [hzero v,hzero w,deriv_const,deriv_const]

omit [Group G] in
theorem chartFiniteAxes_d {f : ChartFamily G} (hf : chartFiniteAxes f) (hd : chartFiniteDependence f) :
    chartFiniteAxes (fun n labels => Gr.d (f n labels)) := by
  intro n labels v I hI
  obtain ⟨j,hj,hjn⟩ := Finset.not_subset.mp hI
  rw [Gr.d_apply]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : i=j
  · subst i
    have he : (fun t => f n labels (Function.update v j t) (I.erase j)) = fun _ => f n labels v (I.erase j) := by
      funext t
      refine congrArg (fun F : Gr ℝ => F (I.erase j)) (hd n labels _ _ ?_)
      intro k hk
      have hne : k ≠ j := fun e => hjn (by rw [← e]; exact hk)
      exact Function.update_of_ne hne _ _
    rw [Gr.pd,he,deriv_const,smul_zero]
  · have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨Ne.symm h,hj⟩
    have he : (fun t => f n labels (Function.update v i t) (I.erase i)) = fun _ => 0 := by
      funext t
      exact hf n labels _ _ (fun h => hjn (h hj'))
    rw [Gr.pd,he,deriv_const,smul_zero]

theorem formCoordinateDerivs_zero (l : List ℤ) : formCoordinateDerivs l (fun (_ : ℤ→ℝ) => (0:ℝ)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [formCoordinateDerivs,ih]; funext v; exact Gr.pd_const _ _ _

theorem RegularPathConnection.extraAxis_zero_derivs (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {n : ℕ} (labels : Fin (n+2)→G) (w : Fin (n+1)→ℝ) (hw : validCutCoordinates w)
    (hzero : w (Fin.last n) = 0) (I : Finset ℤ) (hI : (n:ℤ) ∈ I) (l : List ℤ) :
    formCoordinateDerivs l (fun v => (R.connection τ).form (n+1) labels v I) (cutCoordinates w) = 0 ∧
    formCoordinateDerivs l (fun v => Gr.d ((R.connection τ).form (n+1) labels) v I) (cutCoordinates w) = 0 := by
  obtain ⟨a,b,ha,hab,hb,hcompat⟩ := R.interiorSupport
  let f : ChartFamily G := (R.connection τ).form
  have hs : chartSmooth f := fun n labels => Gr.GCD.oneForm ((R.connection τ).smooth n labels)
  have hn : ¬ I ⊆ chartAxes n := by
    intro h
    have h' := Finset.mem_Ico.mp (h hI)
    omega
  have hF : (fun v => f n (fun i => labels i.castSucc) v I) = fun _ => 0 := by
    funext v
    exact R.finiteAxes τ n _ v I hn
  have hD : (fun v => Gr.d (f n (fun i => labels i.castSucc)) v I) = fun _ => 0 := by
    funext v
    exact chartFiniteAxes_d (R.finiteAxes τ) (R.finiteDependence τ) n _ v I hn
  have hlast : b < w (Fin.last n) := by rw [hzero]; exact hb
  constructor
  · rw [forgetLast_derivs f hs (R.finiteAxes τ) (R.finiteDependence τ) (hcompat τ) labels I l w hw hlast,hF,formCoordinateDerivs_zero]
  · rw [forgetLast_d_derivs f hs (R.finiteAxes τ) (R.finiteDependence τ) (hcompat τ) labels I l w hw hlast,hD,formCoordinateDerivs_zero]

private theorem face_cutCoordinates_axis {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    cutCoordinates v (i.val:ℤ) = v i := by
  have h : 0 ≤ (i.val:ℤ) ∧ (i.val:ℤ).toNat < n := by simp
  rw [cutCoordinates,dite_eq_left h]
  congr 1

theorem cutCoordinates_snoc_zero {n : ℕ} (v : Fin n → ℝ) :
    cutCoordinates (Fin.snoc v 0) = Function.update (cutCoordinates v) (n:ℤ) 0 := by
  funext i
  by_cases hi : i=(n:ℤ)
  · subst i
    rw [Function.update_self]
    rw [show (n:ℤ)=((Fin.last n).val:ℤ) from rfl,face_cutCoordinates_axis,Fin.snoc_last]
  · rw [Function.update_of_ne hi]
    by_cases hn : 0 ≤ i ∧ i < (n:ℤ)
    · let j : Fin n := ⟨i.toNat,by omega⟩
      have he : i=(j.val:ℤ) := by dsimp [j]; omega
      rw [he,face_cutCoordinates_axis v j,show (j.val:ℤ)=(j.castSucc.val:ℤ) from rfl,face_cutCoordinates_axis (Fin.snoc v 0) j.castSucc,Fin.snoc_castSucc]
    · rw [cutCoordinates,cutCoordinates,dite_eq_right (by omega),dite_eq_right (by omega)]

theorem moveCuts_zero (S : Finset ℤ) (j : ℤ) (v : ℤ→ℝ) :
    moveCuts S j (Function.update v j 0) = Function.update v j 0 := by
  funext i
  by_cases hi : i=j <;> simp [moveCuts,hi]

end Novikov.PathCalculus
