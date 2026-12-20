module

public import Novikov.ChartFaceCurvature
public import Novikov.RowDifferential

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function Set MeasureTheory
open scoped Classical NNReal ContDiff

variable {n k : ℕ}

def cutInclusion (e : Fin k ↪o Fin n) (i : ℤ) : ℤ :=
  if h : 0 ≤ i ∧ i.toNat < k then ((e ⟨i.toNat,h.2⟩).val : ℤ)
  else if i < 0 then i else i + n - k

theorem cutInclusion_strictMono (e : Fin k ↪o Fin n) : StrictMono (cutInclusion e) := by
  intro i j hij
  unfold cutInclusion
  split_ifs with hi hj hz hj hneg hjneg <;> try omega
  · exact_mod_cast e.strictMono (show (⟨i.toNat,hi.2⟩ : Fin k) < ⟨j.toNat,hj.2⟩ from by change i.toNat < j.toNat; omega)

def cutReindex (e : Fin k ↪o Fin n) : Gr.Reidx where
  toFun := cutInclusion e
  mono := (cutInclusion_strictMono e).monotone
  fib j := if h : ∃ i, cutInclusion e i = j then {h.choose} else ∅
  mem_fib i j := by
    split_ifs with h
    · simp only [Finset.mem_singleton]
      exact ⟨fun he => he ▸ h.choose_spec,fun he => (cutInclusion_strictMono e).injective (he.trans h.choose_spec.symm)⟩
    · exact iff_of_false (by simp) (fun he => h ⟨i,he⟩)

theorem cutReindex_injective (e : Fin k ↪o Fin n) : Injective (cutReindex e) :=
  (cutInclusion_strictMono e).injective

@[simp] theorem cutReindex_axis (e : Fin k ↪o Fin n) (i : Fin k) :
    cutReindex e (i.val : ℤ) = ((e i).val : ℤ) := by
  change cutInclusion e _ = _
  simp [cutInclusion,i.isLt]

@[simp] theorem cutReindex_new (e : Fin k ↪o Fin n) : cutReindex e (k:ℤ) = (n:ℤ) := by
  change cutInclusion e _ = _
  simp [cutInclusion]

theorem cutReindex_mem_axes (e : Fin k ↪o Fin n) (i : ℤ) :
    cutReindex e i ∈ chartAxes n ↔ i ∈ chartAxes k := by
  change cutInclusion e i ∈ chartAxes n ↔ _
  simp only [chartAxes,Finset.mem_Ico]
  unfold cutInclusion
  split_ifs with h hn
  · have he := (e ⟨i.toNat,h.2⟩).isLt
    omega
  · omega
  · omega

theorem cutCoordinates_comp (e : Fin k ↪o Fin n) (v : Fin n → ℝ) :
    cutCoordinates (v ∘ e) = cutCoordinates v ∘ cutReindex e := by
  funext i
  by_cases hi : i ∈ chartAxes k
  · have h := Finset.mem_Ico.mp hi
    let j : Fin k := ⟨i.toNat,by omega⟩
    have he : i = (j.val:ℤ) := by dsimp [j]; omega
    rw [he,cutCoordinates_axis]
    change v (e j) = cutCoordinates v (cutReindex e (j.val:ℤ))
    rw [cutReindex_axis,cutCoordinates_axis]
  · have hn : cutReindex e i ∉ chartAxes n := fun h => hi ((cutReindex_mem_axes e i).mp h)
    simp only [cutCoordinates,Function.comp_apply]
    have h₁ : ¬ (0 ≤ i ∧ i.toNat < k) := by
      simp only [chartAxes,Finset.mem_Ico] at hi
      omega
    have h₂ : ¬ (0 ≤ cutReindex e i ∧ (cutReindex e i).toNat < n) := by
      simp only [chartAxes,Finset.mem_Ico] at hn
      omega
    rw [dite_eq_right h₁,dite_eq_right h₂]

theorem push_cutReindex_image (e : Fin k ↪o Fin n) (f : Gr ℝ) (I : Finset ℤ) :
    Gr.push (cutReindex e) f (I.image (cutReindex e)) = f I := by
  rw [Gr.push_apply,Finset.sum_eq_single I]
  · intro J hJ hne
    exact False.elim (hne (Finset.image_injective (cutReindex_injective e) (Gr.Reidx.mem_lifts.mp hJ).2))
  · intro hI
    exact False.elim (hI (Gr.Reidx.mem_lifts.mpr ⟨(Finset.card_image_of_injective _ (cutReindex_injective e)).symm,rfl⟩))

theorem cutReindex_axis_image (e : Fin k ↪o Fin n) (J : Finset (Fin k)) :
    (axesMonomial J).image (cutReindex e) = axesMonomial (J.map e.toEmbedding) := by
  rw [axesMonomial,Finset.map_eq_image,Finset.image_image,axesMonomial,Finset.map_map,Finset.map_eq_image]
  apply Finset.image_congr
  intro i _
  exact cutReindex_axis e i

theorem pull_cutReindex_coefficients (e : Fin k ↪o Fin n) (F H : Gr ℝ)
    (hF : supportedOn (chartAxes k) F) (hH : supportedOn (chartAxes n) H)
    (h : ∀ (r : ℕ) (z : Fin r → Fin n → ℝ), evaluateDifferentialForm H z =
      evaluateDifferentialForm F (fun j => z j ∘ e)) :
    H = Gr.push (cutReindex e) F := by
  ext I
  by_cases hI : I ⊆ chartAxes n
  · have hJ := Finset.mem_powerset.mpr hI
    rw [axes_powerset] at hJ
    obtain ⟨J,_,rfl⟩ := Finset.mem_image.mp hJ
    rw [← evaluate_axisVectors_id, h, evaluate_axisVectors]
    by_cases he : ∃ K : Finset (Fin k), K.map e.toEmbedding = J
    · obtain ⟨K,rfl⟩ := he
      rw [Finset.sum_eq_single K,ite_eq_left rfl,← cutReindex_axis_image,push_cutReindex_image]
      · intro L _ hL
        exact ite_eq_right (fun hl => hL (Finset.map_injective _ hl))
      · simp
    · rw [Finset.sum_eq_zero (fun K _ => ite_eq_right (fun hk => he ⟨K,hk⟩)),Gr.push_apply]
      symm
      apply Finset.sum_eq_zero
      intro L hL
      apply hF
      intro hsub
      have hK := Finset.mem_powerset.mpr hsub
      rw [axes_powerset] at hK
      obtain ⟨K,_,rfl⟩ := Finset.mem_image.mp hK
      exact he ⟨K,axesMonomial_inj (by rw [← cutReindex_axis_image,(Gr.Reidx.mem_lifts.mp hL).2])⟩
  · rw [hH _ hI,Gr.push_apply]
    symm
    apply Finset.sum_eq_zero
    intro J hJ
    apply hF
    intro hj
    apply hI
    rw [← (Gr.Reidx.mem_lifts.mp hJ).2]
    intro i hi
    obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hi
    exact (cutReindex_mem_axes e j).mpr (hj hj')

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function Set Filter
open scoped Classical ContDiff Topology

variable {G : Type*} [Group G]

def AffineCompatible (f : ChartFamily G) : Prop :=
  ∀ (n k : ℕ) (labels : Fin (n+1)→G) (labels' : Fin (k+1)→G) (e : Fin k ↪o Fin n)
    (U : Set (Fin n→ℝ)), IsOpen U →
    (∀ v ∈ U, validCutCoordinates v) →
    (∀ v (_hv : v ∈ U) (h : validCutCoordinates v) (h' : validCutCoordinates (v ∘ e)),
      (cutsToChart labels v h).path = (cutsToChart labels' (v ∘ e) h').path) →
    ∀ v ∈ U, f n labels (cutCoordinates v) = Gr.pull (cutReindex e) (f k labels') (cutCoordinates v)

omit [Group G] in
theorem AffineCompatible.of_compatible {f : ChartFamily G} (hf : chartFiniteAxes f) {a b : ℝ}
    (hc : chartCompatibleOn a b f) : AffineCompatible f := by
  intro n k labels labels' e U hU hvalid he v hv
  have H := hc n (Chart.affinePlot labels (Chart.identityEmbedding n)) (Chart.affinePlot labels' e) U hU
    (fun w hw => ⟨Chart.affinePlot_valid _ _ (hvalid w hw),Chart.affinePlot_valid _ _ (hvalid w hw)⟩)
    (fun w hw hp hq t _ _ => congrArg (fun p : Path G => p.value t) (he w hw hp hq)) v hv
  rw [Gr.pull,← cutCoordinates_comp]
  apply pull_cutReindex_coefficients e _ _ (hf k labels' _) (hf n labels _)
  intro r z
  simp only [ChartPlot.pullbackValue,Chart.affinePlot_fderiv] at H
  exact H r z

theorem TestForm.affineCompatible (f : TestForm G) : AffineCompatible f.charts :=
  AffineCompatible.of_compatible f.finiteAxes f.compatible

theorem RegularPathConnection.affineCompatible_form (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) :
    AffineCompatible (R.connection τ).form := by
  obtain ⟨a,b,ha,hab,hb,h⟩ := R.interiorSupport
  exact AffineCompatible.of_compatible (R.finiteAxes τ) (h τ)

omit [Group G] in
theorem AffineCompatible.d {f : ChartFamily G} (hf : AffineCompatible f)
    (hs : chartSmooth f) (hd : chartFiniteDependence f) :
    AffineCompatible (fun n labels => Gr.d (f n labels)) := by
  intro n k labels labels' e U hU hvalid he v hv
  rw [← Gr.d_pull ((hs k labels').of_le (by simp))]
  ext I
  simp only [Gr.d_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  by_cases haxis : i ∈ chartAxes n
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (by rwa [← axes_range] : i ∈ Finset.univ.image fun j : Fin n => (j.val:ℤ))
    unfold Gr.pd
    rw [cutCoordinates_axis]
    have hcont : Continuous (fun t : ℝ => update v j t) := continuous_const.update j continuous_id
    have hu : ∀ᶠ t : ℝ in 𝓝 (v j), update v j t ∈ U := hcont.continuousAt.eventually
      (hU.mem_nhds (by simpa using hv))
    apply EventuallyEq.deriv_eq
    filter_upwards [hu] with t ht
    simpa only [cutCoordinates_update] using congrArg (fun F : Gr ℝ => F (I.erase (j.val:ℤ)))
      (hf n k labels labels' e U hU hvalid he (update v j t) ht)
  · have hconst (t : ℝ) : f n labels (update (cutCoordinates v) i t) = f n labels (cutCoordinates v) :=
      hd n labels _ _ fun j hj => update_of_ne (fun e : j = i => haxis (e ▸ hj)) _ _
    have hpconst (t : ℝ) : Gr.pull (cutReindex e) (f k labels') (update (cutCoordinates v) i t) =
        Gr.pull (cutReindex e) (f k labels') (cutCoordinates v) := by
      unfold Gr.pull
      congr 1
      apply hd k labels'
      intro j hj
      exact update_of_ne (fun eq : cutReindex e j = i => haxis (eq ▸ (cutReindex_mem_axes e j).mpr hj)) _ _
    unfold Gr.pd
    rw [show (fun t => f n labels (update (cutCoordinates v) i t) (I.erase i)) =
      fun _ => f n labels (cutCoordinates v) (I.erase i) from funext fun t => congrArg (fun F : Gr ℝ => F (I.erase i)) (hconst t),
      show (fun t => Gr.pull (cutReindex e) (f k labels') (update (cutCoordinates v) i t) (I.erase i)) =
      fun _ => Gr.pull (cutReindex e) (f k labels') (cutCoordinates v) (I.erase i) from funext fun t => congrArg (fun F : Gr ℝ => F (I.erase i)) (hpconst t)]
    simp

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function Set Filter
open scoped Classical ContDiff Topology NNReal

variable {n k : ℕ}

def appendInclusion (e : Fin k ↪o Fin n) : Fin (k+1) ↪o Fin (n+1) :=
  OrderEmbedding.ofStrictMono (Fin.snoc (fun i => (e i).castSucc) (Fin.last n)) (by
    intro i j
    refine Fin.lastCases ?_ (fun b => ?_) j
    · intro hij
      have hi : i ≠ Fin.last k := fun h => lt_irrefl _ (h ▸ hij)
      obtain ⟨a,rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      simp
    · intro hij
      have hi : i ≠ Fin.last k := by
        intro h; subst i
        exact (not_lt_of_ge (Fin.le_last b.castSucc)) hij
      obtain ⟨a,rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      simp only [Fin.snoc_castSucc,Fin.castSucc_lt_castSucc_iff] at hij ⊢
      exact e.strictMono hij)

@[simp] theorem appendInclusion_castSucc (e : Fin k ↪o Fin n) (i : Fin k) :
    appendInclusion e i.castSucc = (e i).castSucc := by simp [appendInclusion]

@[simp] theorem appendInclusion_last (e : Fin k ↪o Fin n) :
    appendInclusion e (Fin.last k) = Fin.last n := by simp [appendInclusion]

theorem cutReindex_append_apply (e : Fin k ↪o Fin n) (i : ℤ) :
    cutReindex (appendInclusion e) i = cutReindex e i := by
  by_cases h : i ∈ chartAxes k
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (by rwa [← axes_range] : i ∈ Finset.univ.image fun j : Fin k => (j.val:ℤ))
    change cutReindex (appendInclusion e) (j.castSucc.val:ℤ) = cutReindex e (j.val:ℤ)
    rw [cutReindex_axis,appendInclusion_castSucc,cutReindex_axis]
    rfl
  · by_cases hi : i = (k:ℤ)
    · subst i
      change cutReindex (appendInclusion e) ((Fin.last k).val:ℤ) = _
      rw [cutReindex_axis,appendInclusion_last,Fin.val_last,cutReindex_new]
    · change cutInclusion (appendInclusion e) i = cutInclusion e i
      simp only [chartAxes,Finset.mem_Ico] at h
      unfold cutInclusion
      split_ifs <;> omega

theorem cutReindex_append (e : Fin k ↪o Fin n) : cutReindex (appendInclusion e) = cutReindex e := by
  have he : ∀ i, cutReindex (appendInclusion e) i = cutReindex e i := cutReindex_append_apply e
  generalize ha : cutReindex (appendInclusion e) = a at he ⊢
  generalize hb : cutReindex e = b at he ⊢
  cases a with
  | mk af am aFib haFib =>
    cases b with
    | mk bf bm bFib hbFib =>
      change ∀ i, af i = bf i at he
      have hab : af=bf := funext he
      subst bf
      have hFib : aFib=bFib := funext fun j => Finset.ext fun i => (haFib i j).trans (hbFib i j).symm
      subst bFib
      rfl

theorem appendCuts_inclusion (e : Fin k ↪o Fin n) (v : Fin n→ℝ) (u : ℝ≥0) :
    appendCuts v u ∘ appendInclusion e = appendCuts (v ∘ e) u := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [appendCuts]

variable {G : Type*} [Group G]

omit [Group G] in
theorem chart_eq_of_coordinates {m : ℕ} {c d : Chart G m} (h₁ : c.labels=d.labels) (h₂ : c.cuts=d.cuts) : c=d := by
  cases c
  cases d
  simp_all

omit [Group G] in
theorem AffineCompatible.appendValue {f : ChartFamily G} (hf : AffineCompatible f)
    (hs : chartSmooth f)
    (labels : Fin (n+1)→G) (labels' : Fin (k+1)→G) (e : Fin k ↪o Fin n)
    (U : Set (Fin n→ℝ)) (hU : IsOpen U)
    (hvalid : ∀ v ∈ U, validCutCoordinates v)
    (he : ∀ v (_hv : v ∈ U) (h : validCutCoordinates v) (h' : validCutCoordinates (v ∘ e)),
      (cutsToChart labels v h).path = (cutsToChart labels' (v ∘ e) h').path)
    (v : Fin n→ℝ) (hv : v∈U) (u : ℝ≥0) (a : G) :
    f (n+1) (Fin.snoc labels a) (cutCoordinates (appendCuts v u)) =
      Gr.push (cutReindex e) (f (k+1) (Fin.snoc labels' a) (cutCoordinates (appendCuts (v ∘ e) u))) := by
  let old (w : Fin (n+1)→ℝ) : Fin n→ℝ := fun i => w i.castSucc-w (Fin.last n)
  let V := {w : Fin (n+1)→ℝ | old w ∈ U} ∩ {w | w (Fin.last n)<0}
  have hV : IsOpen V := (hU.preimage (continuous_pi fun i => (continuous_apply i.castSucc).sub (continuous_apply (Fin.last n)))).inter
      (isOpen_lt (continuous_apply _) continuous_const)
  have hOld (w : Fin (n+1)→ℝ) (hw : w∈V) : appendCuts (old w) ⟨-w (Fin.last n),neg_nonneg.mpr hw.2.le⟩ = w := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [appendCuts,Fin.snoc_last]
      change -(-w (Fin.last n)) = w (Fin.last n)
      exact neg_neg _
    · simp only [appendCuts,Fin.snoc_castSucc,old]
      change w i.castSucc-w (Fin.last n)-(-w (Fin.last n))=w i.castSucc
      ring
  have hValid (w : Fin (n+1)→ℝ) (hw : w∈V) : validCutCoordinates w := by
    rw [← hOld w hw]
    exact appendCuts_valid _ (hvalid _ hw.1) _
  have H := hf (n+1) (k+1) (Fin.snoc labels a) (Fin.snoc labels' a) (appendInclusion e) V hV hValid
    (fun w hw hwv hwv' => by
      let r : ℝ≥0 := ⟨-w (Fin.last n),neg_nonneg.mpr hw.2.le⟩
      let c := cutsToChart labels (old w) (hvalid _ hw.1)
      let d := cutsToChart labels' (old w ∘ e) ⟨(hvalid _ hw.1).1.comp e.monotone,fun _ => (hvalid _ hw.1).2 _⟩
      have hc : cutsToChart (Fin.snoc labels a) w hwv = c.append a r := by
        refine chart_eq_of_coordinates ?_ ?_
        · rfl
        change w = appendCuts (old w) r
        exact (hOld w hw).symm
      have hd : cutsToChart (Fin.snoc labels' a) (w ∘ appendInclusion e) hwv' = d.append a r := by
        refine chart_eq_of_coordinates ?_ ?_
        · rfl
        change w ∘ appendInclusion e = appendCuts (old w ∘ e) r
        rw [← appendCuts_inclusion,hOld w hw]
      rw [hc,hd,Chart.append_path,Chart.append_path]
      exact congrArg (fun p : Path G => p.append a r)
        (he (old w) hw.1 (hvalid _ hw.1) ⟨(hvalid _ hw.1).1.comp e.monotone,fun _ => (hvalid _ hw.1).2 _⟩))
  have hPositive (z : ℝ≥0) (hz : 0 < z) :
      f (n+1) (Fin.snoc labels a) (cutCoordinates (appendCuts v z)) =
        Gr.push (cutReindex e) (f (k+1) (Fin.snoc labels' a) (cutCoordinates (appendCuts (v ∘ e) z))) := by
    have hzV : appendCuts v z ∈ V := by
      have hv' : old (appendCuts v z) = v := by funext i; simp [old,appendCuts]
      refine ⟨?_,?_⟩
      · change old (appendCuts v z) ∈ U
        rwa [hv']
      · change appendCuts v z (Fin.last n) < 0
        simpa [appendCuts] using (neg_lt_zero.mpr (show (0:ℝ)<z from hz))
    have h := H (appendCuts v z) hzV
    rw [Gr.pull,← cutCoordinates_comp,appendCuts_inclusion,cutReindex_append] at h
    exact h
  by_cases h : 0 < u
  · exact hPositive u h
  · have hu : u=0 := le_antisymm (le_of_not_gt h) (by positivity)
    subst u
    ext I
    let F (r : ℝ≥0) := f (n+1) (Fin.snoc labels a) (cutCoordinates (appendCuts v r)) I
    let H (r : ℝ≥0) := Gr.push (cutReindex e) (f (k+1) (Fin.snoc labels' a) (cutCoordinates (appendCuts (v∘e) r))) I
    have hc (m : ℕ) (y : Fin m→ℝ) : Continuous (fun r : ℝ≥0 => appendCuts y r) := by
      apply continuous_pi
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [appendCuts,Fin.snoc_last]
        exact Continuous.neg NNReal.continuous_coe
      · simp only [appendCuts,Fin.snoc_castSucc]
        exact continuous_const.sub NNReal.continuous_coe
    have hcF : Continuous F := (CD_cutCoordinates (hs _ _ I)).continuous.comp (hc _ _)
    have hcH : Continuous H := by
      unfold H
      simp only [Gr.push_apply]
      exact continuous_finsetSum _ fun J _ => (CD_cutCoordinates (hs _ _ J)).continuous.comp (hc _ _)
    have hEq : Set.Ioi (0:ℝ≥0) ⊆ {r | F r=H r} := fun r hr => congrArg (fun f : Gr ℝ => f I) (hPositive r hr)
    have h0 : (0:ℝ≥0) ∈ closure (Set.Ioi 0) := by rw [closure_Ioi]; exact le_rfl
    exact closure_minimal hEq (isClosed_eq hcF hcH) h0

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function Set Filter MeasureTheory
open scoped Classical ContDiff Topology NNReal

variable {n k : ℕ} (e : Fin k ↪o Fin n)

local notation "π" => cutReindex e

theorem cutReindex_new_iff (i : ℤ) : π i = (n:ℤ) ↔ i=(k:ℤ) := by
  rw [← cutReindex_new e]
  exact (cutReindex_injective e).eq_iff

theorem cutReindex_motionHom (F : Gr ℝ) (hf : supportedOn (chartAxes (k+1)) F) :
    motionFormHom (chartAxes n) n (Gr.push π F) =
      Gr.push π (motionFormHom (chartAxes k) k F) := by
  apply ringHom_ext_supported _ ((motionFormHom (chartAxes n) n).comp (Gr.push π))
    ((Gr.push π).comp (motionFormHom (chartAxes k) k)) _ _ F hf
  · intro a; simp [motionFormHom_scalar]
  · intro i hi
    simp only [RingHom.comp_apply,motionFormHom_dv,Gr.push_dv]
    by_cases h : i=(k:ℤ)
    · subst i; simp
    · have h' : π i ≠ (n:ℤ) := fun he => h ((cutReindex_new_iff e i).mp he)
      rw [ite_eq_right h,ite_eq_right h']
      have haxis : i ∈ chartAxes k := by
        rw [chartAxes_succ_insert] at hi
        exact (Finset.mem_insert.mp hi).resolve_left h
      simp [(cutReindex_mem_axes e i).mpr haxis,haxis]

variable {G : Type*} [Group G]
variable (labels : Fin (n+1)→G) (labels' : Fin (k+1)→G)
    (U : Set (Fin n→ℝ)) (hU : IsOpen U) (hvalid : ∀ v ∈ U, validCutCoordinates v)
    (he : ∀ v (_hv : v ∈ U) (h : validCutCoordinates v) (h' : validCutCoordinates (v ∘ e)),
      (cutsToChart labels v h).path = (cutsToChart labels' (v ∘ e) h').path)
    (v : Fin n→ℝ) (hv : v∈U)

include hU hvalid he hv

omit [Group G] in
theorem AffineCompatible.motionValue {f : ChartFamily G} (hf : AffineCompatible f)
    (hs : chartSmooth f) (ha : ValidAxisSupport f) (u : ℝ≥0) (a : G) :
    motionPullback (chartAxes n) n (f (n+1) (Fin.snoc labels a)) (relativeCoordinates v u) =
      Gr.push π (motionPullback (chartAxes k) k (f (k+1) (Fin.snoc labels' a)) (relativeCoordinates (v ∘ e) u)) := by
  let hsmall : validCutCoordinates (v ∘ e) := ⟨(hvalid v hv).1.comp e.monotone,fun _ => (hvalid v hv).2 _⟩
  rw [motionPullback_eval,motionPullback_eval,relative_moveCuts _ (hvalid v hv),relative_moveCuts _ hsmall]
  rw [hf.appendValue hs labels labels' e U hU hvalid he v hv u a]
  exact cutReindex_motionHom e _ (ha _ _ _ (appendCuts_valid _ hsmall _))

omit [Group G] in
theorem AffineCompatible.motionVerticalValue {f : ChartFamily G} (hf : AffineCompatible f)
    (hs : chartSmooth f) (ha : ValidAxisSupport f) (u : ℝ≥0) (a : G) :
    motionVertical (chartAxes n) n (f (n+1) (Fin.snoc labels a)) (relativeCoordinates v u) =
      Gr.push π (motionVertical (chartAxes k) k (f (k+1) (Fin.snoc labels' a)) (relativeCoordinates (v ∘ e) u)) := by
  rw [← vertical_motionPullback,← vertical_motionPullback]
  change Gr.ins n (motionPullback (chartAxes n) n (f (n+1) (Fin.snoc labels a)) (relativeCoordinates v u)) =
    Gr.push π (Gr.ins k (motionPullback (chartAxes k) k (f (k+1) (Fin.snoc labels' a)) (relativeCoordinates (v ∘ e) u)))
  rw [hf.motionValue e labels labels' U hU hvalid he v hv hs ha u a]
  have hsmall : validCutCoordinates (v ∘ e) := ⟨(hvalid v hv).1.comp e.monotone,fun _ => (hvalid v hv).2 _⟩
  exact (push_ins_supported π k n (cutReindex_new_iff e) _ _
    (motionValue_axes ha (Fin.snoc labels' a) (v ∘ e) hsmall u)).symm

theorem affineTransportWeightValue (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (u : ℝ≥0) :
    transportWeight n (pulledConnectionCoeff (chartAxes n) n ((R.connection τ).coeff (n+1) (Fin.snoc labels 1)))
      (relativeCoordinates v u) =
    transportWeight k (pulledConnectionCoeff (chartAxes k) k ((R.connection τ).coeff (k+1) (Fin.snoc labels' 1)))
      (relativeCoordinates (v ∘ e) u) := by
  unfold transportWeight logarithmicTransport timeIntegral
  simp only [relativeCoordinates,update_self,Function.update_idem]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht0 : 0 ≤ t := by
    rcases Set.mem_uIcc.mp ht with h|h
    · exact h.1
    · exact u.property.trans h.1
  let z : ℝ≥0 := ⟨t,ht0⟩
  let f : ChartFamily G := (R.connection τ).form
  have hs : chartSmooth f := fun n b => Gr.GCD.oneForm ((R.connection τ).smooth n b)
  have H := (R.affineCompatible_form τ).motionValue e labels labels' U hU hvalid he v hv hs (ValidAxisSupport.of_finiteAxes (R.finiteAxes τ)) z 1
  have h := congrArg (fun F : Gr ℝ => F {(n:ℤ)}) H
  have hp (F : Gr ℝ) : Gr.push π F {(n:ℤ)} = F {(k:ℤ)} := by
    simpa using push_cutReindex_image e F {(k:ℤ)}
  rw [hp] at h
  unfold ChartConnection.form at h
  simp only [motion_pullback_oneForm,Gr.oneForm_singleton,relativeCoordinates] at h
  exact h

theorem affineCurvatureIntegralValue (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (u : ℝ≥0) :
    curvatureIntegral n (pulledConnectionCoeff (chartAxes n) n ((R.connection τ).coeff (n+1) (Fin.snoc labels 1)))
      (relativeCoordinates v u) = Gr.push π
    (curvatureIntegral k (pulledConnectionCoeff (chartAxes k) k ((R.connection τ).coeff (k+1) (Fin.snoc labels' 1)))
      (relativeCoordinates (v ∘ e) u)) := by
  rw [curvatureIntegral_eq_relative,curvatureIntegral_eq_relative,
    push_integralCoefficients _ _ _ (curvatureRelative_integrable _ _ _ _)]
  ext I
  rw [integralCoefficients_apply,integralCoefficients_apply]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht0 : 0≤t := by
    rcases Set.mem_uIcc.mp ht with h|h
    · exact h.1
    · exact u.property.trans h.1
  let z : ℝ≥0 := ⟨t,ht0⟩
  let f : ChartFamily G := (R.connection τ).form
  have hs : chartSmooth f := fun n b => Gr.GCD.oneForm ((R.connection τ).smooth n b)
  have hsd : chartSmooth (fun n b => Gr.d (f n b)) := fun n b => (hs n b).d (by simp)
  have H := (R.affineCompatible_form τ).d hs (R.finiteDependence τ)
  have E := H.motionVerticalValue e labels labels' U hU hvalid he v hv hsd
    (ValidAxisSupport.of_finiteAxes (chartFiniteAxes_d (R.finiteAxes τ) (R.finiteDependence τ))) z 1
  exact congrArg (fun F : Gr ℝ => F I) E

theorem AffineCompatible.weightedValue {f : ChartFamily G} (hf : AffineCompatible f)
    (hs : chartSmooth f) (ha : ValidAxisSupport f) (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (u : ℝ≥0) :
    weightedPullback (chartAxes n) n ((R.connection τ).coeff (n+1) (Fin.snoc labels 1))
      (f (n+1) (Fin.snoc labels 1)) (relativeCoordinates v u) =
    Gr.push π (weightedPullback (chartAxes k) k ((R.connection τ).coeff (k+1) (Fin.snoc labels' 1))
      (f (k+1) (Fin.snoc labels' 1)) (relativeCoordinates (v ∘ e) u)) := by
  unfold weightedPullback
  rw [affineTransportWeightValue e labels labels' U hU hvalid he v hv R τ u,
    hf.motionValue e labels labels' U hU hvalid he v hv hs ha u 1,Gr.push_smul]

end Novikov.PathCalculus
