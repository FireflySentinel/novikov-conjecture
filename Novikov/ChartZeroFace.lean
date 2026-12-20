module

public import Novikov.ChartDuplicate
public import Novikov.PathAbsoluteBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Set
open scoped ContDiff Topology

theorem axisMinor_zero_axis {k : ℕ} (I : Finset ℤ) (v : Fin k→ℤ→ℝ) {i : ℤ}
    (hi : i∈I) (hz : ∀ j, v j i = 0) : axisMinor I v = 0 := by
  unfold axisMinor
  split_ifs with h
  · obtain ⟨r,hr⟩ := (I.orderIsoOfFin h).surjective ⟨i,hi⟩
    apply Matrix.det_eq_zero_of_row_eq_zero r
    intro j
    simpa only [Matrix.of_apply,show I.orderEmbOfFin h r=i from congrArg Subtype.val hr] using hz j
  · rfl

theorem evaluateAxes_shrink_zeros {k : ℕ} (S T : Finset ℤ) (hST : S⊆T) (f : Gr ℝ) (v : Fin k→ℤ→ℝ)
    (hz : ∀ i ∈ T, i∉S → ∀ j, v j i = 0) : evaluateAxes T f v = evaluateAxes S f v := by
  unfold evaluateAxes
  symm
  apply Finset.sum_subset (Finset.powerset_mono.mpr hST)
  intro I hI hn
  obtain ⟨i,hi,his⟩ := Finset.not_subset.mp (fun h => hn (Finset.mem_powerset.mpr h))
  rw [axisMinor_zero_axis I v hi (hz i (Finset.mem_powerset.mp hI hi) his),mul_zero]

theorem evaluateAxes_omit_outside {k : ℕ} (S : Finset ℤ) (f : Gr ℝ) (v : Fin k→ℤ→ℝ) (i : ℤ) (hi : i∉S) :
    evaluateAxes S (Gr.omitAxis i f) v = evaluateAxes S f v := by
  unfold evaluateAxes
  apply Finset.sum_congr rfl
  intro I hI
  rw [Gr.omitAxis_apply,ite_eq_right (fun h => hi (Finset.mem_powerset.mp hI h))]

theorem chartAxes_subset_succ (n : ℕ) : chartAxes n ⊆ chartAxes (n+1) := by
  intro i hi
  simp [chartAxes] at hi ⊢
  omega

theorem chartAxes_succ_insert (n : ℕ) : chartAxes (n+1) = insert (n:ℤ) (chartAxes n) := by
  ext i
  simp [chartAxes]

theorem omitAxis_chart_support (n : ℕ) (f : Gr ℝ) (hf : supportedOn (chartAxes (n+1)) f) :
    supportedOn (chartAxes n) (Gr.omitAxis n f) := by
  intro I hI
  rw [Gr.omitAxis_apply]
  split_ifs with hn
  · rfl
  · apply hf I
    intro h
    rw [chartAxes_succ_insert] at h
    apply hI
    intro i hi
    rcases Finset.mem_insert.mp (h hi) with he|hi'
    · exact False.elim (hn (he ▸ hi))
    · exact hi'

theorem absoluteHorizontal_omit_supported (n : ℕ) (f : Gr ℝ) (hf : supportedOn (chartAxes (n+1)) f) :
    absoluteHorizontalHom n f = Gr.omitAxis n f := by
  apply ringHom_ext_supported (chartAxes (n+1)) (absoluteHorizontalHom n) (omitAxisHom n) _ _ f hf
  · intro a
    rw [absoluteHorizontalHom_scalar]
    ext I
    by_cases hi : (n:ℤ) ∈ I
    · simp [omitAxisHom,Gr.omitAxis_apply,hi,Gr.scalar_apply,show I≠∅ from Finset.ne_empty_of_mem hi]
    · simp [omitAxisHom,Gr.omitAxis_apply,hi,Gr.scalar_apply]
  · intro i hi
    have hp := Finset.mem_Ico.mp hi
    rw [absoluteHorizontalHom_dv]
    change _ = Gr.omitAxis n (Gr.dv i)
    by_cases h : i=(n:ℤ)
    · subst i
      simp only [lt_self_iff_false,ite_false,ite_true]
      ext I
      by_cases hI : (n:ℤ) ∈ I
      · simp [Gr.omitAxis_apply,hI]
      · simp [Gr.omitAxis_apply,hI,Gr.dv_apply,show I≠{(n:ℤ)} from fun e => hI (by simp [e])]
    · have hlt : i<(n:ℤ) := by omega
      rw [ite_eq_left hlt]
      ext I
      by_cases hI : (n:ℤ) ∈ I
      · simp [Gr.omitAxis_apply,hI,Gr.dv_apply,show I≠{i} from fun e => h (show n=i from by simpa [e] using hI).symm]
      · simp [Gr.omitAxis_apply,hI]

variable {G : Type*} {n : ℕ}

def zeroLastPlot (labels : Fin (n+1)→G) (g : G) : ChartPlot G n where
  cuts := n+1
  labels := Fin.snoc labels g
  cutMap := fun v => Fin.snoc v 0
  smooth := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.lastCases ?_ (fun r => ?_) i
    · simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin n→ℝ => (0:ℝ)))
    · simpa using contDiff_apply ℝ (fun _ : Fin n=>ℝ) r

theorem zeroLastPlot_fderiv (labels : Fin (n+1)→G) (g : G) (v w : Fin n→ℝ) :
    fderiv ℝ (zeroLastPlot labels g).cutMap v w = Fin.snoc w 0 := by
  let L : (Fin n→ℝ) →L[ℝ] (Fin (n+1)→ℝ) :=
    ContinuousLinearMap.pi (fun i => Fin.lastCases 0 (fun r => ContinuousLinearMap.proj r) i)
  have he : (zeroLastPlot labels g).cutMap = L := by
    funext q i
    refine Fin.lastCases ?_ (fun r => ?_) i <;> simp [zeroLastPlot,L]
  change fderiv ℝ (fun q : Fin n→ℝ => Fin.snoc (α := fun _ => ℝ) q 0) v w = _
  rw [show (fun q : Fin n→ℝ => Fin.snoc (α := fun _ => ℝ) q 0) = L from he]
  exact (DFunLike.congr_fun L.hasFDerivAt.fderiv w).trans (congrFun he w).symm

theorem zeroLastPlot_valid (labels : Fin (n+1)→G) (g : G) {v : Fin n→ℝ} (hv : validCutCoordinates v) :
    (zeroLastPlot labels g).validAt v := by
  change validCutCoordinates (Fin.snoc (α := fun _ => ℝ) v 0)
  refine ⟨?_,?_⟩
  · intro i j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro _; simp
      · intro _; simp [hv.2]
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hij; exact False.elim ((not_le_of_gt (Fin.castSucc_lt_last j')) hij)
      · intro hij; simpa using hv.1 (show i'≤j' from hij)
  · intro i
    refine Fin.lastCases ?_ (fun r => ?_) i <;> simp [hv.2]

theorem zeroLastPlot_same_path (labels : Fin (n+1)→G) (g : G) (v : Fin n→ℝ)
    (hp : (zeroLastPlot labels g).validAt v) (hq : (identityPlot labels).validAt v) (t : UnitTime) :
    ((zeroLastPlot labels g).valueAt v hp).value t = ((identityPlot labels).valueAt v hq).value t := by
  have he : Chart.cutIndex (Fin.snoc v 0) t = (Chart.cutIndex v t).castSucc := by
    apply Fin.ext
    change (Finset.univ.filter fun i => Fin.snoc (α := fun _ => ℝ) v 0 i ≤ (t:ℝ)).card =
      (Finset.univ.filter fun i => v i ≤ (t:ℝ)).card
    rw [Chart.card_filter_snoc]
    simp [not_le_of_gt t.property.2]
  change Fin.snoc (α := fun _ => G) labels g (Chart.cutIndex (Fin.snoc v 0) t) = labels (Chart.cutIndex v t)
  rw [he,Fin.snoc_castSucc]

theorem evaluateDifferentialForm_zeroLast {k : ℕ} (f : Gr ℝ) (v : Fin k→Fin n→ℝ) :
    evaluateDifferentialForm f (fun j => Fin.snoc (v j) 0) =
      evaluateDifferentialForm (Gr.omitAxis n f) v := by
  rw [evaluateDifferentialForm_eq_axes,evaluateDifferentialForm_eq_axes]
  have hs (z : Fin n→ℝ) : cutCoordinates (Fin.snoc z 0) = cutCoordinates z := by
    rw [cutCoordinates_snoc_zero]
    have hzero : cutCoordinates z (n:ℤ) = 0 := by simp [cutCoordinates]
    rw [← hzero,Function.update_eq_self]
  simp_rw [hs]
  rw [evaluateAxes_shrink_zeros (chartAxes n) (chartAxes (n+1)) (chartAxes_subset_succ n)]
  · symm
    apply evaluateAxes_omit_outside
    simp [chartAxes]
  · intro i hi his j
    have he : i=(n:ℤ) := by
      rw [chartAxes_succ_insert] at hi
      rcases Finset.mem_insert.mp hi with he|he
      · exact he
      · exact (his he).elim
    simp [he,cutCoordinates]

theorem zeroLastPlot_coeff_regular (f : ChartFamily G) (hf : chartFiniteAxes f)
    {a b : ℝ} (hc : chartCompatibleOn a b f) (labels : Fin (n+1)→G) (g : G) (v : Fin n→ℝ)
    (hv : StrictMono v) (hn : ∀ i, v i < 0) :
    Gr.omitAxis n (f (n+1) (Fin.snoc labels g) (cutCoordinates (Fin.snoc v 0))) = f n labels (cutCoordinates v) := by
  let S := {w : Fin n→ℝ | StrictMono w ∧ ∀ i, w i < 0}
  have hcompat := hc n (zeroLastPlot labels g) (identityPlot labels) S (regularRegion_open n)
    (fun w hw => ⟨zeroLastPlot_valid labels g ⟨hw.1.monotone,fun i => (hw.2 i).le⟩,
      ⟨hw.1.monotone,fun i => (hw.2 i).le⟩⟩)
    (fun w hw hp hq t _ _ => zeroLastPlot_same_path labels g w hp hq t) v ⟨hv,hn⟩
  let F := f (n+1) (Fin.snoc labels g) (cutCoordinates (Fin.snoc v 0))
  let H := f n labels (cutCoordinates v)
  have hF : supportedOn (chartAxes (n+1)) F := hf (n+1) _ _
  ext I
  by_cases hI : I ⊆ chartAxes n
  · let B : Fin I.card→Fin n→ℝ := fun r i => axisBasis I r i.val
    have he := hcompat I.card B
    simp only [ChartPlot.pullbackValue,zeroLastPlot_fderiv,identityPlot_fderiv] at he
    change evaluateDifferentialForm F (fun r => Fin.snoc (B r) 0) = evaluateDifferentialForm H B at he
    rw [evaluateDifferentialForm_zeroLast] at he
    exact (evaluateDifferentialForm_basis (Gr.omitAxis n F) I hI).symm.trans (he.trans (evaluateDifferentialForm_basis H I hI))
  · rw [omitAxis_chart_support n F hF I hI,hf n labels _ I hI]

theorem zeroLastPlot_coeff (f : ChartFamily G) (hs : chartSmooth f) (hf : chartFiniteAxes f)
    {a b : ℝ} (hc : chartCompatibleOn a b f) (labels : Fin (n+1)→G) (g : G) (v : Fin n→ℝ)
    (hv : validCutCoordinates v) :
    Gr.omitAxis n (f (n+1) (Fin.snoc labels g) (cutCoordinates (Fin.snoc v 0))) = f n labels (cutCoordinates v) := by
  cases n with
  | zero => exact zeroLastPlot_coeff_regular f hf hc labels g v (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | succ n =>
    ext I
    have hc₁ : Continuous (fun v : Fin (n+1)→ℝ =>
        Gr.omitAxis (n+1:ℕ) (f (n+2) (Fin.snoc labels g) (cutCoordinates (Fin.snoc v 0))) I) := by
      by_cases h : ((n+1:ℕ):ℤ)∈I
      · simpa only [Gr.omitAxis_apply,ite_eq_left h] using
          (continuous_const : Continuous (fun _ : Fin (n+1)→ℝ => (0:ℝ)))
      · simp only [Gr.omitAxis_apply,ite_eq_right h]
        change Continuous ((fun v : Fin (n+2)→ℝ => f (n+2) (Fin.snoc labels g) (cutCoordinates v) I) ∘ (fun v : Fin (n+1)→ℝ => Fin.snoc v 0))
        apply (chartSmooth_coeff_contDiff hs (n+2) (Fin.snoc labels g) I).continuous.comp
        apply continuous_pi
        intro i
        refine Fin.lastCases ?_ (fun r => ?_) i
        · simpa using (continuous_const : Continuous (fun _ : Fin (n+1)→ℝ => (0:ℝ)))
        · simpa using (continuous_apply r : Continuous (fun v : Fin (n+1)→ℝ => v r))
    have hc₂ := (chartSmooth_coeff_contDiff hs (n+1) labels I).continuous
    have hL : Filter.Tendsto (strictifyCuts v) (𝓝[>] (0:ℝ)) (𝓝 v) := by
      simpa using ((strictifyCuts_continuous v).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique_of_eventuallyEq (hc₁.continuousAt.tendsto.comp hL) (hc₂.continuousAt.tendsto.comp hL)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < (1:ℝ) by norm_num))] with t ht ht'
    change t < (1:ℝ) at ht'
    have he : t < v (Fin.last n)-(v (Fin.last n)-1) := by linarith
    have hr := strictifyCuts_mem_region v hv t ht he
    exact congrArg (fun F : Gr ℝ => F I) (zeroLastPlot_coeff_regular f hf hc labels g (strictifyCuts v t) hr.1 hr.2.1)

end Novikov.PathCalculus
