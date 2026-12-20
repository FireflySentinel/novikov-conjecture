module

public import Novikov.KernelMeasurable
public import Novikov.RowSupremum
public import Novikov.CurvatureRowContinuity

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Set Function Sampling MeasureTheory MeasureTheory.VectorMeasure IntegratedWords Filter
open scoped Classical ENNReal Topology

variable {G : Type*} [Group G] [Countable G] {m : ℕ}
    (q : IntegratedWord m) (g : Fin (m+1)→G) (t : Side) (C : ChartConnection G)
    (weight : RowIndex G→ℝ) (i j : RowIndex G)

def sideDifference (u : Times m) : ℝ≥0∞ :=
  if h : longTimes q u then
    (((kernelSide q u g h.1 h.2 t).weightedRows C weight i) -
      ((kernelSide q u g h.1 h.2 t).weightedRows C weight j)).variation univ else 0

theorem sideDifference_eq_sum (u : Times m) : sideDifference q g t C weight i j u =
    ∑ I ∈ (chartAxes m).powerset, ‖monomialAt q g t C i I (fun z => weight z / weight i) u -
      monomialAt q g t C j I (fun z => weight z / weight j) u‖ₑ := by
  classical
  by_cases hu : longTimes q u
  · simp only [sideDifference,monomialAt,dite_eq_left hu]
    let w := kernelSide q u g hu.1 hu.2 t
    change ((w.weightedRows C weight i-w.weightedRows C weight j)).variation univ = _
    rw [SmoothedWord.weightedRows,SmoothedWord.weightedRows,atomicRow_sub]
    unfold atomicRow
    rw [variation_atomicVectorRow _ _ w.output_injective]
    let e : w.Monomial ↪ Finset ℤ := ⟨fun J => (w.output J).monomial,fun J K h =>
      w.output_injective (RowIndex.ext ((w.output_path J).trans (w.output_path K).symm) h)⟩
    have hsub : Finset.univ.map e ⊆ (chartAxes m).powerset := by
      rintro I hI
      obtain ⟨J,_,rfl⟩ := Finset.mem_map.mp hI
      apply Finset.mem_powerset.mpr
      apply (w.output J).monomial_axes.trans
      have h : (w.output J).1.1 ≤ m := by
        rw [← (w.output J).card_jumps,w.output_path]
        exact kernelSide_jumps g hu.1 hu.2 t
      exact Finset.Ico_subset_Ico le_rfl (by exact_mod_cast h)
    let F (I : Finset ℤ) := ‖monomialTerm C i w I (fun z => weight z / weight i) -
      monomialTerm C j w I (fun z => weight z / weight j)‖ₑ
    change (∑ J : w.Monomial, ‖w.weightedRowCoefficient C weight i J - w.weightedRowCoefficient C weight j J‖ₑ) =
      ∑ I ∈ (chartAxes m).powerset, F I
    calc
      _ = ∑ I ∈ Finset.univ.map e, F I := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun J _ => ?_
        change ‖w.weightedRowCoefficient C weight i J-w.weightedRowCoefficient C weight j J‖ₑ =
          ‖monomialTerm C i w (w.output J).monomial (fun z => weight z / weight i) -
            monomialTerm C j w (w.output J).monomial (fun z => weight z / weight j)‖ₑ
        rw [monomialTerm_eq C i w _ _ J rfl,monomialTerm_eq C j w _ _ J rfl]
        simp [SmoothedWord.weightedRowCoefficient,mul_div_assoc]
      _ = _ := by
        apply Finset.sum_subset hsub
        intro I _ hnot
        have hx : ∀ J : w.Monomial, (w.output J).monomial ≠ I := fun J hj =>
          hnot (Finset.mem_map.mpr ⟨J,Finset.mem_univ _,hj⟩)
        have hzero (k : RowIndex G) : monomialTerm C k w I (fun z => weight z / weight k)=0 := by
          unfold monomialTerm
          exact Finset.sum_eq_zero fun J _ => ite_eq_right (hx J)
        simp [F,hzero]
  · simp [sideDifference,monomialAt,hu]

theorem sideDifference_aemeasurable (hC : Invariant C) (hq : NormalWord q.word) (hw : Measurable weight) :
    AEMeasurable (sideDifference q g t C weight i j) (volume.restrict (orthant m)) := by
  have he : sideDifference q g t C weight i j = fun u =>
      ∑ I ∈ (chartAxes m).powerset, ‖monomialAt q g t C i I (fun z => weight z / weight i) u -
        monomialAt q g t C j I (fun z => weight z / weight j) u‖ₑ := funext (sideDifference_eq_sum q g t C weight i j)
  rw [he]
  exact Finset.aemeasurable_fun_sum _ fun I _ =>
    ((monomialAt_aemeasurable q g t C i hC hq I _ (hw.div_const _)).sub
      (monomialAt_aemeasurable q g t C j hC hq I _ (hw.div_const _))).enorm


section ParameterOscillation

variable [PseudoMetricSpace G] [DecidableEq G] (p : CurvatureParameters G) (κ ζ : ℝ) (n : ℕ)

abbrev OscillationDomain (k : RowLabel G) (δ : ℝ) :=
  {z : Icc (0:ℝ) 1 × (OpenCuts k.1 × OpenCuts k.1) // dist z.2.1.val z.2.2.val < δ}


local notation "wt" => RowIndex.weight κ ζ n (pathVariation dist)

def sideOscillation (k : RowLabel G) (δ : ℝ) (u : Times m) : ℝ≥0∞ :=
  ⨆ x : OscillationDomain k δ, sideDifference q g t (p.connection x.val.1) wt ⟨k,x.val.2.1⟩ ⟨k,x.val.2.2⟩ u

theorem sideDifference_continuous_parameter (k : RowLabel G) (δ : ℝ) (u : Times m) :
    Continuous (fun x : OscillationDomain k δ => sideDifference q g t (p.connection x.val.1) wt ⟨k,x.val.2.1⟩ ⟨k,x.val.2.2⟩ u) := by
  classical
  by_cases hu : longTimes q u
  · let w := kernelSide q u g hu.1 hu.2 t
    have he (x : OscillationDomain k δ) : sideDifference q g t (p.connection x.val.1) wt ⟨k,x.val.2.1⟩ ⟨k,x.val.2.2⟩ u =
      ∑ J : w.Monomial, ‖w.weightedRowCoefficient (p.connection x.val.1) wt ⟨k,x.val.2.1⟩ J -
        w.weightedRowCoefficient (p.connection x.val.1) wt ⟨k,x.val.2.2⟩ J‖ₑ := by
      simp only [sideDifference,dite_eq_left hu]
      change ((w.weightedRows (p.connection x.val.1) wt ⟨k,x.val.2.1⟩)-(w.weightedRows (p.connection x.val.1) wt ⟨k,x.val.2.2⟩)).variation univ = _
      rw [SmoothedWord.weightedRows,SmoothedWord.weightedRows,atomicRow_sub]
      exact variation_atomicVectorRow _ _ w.output_injective
    simp_rw [he]
    apply continuous_finsetSum
    intro J _
    obtain ⟨F,hF,hEq⟩ := w.curvatureWeightedRowCoefficient_extension p κ ζ n k J
    have h₁ : Continuous (fun x : OscillationDomain k δ => w.weightedRowCoefficient (p.connection x.val.1) wt ⟨k,x.val.2.1⟩ J) := by
      refine (hF.comp ((continuous_subtype_val.comp continuous_subtype_val.fst).prodMk
        (continuous_subtype_val.comp continuous_subtype_val.snd.fst))).congr ?_
      intro x
      exact hEq x.val.1 x.val.2.1
    have h₂ : Continuous (fun x : OscillationDomain k δ => w.weightedRowCoefficient (p.connection x.val.1) wt ⟨k,x.val.2.2⟩ J) := by
      refine (hF.comp ((continuous_subtype_val.comp continuous_subtype_val.fst).prodMk
        (continuous_subtype_val.comp continuous_subtype_val.snd.snd))).congr ?_
      intro x
      exact hEq x.val.1 x.val.2.2
    exact (h₁.sub h₂).enorm
  · simp only [sideDifference,hu,dite_false]
    exact continuous_const

theorem sideOscillation_aemeasurable (hdist : ∀ g x y : G, dist (g*x) (g*y)=dist x y)
    (hq : NormalWord q.word) (k : RowLabel G) (δ : ℝ) :
    AEMeasurable (sideOscillation q g t p κ ζ n k δ) (volume.restrict (orthant m)) := by
  obtain ⟨D,hD,hdense⟩ := TopologicalSpace.exists_countable_dense (OscillationDomain k δ)
  let _ : Countable D := hD.to_subtype
  have he (u : Times m) : sideOscillation q g t p κ ζ n k δ u =
      ⨆ x : D, sideDifference q g t (p.connection x.val.val.1) wt ⟨k,x.val.val.2.1⟩ ⟨k,x.val.val.2.2⟩ u := by
    apply le_antisymm
    · unfold sideOscillation
      apply iSup_le
      intro x
      let b : ℝ≥0∞ := ⨆ z : D, sideDifference q g t (p.connection z.val.val.1) wt ⟨k,z.val.val.2.1⟩ ⟨k,z.val.val.2.2⟩ u
      have Hclosed : IsClosed {z : OscillationDomain k δ | sideDifference q g t (p.connection z.val.1) wt ⟨k,z.val.2.1⟩ ⟨k,z.val.2.2⟩ u ≤ b} :=
        isClosed_le (sideDifference_continuous_parameter q g t p κ ζ n k δ u) continuous_const
      have Hsubset : D ⊆ {z : OscillationDomain k δ | sideDifference q g t (p.connection z.val.1) wt ⟨k,z.val.2.1⟩ ⟨k,z.val.2.2⟩ u ≤ b} := by
        intro z hz
        change sideDifference q g t (p.connection z.val.1) wt ⟨k,z.val.2.1⟩ ⟨k,z.val.2.2⟩ u ≤ b
        exact le_iSup_of_le (⟨z,hz⟩ : D) le_rfl
      exact closure_minimal Hsubset Hclosed (hdense x)
    · exact iSup_le fun x => le_iSup_of_le x.val le_rfl
  rw [show sideOscillation q g t p κ ζ n k δ = fun u =>
      ⨆ x : D, sideDifference q g t (p.connection x.val.val.1) wt ⟨k,x.val.val.2.1⟩ ⟨k,x.val.val.2.2⟩ u from funext he]
  refine AEMeasurable.iSup fun x => ?_
  exact sideDifference_aemeasurable q g t (p.connection x.val.val.1) wt ⟨k,x.val.val.2.1⟩ ⟨k,x.val.val.2.2⟩
    (p.connection_invariant hdist _) hq (pathWeight_measurable dist κ ζ n)

omit [Countable G] in
theorem sideOscillation_small (k : RowLabel G) (u : Times m) (ε : ℝ) (hε : 0<ε) :
    ∃ δ>0, ∀ δ'≤δ, sideOscillation q g t p κ ζ n k δ' u ≤ ENNReal.ofReal ε := by
  by_cases hu : longTimes q u
  · let w := kernelSide q u g hu.1 hu.2 t
    obtain ⟨δ,hδ,hctrl⟩ := w.curvatureWeightedRows_uniformOscillation p κ ζ n k ε hε
    refine ⟨δ,hδ,fun δ' hle => iSup_le fun x => ?_⟩
    simp only [sideDifference,dite_eq_left hu]
    exact hctrl x.val.1 x.val.2.1 x.val.2.2 (x.property.trans_le hle)
  · refine ⟨1,zero_lt_one,fun δ' _ => iSup_le fun x => ?_⟩
    simp [sideDifference,hu]

omit [Countable G] in
theorem sideOscillation_tendsto (k : RowLabel G) (u : Times m) :
    Tendsto (fun a : ℕ => sideOscillation q g t p κ ζ n k (1/((a:ℝ)+1)) u) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨b,hb,hbε⟩ := exists_between hε
  have hbTop : b ≠ ∞ := (hbε.trans_le le_top).ne
  obtain ⟨δ,hδ,hsmall⟩ := sideOscillation_small q g t p κ ζ n k u b.toReal (ENNReal.toReal_pos hb.ne' hbTop)
  have ht : Tendsto (fun a : ℕ => (1:ℝ)/((a:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with a ha
  exact ((hsmall _ ha.le).trans_eq (ENNReal.ofReal_toReal hbTop)).trans hbε.le

theorem integrated_weighted_sideOscillation_tendsto (hdist : ∀ g x y : G, dist (g*x) (g*y)=dist x y)
    (hq : NormalWord q.word) (k : RowLabel G) (a B : Times m→ℝ≥0∞)
    (ha : AEMeasurable a (volume.restrict (orthant m)))
    (haFin : ∀ᵐ u ∂volume.restrict (orthant m), a u ≠ ∞)
    (hB : (∫⁻ u in orthant m, B u) ≠ ∞)
    (hbound : ∀ j : ℕ, ∀ᵐ u ∂volume.restrict (orthant m),
      a u * sideOscillation q g t p κ ζ n k (1/((j:ℝ)+1)) u ≤ B u) :
    Tendsto (fun j : ℕ => ∫⁻ u in orthant m, a u * sideOscillation q g t p κ ζ n k (1/((j:ℝ)+1)) u)
      atTop (𝓝 0) := by
  have H := tendsto_lintegral_of_dominated_convergence' (f := fun _ => 0) B
    (fun j => ha.mul (sideOscillation_aemeasurable q g t p κ ζ n hdist hq k (1/((j:ℝ)+1)))) hbound hB
    (haFin.mono fun u hu => by simpa using ENNReal.Tendsto.const_mul (sideOscillation_tendsto q g t p κ ζ n k u) (Or.inr hu))
  simpa using H

end ParameterOscillation

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Set Function Sampling MeasureTheory MeasureTheory.VectorMeasure IntegratedWords Filter
open scoped Classical ENNReal Topology

variable {G : Type*} [SeminormedGroup G] [DecidableEq G] {m : ℕ}
    (q : IntegratedWord m) (g : Fin (m+1) → G) (t : Side)
    (p : CurvatureParameters G) (κ ζ : ℝ) (n : ℕ)

local notation "wt" => RowIndex.weight κ ζ n (pathVariation dist)

def retainedOscillation (δ : ℝ) (u : Times m) : ℝ≥0∞ :=
  ⨆ k : retainedLabels G n, sideOscillation q g t p κ ζ n k.val δ u

theorem retainedOscillation_mono {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) (u : Times m) :
    retainedOscillation q g t p κ ζ n δ₁ u ≤ retainedOscillation q g t p κ ζ n δ₂ u := by
  unfold retainedOscillation sideOscillation
  refine iSup_le fun k => iSup_le fun z => ?_
  exact le_iSup₂_of_le k (⟨z.val,z.property.trans_le h⟩ : OscillationDomain k.val δ₂) le_rfl

theorem retainedOscillation_cell {δ : ℝ} {hδ : 0 < δ} (u : Times m)
    (h : longTimes q u) (τ : Icc (0:ℝ) 1) (i : RowSample G n hδ)
    (x y : RowIndex G) (hx : x ∈ RowSample.cell i) (hy : y ∈ RowSample.cell i) :
    (((kernelSide q u g h.1 h.2 t).weightedRows (p.connection τ) wt x) -
      ((kernelSide q u g h.1 h.2 t).weightedRows (p.connection τ) wt y)).variation univ ≤
      retainedOscillation q g t p κ ζ n δ u := by
  obtain ⟨v,w,rfl,rfl,hd⟩ := RowSample.cell_diameter i hx hy
  have he : sideDifference q g t (p.connection τ) wt ⟨i.1.val,v⟩ ⟨i.1.val,w⟩ u =
      (((kernelSide q u g h.1 h.2 t).weightedRows (p.connection τ) wt ⟨i.1.val,v⟩) -
        ((kernelSide q u g h.1 h.2 t).weightedRows (p.connection τ) wt ⟨i.1.val,w⟩)).variation univ := by
    simp only [sideDifference,dite_eq_left h]
  rw [← he]
  exact le_iSup₂_of_le i.1 (⟨(τ,v,w),hd⟩ : OscillationDomain i.1.val δ) le_rfl

theorem retainedOscillation_le (u : Times m) (δ : ℝ) (M : ℝ≥0∞)
    (hM : ∀ h : longTimes q u, ∀ τ : Icc (0:ℝ) 1,
      (kernelSide q u g h.1 h.2 t).rowNorm (p.connection τ) wt (fun _ => True) ≤ M) :
    retainedOscillation q g t p κ ζ n δ u ≤ M+M := by
  unfold retainedOscillation sideOscillation
  refine iSup_le fun k => iSup_le fun z => ?_
  by_cases h : longTimes q u
  · simp only [sideDifference,dite_eq_left h]
    have hb (v : OpenCuts k.val.1) : ((kernelSide q u g h.1 h.2 t).weightedRows (p.connection z.val.1) wt ⟨k.val,v⟩).variation univ ≤ M :=
      (le_iSup₂_of_le (⟨k.val,v⟩ : RowIndex G) trivial le_rfl).trans (hM h z.val.1)
    refine (variation_sub_le (univ : Set (RowIndex G))).trans ?_
    rw [Measure.add_apply]
    exact add_le_add (hb z.val.2.1) (hb z.val.2.2)
  · simp [sideDifference,h]

theorem retainedOscillation_tendsto (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite) (u : Times m) :
    Tendsto (fun a : ℕ => retainedOscillation q g t p κ ζ n (1/((a:ℝ)+1)) u) atTop (𝓝 0) := by
  let _ := (retainedLabels_finite hball).fintype
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have h : ∀ k : retainedLabels G n, ∀ᶠ a : ℕ in atTop,
    sideOscillation q g t p κ ζ n k.val (1/((a:ℝ)+1)) u ≤ ε := fun k =>
    ENNReal.tendsto_nhds_zero.mp (sideOscillation_tendsto q g t p κ ζ n k.val u) ε hε
  filter_upwards [eventually_all.mpr h] with a ha
  exact iSup_le ha

variable [Countable G]

theorem retainedOscillation_aemeasurable (hq : NormalWord q.word) (δ : ℝ) :
    AEMeasurable (retainedOscillation q g t p κ ζ n δ) (volume.restrict (orthant m)) := by
  exact AEMeasurable.iSup fun k => sideOscillation_aemeasurable q g t p κ ζ n
    (fun a x y => dist_mul_left a x y) hq k.val δ

theorem integrate_retainedOscillation_tendsto (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite)
    (hq : NormalWord q.word) (a B : Times m → ℝ≥0∞)
    (ha : AEMeasurable a (volume.restrict (orthant m)))
    (haFin : ∀ᵐ u ∂volume.restrict (orthant m), a u ≠ ∞)
    (hB : (∫⁻ u in orthant m, B u) ≠ ∞)
    (hbound : ∀ j : ℕ, ∀ᵐ u ∂volume.restrict (orthant m),
      a u * retainedOscillation q g t p κ ζ n (1/((j:ℝ)+1)) u ≤ B u) :
    Tendsto (fun j : ℕ => ∫⁻ u in orthant m, a u * retainedOscillation q g t p κ ζ n (1/((j:ℝ)+1)) u)
      atTop (𝓝 0) := by
  have H := tendsto_lintegral_of_dominated_convergence' (f := fun _ => 0) B
    (fun j => ha.mul (retainedOscillation_aemeasurable q g t p κ ζ n hq (1/((j:ℝ)+1)))) hbound hB
    (haFin.mono fun u hu => by simpa using ENNReal.Tendsto.const_mul (retainedOscillation_tendsto q g t p κ ζ n hball u) (Or.inr hu))
  simpa using H

end Novikov.PathCalculus
