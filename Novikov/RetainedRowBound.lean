module

public import Novikov.RowOscillationMeasurable
public import Novikov.RowMass

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Set Function Sampling MeasureTheory MeasureTheory.VectorMeasure IntegratedWords Filter
open scoped Classical ENNReal Topology

variable {G : Type*} [SeminormedGroup G] [DecidableEq G] [Countable G] {m : ℕ}
    (q : IntegratedWord m) (g : Fin (m+1)→G) (t : Side)
    (p : CurvatureParameters G) (κ ζ : ℝ) (n : ℕ)

local notation "wt" => RowIndex.weight κ ζ n (pathVariation dist)

def retainedSideMass (u : Times m) : ℝ≥0∞ :=
  ⨆ k : retainedLabels G n, ⨆ z : Icc (0:ℝ) 1 × OpenCuts k.val.1,
    sideMass (p.connection z.1) wt ⟨k.val,z.2⟩ q g t u

omit [Countable G] in
theorem retainedSideMass_le_row (u : Times m) (h : longTimes q u) (τ : Icc (0:ℝ) 1) :
    (kernelSide q u g h.1 h.2 t).rowNorm (p.connection τ) wt (fun i => i∈retainRows G n) ≤ retainedSideMass q g t p κ ζ n u := by
  unfold SmoothedWord.rowNorm retainedSideMass
  refine iSup_le fun i => iSup_le fun hi => ?_
  let k : retainedLabels G n := ⟨i.1,(mem_retainRows n i).mp hi⟩
  exact le_iSup₂_of_le k (τ,i.2) (by simp [sideMass,h,k])

theorem sideMass_continuous_parameter (k : RowLabel G) (u : Times m) :
    Continuous (fun z : Icc (0:ℝ) 1 × OpenCuts k.1 => sideMass (p.connection z.1) wt ⟨k,z.2⟩ q g t u) := by
  by_cases hu : longTimes q u
  · let w := kernelSide q u g hu.1 hu.2 t
    have he (z : Icc (0:ℝ) 1 × OpenCuts k.1) : sideMass (p.connection z.1) wt ⟨k,z.2⟩ q g t u =
        ∑ J : w.Monomial, ‖w.weightedRowCoefficient (p.connection z.1) wt ⟨k,z.2⟩ J‖ₑ := by
      simp only [sideMass,dite_eq_left hu]
      exact w.weightedRows_mass_eq _ _ _
    simp_rw [he]
    refine continuous_finsetSum _ fun J _ => ?_
    obtain ⟨F,hF,hEq⟩ := w.curvatureWeightedRowCoefficient_extension p κ ζ n k J
    have h : Continuous (fun z : Icc (0:ℝ) 1 × OpenCuts k.1 => w.weightedRowCoefficient (p.connection z.1) wt ⟨k,z.2⟩ J) := by
      refine (hF.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).congr ?_
      intro z
      exact hEq z.1 z.2
    exact h.enorm
  · simp only [sideMass,dite_eq_right hu]
    exact continuous_const

theorem retainedSideMass_aemeasurable (hq : NormalWord q.word) :
    AEMeasurable (retainedSideMass q g t p κ ζ n) (volume.restrict (orthant m)) := by
  unfold retainedSideMass
  apply AEMeasurable.iSup
  intro k
  let Z := Icc (0:ℝ) 1 × OpenCuts k.val.1
  obtain ⟨D,hD,hdense⟩ := TopologicalSpace.exists_countable_dense Z
  let _ : Countable D := hD.to_subtype
  let F (z : Z) (u : Times m) := sideMass (p.connection z.1) wt ⟨k.val,z.2⟩ q g t u
  have hEq (u : Times m) : (⨆ z, F z u) = ⨆ z : D, F z.val u := by
    apply le_antisymm
    · apply iSup_le
      intro z
      let b : ℝ≥0∞ := ⨆ x : D, F x.val u
      have hb : IsClosed {z : Z | F z u ≤ b} := isClosed_le (sideMass_continuous_parameter q g t p κ ζ n k.val u) continuous_const
      have hd : D⊆{z : Z | F z u ≤ b} := by
        intro z hz
        change F z u ≤ b
        exact le_iSup_of_le (⟨z,hz⟩ : D) le_rfl
      exact closure_minimal hd hb (hdense z)
    · exact iSup_le fun z => le_iSup_of_le z.val le_rfl
  change AEMeasurable (fun u => ⨆ z, F z u) _
  simp_rw [hEq]
  apply AEMeasurable.iSup
  intro z
  exact sideMass_aemeasurable (p.connection z.val.1) wt ⟨k.val,z.val.2⟩ q g t
    (p.connection_invariant (fun a x y => dist_mul_left a x y) _) hq (pathWeight_measurable dist κ ζ n)

theorem retainedSideMass_ne_top (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite) (u : Times m) :
    retainedSideMass q g t p κ ζ n u ≠ ∞ := by
  classical
  by_cases hu : longTimes q u
  · let w := kernelSide q u g hu.1 hu.2 t
    have hB (k : retainedLabels G n) (J : w.Monomial) : ∃ B : ℝ, 0≤B ∧ ∀ z : Icc (0:ℝ) 1 × OpenCuts k.val.1,
        ‖w.weightedRowCoefficient (p.connection z.1) wt ⟨k.val,z.2⟩ J‖ ≤ B := by
      obtain ⟨F,hF,he⟩ := w.curvatureWeightedRowCoefficient_extension p κ ζ n k.val J
      have hc := ((isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).prod (closedCuts_compact k.val.1)).image hF.norm
      obtain ⟨B,hB⟩ := hc.bddAbove
      refine ⟨max B 0,le_max_right _ _,fun z => ?_⟩
      rw [← he z.1 z.2]
      exact (hB ⟨(z.1.val,z.2.val),⟨z.1.property,interior_closedCuts _ z.2.property⟩,rfl⟩).trans (le_max_left _ _)
    choose B hBn hB using hB
    let _ : Fintype (retainedLabels G n) := (retainedLabels_finite hball).fintype
    let M : ℝ := ∑ k : retainedLabels G n, ∑ J : w.Monomial, B k J
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal M) ENNReal.ofReal_ne_top ?_
    show retainedSideMass q g t p κ ζ n u ≤ ENNReal.ofReal M
    unfold retainedSideMass
    refine iSup_le fun k => iSup_le fun z => ?_
    simp only [sideMass,dite_eq_left hu]
    rw [w.weightedRows_mass_eq]
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine (Finset.sum_le_sum fun J _ => hB k J z).trans ?_
    unfold M
    exact Finset.single_le_sum (f := fun y : retainedLabels G n => ∑ J : w.Monomial, B y J)
      (fun y _ => Finset.sum_nonneg fun J _ => hBn y J) (Finset.mem_univ k)
  · simp [retainedSideMass,sideMass,hu]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Set Function Sampling MeasureTheory MeasureTheory.VectorMeasure IntegratedWords Filter
open scoped Classical ENNReal Topology

variable {G : Type*} [SeminormedGroup G] [DecidableEq G] {m : ℕ}
    (q : IntegratedWord m) (g : Fin (m+1)→G) (t : Side)
    (p : CurvatureParameters G) (κ ζ : ℝ) (n : ℕ)

local notation "wt" => RowIndex.weight κ ζ n (pathVariation dist)

theorem retainedOscillation_le_retainedSideMass (δ : ℝ) (u : Times m) :
    retainedOscillation q g t p κ ζ n δ u ≤ retainedSideMass q g t p κ ζ n u + retainedSideMass q g t p κ ζ n u := by
  unfold retainedOscillation sideOscillation
  refine iSup_le fun k => iSup_le fun z => ?_
  by_cases h : longTimes q u
  · simp only [sideDifference,dite_eq_left h]
    have hb (v : OpenCuts k.val.1) : ((kernelSide q u g h.1 h.2 t).weightedRows (p.connection z.val.1) wt ⟨k.val,v⟩).variation univ ≤
        retainedSideMass q g t p κ ζ n u := by
      have hi : (⟨k.val,v⟩ : RowIndex G) ∈ retainRows G n := (mem_retainRows n _).mpr k.property
      exact (show _ ≤ (kernelSide q u g h.1 h.2 t).rowNorm (p.connection z.val.1) wt (fun i=>i∈retainRows G n) from
        le_iSup₂_of_le _ hi le_rfl).trans (retainedSideMass_le_row q g t p κ ζ n u h z.val.1)
    refine (variation_sub_le (univ : Set (RowIndex G))).trans ?_
    rw [Measure.add_apply]
    exact add_le_add (hb z.val.2.1) (hb z.val.2.2)
  · simp [sideDifference,h]

end Novikov.PathCalculus
