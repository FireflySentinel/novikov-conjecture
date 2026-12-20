module

public import NovikovDefinitions.RowPartition

public import NovikovDefinitions.KernelEstimates

public import Novikov.KernelOrder

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Set MeasureTheory Function IntegratedWords
open scoped Classical



theorem closedCuts_compact (k : ℕ) : IsCompact (closedCuts k) :=
  isCompact_Icc.inter_right isClosed_monotone

theorem interior_closedCuts (k : ℕ) : {v : Fin k → ℝ | Chart.Interior v} ⊆ closedCuts k := by
  intro v h
  exact ⟨⟨fun i => (h.2 i).1.le,fun i => (h.2 i).2.le⟩,h.1.monotone⟩

theorem cutMesh_nonempty (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : Nonempty (CutMesh k δ) := by
  obtain ⟨N,C,x,hC,hd,hcover,hmem,hsmall⟩ := Sampling.exists_finite_cell_sampling_subset
    (T := (univ : Set Unit)) isCompact_univ (closedCuts_compact k)
    (openCuts_open k).measurableSet (interior_closedCuts k)
    (f := fun p => p.2) continuous_snd.continuousOn (half_pos hδ)
  have hx (i : Fin N) : Chart.Interior (x i) := by
    change x i ∈ {v | Chart.Interior v}
    rw [← hcover]
    exact mem_iUnion.mpr ⟨i,hmem i⟩
  refine ⟨⟨N,C,fun i => ⟨x i,hx i⟩,hC,hd,hcover,hmem,?_⟩⟩
  intro i v hv w hw
  exact (dist_triangle_right v w (x i)).trans_lt
    ((add_lt_add (hsmall () trivial i v hv) (hsmall () trivial i w hw)).trans_eq (add_halves δ))

variable {G : Type*} [SeminormedGroup G] {n k m : ℕ}

theorem label_dist_le (b : Fin (k+1) → G) (i : Fin (k+1)) :
    dist (b i) 1 ≤ labelsVariation dist b := by
  rw [← tailVariation_zero]
  exact (dist_one_le_tailVariation b i).trans ((le_add_of_nonneg_left dist_nonneg).trans
    (tailVariation_le b 0 i (Fin.zero_le i)))

theorem mem_retainRows (n : ℕ) (i : RowIndex G) :
    i ∈ retainRows G n ↔ i.1 ∈ retainedLabels G n := by
  simp only [retainRows,retainedLabels,mem_ofPred,i.card_jumps,pathVariation_rowIndex]

theorem retainRows_measurable (n : ℕ) : MeasurableSet (retainRows G n) := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro l
  change MeasurableSet ((fun v : OpenCuts l.1 => (⟨l,v⟩ : RowIndex G)) ⁻¹' retainRows G n)
  have he : ((fun v : OpenCuts l.1 => (⟨l,v⟩ : RowIndex G)) ⁻¹' retainRows G n) =
      {v : OpenCuts l.1 | l ∈ retainedLabels G n} := by
    ext v
    exact mem_retainRows n ⟨l,v⟩
  rw [he]
  exact MeasurableSet.const _

theorem retainedLabels_finite (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite) :
    (retainedLabels G n).Finite := by
  let B := Metric.closedBall (1:G) ((n:ℝ)^2)
  let _ : Fintype B := hball.fintype
  let U := Σ i : Fin (n^2+1), (Fin (i.val+1) → B) × Finset (Fin i.val)
  let f : retainedLabels G n → U := fun b =>
    ⟨⟨b.val.1,Nat.lt_succ_of_le b.property.1⟩,
      fun j => ⟨b.val.2.1.val j,(label_dist_le b.val.2.1.val j).trans b.property.2⟩,b.val.2.2⟩
  have hi : Injective f := by
    rintro ⟨⟨k,⟨b,u⟩,I⟩,h⟩ ⟨⟨k',⟨b',u'⟩,I'⟩,h'⟩ he
    have hk : k = k' := congrArg (fun x : U => x.1.val) he
    subst k'
    have hp := sigma_mk_injective he
    have hb : b = b' := funext fun j =>
      congrArg (fun x : (Fin (k+1) → B) × Finset (Fin k) => (x.1 j).val) hp
    have hI : I = I' := congrArg Prod.snd hp
    subst b' I'
    rfl
  exact Set.finite_coe_iff.mp (Finite.of_injective f hi)

theorem retained_terminal (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G)
    (hu : u ∈ orthant m) (ht : ∀ s, 2 ≤ IntegratedWords.sideTime q s u) (s : Side)
    (hm : m ≤ n^2) (hg : ∑ i, ‖g i‖ ≤ (n:ℝ)^2)
    (J : (kernelSide q u g hu ht s).Monomial) :
    (kernelSide q u g hu ht s).output J ∈ retainRows G n := by
  rw [retainRows,mem_ofPred,SmoothedWord.output_path]
  exact ⟨(kernelSide_jumps g hu ht s).trans hm,(kernelSide_endV q u g hu ht s).trans hg⟩

theorem weighted_rows_retained (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G)
    (hu : u ∈ orthant m) (ht : ∀ s, 2 ≤ IntegratedWords.sideTime q s u) (s : Side)
    (hm : m ≤ n^2) (hg : ∑ i, ‖g i‖ ≤ (n:ℝ)^2) (C : ChartConnection G)
    (weight : RowIndex G → ℝ) (i : RowIndex G) :
    let w := kernelSide q u g hu ht s
    (w.weightedRows C weight i).restrict (retainRows G n) = w.weightedRows C weight i :=
  SmoothedWord.weightedRows_supported _ _ _ _ (retainRows_measurable n)
    (retained_terminal q u g hu ht s hm hg)

end Novikov.PathCalculus
