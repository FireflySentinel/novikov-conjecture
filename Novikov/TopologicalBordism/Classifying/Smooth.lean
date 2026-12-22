module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

@[expose] public section

noncomputable section

open Set Function Topology Filter Matrix
open scoped Manifold ContDiff

namespace Novikov

theorem sigmaCompactSpace_of_preconnectedSpace (X : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [ParacompactSpace X] [PreconnectedSpace X] : SigmaCompactSpace X := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨x₀⟩⟩
  · exact SigmaCompactSpace.of_countable ∅ countable_empty (by simp)
      (by rw [sUnion_empty]; exact (univ_eq_empty_iff.mpr h).symm)
  choose K hK hKx using fun x : X => exists_compact_mem_nhds x
  obtain ⟨V, hVo, hVc, hVf, hVK⟩ := precise_refinement (fun x => interior (K x))
    (fun _ => isOpen_interior)
    (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hKx x)⟩)
  have hcpt (i : X) : IsCompact (closure (V i)) :=
    (hK i).of_isClosed_subset isClosed_closure
      (closure_minimal ((hVK i).trans interior_subset) (hK i).isClosed)
  have hfin (i : X) : {j | (V j ∩ closure (V i)).Nonempty}.Finite :=
    hVf.finite_nonempty_inter_compact (hcpt i)
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hVc.symm ▸ mem_univ x₀)
  let T : ℕ → Set X := fun m => Nat.rec {i₀}
    (fun _ S => S ∪ ⋃ i ∈ S, {j | (V j ∩ closure (V i)).Nonempty}) m
  have hT (m : ℕ) : (T m).Finite := by
    induction m with
    | zero => exact finite_singleton _
    | succ m ih => exact ih.union (ih.biUnion fun i _ => hfin i)
  let S := ⋃ m, T m
  have hS : S.Countable := countable_iUnion fun m => (hT m).countable
  have hclosed : IsClosed (⋃ i ∈ S, V i) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hVc.symm ▸ mem_univ x)
    obtain ⟨y, hyj, hyS⟩ := mem_closure_iff.mp hx (V j) (hVo j) hj
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hyS
    obtain ⟨m, hm⟩ := mem_iUnion.mp hi
    refine mem_iUnion₂.mpr ⟨j, mem_iUnion.mpr ⟨m + 1, Or.inr ?_⟩, hj⟩
    exact mem_iUnion₂.mpr ⟨i, hm, y, hyj, subset_closure hyi⟩
  have huniv : (⋃ i ∈ S, V i) = univ :=
    IsClopen.eq_univ ⟨hclosed, isOpen_biUnion fun i _ => hVo i⟩
      ⟨x₀, mem_iUnion₂.mpr ⟨i₀, mem_iUnion.mpr ⟨0, rfl⟩, hi₀⟩⟩
  refine SigmaCompactSpace.of_countable ((fun i => closure (V i)) '' S) (hS.image _) ?_ ?_
  · rintro _ ⟨i, _, rfl⟩
    exact hcpt i
  · rw [sUnion_image]
    exact eq_univ_of_univ_subset
      (huniv ▸ iUnion₂_mono fun i _ => subset_closure)

section Manifold

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace.MetrizableSpace M]

theorem exists_smoothPartition_of_metrizable {ι : Type*} (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ ρ : ι → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧ (∀ i x, 0 ≤ ρ i x) ∧
      LocallyFinite (fun i => support (ρ i)) ∧ (∀ x, ∑ᶠ i, ρ i x = 1) ∧
      ∀ i, tsupport (ρ i) ⊆ U i := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : LocallyConnectedSpace H := by
    have : LocallyPathConnectedSpace (range I) := I.convex_range.locallyPathConnectedSpace
    have : LocallyPathConnectedSpace H :=
      I.isClosedEmbedding.isEmbedding.toHomeomorph.symm.locallyPathConnectedSpace
    infer_instance
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let := TopologicalSpace.metrizableSpaceMetric M
  let C : M → TopologicalSpace.Opens M := fun x =>
    ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hσ (x : M) : SigmaCompactSpace (C x) := by
    have : PreconnectedSpace (C x) :=
      Subtype.preconnectedSpace isPreconnected_connectedComponent
    have : LocallyCompactSpace (C x) := (C x).2.locallyCompactSpace
    exact sigmaCompactSpace_of_preconnectedSpace (C x)
  have key (s : Set M) (hs : ∃ x, s = connectedComponent x) :
      ∃ ρ : ι → M → ℝ, (∀ i, ∀ y ∈ s, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ρ i) y) ∧ (∀ i x, 0 ≤ ρ i x) ∧
        (∀ y ∈ s, ∃ N ∈ 𝓝 y, {i | (support (ρ i) ∩ N).Nonempty}.Finite) ∧
        (∀ y ∈ s, ∑ᶠ i, ρ i y = 1) ∧ ∀ i, ∀ y ∈ s, y ∈ closure (support (ρ i) ∩ s) → y ∈ U i := by
    obtain ⟨x, rfl⟩ := hs
    have := hσ x
    obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (M := C x) (s := univ)
      isClosed_univ (fun i => (Subtype.val : C x → M) ⁻¹' U i)
      (fun i => (hU i).preimage continuous_subtype_val)
      (fun y _ => mem_iUnion.mpr (hc y.1))
    classical
    let ρ : ι → M → ℝ := fun i y => if h : y ∈ C x then f i ⟨y, h⟩ else 0
    have hρ (i : ι) (y : C x) : ρ i y.1 = f i y := dite_eq_left y.2
    refine ⟨ρ, fun i y hy => ?_, fun i y => ?_, fun y hy => ?_, fun y hy => ?_, fun i y hy h => ?_⟩
    · have hfy : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z : C x => ρ i z.1) ⟨y, hy⟩ := by
        have e : (fun z : C x => ρ i z.1) = f i := funext (hρ i)
        rw [e]
        exact (f i).contMDiff _
      exact contMDiffAt_subtype_iff.mp hfy
    · by_cases h : y ∈ C x
      · simp only [ρ, dite_eq_left h]
        exact f.nonneg i _
      · simp only [ρ, dite_eq_right h, le_refl]
    · obtain ⟨N, hN, hNf⟩ := f.locallyFinite ⟨y, hy⟩
      refine ⟨Subtype.val '' N, (C x).2.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hN,
        hNf.subset fun i hi => ?_⟩
      obtain ⟨z, hz, w, hwN, rfl⟩ := hi
      refine ⟨w, ?_, hwN⟩
      rwa [mem_support, hρ] at hz
    · have e : (fun i => ρ i y) = fun i => f i ⟨y, hy⟩ := funext fun i => hρ i ⟨y, hy⟩
      rw [e]
      exact f.sum_eq_one (mem_univ _)
    · have hy' : (⟨y, hy⟩ : C x) ∈ tsupport (f i) := by
        rw [tsupport, closure_subtype]
        refine closure_mono ?_ h
        rintro z ⟨hz, hzC⟩
        refine ⟨⟨z, hzC⟩, ?_, rfl⟩
        rw [mem_support]
        rwa [mem_support, hρ i ⟨z, hzC⟩] at hz
      exact hf i hy'
  choose ρ hρs hρ0 hρf hρ1 hρU using key
  let c : M → Set M := fun x => connectedComponent x
  have hc' (x : M) : ∃ y, c x = connectedComponent y := ⟨x, rfl⟩
  let σ : ι → M → ℝ := fun i x => ρ (c x) (hc' x) i x
  have heq (i : ι) (x : M) : EqOn (σ i) (ρ (c x) (hc' x) i) (connectedComponent x) := by
    intro y hy
    have e : c y = c x := (connectedComponent_eq hy).symm
    change ρ (c y) (hc' y) i y = ρ (c x) (hc' x) i y
    congr 3
  have hnhds (x : M) : connectedComponent x ∈ 𝓝 x :=
    isOpen_connectedComponent.mem_nhds mem_connectedComponent
  refine ⟨σ, fun i x => ?_, fun i x => hρ0 _ _ i x, fun x => ?_, fun x => ?_, fun i y hy => ?_⟩
  · exact (hρs _ (hc' x) i x mem_connectedComponent).congr_of_eventuallyEq
      (eventually_of_mem (hnhds x) (heq i x))
  · obtain ⟨N, hN, hNf⟩ := hρf _ (hc' x) x mem_connectedComponent
    refine ⟨N ∩ connectedComponent x, inter_mem hN (hnhds x), hNf.subset fun i hi => ?_⟩
    obtain ⟨y, hy, hyN, hyc⟩ := hi
    refine ⟨y, ?_, hyN⟩
    rwa [mem_support, ← heq i x hyc]
  · exact hρ1 _ (hc' x) x mem_connectedComponent
  · refine hρU _ (hc' y) i y mem_connectedComponent ?_
    refine mem_closure_iff_nhds.mpr fun N hN => ?_
    obtain ⟨z, ⟨hzN, hzc⟩, hz⟩ := mem_closure_iff_nhds.mp hy _ (inter_mem hN (hnhds y))
    refine ⟨z, hzN, ?_, hzc⟩
    rwa [mem_support, ← heq i y hzc]

end Manifold

def radialWeight (s : ℝ) : ℝ := 1 + Real.smoothTransition (4 * s - 1) / (1 - s)

theorem one_le_radialWeight {s : ℝ} (h : s < 1) : 1 ≤ radialWeight s :=
  le_add_of_nonneg_right (div_nonneg (Real.smoothTransition.nonneg _) (by linarith))

end Novikov
