module

public import Novikov.WallSurgery.Normal.Germ
public import Novikov.HomotopySphere.OddSurgery.Finiteness
public import Novikov.WallSurgery.Odd.FramedHomotopy

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module unitInterval
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel CompactManifold HandleSphere)

section Interior

variable {k q m : ℕ} (V : CompactManifold.{u} (manifoldModel (k + 1)))

def interiorOpens : Opens V :=
  ⟨(manifoldModel (k + 1)).interior V, ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩

def InteriorPart : Type u := interiorOpens V

instance : TopologicalSpace (InteriorPart V) :=
  inferInstanceAs (TopologicalSpace (interiorOpens V))

instance : T2Space (InteriorPart V) := inferInstanceAs (T2Space (interiorOpens V))

instance : SecondCountableTopology (InteriorPart V) :=
  inferInstanceAs (SecondCountableTopology (interiorOpens V))

instance : ChartedSpace (Fin (k + 1) → ℝ) (InteriorPart V) :=
  HomotopySphere.OddSurgery.interiorChartedSpace (interiorOpens V) fun y => y.2

instance : IsManifold (closedModel (k + 1)) ∞ (InteriorPart V) :=
  HomotopySphere.OddSurgery.isManifold_interior (interiorOpens V) fun y => y.2

variable {V}

def interiorVal (x : InteriorPart V) : V := Subtype.val (p := (· ∈ interiorOpens V)) x

theorem eventually_interiorVal_chart (x : InteriorPart V) :
    ∀ᶠ v in 𝓝 (chartAt (Fin (k + 1) → ℝ) x x),
      extChartAt (manifoldModel (k + 1)) (interiorVal x)
        (interiorVal ((chartAt (Fin (k + 1) → ℝ) x).symm v)) = v := by
  have h1 := (chartAt (Fin (k + 1) → ℝ) x).open_target.mem_nhds
    ((chartAt (Fin (k + 1) → ℝ) x).map_source (mem_chart_source _ x))
  filter_upwards [h1] with v hv
  exact (chartAt (Fin (k + 1) → ℝ) x).right_inv hv

theorem continuous_interiorVal : Continuous (interiorVal (V := V)) :=
  continuous_subtype_val (p := (· ∈ interiorOpens V))

theorem hasMFDerivAt_interiorVal (x : InteriorPart V) :
    HasMFDerivAt (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal x
      (ContinuousLinearMap.id ℝ (Fin (k + 1) → ℝ)) := by
  refine ⟨continuous_interiorVal.continuousAt, ?_⟩
  refine (hasFDerivWithinAt_id (𝕜 := ℝ) _ _).congr_of_eventuallyEq ?_ ?_
  · exact (eventually_interiorVal_chart x).filter_mono nhdsWithin_le_nhds
  · exact (eventually_interiorVal_chart x).self_of_nhds

theorem contMDiff_interiorVal :
    ContMDiff (closedModel (k + 1)) (manifoldModel (k + 1)) ∞ (interiorVal (V := V)) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_interiorVal.continuousAt, ?_⟩
  refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
  · exact (eventually_interiorVal_chart x).filter_mono nhdsWithin_le_nhds
  · exact (eventually_interiorVal_chart x).self_of_nhds

theorem bijective_mfderiv_interiorVal (x : InteriorPart V) :
    Bijective (mfderiv (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal x) := by
  rw [(hasMFDerivAt_interiorVal x).mfderiv]
  exact bijective_id

theorem exists_interiorLift
    {g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V} (hg : IsTubeImmersion V g) :
    ∃ g' : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → InteriorPart V,
      interiorVal ∘ g' = g ∧ IsSmoothImmersion (tubeModel q m) (closedModel (k + 1)) g' := by
  have hint : ∀ x, g x ∈ interiorOpens V := fun x =>
    ((hg x).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  set g' : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → InteriorPart V :=
    fun x => (⟨g x, hint x⟩ : interiorOpens V) with hg'
  have hgc : Continuous g := hg.contMDiff.continuous
  have hg'c : Continuous g' := hgc.subtype_mk _
  have hg's : ContMDiff (tubeModel q m) (closedModel (k + 1)) ∞ g' := by
    intro x
    rw [contMDiffAt_iff_target]
    refine ⟨hg'c.continuousAt, ?_⟩
    exact (contMDiffAt_iff_target.1 (hg.contMDiff x)).2
  refine ⟨g', rfl, hg's, fun x => ?_⟩
  have h1 := mfderiv_comp x (contMDiff_interiorVal.mdifferentiableAt (by simp))
    (hg's.mdifferentiableAt (x := x) (by simp))
  change mfderiv (tubeModel q m) (manifoldModel (k + 1)) g x = _ at h1
  have h2 : Bijective (mfderiv (tubeModel q m) (manifoldModel (k + 1)) g x) :=
    ((hg x).mfderivToContinuousLinearEquiv (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).bijective
  rw [h1] at h2
  exact Injective.of_comp h2.injective

theorem isTubeImmersion_interiorVal_comp (h : q + m = k + 1)
    {g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → InteriorPart V}
    (hg : IsSmoothImmersion (tubeModel q m) (closedModel (k + 1)) g) :
    IsTubeImmersion V (interiorVal ∘ g) := by
  cases q with
  | zero => exact fun x => (ne_zero_of_mem_unit_sphere x.1 (Subsingleton.elim _ _)).elim
  | succ p =>
    refine Odd.isLocalDiffeomorph_of_bijective_mfderiv
      (contMDiff_interiorVal.comp hg.contMDiff) (fun x => ?_) fun x => (g x).2
    have h1 := mfderiv_comp x (contMDiff_interiorVal.mdifferentiableAt (by simp))
      (hg.contMDiff.mdifferentiableAt (x := x) (by simp))
    have h2 : Bijective (mfderiv (tubeModel (p + 1) m) (closedModel (k + 1)) g x) := by
      have hd : finrank ℝ (EuclideanSpace ℝ (Fin (p + 1 - 1)) × EuclideanSpace ℝ (Fin (m + 1))) =
          finrank ℝ (Fin (k + 1) → ℝ) := by
        rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_fin_fun]
        omega
      exact ⟨hg.injective_mfderiv x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (show (EuclideanSpace ℝ (Fin (p + 1 - 1)) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
          (Fin (k + 1) → ℝ) from
            mfderiv (tubeModel (p + 1) m) (closedModel (k + 1)) g x).toLinearMap) hd).1
          (hg.injective_mfderiv x)⟩
    rw [h1]
    exact (bijective_mfderiv_interiorVal (g x)).comp h2

theorem regularHomotopic_interiorVal_comp (h : q + m = k + 1)
    {g₀ g₁ : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → InteriorPart V}
    (hg : RegularlyHomotopic (tubeModel q m) (closedModel (k + 1)) g₀ g₁) :
    RegularHomotopic (V := V) (interiorVal ∘ g₀) (interiorVal ∘ g₁) := by
  obtain ⟨G, hG, hc, h0, h1⟩ := hg.exists_family
  refine ⟨fun t => interiorVal ∘ G t, by rw [← h0], by rw [← h1],
    fun t => isTubeImmersion_interiorVal_comp h (hG t), ?_⟩
  have h2 : ∀ t, tangentMap (tubeModel q m) (manifoldModel (k + 1)) (interiorVal ∘ G t) =
      tangentMap (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal ∘
        tangentMap (tubeModel q m) (closedModel (k + 1)) (G t) := fun t => by
    funext v
    exact tangentMap_comp_at v (contMDiff_interiorVal.mdifferentiableAt (by simp))
      ((hG t).contMDiff.mdifferentiableAt (by simp))
  simp only [h2]
  exact (contMDiff_interiorVal.continuous_tangentMap (by simp)).comp hc

end Interior

end Novikov.WallSurgery.Normal
