module

public import Novikov.SmoothCobordism.HandleSlide.PointPush

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module OAI OAI.DifferentialTopology
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

theorem exists_isotopy_drag {EN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [FiniteDimensional ℝ EN] [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N] {V : Set N} (hV : IsOpen V) {x y : N}
    (γ : Path x y) (hγ : range γ ⊆ V) :
    ∃ F : Isotopy N N,
      F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EN) N)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, EN) N) ∧
      F.slice 0 = Homeomorph.refl N ∧ IsCompact F.support ∧ F.support ⊆ V ∧
      ∃ τ : Path x y, (∀ s, τ s = F.slice s x) ∧ τ.Homotopic γ := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace EN N
  obtain ⟨L, hL, hγL, hLV⟩ := exists_compact_between (isCompact_range γ.continuous) hV hγ
  obtain ⟨F, hF, hF0, hFc, hfix, -, τ, hτ, hτγ⟩ :=
    Novikov.SmoothCobordism.HandleSlide.exists_pointPush (EM := EN) γ
      isOpen_interior.isClosed_compl fun t h => h (hγL (mem_range_self t))
  refine ⟨F, hF, hF0, hFc, (closure_minimal (fun z hz => ?_) hL.isClosed).trans hLV, τ, hτ, hτγ⟩
  obtain ⟨t, ht⟩ := hz
  by_contra hzL
  have h : z ∈ (interior L)ᶜ := fun h => hzL (interior_subset h)
  exact ht ((hfix t z h).trans (hfix 0 z h).symm)

end Novikov.WallSurgery.Odd
