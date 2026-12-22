module

public import Novikov.HomotopySphere.EvenSurgery.Disjoint.Complement
public import Novikov.SmoothCobordism.Slide.Interior
public import Novikov.SmoothCobordism.Slide.IsotopyDiffeomorph

@[expose] public section

noncomputable section

open Set Function Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism.Slide

universe u

theorem projection_homologyMap_eq_zero_iff {Y : Type*} [TopologicalSpace Y] (W : Set Y) (n : ℕ)
    (y : Homology ℤ Y n) :
    (supportedComplex ℤ W).projection.homologyMap n y = 0 ↔
      ∃ y' : Homology ℤ W n, Homology.map ℤ (Chains.inclusion W) n y' = y := by
  have key (y' : Homology ℤ W n) : Homology.map ℤ (Chains.inclusion W) n y' =
      (supportedComplex ℤ W).inclusion.homologyMap n
        ((subspaceMap ℤ W).homologyMap n y') := by
    change (inducedMap ℤ (Chains.inclusion W)).homologyMap n y' = _
    rw [← inclusion_comp_subspaceMap, ChainMap.homologyMap_comp]
    rfl
  refine ((supportedComplex ℤ W).shortExact.exact_middle n y).trans ⟨?_, ?_⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨y', rfl⟩ := (Excision.subspaceEquiv ℤ (U := W) n).surjective v
    exact ⟨y', key y'⟩
  · rintro ⟨y', rfl⟩
    exact ⟨_, (key y').symm⟩

theorem homotopic_slice_one_id {X : Type*} [TopologicalSpace X] (G : Isotopy X X)
    (h0 : G.slice 0 = Homeomorph.refl X) :
    (⟨G.slice 1, (G.slice 1).continuous⟩ : C(X, X)).Homotopic (ContinuousMap.id X) := by
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => (G.toHomeomorph (p.1, p.2)).2
    continuous_toFun := continuous_snd.comp
      (G.toHomeomorph.continuous.comp (continuous_fst.prodMk continuous_snd))
    map_zero_left := fun x => ?_
    map_one_left := fun _ => rfl }⟩
  exact DFunLike.congr_fun h0 x

namespace Filling

variable {n k : ℕ} {M : OrientedHomotopySphere.{u} n} (F : Filling k M)

theorem simplyConnectedSpace_manifoldInterior (hk : 1 < k) :
    SimplyConnectedSpace (ManifoldInterior (manifoldModel (n + 1)) F.total) := by
  have := F.isConnectedBelow.1
  have : SimplyConnectedSpace F.total :=
    simplyConnectedSpace_of_subsingleton_pi (F.isConnectedBelow.2 1 one_pos hk)
  obtain ⟨c, hc, h0, ho⟩ :=
    (LefschetzDuality.isCollaredManifold_range_boundaryParametrization F.boundary).1
  let C : LefschetzDuality.Collar (range F.boundary.toFun) := ⟨c, hc, h0, ho⟩
  have : SimplyConnectedSpace ((range F.boundary.toFun)ᶜ : Set F.total) :=
    simplyConnectedSpace_compl_of_collar C
  have e : (manifoldModel (n + 1)).interior F.total = (range F.boundary.toFun)ᶜ := by
    rw [F.boundary.range_eq, ModelWithCorners.compl_boundary]
  let E : ManifoldInterior (manifoldModel (n + 1)) F.total ≃ₜ
      ((range F.boundary.toFun)ᶜ : Set F.total) := Homeomorph.setCongr e
  exact E.toHomotopyEquiv.simplyConnectedSpace

end Filling

end Novikov.HomotopySphere.EvenSurgery
