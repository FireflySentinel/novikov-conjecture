module

public import Novikov.HomotopySphere.EvenSurgery.Disjoint.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (SurgeryTube HandleSphere)

universe u

namespace Filling

variable {n k : ℕ} {M : OrientedHomotopySphere.{u} n} (F : Filling k M)

theorem isEmbeddedSphere_tubeCore (T : SurgeryTube F.total (k + 1) (k - 1)) :
    F.IsEmbeddedSphere ⟨fun a => T.toFun (a, 0),
      T.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const)⟩ := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hT := T.isSmoothOpenEmbedding.isLocalDiffeomorph
  have hi : ContMDiff (𝓡 (k + 1 - 1)) ((𝓡 (k + 1 - 1)).prod (𝓡 (k - 1 + 1))) ∞
      fun a : HandleSphere (k + 1) => (a, (0 : EuclideanSpace ℝ (Fin (k - 1 + 1)))) :=
    contMDiff_id.prodMk contMDiff_const
  refine ⟨?_, hT.contMDiff.comp hi, fun s => ?_, fun s => ?_⟩
  · exact T.isSmoothOpenEmbedding.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft _)
  · have hd := mfderiv_comp s (g := T.toFun)
      (f := fun a : HandleSphere (k + 1) => (a, (0 : EuclideanSpace ℝ (Fin (k - 1 + 1)))))
      (hT.contMDiff.mdifferentiableAt hne) (hi.mdifferentiableAt hne)
    rw [mfderiv_prod_left] at hd
    change Injective (mfderiv (𝓡 (k + 1 - 1)) (manifoldModel (n + 1))
      (T.toFun ∘ fun a : HandleSphere (k + 1) =>
        (a, (0 : EuclideanSpace ℝ (Fin (k - 1 + 1))))) s)
    rw [hd]
    exact ((hT (s, 0)).mfderivToContinuousLinearEquiv hne).injective.comp
      fun a b hab => congrArg Prod.fst hab
  · exact ((hT (s, 0)).isInteriorPoint_iff hne).1 BoundarylessManifold.isInteriorPoint

theorem exists_tube_disjoint (hk : 3 ≤ k) (h : k + k = n + 1)
    (T T' : SurgeryTube F.total (k + 1) (k - 1)) (g g' : Homology ℤ (HandleSphere (k + 1)) k)
    (hg : AddSubgroup.zmultiples g = ⊤) (hg' : AddSubgroup.zmultiples g' = ⊤) (x y : F.homology)
    (hx : Homology.map ℤ ⟨fun a => T.toFun (a, 0),
      T.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const)⟩ k g = x)
    (hy : Homology.map ℤ ⟨fun a => T'.toFun (a, 0),
      T'.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const)⟩ k g' = y)
    (hμ : ∃ μ, F.form x μ = 1) (h0 : F.form x y = 0) :
    ∃ T'' : SurgeryTube F.total (k + 1) (k - 1),
      Homology.map ℤ ⟨fun a => T''.toFun (a, 0),
        T''.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
          (continuous_id.prodMk continuous_const)⟩ k g' = y ∧
        Disjoint (range fun a => T.toFun (a, 0)) (range T''.toFun) := by
  set f : C(HandleSphere (k + 1), F.total) := ⟨fun a => T.toFun (a, 0),
    T.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const)⟩ with hf
  set f' : C(HandleSphere (k + 1), F.total) := ⟨fun a => T'.toFun (a, 0),
    T'.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const)⟩ with hf'
  obtain ⟨Φ, hΦ, hd⟩ := F.exists_diffeomorph_disjoint hk h f f'
    (F.isEmbeddedSphere_tubeCore T) (F.isEmbeddedSphere_tubeCore T') x y ⟨g, hg, hx⟩
    ⟨g', hg', hy⟩ hμ h0
  let S : SurgeryTube F.total (k + 1) (k - 1) := ⟨T'.dim_eq, Φ ∘ T'.toFun,
    ⟨Φ.toHomeomorph.isOpenEmbedding.comp T'.isSmoothOpenEmbedding.isOpenEmbedding,
      fun p => (T'.isSmoothOpenEmbedding.isLocalDiffeomorph p).comp (manifoldModel (n + 1)) _
        (Φ.isLocalDiffeomorph _)⟩⟩
  obtain ⟨T'', hcore, hrange⟩ := exists_shrunk_tube S (range f)ᶜ
    (isCompact_range f.continuous).isClosed.isOpen_compl
    fun s hs => Set.disjoint_left.1 hd hs (mem_range_self s)
  refine ⟨T'', ?_, Set.disjoint_left.2 fun z hz hz' => hrange hz' hz⟩
  have e : (⟨fun a => T''.toFun (a, 0),
      T''.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const)⟩ : C(HandleSphere (k + 1), F.total)) =
      (⟨Φ, Φ.continuous⟩ : C(F.total, F.total)).comp f' :=
    ContinuousMap.ext hcore
  rw [e]
  refine (LinearMap.congr_fun (Homology.map_comp ℤ f' ⟨Φ, Φ.continuous⟩ k) g').trans ?_
  change Homology.map ℤ ⟨Φ, Φ.continuous⟩ k (Homology.map ℤ f' k g') = y
  rw [hy, Homology.map_eq_of_homotopic ℤ hΦ, Homology.map_id]
  rfl

end Filling

end Novikov.HomotopySphere.EvenSurgery
