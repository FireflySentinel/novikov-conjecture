module

public import Novikov.HomotopySphere.EvenSurgery.Spheres
public import Novikov.HomotopySphere.Framed.Parallelizable.TubeEmbedding
public import Novikov.HomotopySphere.EvenSurgery.TubeNormal

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (CompactManifold SurgeryTube HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)
open SmoothCobordism.Whitney (Ambient)
open Framed (HasFrame IsFrameOf normalProjection tangentPart leftInverseMap)

universe u

theorem exists_tangentFrame {m : ℕ} {V : CompactManifold.{u} (manifoldModel m)}
    (hV : IsParallelizable V)
    (A : Ambient (Fin m → ℝ) (ManifoldInterior (manifoldModel m) V)) {X : Type*}
    [TopologicalSpace X] [Nonempty X] (g : C(X, ManifoldInterior (manifoldModel m) V)) :
    ∃ T : X → (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin A.N),
      IsFrameOf (fun x => A.proj (g x)) T := by
  have : Nonempty (ManifoldInterior (manifoldModel m) V) := ⟨g (Classical.arbitrary X)⟩
  obtain ⟨Φ, hΦ, hΦl⟩ := hV
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set c := (ManifoldInterior.isOpenEmbedding_val (I := manifoldModel m)
    (M := V)).toOpenPartialHomeomorph
      (ManifoldInterior.val : ManifoldInterior (manifoldModel m) V → V) with hc
  set h : V → EuclideanSpace ℝ (Fin A.N) := A.e ∘ c.symm with hh
  set O := (manifoldModel m).interior V with hO
  have hOo : IsOpen O := (manifoldModel m).isOpen_interior hne
  have hhs : ContMDiffOn (manifoldModel m) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ h O :=
    A.contMDiff.comp_contMDiffOn ManifoldInterior.contMDiffOn_symm_val
  have hcval (z : ManifoldInterior (manifoldModel m) V) : c.symm z.val = z :=
    c.left_inv (mem_univ z)
  have hd (z : ManifoldInterior (manifoldModel m) V) :
      (show (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
        mfderiv (manifoldModel m) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) h z.val) =
      mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e z := by
    have e : h ∘ ManifoldInterior.val = A.e := funext fun w => congrArg A.e (hcval w)
    have h1 : MDifferentiableAt (manifoldModel m) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) h z.val :=
      (hhs.contMDiffAt (hOo.mem_nhds z.val_mem)).mdifferentiableAt hne
    have h2 := mfderiv_comp z h1
      ((ManifoldInterior.contMDiff_val (I := manifoldModel m) (M := V) z).mdifferentiableAt hne)
    rw [e] at h2
    refine ContinuousLinearMap.ext fun v => ?_
    refine Eq.trans ?_ (DFunLike.congr_fun h2 v).symm
    exact congrArg _ (DFunLike.congr_fun (ManifoldInterior.mfderiv_val z) v).symm
  let φ : V → (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := fun y => IsLinearMap.mk' _ (hΦl y)
  have hφ (y : V) (v : Fin m → ℝ) : Φ ⟨y, v⟩ = (y, φ y v) := Prod.ext (hΦ ⟨y, v⟩) rfl
  have hφinj (y : V) : Injective (φ y) := fun v w hvw => by
    have e : Φ ⟨y, v⟩ = Φ ⟨y, w⟩ := by rw [hφ, hφ, hvw]
    exact eq_of_heq (TotalSpace.mk.inj (Φ.injective e)).2
  let ψ : V → (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := fun y =>
    (LinearEquiv.ofInjectiveEndo (φ y) (hφinj y)).symm
  have hψ (y : V) (w : Fin m → ℝ) : Φ.symm (y, w) = ⟨y, ψ y w⟩ := by
    refine Φ.injective ?_
    rw [Φ.apply_symm_apply, hφ]
    exact Prod.ext rfl ((LinearEquiv.ofInjectiveEndo (φ y) (hφinj y)).apply_symm_apply w).symm
  set T : X → (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun x =>
    (show (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
      mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (g x)).comp
      (ψ (g x).val).toLinearMap.toContinuousLinearMap with hT
  refine ⟨T, continuous_clm_apply.2 fun w => ?_, fun x => ?_, fun x => ?_⟩
  · have hF := hhs.continuousOn_tangentMapWithin (mod_cast le_top) hOo.uniqueMDiffOn
    have hs : Continuous fun x => Φ.symm ((g x).val, w) :=
      Φ.symm.continuous.comp
        ((ManifoldInterior.continuous_val.comp g.continuous).prodMk continuous_const)
    have hmem : ∀ x, Φ.symm ((g x).val, w) ∈
        TotalSpace.proj ⁻¹' O := fun x => by
      rw [mem_preimage, hψ]
      exact (g x).val_mem
    have h1 := hF.comp_continuous hs hmem
    have h2 := continuous_snd.comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))).continuous.comp h1)
    refine h2.congr fun x => ?_
    change (show EuclideanSpace ℝ (Fin A.N) from
      (tangentMapWithin (manifoldModel m) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) h O
        (Φ.symm ((g x).val, w))).2) = T x w
    rw [hψ]
    change (show (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
      mfderivWithin (manifoldModel m) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) h O (g x).val)
        (ψ (g x).val w) = T x w
    rw [mfderivWithin_of_isOpen hOo (g x).val_mem]
    exact DFunLike.congr_fun (hd (g x)) _
  · exact (A.injective_mfderiv (g x)).comp (ψ (g x).val).injective
  · change range (T x) = range (A.proj (g x))
    have h1 : range (T x) = (A.tangent (g x) : Set (EuclideanSpace ℝ (Fin A.N))) :=
      (ψ (g x).val).surjective.range_comp
        (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (g x))
    have h2 : range (A.proj (g x)) = (A.tangent (g x) : Set (EuclideanSpace ℝ (Fin A.N))) := by
      refine Subset.antisymm ?_ fun w hw => ⟨w, Submodule.starProjection_eq_self_iff.2 hw⟩
      rintro _ ⟨z, rfl⟩
      exact Submodule.starProjection_apply_mem _ z
    rw [h1, h2]

namespace Filling

variable {n j : ℕ} {M : OrientedHomotopySphere.{u} n} (F : Filling (j + 1) M)

structure SphereData (f : C(HandleSphere (j + 2), F.total)) extends
    NormalData n j (ManifoldInterior (manifoldModel (n + 1)) F.total) where
  val_lift : ∀ s, (lift s).val = f s

theorem nonempty_sphereData (f : C(HandleSphere (j + 2), F.total)) (hf : F.IsEmbeddedSphere f) :
    Nonempty (F.SphereData f) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hint (s) : f s ∈ (manifoldModel (n + 1)).interior F.total := hf.isInteriorPoint s
  let g : HandleSphere (j + 2) → ManifoldInterior (manifoldModel (n + 1)) F.total := fun s =>
    ManifoldInterior.mk (f s) (hint s)
  have hgs : ContMDiff (𝓡 (j + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ g := fun s =>
    ManifoldInterior.contMDiffAt_iff_val.2 (hf.contMDiff s)
  have : Nonempty (HandleSphere (j + 2)) :=
    ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  have : Nonempty (ManifoldInterior (manifoldModel (n + 1)) F.total) :=
    ⟨g (Classical.arbitrary _)⟩
  obtain ⟨A⟩ := SmoothCobordism.Whitney.nonempty_ambient (EV := Fin (n + 1) → ℝ)
    (V := ManifoldInterior (manifoldModel (n + 1)) F.total)
  refine ⟨⟨⟨A, ⟨g, hgs.continuous⟩, hgs, fun a b h => ?_, fun s v w hvw => ?_⟩, fun _ => rfl⟩⟩
  · exact hf.isEmbedding.injective (congrArg ManifoldInterior.val h)
  · have e := ManifoldInterior.mfderiv_eq_val (K := 𝓡 (j + 1)) (I := manifoldModel (n + 1))
      (M := F.total) g s
    refine hf.injective_mfderiv s ?_
    exact (DFunLike.congr_fun e v).symm.trans (hvw.trans (DFunLike.congr_fun e w))

namespace SphereData

variable {F} {f : C(HandleSphere (j + 2), F.total)} (D : F.SphereData f)

theorem extends_of_hasFrame_normal (hn : j + 1 + (j + 1) = n + 1)
    (hfr : HasFrame (EuclideanSpace ℝ (Fin (j + 1))) D.normal) : F.Extends f := by
  obtain ⟨ν, hνs, hνmem, htr⟩ := D.toNormalData.exists_smooth_transverse hfr
  have hG0 (s) : D.ambient.retract (D.immersion s + ν s 0) = D.lift s := by
    rw [map_zero, add_zero]
    exact D.ambient.retract_e _
  obtain ⟨σ, hσld, hσinj, hσ0⟩ := D.toNormalData.exists_tubular
    (G := fun p => D.ambient.retract (D.immersion p.1 + ν p.1 p.2))
    (fun s => D.toNormalData.isLocalDiffeomorphAt_retract hn hνs hνmem htr s) hG0
  have : Nonempty (HandleSphere (j + 2)) :=
    ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  have : Nonempty (ManifoldInterior (manifoldModel (n + 1)) F.total) :=
    ⟨D.lift (Classical.arbitrary _)⟩
  let τ : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 1)) → F.total := fun p => (σ p).val
  have hτld : IsLocalDiffeomorph ((𝓡 (j + 1)).prod (𝓡 (j + 1))) (manifoldModel (n + 1)) ∞ τ :=
    fun p => (hσld p).comp (manifoldModel (n + 1)) _ (ManifoldInterior.isLocalDiffeomorphAt_val _)
  have hτinj : Injective τ := fun p q hpq => hσinj (ManifoldInterior.val_injective hpq)
  have hτc : Continuous τ := continuous_iff_continuousAt.2 fun p =>
    (hτld p).contMDiffAt.continuousAt
  have hdim : j + 2 + (j + 1 - 1) = n + 1 := by omega
  refine ⟨⟨hdim, τ, ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hτc hτinj hτld.isOpenMap,
    hτld⟩⟩, fun s => ?_⟩
  change (σ (s, 0)).val = f s
  rw [hσ0, D.val_lift]

end SphereData

end Filling

end Novikov.HomotopySphere.EvenSurgery
