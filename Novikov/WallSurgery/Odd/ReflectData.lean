module

public import Novikov.WallSurgery.Odd.ReflectMatrix

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover Orientation DegreeOneData IsNormalFrame
  BundleOrientation framingAt IsFramingOrientation IsOrientationChain surgeryKernel
  homologyMap_smul_of_equivariant)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

namespace TargetReflection

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {U : UniversalCover π Y}
  {A : Set Y} {k : ℕ} {z : Chains ℤ U.space (2 * k + 1)}
  (R : TargetReflection π Y U A (2 * k) z) {ξ : ProjectionBundle Y}
  (L : (Fin (2 * k + 1) → ℝ) ≃L[ℝ] (Fin (2 * k + 1) → ℝ))

def bundleOrientation (ε : BundleOrientation (1 : π →* ℤˣ) U ξ) :
    BundleOrientation (1 : π →* ℤˣ) U (ξ.pullback ⟨R.target.symm, R.target.symm.continuous⟩) where
  sign e β := ε.sign (R.lift.symm e) β
  frame_change e β g h := ε.frame_change _ β g (by
    rw [R.proj_lift_symm]
    exact h)
  isLocallyConstant := by
    have hm : ∀ p : {p : U.space × ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
        IsNormalFrame (ξ.pullback ⟨R.target.symm, R.target.symm.continuous⟩) (U.proj p.1) p.2},
        IsNormalFrame ξ (U.proj (R.lift.symm p.1.1)) p.1.2 := fun p => by
      rw [R.proj_lift_symm]
      exact p.2
    exact ε.isLocallyConstant.comp_continuous (f := fun p => ⟨(R.lift.symm p.1.1, p.1.2), hm p⟩)
      (((R.lift.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  equivariant g e β h := by
    rw [R.lift_symm_smul]
    exact ε.equivariant g _ β (by
      rw [R.proj_lift_symm]
      exact h)

def degreeOneNormalMap (hL : LinearMap.det (L.toLinearEquiv :
      (Fin (2 * k + 1) → ℝ) →ₗ[ℝ] Fin (2 * k + 1) → ℝ) < 0)
    (Q : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z) :
    DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A
      (ξ.pullback ⟨R.target.symm, R.target.symm.continuous⟩) k z where
  toNormalMap := reflectNormalMap R.target L Q.toNormalMap
  degreeOne := R.degreeOneData Q.map Q.degreeOne
  isFramingOrientation := by
    obtain ⟨ε, hε⟩ := Q.isFramingOrientation
    refine ⟨R.bundleOrientation ε, fun x β hβ => ?_⟩
    set x₀ := (R.coverHomeomorph Q.map).symm x with hx₀
    have hβ₀ : IsNormalFrame ξ (Q.map x₀.1.1) β := by
      refine ⟨hβ.1, fun v => ?_⟩
      have h := hβ.2 v
      change ξ.proj (R.target.symm (R.target (Q.map x.1.1))) (β v) = β v at h
      rwa [R.target.symm_apply_apply] at h
    change ((-Q.degreeOne.orientation.sign x₀ : ℤˣ) : ℤ) =
      (ε.sign (R.lift.symm x.1.2) β : ℤ) * (SignType.sign (LinearMap.det
        (framingAt (ξ := ξ.pullback ⟨R.target.symm, R.target.symm.continuous⟩)
          (flipFraming (ψ := (⟨R.target, R.target.continuous⟩ : C(Y, Y)).comp Q.map)
            Q.framing R.target (fun y => R.target.symm_apply_apply (Q.map y)) L)
          x.1.1 β)) : ℤ)
    have hd := det_framingAt_flipFraming (φ := Q.map)
      (ψ := (⟨R.target, R.target.continuous⟩ : C(Y, Y)).comp Q.map) Q.framing R.target
      (fun y => R.target.symm_apply_apply (Q.map y)) L x.1.1 β
    refine Eq.trans ?_ (congrArg (fun t : ℝ => (ε.sign (R.lift.symm x.1.2) β : ℤ) *
      (SignType.sign t : ℤ)) hd).symm
    change _ = (ε.sign (R.lift.symm x.1.2) β : ℤ) * (SignType.sign
      (LinearMap.det (L.toLinearEquiv : (Fin (2 * k + 1) → ℝ) →ₗ[ℝ] Fin (2 * k + 1) → ℝ) *
        LinearMap.det (framingAt Q.framing x₀.1.1 β)) : ℤ)
    rw [Units.val_neg, hε x₀ β hβ₀, sign_mul, sign_neg hL, SignType.coe_mul,
      SignType.coe_neg_one, neg_one_mul, mul_neg]
    rfl

theorem hasMatrix_reflect (hk : 1 ≤ k) (hL : LinearMap.det (L.toLinearEquiv :
      (Fin (2 * k + 1) → ℝ) →ₗ[ℝ] Fin (2 * k + 1) → ℝ) < 0)
    (Q : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z) {r : ℕ}
    (a : SU (1 : π →* ℤˣ) k r) (ha : Q.HasMatrix a) :
    (R.degreeOneNormalMap L hL Q).HasMatrix (primeSU a) := by
  rw [DegreeOneNormalMap.hasMatrix_iff] at ha ⊢
  obtain ⟨f, hf, hs, hrel⟩ := ha
  have hgs : (R.degreeOneNormalMap L hL Q).IsTubeSystem (R.reflectTube f) := by
    refine ⟨fun i => R.isFramedTube_reflect L Q.framing Q.degreeOne.orientation
      (oddCoordinates k) (f i) (hf.framed i), fun i j hij => ?_⟩
    change Disjoint (range fun p => (R.reflectTube f i p).1.1)
      (range fun p => (R.reflectTube f j p).1.1)
    rw [range_reflectTube, range_reflectTube]
    exact hf.disjoint hij
  refine ⟨R.reflectTube f, hgs, R.span_reflectTube f hs, fun x => ?_⟩
  have hC := R.coreUnion_reflectTube f
  have hGm : ∀ t y, (boundarySpheres (P := R.degreeOneNormalMap L hL Q)
      (R.reflectTube f) t y).1.1 ∈ (coreUnion f)ᶜ := fun t y => by
    rw [← hC]
    exact hgs.boundary_notMem t y
  have h0 : hgs.relations = relationsOff (1 : π →* ℤˣ) (coreUnion f)
      (boundarySpheres (P := R.degreeOneNormalMap L hL Q) (R.reflectTube f)) hGm :=
    relationsOff_congr hC _ hGm
  rw [h0]
  refine (R.relationsOff_reflectTube f hk (boundarySpheres f) rfl _ rfl
    (coreUnion f) hf.boundary_notMem hGm x).trans ?_
  exact (hrel (flipFirst x)).trans (exists_blockMatrix_primeSU a x)

theorem isConnectedMap_reflected {M : Type u} [TopologicalSpace M] {φ : C(M, Y)} {m : ℕ}
    (h : IsConnectedMap m φ) : IsConnectedMap m (R.reflected φ) := by
  intro q hq α
  let α₀ : SphereDatum φ q :=
    ⟨α.sphere, (⟨R.target.symm, R.target.symm.continuous⟩ : C(Y, Y)).comp α.disc, fun z => by
      change R.target.symm (α.disc (sphereToBall z)) = φ (α.sphere z)
      rw [α.disc_sphere]
      exact R.target.symm_apply_apply _⟩
  obtain ⟨g, hg, ⟨H⟩⟩ := h q hq α₀
  refine ⟨g, hg, ⟨{ toFun := fun p => R.target (H p)
                    continuous_toFun := R.target.continuous.comp H.continuous
                    map_zero_left := fun x => ?_
                    map_one_left := fun x => ?_
                    prop' := fun t x hx => ?_ }⟩⟩
  · rw [H.apply_zero]
    rfl
  · rw [H.apply_one]
    exact R.target.apply_symm_apply _
  · exact congrArg R.target (H.prop' t x hx)

theorem hasObstruction_reflect (hk : 1 ≤ k) (hL : LinearMap.det (L.toLinearEquiv :
      (Fin (2 * k + 1) → ℝ) →ₗ[ℝ] Fin (2 * k + 1) → ℝ) < 0)
    (Q : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z) (θ : OddLGroup (1 : π →* ℤˣ) k)
    (h : Q.HasObstruction θ) : (R.degreeOneNormalMap L hL Q).HasObstruction (-θ) := by
  obtain ⟨Q₁, hb, hconn, r, a, ha, rfl⟩ := h
  refine ⟨R.degreeOneNormalMap L hL Q₁, normalBordant_reflectNormalMap R.target hb L,
    R.isConnectedMap_reflected hconn, r, primeSU a, R.hasMatrix_reflect L hk hL Q₁ a ha, ?_⟩
  rw [oddClass_primeSU]

end TargetReflection

end Novikov.WallSurgery.Odd
