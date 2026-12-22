module

public import Novikov.WallSurgery.Odd.ReflectTubes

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

section Algebra

variable {π : Type} [Group π] {r : ℕ}

def flipFirst (v : Fin r ⊕ Fin r → OrientedGroupRing (1 : π →* ℤˣ)) :
    Fin r ⊕ Fin r → OrientedGroupRing (1 : π →* ℤˣ) :=
  Sum.elim (fun i => -v (.inl i)) (fun i => v (.inr i))

theorem flipFirst_flipFirst (v : Fin r ⊕ Fin r → OrientedGroupRing (1 : π →* ℤˣ)) :
    flipFirst (flipFirst v) = v := by
  funext t
  rcases t with i | i
  · exact neg_neg _
  · rfl

theorem exists_blockMatrix_primeSU {k : ℕ} (a : SU (1 : π →* ℤˣ) k r)
    (x : Fin r ⊕ Fin r → OrientedGroupRing (1 : π →* ℤˣ)) :
    (∃ y : Fin r → OrientedGroupRing (1 : π →* ℤˣ),
        flipFirst x = Matrix.mulVec (blockMatrix a.1) (Sum.elim y 0)) ↔
      ∃ y : Fin r → OrientedGroupRing (1 : π →* ℤˣ),
        x = Matrix.mulVec (blockMatrix (primeSU a).1) (Sum.elim y 0) := by
  have hsign : ∀ v : Fin r ⊕ Fin r → OrientedGroupRing (1 : π →* ℤˣ),
      (signGL (1 : π →* ℤˣ) r).val.mulVec v = -flipFirst v := by
    intro v
    have e : v = Sum.elim (fun i => v (.inl i)) (fun i => v (.inr i)) := by
      funext t
      rcases t with i | i <;> rfl
    rw [val_signGL]
    conv_lhs => rw [e]
    rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.zero_mulVec,
      add_zero, zero_add, Matrix.neg_mulVec]
    funext t
    rcases t with i | i
    · exact (neg_neg _).symm
    · rfl
  have hDe : ∀ y : Fin r → OrientedGroupRing (1 : π →* ℤˣ),
      flipFirst (Sum.elim y 0) = Sum.elim (-y) 0 := by
    intro y
    funext t
    rcases t with i | i <;> rfl
  have hB : ∀ y : Fin r → OrientedGroupRing (1 : π →* ℤˣ),
      Matrix.mulVec (blockMatrix (primeSU a).1) (Sum.elim y 0) =
        flipFirst (Matrix.mulVec (blockMatrix a.1) (Sum.elim (-y) 0)) := by
    intro y
    have h : blockMatrix (primeSU a).1 = (signGL (1 : π →* ℤˣ) r).val * blockMatrix a.1 *
        (signGL (1 : π →* ℤˣ) r).val := rfl
    rw [h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsign, hsign, hDe,
      Matrix.mulVec_neg]
    funext t
    rcases t with i | i
    · exact neg_neg _
    · exact neg_neg _
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨-y, ?_⟩
    rw [hB, neg_neg, ← hy, flipFirst_flipFirst]
  · rintro ⟨y, hy⟩
    exact ⟨-y, by rw [hy, hB, flipFirst_flipFirst]⟩

end Algebra

theorem inducedMap_homeomorph_symm {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    (e : X ≃ₜ X') (k : ℕ) (x : Homology ℤ X k) :
    (inducedMap ℤ (⟨e.symm, e.symm.continuous⟩ : C(X', X))).homologyMap k
      ((inducedMap ℤ (⟨e, e.continuous⟩ : C(X, X'))).homologyMap k x) = x := by
  have h : (⟨e.symm, e.symm.continuous⟩ : C(X', X)).comp ⟨e, e.continuous⟩ =
      ContinuousMap.id X := ContinuousMap.ext fun y => e.symm_apply_apply y
  rw [← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, ← inducedMap_comp, h,
    inducedMap_id, ChainMap.homologyMap_id, LinearMap.id_apply]

namespace TargetReflection

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {U : UniversalCover π Y}
  {A : Set Y} {n : ℕ} {z : Chains ℤ U.space (n + 1)} (R : TargetReflection π Y U A n z)
  {M : Type u} [TopologicalSpace M] (φ : C(M, Y)) (k : ℕ)

def homologyLinear : Homology ℤ (Cover U φ) k →ₗ[(OrientedGroupRing (1 : π →* ℤˣ))ᵐᵒᵖ]
    Homology ℤ (Cover U (R.reflected φ)) k where
  toFun := (inducedMap ℤ (R.coverMapping φ)).homologyMap k
  map_add' := map_add _
  map_smul' := fun a x =>
    homologyMap_smul_of_equivariant (R.coverMapping φ) (R.coverMapping_smul φ) k a x

theorem homologyLinear_injective : Injective (R.homologyLinear φ k) :=
  LeftInverse.injective (g := (inducedMap ℤ (⟨(R.coverHomeomorph φ).symm,
      (R.coverHomeomorph φ).symm.continuous⟩ :
      C(Cover U (R.reflected φ), Cover U φ))).homologyMap k)
    fun y => inducedMap_homeomorph_symm (R.coverHomeomorph φ) k y

theorem homologyLinear_surjective : Surjective (R.homologyLinear φ k) := fun x =>
  ⟨(inducedMap ℤ (⟨(R.coverHomeomorph φ).symm, (R.coverHomeomorph φ).symm.continuous⟩ :
      C(Cover U (R.reflected φ), Cover U φ))).homologyMap k x,
    inducedMap_homeomorph_symm (R.coverHomeomorph φ).symm k x⟩

theorem sphereImage_reflect (g : C(HandleSphere (k + 1), Cover U φ)) :
    (sphereImage ((R.coverMapping φ).comp g) : Homology ℤ (Cover U (R.reflected φ)) k) =
      R.homologyLinear φ k (sphereImage g) := by
  change _ = (inducedMap ℤ (R.coverMapping φ)).homologyMap k (sphereImage g)
  unfold sphereImage
  rw [inducedMap_comp, ChainMap.homologyMap_comp]
  rfl

theorem surgeryKernel_reflect : surgeryKernel (1 : π →* ℤˣ) U (R.reflected φ) k =
    (surgeryKernel (1 : π →* ℤˣ) U φ k).map (R.homologyLinear φ k) := by
  have hker : ∀ x, R.homologyLinear φ k x ∈
      surgeryKernel (1 : π →* ℤˣ) U (R.reflected φ) k ↔
      x ∈ surgeryKernel (1 : π →* ℤˣ) U φ k := by
    intro x
    change (inducedMap ℤ (Even.Cover.map U (R.reflected φ))).homologyMap k
      ((inducedMap ℤ (R.coverMapping φ)).homologyMap k x) = 0 ↔
      (inducedMap ℤ (Even.Cover.map U φ)).homologyMap k x = 0
    have h : (Even.Cover.map U (R.reflected φ)).comp (R.coverMapping φ) =
        (⟨R.lift, R.lift.continuous⟩ : C(U.space, U.space)).comp (Even.Cover.map U φ) :=
      ContinuousMap.ext fun _ => rfl
    rw [← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, ← inducedMap_comp, h,
      inducedMap_comp, ChainMap.homologyMap_comp, LinearMap.comp_apply]
    constructor
    · intro hx
      have h' := congrArg ((inducedMap ℤ (⟨R.lift.symm, R.lift.symm.continuous⟩ :
        C(U.space, U.space))).homologyMap k) hx
      rwa [map_zero, inducedMap_homeomorph_symm R.lift k] at h'
    · intro hx
      rw [hx, map_zero]
  refine le_antisymm (fun x' hx' => ?_) ?_
  · obtain ⟨x, rfl⟩ := R.homologyLinear_surjective φ k x'
    exact Submodule.mem_map_of_mem ((hker x).1 hx')
  · rintro _ ⟨x, hx, rfl⟩
    exact (hker x).2 hx

variable {φ k} {r : ℕ} (f : Fin r → FramedTube U φ k)

def reflectTube (i : Fin r) : FramedTube U (R.reflected φ) k :=
  (R.coverMapping φ).comp ((f i).comp (normalReflectionMap k))

theorem range_reflectTube (i : Fin r) :
    (range fun p => (R.reflectTube f i p).1.1) = range fun p => (f i p).1.1 :=
  (normalReflection k).surjective.range_comp fun p => (f i p).1.1

theorem coreUnion_reflectTube : coreUnion (R.reflectTube f) = coreUnion f := by
  refine iUnion_congr fun i => ?_
  refine congrArg range (funext fun x => ?_)
  change (f i (normalReflectionMap k (x, 0))).1.1 = (f i (x, 0)).1.1
  rw [normalReflectionMap_zero]

theorem span_reflectTube (hs : surgeryKernel (1 : π →* ℤˣ) U φ k =
      Submodule.span (OrientedGroupRing (1 : π →* ℤˣ))ᵐᵒᵖ
        (range fun i => sphereImage ((f i).comp (coreSphere k)))) :
    surgeryKernel (1 : π →* ℤˣ) U (R.reflected φ) k =
      Submodule.span (OrientedGroupRing (1 : π →* ℤˣ))ᵐᵒᵖ
        (range fun i => sphereImage ((R.reflectTube f i).comp (coreSphere k))) := by
  have hcore : ∀ i, (sphereImage ((R.reflectTube f i).comp (coreSphere k)) :
      Homology ℤ (Cover U (R.reflected φ)) k) =
      R.homologyLinear φ k (sphereImage ((f i).comp (coreSphere k))) := by
    intro i
    have h : (R.reflectTube f i).comp (coreSphere k) =
        (R.coverMapping φ).comp ((f i).comp (coreSphere k)) := by
      change ((R.coverMapping φ).comp ((f i).comp (normalReflectionMap k))).comp
        (coreSphere k) = _
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, normalReflection_coreSphere]
    rw [h, sphereImage_reflect]
  rw [surgeryKernel_reflect, hs, Submodule.map_span, ← range_comp]
  exact congrArg (fun v => Submodule.span _ (range v)) (funext fun i => (hcore i).symm)

theorem relationsOff_reflectTube (hk : 1 ≤ k)
    (g : Fin r ⊕ Fin r → C(HandleSphere (k + 1), Cover U φ))
    (hg : g = Sum.elim (fun i => (f i).comp (meridian k)) fun i => (f i).comp (parallel k))
    (G : Fin r ⊕ Fin r → C(HandleSphere (k + 1), Cover U (R.reflected φ)))
    (hG : G = Sum.elim (fun i => (R.reflectTube f i).comp (meridian k))
      fun i => (R.reflectTube f i).comp (parallel k))
    (C : Set M) (hgm : ∀ t x, (g t x).1.1 ∈ Cᶜ) (hGm : ∀ t x, (G t x).1.1 ∈ Cᶜ)
    (x : Fin r ⊕ Fin r → OrientedGroupRing (1 : π →* ℤˣ)) :
    x ∈ relationsOff (1 : π →* ℤˣ) C G hGm ↔
      flipFirst x ∈ relationsOff (1 : π →* ℤˣ) C g hgm := by
  let cCl : Homology ℤ (Cover U (offMap φ C)) k →ₗ[(OrientedGroupRing (1 : π →* ℤˣ))ᵐᵒᵖ]
      Homology ℤ (Cover U (offMap (R.reflected φ) C)) k := R.homologyLinear (offMap φ C) k
  have himg : ∀ g₀ : C(HandleSphere (k + 1), Cover U (offMap φ C)),
      (sphereImage ((R.coverMapping (offMap φ C)).comp g₀) :
        Homology ℤ (Cover U (offMap (R.reflected φ) C)) k) =
        cCl (sphereImage g₀) := fun g₀ =>
    R.sphereImage_reflect (offMap φ C) k g₀
  have hmer : ∀ i, (sphereImage (liftOff C (G (.inl i)) (hGm _)) :
        Homology ℤ (Cover U (offMap (R.reflected φ) C)) k) =
      -cCl (sphereImage (liftOff C (g (.inl i)) (hgm _))) := by
    intro i
    have e : liftOff C (G (.inl i)) (hGm _) =
        (R.coverMapping (offMap φ C)).comp ((liftOff C (g (.inl i)) (hgm _)).comp
          ⟨sphereReflection k, (sphereReflection k).continuous⟩) := by
      subst hg hG
      refine ContinuousMap.ext fun x => Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · change (f i (normalReflectionMap k (meridian k x))).1.1 =
          (f i (meridian k (sphereReflection k x))).1.1
        exact congrArg (fun m => (f i m).1.1)
          (DFunLike.congr_fun (normalReflection_meridian k) x)
      · change R.lift (f i (normalReflectionMap k (meridian k x))).1.2 =
          R.lift (f i (meridian k (sphereReflection k x))).1.2
        exact congrArg (fun m => R.lift (f i m).1.2)
          (DFunLike.congr_fun (normalReflection_meridian k) x)
    rw [e, himg, sphereImage_comp_sphereReflection k hk, map_neg]
  have hpar : ∀ i, (sphereImage (liftOff C (G (.inr i)) (hGm _)) :
        Homology ℤ (Cover U (offMap (R.reflected φ) C)) k) =
      cCl (sphereImage (liftOff C (g (.inr i)) (hgm _))) := by
    intro i
    have e : liftOff C (G (.inr i)) (hGm _) =
        (R.coverMapping (offMap φ C)).comp (liftOff C (g (.inr i)) (hgm _)) := by
      subst hg hG
      refine ContinuousMap.ext fun x => Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · change (f i (normalReflectionMap k (parallel k x))).1.1 = (f i (parallel k x)).1.1
        exact congrArg (fun m => (f i m).1.1)
          (DFunLike.congr_fun (normalReflection_parallel k hk) x)
      · change R.lift (f i (normalReflectionMap k (parallel k x))).1.2 =
          R.lift (f i (parallel k x)).1.2
        exact congrArg (fun m => R.lift (f i m).1.2)
          (DFunLike.congr_fun (normalReflection_parallel k hk) x)
    rw [e, himg]
  rw [mem_relationsOff, mem_relationsOff]
  have hsum : (∑ t, op (x t) • (sphereImage (liftOff C (G t) (hGm t)) :
        Homology ℤ (Cover U (offMap (R.reflected φ) C)) k)) =
      cCl (∑ t, op (flipFirst x t) •
        (sphereImage (liftOff C (g t) (hgm t)) :
          Homology ℤ (Cover U (offMap φ C)) k)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, map_add, map_sum, map_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · rw [hmer, map_smul, smul_neg]
      change _ = op (-x (.inl i)) • _
      rw [op_neg, neg_smul]
    · rw [hpar, map_smul]
      rfl
  rw [hsum]
  exact ⟨fun h => R.homologyLinear_injective (offMap φ C) k (h.trans (map_zero _).symm),
    fun h => by rw [h, map_zero]⟩

end TargetReflection

end Novikov.WallSurgery.Odd
