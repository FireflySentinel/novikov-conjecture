module

public import Novikov.WallSurgery.Odd.Reflect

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
  FramingExtendsIn sphereSign sphereClass homologyMap_smul_of_equivariant)
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)

universe u v

section NormalReflection

variable (k : ℕ)

def normalReflection : (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)))
    ≃ₘ⟮tubeModel (k + 1) k, tubeModel (k + 1) k⟯
      (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :=
  (Diffeomorph.refl (𝓡 (k + 1 - 1)) (HandleSphere (k + 1)) ∞).prodCongr
    (lastReflection k).toContinuousLinearEquiv.toDiffeomorph

def normalReflectionMap : C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)),
    HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :=
  ⟨normalReflection k, (normalReflection k).continuous⟩

theorem normalReflectionMap_zero (a : HandleSphere (k + 1)) :
    normalReflectionMap k (a, 0) = (a, 0) :=
  Prod.ext rfl (map_zero (lastReflection k))

theorem normalReflection_coreSphere :
    (normalReflectionMap k).comp (coreSphere k) = coreSphere k :=
  ContinuousMap.ext fun z => normalReflectionMap_zero k z

theorem normalReflection_meridian :
    (normalReflectionMap k).comp (meridian k) =
      (meridian k).comp ⟨sphereReflection k, (sphereReflection k).continuous⟩ :=
  ContinuousMap.ext fun _ => rfl

theorem normalReflection_parallel (hk : 1 ≤ k) :
    (normalReflectionMap k).comp (parallel k) = parallel k :=
  ContinuousMap.ext fun _ =>
    Prod.ext rfl (congrArg Subtype.val (sphereReflection_basePoint k hk))

theorem mfderiv_comp_normalReflection {M : Type*} [TopologicalSpace M] {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [ChartedSpace H M] (f : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → M)
    (hf : ContMDiff (tubeModel (k + 1) k) J ∞ f) (z : HandleSphere (k + 1))
    (v' : EuclideanSpace ℝ (Fin (k + 1 - 1))) (e' : EuclideanSpace ℝ (Fin (k + 1))) :
    mfderiv (tubeModel (k + 1) k) J (f ∘ normalReflectionMap k) (z, 0) (v', e') =
      mfderiv (tubeModel (k + 1) k) J f (z, 0) (v', lastReflection k e') := by
  set R := lastReflection k
  let RR := R.toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ : MDifferentiableAt (tubeModel (k + 1) k) (tubeModel (k + 1) k)
      (normalReflection k) (z, 0) := (normalReflection k).mdifferentiable (by simp) _
  have h₂ : MDifferentiableAt (tubeModel (k + 1) k) J f (normalReflection k (z, 0)) :=
    (hf _).mdifferentiableAt (by simp)
  change mfderiv (tubeModel (k + 1) k) J (f ∘ normalReflection k) (z, 0) (v', e') = _
  rw [mfderiv_comp _ h₂ h₁]
  have h₃ : mfderiv (tubeModel (k + 1) k) (tubeModel (k + 1) k) (normalReflection k) (z, 0)
      (v', e') = (v', R e') := by
    change mfderiv (tubeModel (k + 1) k) (tubeModel (k + 1) k) (Prod.map id R) (z, 0)
      (v', e') = _
    have hR : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) R 0 = RR :=
      RR.mfderiv_eq
    have hR' : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) R 0 := RR.differentiableAt.mdifferentiableAt
    have hP := mfderiv_prodMap (p := (z, (0 : EuclideanSpace ℝ (Fin (k + 1)))))
      (mdifferentiableAt_id (I := 𝓡 (k + 1 - 1)) (x := z)) hR'
    refine (DFunLike.congr_fun hP (v', e')).trans (Prod.ext ?_ (DFunLike.congr_fun hR e'))
    exact DFunLike.congr_fun (mfderiv_id (I := 𝓡 (k + 1 - 1)) (x := z)) v'
  have h₄ : normalReflection k (z, 0) = (z, 0) := normalReflectionMap_zero k z
  change mfderiv (tubeModel (k + 1) k) J f (normalReflection k (z, 0))
    (mfderiv (tubeModel (k + 1) k) (tubeModel (k + 1) k) (normalReflection k) (z, 0) (v', e')) = _
  rw [h₃]
  exact congrArg (fun p => (mfderiv (tubeModel (k + 1) k) J f p :
    EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E)
      (v', R e')) h₄

end NormalReflection

namespace TargetReflection

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {U : UniversalCover π Y}
  {A : Set Y} {n : ℕ} {z : Chains ℤ U.space (n + 1)} (R : TargetReflection π Y U A n z)
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] {φ : C(M, Y)} {ξ : ProjectionBundle Y} {s k : ℕ}
  (L : E ≃L[ℝ] E)

theorem isFramedTube_reflect (F : StableFraming J (ξ.pullback φ) s) (o : Orientation J 1 U φ)
    (e : (Fin (k + (k + 1)) → ℝ) ≃L[ℝ] E) (f : FramedTube U φ k)
    (hf : IsFramedTube F o e f) :
    IsFramedTube (flipFraming (ψ := R.reflected φ) F R.target
        (fun y => R.target.symm_apply_apply (φ y)) L) (R.orientation φ o) e
      ((R.coverMapping φ).comp (f.comp (normalReflectionMap k))) := by
  have hs : ContMDiff (tubeModel (k + 1) k) J ∞ fun p => (f p).1.1 :=
    hf.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
  refine ⟨⟨hf.isSmoothOpenEmbedding.isOpenEmbedding.comp
      (normalReflection k).toHomeomorph.isOpenEmbedding, fun p => ?_⟩,
    fun p => hf.isInteriorPoint (normalReflectionMap k p), ?_, fun a => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (hf := (normalReflection k).isLocalDiffeomorph p)
      (hg := hf.isSmoothOpenEmbedding.isLocalDiffeomorph _)
  · obtain ⟨β, hβ, j, Φ, hc, hp, hb, he⟩ := hf.framed
    set RR := (lastReflection k).toContinuousLinearEquiv.toContinuousLinearMap with hRR
    let Lh : ((EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) ×
        (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)) →L[ℝ]
        ((EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) ×
        (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)) :=
      ((ContinuousLinearMap.id ℝ _).prodMap RR).prodMap
        (ContinuousLinearMap.id ℝ ((Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)))
    let Fl : (E × (Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ)) ≃L[ℝ]
        (E × (Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ)) :=
      L.prodCongr (ContinuousLinearEquiv.refl ℝ
        ((Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ)))
    have hproj : ∀ x, (ξ.pullback ⟨R.target.symm, R.target.symm.continuous⟩).proj
        (R.target (β.disc x)) = ξ.proj (β.disc x) := fun x =>
      congrArg ξ.proj (R.target.symm_apply_apply _)
    refine ⟨⟨β.sphere, (⟨R.target, R.target.continuous⟩ : C(Y, Y)).comp β.disc,
      fun z => congrArg R.target (β.disc_sphere z)⟩, fun z => ?_, j,
      fun x => Fl.toContinuousLinearMap.comp ((Φ x).comp Lh),
      continuous_const.clm_comp (hc.clm_comp continuous_const), ?_, ?_, ?_⟩
    · refine (hβ z).trans ?_
      change (f (z, 0)).1.1 = (f (normalReflectionMap k (z, 0))).1.1
      rw [normalReflectionMap_zero]
    · intro x h w c
      refine congrArg Fl ?_
      refine Eq.trans (congrArg (fun w' => Φ x ((h.1, RR h.2), w', c))
        (DFunLike.congr_fun (hproj x) w)) (hp x (h.1, RR h.2) w c)
    · intro x
      have inv : ∀ q, Lh (Lh q) = q := fun q =>
        Prod.ext (Prod.ext rfl (lastReflection_lastReflection k _)) rfl
      have hLh : BijOn Lh {p | ξ.proj (β.disc x) p.2.1 = p.2.1}
          {p | ξ.proj (β.disc x) p.2.1 = p.2.1} := by
        refine ⟨fun q hq => hq, fun a _ b _ hab => ?_, fun q hq => ⟨Lh q, hq, inv q⟩⟩
        rw [← inv a, ← inv b, hab]
      have h := (Bijective.bijOn_univ Fl.bijective).comp ((hb x).comp hLh)
      rw [← hproj x] at h
      exact h
    intro z v r e' w c y
    have h0 : (f (normalReflectionMap k (z, 0))).1.1 = (f (z, 0)).1.1 := by
      rw [normalReflectionMap_zero]
    have hD := mfderiv_comp_normalReflection k (J := J) (fun p => (f p).1.1) hs z v e'
    have key := he z v r (lastReflection k e') w c
    have h2 : ∀ (m m' : M) (hm : m = m') (u : E),
        F.toFun m (u, w, fun i => c (Fin.castAdd j i)) =
          F.toFun m' (u, w, fun i => c (Fin.castAdd j i)) := by
      rintro m m' rfl u
      rfl
    set y₀ := F.toFun (f (z, 0)).1.1
      (mfderiv (tubeModel (k + 1) k) J (fun p => (f p).1.1) (z, 0)
        (v, lastReflection k e'), w, fun i => c (Fin.castAdd j i)) with hy₀
    have hy : y = (L y₀.1, y₀.2) :=
      congrArg (fun q => (L q.1, q.2)) ((h2 _ _ h0 _).trans (congrArg (fun u : E =>
        F.toFun (f (z, 0)).1.1 (u, w, fun i => c (Fin.castAdd j i))) hD))
    rw [hy]
    exact congrArg Fl key
  · have h := hf.tubeSign_eq a
    have hD : (mfderiv (tubeModel (k + 1) k) J
        (fun p => (f (normalReflectionMap k p)).1.1) (a, 0) :
          EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E) =
        (mfderiv (tubeModel (k + 1) k) J (fun p => (f p).1.1) (a, 0) :
          EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (k + 1 - 1)))).prodMap
            (lastReflection k).toContinuousLinearEquiv.toContinuousLinearMap) :=
      ContinuousLinearMap.ext fun p =>
        mfderiv_comp_normalReflection k (J := J) (fun p => (f p).1.1) hs a p.1 p.2
    set D : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E :=
      mfderiv (tubeModel (k + 1) k) J (fun p => (f p).1.1) (a, 0) with hDdef
    set P : Module.End ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))) :=
      tubeSplit k ∘ₗ e.symm.toContinuousLinearMap.toLinearMap ∘ₗ D.toLinearMap with hP
    set N : Module.End ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))) :=
      LinearMap.prodMap LinearMap.id ((lastReflection k).toLinearEquiv :
        EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) with hN
    have hdet : LinearMap.det (P ∘ₗ N) = -LinearMap.det P := by
      rw [LinearMap.det_comp, hN, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
        det_lastReflection, mul_neg_one]
    have hM' : (tubeSplit k ∘ₗ e.symm.toContinuousLinearMap.toLinearMap ∘ₗ
        (mfderiv (tubeModel (k + 1) k) J
          (fun p => (f (normalReflectionMap k p)).1.1) (a, 0) :
            EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
              E).toLinearMap :
          Module.End ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)))) =
        P ∘ₗ N := by
      rw [hD]
      rfl
    have ho : (R.orientation φ o).sign
        (((R.coverMapping φ).comp (f.comp (normalReflectionMap k))) (a, 0)) =
        -o.sign (f (a, 0)) := by
      change -o.sign ((R.coverHomeomorph φ).symm
        ((R.coverHomeomorph φ) (f (normalReflectionMap k (a, 0))))) = _
      rw [(R.coverHomeomorph φ).symm_apply_apply, normalReflectionMap_zero]
    change ((R.orientation φ o).sign
        (((R.coverMapping φ).comp (f.comp (normalReflectionMap k))) (a, 0)) : ℤ) *
      sphereSign k a * (SignType.sign (LinearMap.det (tubeSplit k ∘ₗ
        e.symm.toContinuousLinearMap.toLinearMap ∘ₗ
        (mfderiv (tubeModel (k + 1) k) J
          (fun p => (f (normalReflectionMap k p)).1.1) (a, 0) :
            EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
              E).toLinearMap :
          Module.End ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))))) : ℤ) = 1
    change (o.sign (f (a, 0)) : ℤ) * sphereSign k a *
      (SignType.sign (LinearMap.det P) : ℤ) = 1 at h
    rw [ho, hM', hdet, Left.sign_neg, SignType.coe_neg, Units.val_neg, neg_mul, neg_mul,
      mul_neg, neg_neg]
    exact h

end TargetReflection

end Novikov.WallSurgery.Odd
