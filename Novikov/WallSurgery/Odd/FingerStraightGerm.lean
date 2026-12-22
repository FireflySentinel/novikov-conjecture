module

public import Novikov.SmoothCobordism.SphereSum.Move
public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.WallSurgery.Odd.Reversal
public import Novikov.WallSurgery.Immersion.TubeCharts

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism (HandleSphere)
open Novikov.SmoothCobordism.Whitney Novikov.SmoothCobordism.SphereSum
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover Orientation sphereSign sphereSplit)

theorem exists_germ_move {EM N : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace EM N] [IsManifold 𝓘(ℝ, EM) ∞ N] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hdim : finrank ℝ V = finrank ℝ EM) {j g : V → N}
    (hj : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, EM) ∞ j z)
    (hg : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, EM) ∞ g z)
    (hjd : Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, EM) j 0)) (e : g 0 = j 0) (C : V →L[ℝ] V)
    (hC : 0 < C.det)
    (hgC : ∀ v : V, (show V →L[ℝ] EM from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, EM) g 0) v =
      (show V →L[ℝ] EM from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, EM) j 0) (C v))
    {B : Set N} (hB : IsOpen B) (hjB : j 0 ∈ B) :
    ∃ F : Isotopy N N,
      F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) N)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) N) ∧
      F.slice 0 = Homeomorph.refl N ∧ IsCompact F.support ∧ F.support ⊆ B ∧
      ∀ᶠ z in 𝓝 0, F.slice 1 (j z) = g z := by
  have : Nonempty N := ⟨j 0⟩
  let A : Ambient EM N := Classical.choice (nonempty_ambient EM N)
  let _ := A.copyRetract
  have hCi : Injective C := by
    have h := (LinearMap.equivOfDetNeZero (C : V →ₗ[ℝ] V) hC.ne').injective
    exact h
  have hgd : Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, EM) g 0) := fun a b h => by
    exact hCi (hjd ((hgC a).symm.trans (h.trans (hgC b))))
  set f₀ : V → A.Copy := A.toCopy ∘ j with hf₀
  set g₀ : V → A.Copy := A.toCopy ∘ g with hg₀
  have a : LocalDiffeoAt f₀ 0 := localDiffeoAt_toCopy_comp A hj hjd hdim
  have b : LocalDiffeoAt g₀ 0 := localDiffeoAt_toCopy_comp A hg hgd hdim
  have e₀ : f₀ 0 = g₀ 0 := congrArg A.toCopy e.symm
  let L (p : N) : EM →L[ℝ] EuclideanSpace ℝ (Fin A.N) :=
    mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e p
  have hd (h : V → N) (hh : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, EM) ∞ h z) (v : V) :
      differential (A.toCopy ∘ h) 0 v =
        L (h 0) ((show V →L[ℝ] EM from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, EM) h 0) v) := by
    have em : ambientMap (A.toCopy ∘ h) = A.e ∘ h := by
      rw [ambientMap_eq_comp]
      rfl
    have hc := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, EM))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) (0 : V) (g := A.e) (f := h)
      (A.contMDiff.mdifferentiableAt (by simp)) (hh.self_of_nhds.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    change fderiv ℝ (ambientMap (A.toCopy ∘ h)) (0 : V) v = _
    rw [em]
    exact DFunLike.congr_fun hc v
  have key : inverseDifferential f₀ 0 ∘L differential g₀ 0 = C := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 : differential g₀ 0 v = differential f₀ 0 (C v) := by
      rw [hg₀,hf₀,hd g hg,hd j hj,hgC]
      exact congrArg (fun p => L p ((show V →L[ℝ] EM from
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, EM) j 0) (C v))) e
    change inverseDifferential f₀ 0 (differential g₀ 0 v) = C v
    rw [h1,a.inv_left,tangentProjection_eq_id]
    rfl
  have hs : detSign (inverseDifferential f₀ 0 ∘L differential g₀ 0) = 1 := by
    rw [key]
    exact detSign_plus hC
  have hU : A.ofCopy ⁻¹' B ∈ 𝓝 (f₀ 0) := by
    refine (hB.preimage (copyHomeomorph A).symm.continuous).mem_nhds ?_
    change A.ofCopy (A.toCopy (j 0)) ∈ B
    rwa [A.ofCopy_toCopy]
  obtain ⟨d, hd1, -, hd2⟩ := pointed a b e₀ hs hU
  obtain ⟨F, hF, h0, hc, hsupp, h1⟩ := exists_isotopy_of_isAmbientIsotopyEnd A d hd1
  refine ⟨F, hF, h0, hc, hsupp, ?_⟩
  rw [nhdsSet_singleton] at hd2
  filter_upwards [hd2] with z hz
  rw [h1]
  change A.ofCopy (d (f₀ z)) = g z
  rw [show d (f₀ z) = g₀ z from hz]
  exact A.ofCopy_toCopy _

section Sign

variable {k : ℕ}

def capSphereSign (k : ℕ) (b : Bool) : ℤ :=
  (SignType.sign (LinearMap.det (sphereSplit k ∘ₗ
    (LinearMap.toSpanSingleton ℝ _
      (capSphere' b (0 : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k+1)))).coprod
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin k) =>
        (capSphere' b y : EuclideanSpace ℝ (Fin (k+1)))) 0).toLinearMap)) : ℤ)

def sphereSplitEquiv (k : ℕ) : EuclideanSpace ℝ (Fin (k+1)) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin k) :=
  LinearEquiv.ofInjectiveOfFinrankEq (sphereSplit k) (fun a b h => by
    refine PiLp.ext fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg Prod.fst h
    · exact congrArg (fun q => q.2 j) h) (by
    rw [finrank_euclideanSpace_fin,finrank_prod,finrank_self,finrank_euclideanSpace_fin]
    omega)

theorem det_lastFlip (k : ℕ) :
    LinearMap.det (lastFlip k : EuclideanSpace ℝ (Fin (k+1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k+1)))
      = -1 := by
  have h : (lastFlip k : EuclideanSpace ℝ (Fin (k+1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k+1))) =
      ((lastReflection k).toLinearEquiv :
        EuclideanSpace ℝ (Fin (k+1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k+1))) := by
    refine LinearMap.ext fun x => PiLp.ext fun i => ?_
    change lastFlip k x i = lastReflection k x i
    rw [lastReflection_apply,lastFlip_apply]
    by_cases hi : i = Fin.last k
    · subst hi
      simp [pole,lastCoord]
      ring
    · simp [pole,lastCoord,hi]
  rw [h]
  exact det_lastReflection k

theorem capSphereSign_true (k : ℕ) : capSphereSign k true = -capSphereSign k false := by
  have hf : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin k) =>
      (capSphere' false y : EuclideanSpace ℝ (Fin (k+1)))) 0 :=
    (contDiff_stereo k 1).differentiable (by simp) 0
  have hd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin k) =>
      (capSphere' true y : EuclideanSpace ℝ (Fin (k+1)))) 0 =
      (lastFlip k).comp (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin k) =>
        (capSphere' false y : EuclideanSpace ℝ (Fin (k+1)))) 0) :=
    ((lastFlip k).hasFDerivAt.comp 0 hf.hasFDerivAt).fderiv
  have ha : (capSphere' true (0 : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k+1))) =
      lastFlip k (capSphere' false (0 : EuclideanSpace ℝ (Fin k))) := rfl
  let S := sphereSplitEquiv k
  let X := (LinearMap.toSpanSingleton ℝ _
      (capSphere' false (0 : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k+1)))).coprod
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin k) =>
        (capSphere' false y : EuclideanSpace ℝ (Fin (k+1)))) 0).toLinearMap
  have h : sphereSplit k ∘ₗ (LinearMap.toSpanSingleton ℝ _
      (capSphere' true (0 : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k+1)))).coprod
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin k) =>
        (capSphere' true y : EuclideanSpace ℝ (Fin (k+1)))) 0).toLinearMap =
      (S.toLinearMap ∘ₗ (lastFlip k).toLinearMap ∘ₗ S.symm.toLinearMap) ∘ₗ
        (sphereSplit k ∘ₗ X) := by
    have h1 : (LinearMap.toSpanSingleton ℝ _
        (capSphere' true (0 : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k+1)))).coprod
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin k) =>
          (capSphere' true y : EuclideanSpace ℝ (Fin (k+1)))) 0).toLinearMap =
        (lastFlip k).toLinearMap ∘ₗ X := by
      rw [ha,hd]
      refine LinearMap.ext fun p => ?_
      change p.1 • lastFlip k _ + lastFlip k _ = lastFlip k (p.1 • _ + _)
      rw [map_add,map_smul]
      rfl
    rw [h1]
    refine LinearMap.ext fun p => ?_
    change S _ = S (lastFlip k (S.symm (S (X p))))
    rw [S.symm_apply_apply]
    rfl
  have hdet : LinearMap.det (S.toLinearMap ∘ₗ (lastFlip k).toLinearMap ∘ₗ S.symm.toLinearMap) =
      -1 := by
    rw [LinearMap.det_conj]
    exact det_lastFlip k
  unfold capSphereSign
  rw [h,LinearMap.det_comp,hdet,neg_one_mul,Left.sign_neg,SignType.coe_neg]

theorem hasMFDerivAt_capPar (b : Bool) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k+1)))
      (tubeModel (k+1) k) (capPar (d := k) (m := k) b) (0,0)
      (((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) (capSphere' (d := k) b) 0).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin (k+1))))).prod
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k))
          (EuclideanSpace ℝ (Fin (k+1))))) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) (capSphere' (d := k) b) 0
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) (capSphere' (d := k) b) 0) :=
    ((contMDiff_capSphere' b).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k+1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k))
      (Prod.fst : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k+1)) →
        EuclideanSpace ℝ (Fin k)) (0,0)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin (k+1)))) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k))
      (EuclideanSpace ℝ (Fin (k+1)))).hasFDerivAt.hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k+1)))
      (𝓡 (k+1))
      (Prod.snd : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k+1)) →
        EuclideanSpace ℝ (Fin (k+1))) (0,0)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin (k+1)))) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k))
      (EuclideanSpace ℝ (Fin (k+1)))).hasFDerivAt.hasMFDerivAt
  exact (h1.comp ((0,0) : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k+1))) h2).prodMk h3

theorem injective_mfderiv_capSphere (b : Bool) :
    Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k)
      (capSphere' (d := k) b) 0) := by
  have h2 : MDifferentiableAt (tubeModel (k+1) k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) ×
      EuclideanSpace ℝ (Fin (k+1))) (capCoord (d := k) (m := k) b) (capPar b (0,0)) :=
    ((contMDiffOn_capCoord b).contMDiffAt ((isOpen_capDomain b).mem_nhds
      (capPar_mem_capDomain b _))).mdifferentiableAt (by simp)
  have h3 := (hasMFDerivAt_capPar (k := k) b).mdifferentiableAt
  have h4 := mfderiv_comp (I' := tubeModel (k+1) k) ((0,0) : EuclideanSpace ℝ (Fin k) ×
    EuclideanSpace ℝ (Fin (k+1))) h2 h3
  have h5 : capCoord (d := k) (m := k) b ∘ capPar b = id := funext (capCoord_capPar b)
  rw [h5,mfderiv_id,(hasMFDerivAt_capPar (k := k) b).mfderiv] at h4
  let c : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) (capSphere' (d := k) b) 0
  let Q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k+1)) →L[ℝ]
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k+1)) :=
    mfderiv (tubeModel (k+1) k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k+1)))
      (capCoord (d := k) (m := k) b) (capPar b (0,0))
  have h6 : ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k+1))) =
      Q.comp ((c.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)) := h4
  intro x y hxy
  have hxy' : c x = c y := hxy
  have h7 := DFunLike.congr_fun h6 (x,0)
  have h8 := DFunLike.congr_fun h6 (y,0)
  change (x,(0 : EuclideanSpace ℝ (Fin (k+1)))) = Q (c x,0) at h7
  change (y,(0 : EuclideanSpace ℝ (Fin (k+1)))) = Q (c y,0) at h8
  rw [hxy'] at h7
  exact congrArg Prod.fst (h7.trans h8.symm)

end Sign

end Novikov.WallSurgery.Odd
