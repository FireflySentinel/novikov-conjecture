module

public import Novikov.WallSurgery.Odd.DualBeltSphere
public import Novikov.WallSurgery.Odd.DualBelt
public import Novikov.WallSurgery.Odd.DualFramingDisc

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open _root_.Novikov.SmoothCobordism (HandleSphere CompactManifold closedModel cobordismModel
  RelativeCobordism SurgeryTube Surgery openUnitBall)
open _root_.Novikov.WallSurgery.Normal

universe u

variable {k : ℕ} {a : ℝ} (ha : 0 < a)
  (R : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))

local notation "V" => EuclideanSpace ℝ (Fin (k + 1))

theorem beltBall_zero : beltBall k a 0 = 0 := by
  rw [beltBall, map_zero]
  have e : (Homeomorph.unitBall (0 : V) : V) = 0 := by
    rw [Homeomorph.coe_unitBall_apply_zero]
  rw [e, smul_zero]

def beltOrigin : openUnitBall (k + 1) := ⟨0, mem_ball_self one_pos⟩

include ha in
theorem contDiff_beltBall : ContDiff ℝ ∞ (beltBall k a) := by
  have h : beltBall k a = OpenPartialHomeomorph.univBall (0 : V) (dualScale a) ∘ dualFlip k :=
    funext fun v => beltBall_eq k ha v
  rw [h]
  exact OpenPartialHomeomorph.contDiff_univBall.comp (dualFlip k).toContinuousLinearEquiv.contDiff

def beltDeriv (k : ℕ) (a : ℝ) : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (k + 1)) :=
  fderiv ℝ (beltBall k a) 0

theorem beltMap_zero (z : HandleSphere (k + 1)) :
    beltMap k ha R (z, 0) = (beltOrigin, sphereIsometry k R z) :=
  Prod.ext (Subtype.ext (beltBall_zero (k := k) (a := a))) rfl

theorem sphereIncl_sphereIsometry (z : HandleSphere (k + 1))
    (b : EuclideanSpace ℝ (Fin (k + 1 - 1))) :
    sphereIncl (sphereIsometry k R z) (show EuclideanSpace ℝ (Fin (k + 1 - 1)) from
        mfderiv (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) (sphereIsometry k R) z b) =
      R (sphereIncl z b) := by
  have : Fact (Module.finrank ℝ V = k + 1 - 1 + 1) :=
    ⟨finrank_euclideanSpace_fin.trans (by omega)⟩
  have m : MDifferentiableAt (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) (sphereIsometry k R) z :=
    (sphereIsometry k R).contMDiff_toFun.contMDiffAt.mdifferentiableAt (by simp)
  have i : ∀ w : HandleSphere (k + 1), MDifferentiableAt (𝓡 (k + 1 - 1)) 𝓘(ℝ, V)
      ((↑) : HandleSphere (k + 1) → V) w := fun w =>
    ((contMDiff_coe_sphere (m := ∞)) w).mdifferentiableAt (by simp)
  have L : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) R.toContinuousLinearEquiv (z : V) :=
    R.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
  have c1 := mfderiv_comp (I' := 𝓡 (k + 1 - 1)) z (i (sphereIsometry k R z)) m
  have c2 := mfderiv_comp (I' := 𝓘(ℝ, V)) z L (i z)
  have e : ((↑) : HandleSphere (k + 1) → V) ∘ sphereIsometry k R =
      R.toContinuousLinearEquiv ∘ ((↑) : HandleSphere (k + 1) → V) := funext fun _ => rfl
  rw [e] at c1
  have h := DFunLike.congr_fun (c1.symm.trans c2) b
  refine h.trans ?_
  have d : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) R.toContinuousLinearEquiv (z : V) =
      (R.toContinuousLinearEquiv : V →L[ℝ] V) :=
    R.toContinuousLinearEquiv.toContinuousLinearMap.mfderiv_eq
  exact DFunLike.congr_fun d (sphereIncl z b)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
  [IsManifold (manifoldModel (2 * k + 1)) ∞ M]
  {N : openUnitBall (k + 1) × HandleSphere (k + 1) → M}
  (hN : IsLocalDiffeomorph ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) (manifoldModel (2 * k + 1)) ∞ N)

theorem mfderiv_beltMap (z : HandleSphere (k + 1)) (b : EuclideanSpace ℝ (Fin (k + 1 - 1)))
    (e : V) :
    mfderiv ((𝓡 (k + 1 - 1)).prod (𝓡 (k + 1))) ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1)))
        (beltMap k ha R) (z, 0) (b, e) =
      (beltDeriv k a e, (show EuclideanSpace ℝ (Fin (k + 1 - 1)) from
        mfderiv (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) (sphereIsometry k R) z b)) := by
  set f1 : HandleSphere (k + 1) × V → openUnitBall (k + 1) := fun p => (beltMap k ha R p).1
    with hf1
  set f2 : HandleSphere (k + 1) × V → HandleSphere (k + 1) := fun p => (beltMap k ha R p).2
    with hf2
  have sm : ContMDiff ((𝓡 (k + 1 - 1)).prod (𝓡 (k + 1))) (𝓡 (k + 1)) ∞
      (fun p : HandleSphere (k + 1) × V => beltBall k a p.2) :=
    (contDiff_beltBall ha).contMDiff.comp contMDiff_snd
  have v1 : (Subtype.val : openUnitBall (k + 1) → V) ∘ f1 =
      fun p : HandleSphere (k + 1) × V => beltBall k a p.2 := rfl
  have s1 : ContMDiff ((𝓡 (k + 1 - 1)).prod (𝓡 (k + 1))) (𝓡 (k + 1)) ∞ f1 := fun p =>
    (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 (sm p)
  have s2 : ContMDiff ((𝓡 (k + 1 - 1)).prod (𝓡 (k + 1))) (𝓡 (k + 1 - 1)) ∞ f2 :=
    (sphereIsometry k R).contMDiff_toFun.comp contMDiff_fst
  have m1 := (s1 (z, 0)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have m2 := (s2 (z, 0)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h := mfderiv_prodMk m1 m2
  have q1 : mfderiv ((𝓡 (k + 1 - 1)).prod (𝓡 (k + 1))) (𝓡 (k + 1)) f1 (z, 0) (b, e) =
      beltDeriv k a e := by
    have c := mfderiv_comp (I' := 𝓡 (k + 1)) (z, (0 : V))
      (((contMDiff_subtype_val (I := 𝓡 (k + 1)) (n := ∞) (U := openUnitBall (k + 1)))
        (f1 (z, 0))).mdifferentiableAt (by simp)) m1
    rw [v1] at c
    have b' : MDifferentiableAt (𝓡 (k + 1)) (𝓡 (k + 1)) (beltBall k a) (0 : V) :=
      ((contDiff_beltBall ha).differentiable (by simp) 0).mdifferentiableAt
    have c' := mfderiv_comp (I' := 𝓡 (k + 1)) (z, (0 : V)) b'
      (mdifferentiableAt_snd (I := 𝓡 (k + 1 - 1)))
    have l := DFunLike.congr_fun c (b, e)
    have r := DFunLike.congr_fun c' (b, e)
    have q := l.symm.trans r
    change (show V from mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (Subtype.val : openUnitBall (k + 1) → V)
      (f1 (z, 0)) (mfderiv ((𝓡 (k + 1 - 1)).prod (𝓡 (k + 1))) (𝓡 (k + 1)) f1 (z, 0) (b, e))) =
        _ at q
    rw [mfderiv_openUnitBall_val, mfderiv_snd, mfderiv_eq_fderiv] at q
    exact q
  have q2 : mfderiv ((𝓡 (k + 1 - 1)).prod (𝓡 (k + 1))) (𝓡 (k + 1 - 1)) f2 (z, 0) (b, e) =
      mfderiv (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) (sphereIsometry k R) z b := by
    have c := mfderiv_comp (I' := 𝓡 (k + 1 - 1)) (z, (0 : V))
      ((sphereIsometry k R).contMDiff_toFun.contMDiffAt.mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      (mdifferentiableAt_fst (I' := 𝓡 (k + 1)))
    refine (DFunLike.congr_fun c (b, e)).trans ?_
    rw [mfderiv_fst]
    rfl
  exact (DFunLike.congr_fun h (b, e)).trans (Prod.ext q1 q2)

include ha in
theorem bijective_beltDeriv : Bijective (beltDeriv k a) := by
  have z0 : HandleSphere (k + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  have l : IsLocalDiffeomorph ((𝓡 (k + 1 - 1)).prod (𝓡 (k + 1)))
      ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) ∞ (beltMap k ha (LinearIsometryEquiv.refl ℝ V)) :=
    (isSmoothOpenEmbedding_beltMap k ha _).isLocalDiffeomorph
  have s : Surjective (beltDeriv k a) := by
    intro t
    obtain ⟨⟨b, e⟩, h⟩ := ((l (z0, 0)).mfderivToContinuousLinearEquiv (by simp)).surjective
      ((t, 0) : V × EuclideanSpace ℝ (Fin (k + 1 - 1)))
    refine ⟨e, ?_⟩
    have q := mfderiv_beltMap ha (LinearIsometryEquiv.refl ℝ V) z0 b e
    exact (Prod.ext_iff.1 (q.symm.trans h)).1
  exact ⟨(LinearMap.injective_iff_surjective (f := (beltDeriv k a).toLinearMap)).2 s, s⟩

end Novikov.WallSurgery.Odd
