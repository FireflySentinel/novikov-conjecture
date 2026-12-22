module

public import Novikov.WallSurgery.Odd.DualBeltData
public import Novikov.WallSurgery.Odd.DualBeltDerivCont
public import Novikov.WallSurgery.Odd.DualBeltDeriv
public import Novikov.WallSurgery.Odd.DualBeltCollar
public import Novikov.WallSurgery.Tori.FibrewiseInverse

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open _root_.Novikov.SmoothCobordism (HandleSphere CompactManifold closedModel cobordismModel
  RelativeCobordism SurgeryTube Surgery openUnitBall)
open _root_.Novikov.WallSurgery.Normal
open _root_.Novikov.WallSurgery.Even (FramingExtendsIn)

universe u v

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k : ℕ}
  {P Q : NormalMap.{u} ξ (2 * k + 1)} {B : CompactManifold.{u} (closedModel (2 * k))}
  {c : RelativeCobordism P.manifold Q.manifold B}
  {T : SurgeryTube P.manifold (k + 1) k} {s : Surgery T Q.manifold}
  (τ : SurgeryTrace T s c) (G : NormalBordism P Q c) {a : ℝ} (ha : 0 < a)
  (R : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))

local notation "V" => EuclideanSpace ℝ (Fin (k + 1))

theorem framing_congr_point {p q : c.total} (h : p = q)
    (v : (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (w : Fin ξ.amb → ℝ)
    (d : Fin G.stab → ℝ) :
    (show ((Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) ×
        (Fin G.stab → ℝ) from G.framing.toFun p (v, w, d)) = G.framing.toFun q (v, w, d) := by
  subst h
  rfl

def beltTube (p : HandleSphere (k + 1) × V) : Q.manifold := s.new (beltMap k ha R p)

theorem isLocalDiffeomorph_beltTube : IsLocalDiffeomorph (tubeModel (k + 1) k)
    (manifoldModel (2 * k + 1)) ∞ (beltTube (s := s) ha R) := fun p =>
  IsLocalDiffeomorphAt.comp (hf := (isSmoothOpenEmbedding_beltMap k ha R).isLocalDiffeomorph p)
    (hg := s.new_isSmoothOpenEmbedding.isLocalDiffeomorph _)

include τ in
theorem upper_new_point (w : HandleSphere (k + 1)) :
    cocoreMap τ.handle (0, (w : V)) = c.upper (s.new (beltOrigin, w)) := by
  have h := cocoreMap_sphere τ.handle beltOrigin w
  exact h.trans (τ.upper_new _ _).symm

include τ in
theorem cocoreDer_tube (z : HandleSphere (k + 1)) (b : EuclideanSpace ℝ (Fin (k + 1 - 1)))
    (e : V) :
    cocoreDer τ.handle (R z.1) (beltDeriv k a e, R (sphereIncl z b)) =
      (show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) c.upper
          (beltTube (s := s) ha R (z, 0))
          (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) (beltTube (s := s) ha R)
            (z, 0) (b, e))) := by
  set w := sphereIsometry k R z with hw
  set b' : EuclideanSpace ℝ (Fin (k + 1 - 1)) :=
    mfderiv (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) (sphereIsometry k R) z b with hb'
  have h1 := cocoreDer_sphere τ.handle beltOrigin rfl w (beltDeriv k a e) b'
  have i : (show V from mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, V) ((↑) : HandleSphere (k + 1) → V) w b') =
      R (sphereIncl z b) := sphereIncl_sphereIsometry R z b
  rw [i] at h1
  have fe : (fun q : openUnitBall (k + 1) × HandleSphere (k + 1) =>
      τ.handle.rim (q.1, ⟨(q.2, 0), show (0 : ℝ) < 1 / 2 by norm_num⟩)) = c.upper ∘ s.new :=
    funext fun q => (τ.upper_new q.1 q.2).symm
  rw [fe] at h1
  refine h1.trans ?_
  have un : MDifferentiableAt ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) (manifoldModel (2 * k + 1))
      s.new (beltOrigin, w) :=
    (s.new_isSmoothOpenEmbedding.isLocalDiffeomorph _).mdifferentiableAt (by simp)
  have up : ∀ y : Q.manifold, MDifferentiableAt (manifoldModel (2 * k + 1))
      (cobordismModel (2 * k + 1)) c.upper y := fun y =>
    (c.upper_isSmoothEmbedding.contMDiff y).mdifferentiableAt (by simp)
  have c1 := mfderiv_comp (I' := manifoldModel (2 * k + 1)) (beltOrigin, w) (up _) un
  have bm : MDifferentiableAt ((𝓡 (k + 1 - 1)).prod (𝓡 (k + 1)))
      ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) (beltMap k ha R) (z, 0) :=
    ((isSmoothOpenEmbedding_beltMap k ha R).isLocalDiffeomorph _).mdifferentiableAt (by simp)
  have z0 : beltMap k ha R (z, 0) = (beltOrigin, w) := beltMap_zero ha R z
  have c2 := mfderiv_comp (I' := (𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) (z, (0 : V))
    (z0 ▸ un : MDifferentiableAt ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1)))
      (manifoldModel (2 * k + 1)) s.new (beltMap k ha R (z, 0))) bm
  have d : (show Fin (2 * k + 1) → ℝ from
      mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) (beltTube (s := s) ha R)
        (z, 0) (b, e)) =
      mfderiv ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) (manifoldModel (2 * k + 1)) s.new
        (beltOrigin, w) (beltDeriv k a e, b') := by
    refine (DFunLike.congr_fun c2 (b, e)).trans ?_
    have m := mfderiv_beltMap ha R z b e
    refine (congrArg (mfderiv ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) (manifoldModel (2 * k + 1))
      s.new (beltMap k ha R (z, 0))) m).trans ?_
    exact congrArg (fun p => (show Fin (2 * k + 1) → ℝ from
      mfderiv ((𝓡 (k + 1)).prod (𝓡 (k + 1 - 1))) (manifoldModel (2 * k + 1)) s.new p
        (beltDeriv k a e, b'))) z0
  refine (DFunLike.congr_fun c1 (beltDeriv k a e, b')).trans ?_
  have pt : s.new (beltOrigin, w) = beltTube (s := s) ha R (z, 0) := by
    unfold beltTube
    rw [z0]
  have key : ∀ (y y' : Q.manifold), y = y' → ∀ v : Fin (2 * k + 1) → ℝ,
      (show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) c.upper y v) =
      mfderiv (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) c.upper y' v := by
    intro y y' h v
    subst h
    rfl
  refine Eq.trans ?_ (congrArg (fun v => (show (Fin (2 * k + 1) → ℝ) ×
    EuclideanSpace ℝ (Fin 1) from mfderiv (manifoldModel (2 * k + 1))
      (cobordismModel (2 * k + 1)) c.upper (beltTube (s := s) ha R (z, 0)) v)) d).symm
  exact key _ _ pt _

include τ in
theorem cocoreDer_polar (z : HandleSphere (k + 1)) (x e : V) :
    cocoreDer τ.handle (R z.1) (beltDeriv k a e, R x) =
      (show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) c.upper
          (beltTube (s := s) ha R (z, 0))
          (polarDeriv (manifoldModel (2 * k + 1)) (beltTube (s := s) ha R) z (x, e))) +
      ⟪(z : V), x⟫ • cocoreDer τ.handle (R z.1) (0, R z.1) := by
  have split : (beltDeriv k a e, R x) =
      (beltDeriv k a e, R (sphereIncl z (sphereDeriv z x))) +
        ⟪(z : V), x⟫ • ((0 : V), R z.1) := by
    refine Prod.ext ?_ ?_
    · change _ = beltDeriv k a e + ⟪(z : V), x⟫ • (0 : V)
      rw [smul_zero, add_zero]
    · change R x = R (sphereIncl z (sphereDeriv z x)) + ⟪(z : V), x⟫ • R z.1
      rw [← map_smul, ← map_add, sphereIncl_sphereDeriv]
  rw [split, map_add, map_smul, cocoreDer_tube τ ha R]
  refine congrArg (· + ⟪(z : V), x⟫ • cocoreDer τ.handle (R z.1) (0, R z.1)) ?_
  refine congrArg (fun v => (show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
    mfderiv (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) c.upper
      (beltTube (s := s) ha R (z, 0)) v)) ?_
  exact (polarDeriv_apply (isLocalDiffeomorph_beltTube ha R).contMDiff z x e).symm

end Novikov.WallSurgery.Odd
