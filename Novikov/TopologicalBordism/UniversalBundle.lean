module

public import Novikov.TopologicalPontryagin
public import Novikov.TopologicalBordism.TwistedTrivial

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Topology Convexity

namespace Novikov

def barArrow {G : Type} [Monoid G] {N : ℕ} (x : ComposableArrows (SingleObj G) N)
    (i j : Fin (N + 1)) (h : i ≤ j) : G := x.map (homOfLE h)

theorem barArrow_mul {G : Type} [Monoid G] {N : ℕ} (x : ComposableArrows (SingleObj G) N)
    (i j l : Fin (N + 1)) (h : i ≤ j) (h' : j ≤ l) :
    barArrow x i l (h.trans h') = barArrow x j l h' * barArrow x i j h := by
  have e : homOfLE (h.trans h') = homOfLE h ≫ homOfLE h' := Subsingleton.elim _ _
  unfold barArrow
  rw [e, x.map_comp]
  rfl

def universalSimplex {k : ℕ} {n : SimplexCategory}
    (x : (topologicalBundleClassifyingSimplicialSet k).obj (op n)) :
    ComposableArrows (SingleObj (FiberHomeomorphism (SimplexWeight n) (Fin k → ℝ))) n.len :=
  x

theorem fiberAt_mul {X : Type*} [TopologicalSpace X] {k : ℕ}
    (f g : FiberHomeomorphism X (RealFiber k)) (x : X) (v : RealFiber k) :
    fiberAt (f * g) x v = fiberAt f x (fiberAt g x v) :=
  congrArg (fun z => (f.val z).2)
    (show g.val (x, v) = (x, (g.val (x, v)).2) from Prod.ext (g.property.1 _) rfl)

def universalTwist (k : ℕ) :
    SimplicialTwist (topologicalBundleClassifyingSimplicialSet k) k where
  map {m n} α x :=
    FiberHomeomorphism.changeBase (simplexWeightsMap α)
      (barArrow (universalSimplex x) 0 (α 0) (Fin.zero_le _))
  cocycle {l m n} β α x t v := by
    have h₀ : α 0 ≤ α (β 0) := α.toOrderHom.monotone (Fin.zero_le _)
    have h : barArrow (universalSimplex x) 0 ((β ≫ α) 0) (Fin.zero_le _) =
        barArrow (universalSimplex x) (α 0) (α (β 0)) h₀ *
          barArrow (universalSimplex x) 0 (α 0) (Fin.zero_le _) :=
      barArrow_mul (universalSimplex x) 0 (α 0) (α (β 0)) (Fin.zero_le _) h₀
    change fiberAt (FiberHomeomorphism.changeBase (simplexWeightsMap (β ≫ α))
        (barArrow (universalSimplex x) 0 ((β ≫ α) 0) (Fin.zero_le _))) t v =
      fiberAt (FiberHomeomorphism.changeBase (simplexWeightsMap β)
        (FiberHomeomorphism.changeBase (simplexWeightsMap α)
          (barArrow (universalSimplex x) (α 0) (α (β 0)) h₀))) t
        (fiberAt (FiberHomeomorphism.changeBase (simplexWeightsMap α)
          (barArrow (universalSimplex x) 0 (α 0) (Fin.zero_le _))) (deltaMap β t) v)
    rw [h, simplexWeightsMap_comp, FiberHomeomorphism.changeBase_comp, MonoidHom.comp_apply,
      map_mul, map_mul, fiberAt_mul]
    rfl

end Novikov
