module

public import Novikov.WallSurgery.Tori.InteriorPasteFrame
public import Novikov.WallSurgery.Tori.InteriorPasteGlue
public import Novikov.WallSurgery.Normal.Complete

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel SurgeryTube
  Surgery RelativeCobordism)
open _root_.Novikov.WallSurgery.Normal

universe u v

theorem shiftMap_cylinderFrame {X : Type v} [TopologicalSpace X] {ξ η : ProjectionBundle X}
    {fold : C(X, X)} {N s t j : ℕ} (T : TransportData ξ η fold s t)
    {V : CompactManifold.{u} (manifoldModel (N + 1))}
    {Z : Type u} [TopologicalSpace Z]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (N + 1)) (EuclideanHalfSpace 1)) Z]
    [IsManifold (cobordismModel (N + 1)) ∞ Z] (F : C(Z, X)) (Pm : C(V, X))
    (K : StableFraming (cobordismModel (N + 1)) (ξ.pullback F) (s + j))
    (M : StableFraming (manifoldModel (N + 1)) (ξ.pullback Pm) s)
    (w : Z) (a : V.carrier × unitInterval) (hF : F w = Pm a.1)
    (ζ ζ' : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (A : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ))
    (kf : ∀ (p : Fin ξ.amb → ℝ) (c : Fin (s + j) → ℝ),
      (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.amb → ℝ) ×
          (Fin (s + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin ξ.rank → ℝ) × (Fin (s + j) → ℝ) from K.toFun w) (ζ', p, c) =
        cylinderFrame (η := ξ.pullback Pm) (M.stabilize j) a (ζ, p, c))
    (b : Fin η.amb → ℝ) (u : Fin (t + j) → ℝ) :
    (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
        (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
        (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from
      (T.stabilize j).shiftMap F K (fun _ => A.prodMap (ContinuousLinearMap.id ℝ _)) w)
      (ζ', b, u) =
    (let y := (show (((Fin (N + 1) → ℝ)) × (Fin η.amb → ℝ) × (Fin (t + j) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from
      (T.stabilize j).shiftMap Pm (M.stabilize j) (fun _ => A) a.1) (ζ.1, b, u)
    (((y.1, (cylinderFrame (η := ξ.pullback Pm) (M.stabilize j) a
      (ζ, (0 : Fin ξ.amb → ℝ), (0 : Fin (s + j) → ℝ))).1.2), y.2.1, y.2.2))) := by
  set p := (T.stabilize j).inverse (Pm a.1) (T.shift (Pm a.1) b, u) with hp
  have lhs : (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
        (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
        (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from
      (T.stabilize j).shiftMap F K (fun _ => A.prodMap (ContinuousLinearMap.id ℝ _)) w)
        (ζ', b, u) =
      (let y := cylinderFrame (η := ξ.pullback Pm) (M.stabilize j) a (ζ, p.1, p.2)
      ((A y.1.1, y.1.2), T.rankCast ((T.stabilize j).regroup y.2).1,
        ((T.stabilize j).regroup y.2).2)) := by
    refine ((T.stabilize j).shiftMap_apply F K _ w ζ' b u).trans ?_
    have z : (T.stabilize j).coefficientMap F K w
        (ζ', (T.stabilize j).shift (F w) b, u) =
        ((cylinderFrame (η := ξ.pullback Pm) (M.stabilize j) a (ζ, p.1, p.2)).1,
          (T.stabilize j).regroup
            (cylinderFrame (η := ξ.pullback Pm) (M.stabilize j) a (ζ, p.1, p.2)).2) := by
      refine ((T.stabilize j).coefficientMap_apply F K w ζ' _ _).trans ?_
      have inv : (T.stabilize j).inverse (F w) ((T.stabilize j).shift (F w) b, u) = p := by
        rw [hF]
        rfl
      rw [inv]
      have k : TransportData.framingMap F K w (ζ', p) =
          cylinderFrame (η := ξ.pullback Pm) (M.stabilize j) a (ζ, p.1, p.2) := kf p.1 p.2
      have k₁ : (TransportData.framingMap F K w (ζ', p)).1 =
          (cylinderFrame (η := ξ.pullback Pm) (M.stabilize j) a (ζ, p.1, p.2)).1 :=
        congrArg (fun y : ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) ×
          (Fin (s + j) → ℝ) => y.1) k
      have k₂ : (T.stabilize j).regroup (TransportData.framingMap F K w (ζ', p)).2 =
          (T.stabilize j).regroup
            (cylinderFrame (η := ξ.pullback Pm) (M.stabilize j) a (ζ, p.1, p.2)).2 :=
        congrArg (fun y : ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) ×
          (Fin (s + j) → ℝ) => (T.stabilize j).regroup y.2) k
      exact Prod.ext k₁ k₂
    rw [z]
    rfl
  have rhs : (show (((Fin (N + 1) → ℝ)) × (Fin η.amb → ℝ) × (Fin (t + j) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from
      (T.stabilize j).shiftMap Pm (M.stabilize j) (fun _ => A) a.1) (ζ.1, b, u) =
      (let z := (show ((Fin (N + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + j) → ℝ) from
        (M.stabilize j).toFun a.1) (ζ.1, p.1, p.2)
      (A z.1, T.rankCast ((T.stabilize j).regroup z.2).1, ((T.stabilize j).regroup z.2).2)) := rfl
  rw [lhs]
  exact (congrArg (fun y : (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) =>
    (((y.1, (cylinderFrame (η := ξ.pullback Pm) (M.stabilize j) a (ζ, p.1, p.2)).1.2),
      y.2.1, y.2.2) : ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.rank → ℝ) ×
        (Fin (t + j) → ℝ))) rhs).symm

theorem framing_stabilize_transport {X : Type v} [TopologicalSpace X] {η : ProjectionBundle X}
    {N t : ℕ} {V : CompactManifold.{u} (manifoldModel (N + 1))}
    {W : CompactManifold.{u} (manifoldModel (N + 1))} (Pm : C(V, X)) (Rm : C(W, X))
    (Rf : StableFraming (manifoldModel (N + 1)) (η.pullback Rm) t)
    (G : StableFraming (manifoldModel (N + 1)) (η.pullback Pm) t) (x : V) (y : W)
    (L : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ))
    (h : ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin t → ℝ),
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin t → ℝ) from Rf.toFun y) (L v, b, u) =
        (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin t → ℝ) from G.toFun x) (v, b, u))
    (j : ℕ) (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (t + j) → ℝ) :
    (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from
      (Rf.stabilize j).toFun y) (L v, b, u) =
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from
      (G.stabilize j).toFun x) (v, b, u) := by
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := (appendStab t j).surjective u
  refine (stabilize_apply Rf j y (L v) b (appendStab t j (u₁, u₂))).trans ?_
  refine Eq.trans ?_ (stabilize_apply G j x v b (appendStab t j (u₁, u₂))).symm
  have e₁ : appendStab t j (u₁, u₂) ∘ Fin.castAdd j = u₁ := funext fun i => by
    rw [comp_apply, appendStab_eq_append, Fin.append_left]
  have e₂ : appendStab t j (u₁, u₂) ∘ Fin.natAdd t = u₂ := funext fun i => by
    rw [comp_apply, appendStab_eq_append, Fin.append_right]
  rw [e₁, e₂]
  have k := h v b u₁
  exact congrArg (fun y : (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin t → ℝ) =>
    (y.1, y.2.1, Fin.append y.2.2 u₂)) k

end Novikov.WallSurgery.Tori
