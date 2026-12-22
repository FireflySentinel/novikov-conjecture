module

public import Novikov.WallSurgery.Tori.InteriorPasteGlue
public import Novikov.WallSurgery.Tori.FramingOn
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

theorem extendTo_self {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [FiniteDimensional ℝ E] {η : ProjectionBundle M} {s : ℕ}
    (F : StableFraming I η s) : F.extendTo s le_rfl = F :=
  (StableFraming.cast_stabilize F 0 s (Nat.add_zero s) le_rfl).symm.trans (stabilize_zero F)

theorem shiftMap_extendTo {X : Type v} [TopologicalSpace X] {ξ η : ProjectionBundle X}
    {fold : C(X, X)} {N s t : ℕ} (T : TransportData ξ η fold s t)
    {V : CompactManifold.{u} (manifoldModel (N + 1))} (f : C(V, X)) (a k : ℕ) (hak : a ≤ k)
    (F : StableFraming (manifoldModel (N + 1)) (ξ.pullback f) (s + a))
    (A : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)) (hb : Bijective A) (x : V)
    (G : StableFraming (manifoldModel (N + 1)) (η.pullback (fold.comp f)) (t + a))
    (hG : ∀ (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (t + a) → ℝ),
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + a) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + a) → ℝ) from G.toFun x) (v, b, u) =
        (T.stabilize a).shiftMap f F (fun _ => A) x (v, b, u))
    (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (t + k) → ℝ) :
    (T.stabilize k).shiftMap f (F.extendTo (s + k) (Nat.add_le_add_left hak s)) (fun _ => A) x
        (v, b, u) =
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
        (G.extendTo (t + k) (Nat.add_le_add_left hak t)).toFun x) (v, b, u) := by
  induction k, hak using Nat.le_induction with
  | base =>
    rw [extendTo_self, extendTo_self]
    exact (hG v b u).symm
  | succ k hak ih =>
    set F' := F.extendTo (s + k) (Nat.add_le_add_left hak s) with hF'
    set G' := G.extendTo (t + k) (Nat.add_le_add_left hak t) with hG'
    have eF : F.extendTo (s + (k + 1)) (Nat.add_le_add_left (hak.trans k.le_succ) s) =
        F'.stabilize 1 := by
      refine Eq.trans ?_ (StableFraming.stabilize_eq_extendTo F' 1).symm
      exact (StableFraming.extendTo_extendTo F _ _).symm
    have eG : G.extendTo (t + (k + 1)) (Nat.add_le_add_left (hak.trans k.le_succ) t) =
        G'.stabilize 1 := by
      refine Eq.trans ?_ (StableFraming.stabilize_eq_extendTo G' 1).symm
      exact (StableFraming.extendTo_extendTo G _ _).symm
    rw [eF, eG]
    set H' := (T.stabilize k).shiftFraming f F' (fun _ => A) continuous_const fun _ => hb
      with hH'
    have h := (T.stabilize k).stabilize_shiftFraming f 1 F' (fun _ => A) continuous_const
      fun _ => hb
    have s₁ := shiftMap_stabilize_succ T f k (F'.stabilize 1) (fun _ => A) x v b u
    refine s₁.symm.trans ?_
    have s₂ : ((T.stabilize k).stabilize 1).shiftMap f (F'.stabilize 1) (fun _ => A) x (v, b, u) =
        (H'.stabilize 1).toFun x (v, b, u) :=
      congrArg (fun F : StableFraming (manifoldModel (N + 1)) (η.pullback (fold.comp f))
        (t + k + 1) => (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k + 1) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k + 1) → ℝ) from F.toFun x)
          (v, b, u)) h
    refine s₂.trans ?_
    obtain ⟨⟨u₁, u₂⟩, rfl⟩ := (appendStab (t + k) 1).surjective u
    refine (stabilize_apply H' 1 x v b (appendStab (t + k) 1 (u₁, u₂))).trans
      (Eq.trans ?_ (stabilize_apply G' 1 x v b (appendStab (t + k) 1 (u₁, u₂))).symm)
    have e₁ : appendStab (t + k) 1 (u₁, u₂) ∘ Fin.castAdd 1 = u₁ := funext fun i => by
      rw [comp_apply, appendStab_eq_append, Fin.append_left]
    rw [e₁]
    have k' : (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from H'.toFun x) (v, b, u₁) =
        (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from G'.toFun x) (v, b, u₁) :=
      ih u₁
    exact congrArg (fun y : (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) =>
      (y.1, y.2.1, Fin.append y.2.2 (appendStab (t + k) 1 (u₁, u₂) ∘ Fin.natAdd (t + k)))) k'

theorem halfPath_appendStab (s k i : ℕ) (hi : i < k) (τ : unitInterval) (c₀ : Fin s → ℝ)
    (c₁ : Fin k → ℝ) :
    halfPath (⟨s + i, Nat.add_lt_add_left hi s⟩ : Fin (s + k)) τ (appendStab s k (c₀, c₁)) =
      appendStab s k (c₀, halfPath (⟨i, hi⟩ : Fin k) τ c₁) := by
  funext j
  rw [halfPath_apply, appendStab_eq_append, appendStab_eq_append]
  induction j using Fin.addCases with
  | left j =>
    have h : Fin.castAdd k j ≠ (⟨s + i, Nat.add_lt_add_left hi s⟩ : Fin (s + k)) := fun h => by
      have := Fin.val_eq_of_eq h
      rw [Fin.val_castAdd] at this
      have := j.2
      dsimp only at *
      omega
    rw [ite_eq_right h, one_mul, Fin.append_left, Fin.append_left]
  | right j =>
    rw [Fin.append_right, Fin.append_right]
    dsimp only
    rw [halfPath_apply]
    have h : (Fin.natAdd s j = (⟨s + i, Nat.add_lt_add_left hi s⟩ : Fin (s + k))) ↔
        j = ⟨i, hi⟩ := by
      rw [Fin.ext_iff, Fin.ext_iff, Fin.val_natAdd]
      exact Nat.add_left_cancel_iff
    simp only [h]

theorem shiftMap_outMap_halfPath {X : Type v} [TopologicalSpace X] {ξ η : ProjectionBundle X}
    {fold : C(X, X)} {N s t : ℕ} (T : TransportData ξ η fold s t)
    {V : CompactManifold.{u} (manifoldModel (N + 1))} (f : C(V, X)) (k i : ℕ) (hi : i < k)
    (τ : unitInterval) (G : StableFraming (manifoldModel (N + 1)) (ξ.pullback f) (s + k))
    (frame : V → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)) (x : V)
    (v : Fin (N + 1) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (t + k) → ℝ) :
    (T.stabilize k).shiftMap f
        (G.outMap (halfPath (⟨s + i, Nat.add_lt_add_left hi s⟩ : Fin (s + k)) τ)) frame x
        (v, b, u) =
      (let y := (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
        (T.stabilize k).shiftMap f G frame x) (v, b, u)
      (y.1, y.2.1, halfPath (⟨t + i, Nat.add_lt_add_left hi t⟩ : Fin (t + k)) τ y.2.2)) := by
  set q := (T.stabilize k).inverse (f x) ((T.stabilize k).shift (f x) b, u) with hq
  set z := (show ((Fin (N + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin (s + k) → ℝ)) →L[ℝ]
      (Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + k) → ℝ) from G.toFun x) (v, q.1, q.2)
    with hz
  have r : (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
      (T.stabilize k).shiftMap f G frame x) (v, b, u) =
      (frame x z.1, T.rankCast ((T.stabilize k).regroup z.2).1,
        ((T.stabilize k).regroup z.2).2) := rfl
  have l : (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from
      (T.stabilize k).shiftMap f
        (G.outMap (halfPath (⟨s + i, Nat.add_lt_add_left hi s⟩ : Fin (s + k)) τ)) frame x)
        (v, b, u) =
      (let w := (z.2.1, halfPath (⟨s + i, Nat.add_lt_add_left hi s⟩ : Fin (s + k)) τ z.2.2)
      (frame x z.1, T.rankCast ((T.stabilize k).regroup w).1,
        ((T.stabilize k).regroup w).2)) := rfl
  refine l.trans (Eq.trans ?_ (congrArg (fun y : (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) ×
    (Fin (t + k) → ℝ) => (y.1, y.2.1,
      halfPath (⟨t + i, Nat.add_lt_add_left hi t⟩ : Fin (t + k)) τ y.2.2)) r).symm)
  obtain ⟨⟨c₀, c₁⟩, e⟩ := (appendStab s k).surjective z.2.2
  dsimp only
  have h₁ : (T.stabilize k).regroup (z.2.1, z.2.2) = ((T.regroup (z.2.1, c₀)).1,
      appendStab t k ((T.regroup (z.2.1, c₀)).2, c₁)) := by
    rw [← e]
    exact T.stabilize_regroup k _ _ _
  have h₂ : (T.stabilize k).regroup (z.2.1,
      halfPath (⟨s + i, Nat.add_lt_add_left hi s⟩ : Fin (s + k)) τ z.2.2) =
      ((T.regroup (z.2.1, c₀)).1,
        appendStab t k ((T.regroup (z.2.1, c₀)).2, halfPath (⟨i, hi⟩ : Fin k) τ c₁)) := by
    rw [← e, halfPath_appendStab]
    exact T.stabilize_regroup k _ _ _
  have h₃ := halfPath_appendStab t k i hi τ (T.regroup (z.2.1, c₀)).2 c₁
  exact (congrArg (fun y : (Fin T.coefficient.rank → ℝ) × (Fin (t + k) → ℝ) =>
      (frame x z.1, T.rankCast y.1, y.2)) h₂).trans
    (Eq.trans (congrArg (fun y : Fin (t + k) → ℝ =>
      (frame x z.1, T.rankCast (T.regroup (z.2.1, c₀)).1, y)) h₃.symm)
      (congrArg (fun y : (Fin T.coefficient.rank → ℝ) × (Fin (t + k) → ℝ) =>
        (frame x z.1, T.rankCast y.1,
          halfPath (⟨t + i, Nat.add_lt_add_left hi t⟩ : Fin (t + k)) τ y.2)) h₁).symm)

end Novikov.WallSurgery.Tori
