module

public import Novikov.WallSurgery.Tori.AlignExt
public import Novikov.WallSurgery.Tori.AlignFormulas

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab)

variable {k n : ℕ} {y y' y'' : StructureRep k n}

theorem exists_alignFraming {c : Cobordism y y'} {c' : Cobordism y' y''}
    {m : c.Marking} {m' : c'.Marking}
    {κ : y'.manifold × unitInterval → c.data.2.manifold} (hκ : m.IsFaceCollar κ)
    {κ' : y'.manifold × unitInterval → c'.data.2.manifold} (hκ' : m'.reverse.IsFaceCollar κ')
    (hfaces : ∀ q : y'.manifold, 7 / 8 ≤ ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ →
      ∀ (t : FaceModel k n) (v : Fin c'.data.1.bundle.amb → ℝ) (w : Fin c.data.1.bundle.amb → ℝ)
        (u' : Fin c'.data.2.stab → ℝ) (u : Fin c.data.2.stab → ℝ),
      c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, v, u') =
        ((c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, 0, 0)).1,
          c'.data.1.triv (c'.data.2.map (κ' (q, 0))) v, u') ∧
      (faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k))
          (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w, u)).1,
        (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w, u)).2) =
        ((c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, 0, 0)).1,
          c.data.1.triv (c.data.2.map (κ (q, 0))) w, u))
    {σ extra : ℕ}
    (split : (Fin σ → ℝ) ≃L[ℝ] (Fin c.data.2.stab → ℝ) ×
      (Fin ((k + 1 + n) + (c'.data.1.bundle.rank + c'.data.2.stab)) → ℝ))
    (θ : (Fin σ → ℝ) ≃L[ℝ] ((Fin (k + 1 + n) → ℝ) × (Fin c'.data.1.bundle.rank → ℝ) ×
      (Fin c'.data.2.stab → ℝ)) × (Fin c.data.2.stab → ℝ))
    (ι : (Fin extra → ℝ) ≃L[ℝ] (Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) ×
      (Fin c.data.2.stab → ℝ))
    (hθ : ∀ e, (θ e).2 = (split e).1)
    (hθ₁ : ∀ e e', (split e).2 = (split e').2 → (θ e).1 = (θ e').1) :
    ∃ (Ψ : PIso (stabProj c'.data.1.bundle.proj ((Fin c'.data.2.stab → ℝ) × (Fin extra → ℝ)))
        (stabProj c.data.1.reflect.bundle.proj (Fin σ → ℝ)))
      (u w : C(unitInterval × c'.data.2.manifold,
        ((Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) × (Fin σ → ℝ)) →L[ℝ]
          (Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) × (Fin σ → ℝ))),
      (∀ p z, u p (w p z) = z) ∧ (∀ p z, w p (u p z) = z) ∧ (∀ x z, u (0, x) z = z) ∧
      (∀ b₀ : collarDomain (k + 1) n (equatorBand k), (b₀.1.2.2 : ℝ) ≤ 1 / 2 →
        (-1 : ℝ) * (b₀.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ≤
          Real.sin (Real.pi / 16) → ∀ v w' e,
        u (1, c'.data.2.collar.toFun b₀)
          ((Frame.idFrame (Fin (k + 1 + n) → ℝ) (Fin c'.data.1.bundle.rank → ℝ)
              (Fin c'.data.2.stab → ℝ)).rotInv
            (Frame.idFrame (Fin (k + 1 + n) → ℝ) (Fin c.data.1.bundle.rank → ℝ)
              (Fin c.data.2.stab → ℝ)) θ ι 0
            (c'.data.2.framing.toFun (c'.data.2.collar.toFun b₀)
              (mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n))
                  c'.data.2.collar.toFun b₀ v,
                (Ψ.inv (c'.data.2.map (c'.data.2.collar.toFun b₀)) (w', e)).1,
                (Ψ.inv (c'.data.2.map (c'.data.2.collar.toFun b₀)) (w', e)).2.1),
              (Ψ.inv (c'.data.2.map (c'.data.2.collar.toFun b₀)) (w', e)).2.2)) =
          (appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
              𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord b₀ v),
            c.data.1.reflect.triv (c'.data.2.map (c'.data.2.collar.toFun b₀)) w', e)) ∧
      ∀ (q : y'.manifold) (t : FaceModel k n) w' e,
        u (1, κ' (q, 0))
          ((Frame.idFrame (Fin (k + 1 + n) → ℝ) (Fin c'.data.1.bundle.rank → ℝ)
              (Fin c'.data.2.stab → ℝ)).rotInv
            (Frame.idFrame (Fin (k + 1 + n) → ℝ) (Fin c.data.1.bundle.rank → ℝ)
              (Fin c.data.2.stab → ℝ)) θ ι 0
            (c'.data.2.framing.toFun (κ' (q, 0))
              (faceDeriv (c := c'.reverse) κ' q t,
                (Ψ.inv (c'.data.2.map (κ' (q, 0))) (w', e)).1,
                (Ψ.inv (c'.data.2.map (κ' (q, 0))) (w', e)).2.1),
              (Ψ.inv (c'.data.2.map (κ' (q, 0))) (w', e)).2.2)) =
          (faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k))
              (c.data.2.framing.toFun (κ (q, 0))
                (faceDeriv κ q (t.1, -t.2), w', (split e).1)).1,
            (c.data.2.framing.toFun (κ (q, 0))
              (faceDeriv κ q (t.1, -t.2), w', (split e).1)).2.1,
            split.symm ((c.data.2.framing.toFun (κ (q, 0))
              (faceDeriv κ q (t.1, -t.2), w', (split e).1)).2.2, (split e).2)) := by
  obtain ⟨Ψ, u, w, huw, hwu, hu0, hcol, hface⟩ := exists_alignExtension hκ hκ' hfaces θ ι
  refine ⟨Ψ, u, w, huw, hwu, hu0, fun b₀ hb₀ hb₁ v w' e => ?_, fun q t w' e => ?_⟩
  · obtain ⟨huC, A, B, hA, hB, hΨ⟩ := hcol b₀ hb₀ hb₁
    refine Frame.apply_collar θ ι A B _ _ hA hB
      (u (1, c'.data.2.collar.toFun b₀)) huC
      (show ((Fin (k + 1 + n) → ℝ) × (Fin c'.data.1.bundle.amb → ℝ) ×
          (Fin c'.data.2.stab → ℝ)) →L[ℝ] (Fin (k + 1 + n) → ℝ) ×
            (Fin c'.data.1.bundle.rank → ℝ) × (Fin c'.data.2.stab → ℝ) from
        c'.data.2.framing.toFun (c'.data.2.collar.toFun b₀)) _ _
      (fun v₁ u₁ => c'.data.2.framing_collar b₀ hb₀ v v₁ u₁) _ hΨ w' e
  · obtain ⟨A, B, hA, hB, hα⟩ := hface q
    exact Frame.apply_face θ ι A B split (ContinuousLinearEquiv.refl ℝ _) hθ hθ₁
      (u (1, κ' (q, 0))) (Ψ.inv (c'.data.2.map (κ' (q, 0)))) t w' e (hα t w' e)
      (show ((Fin (k + 1 + n) → ℝ) × (Fin c'.data.1.bundle.amb → ℝ) ×
          (Fin c'.data.2.stab → ℝ)) →L[ℝ] (Fin (k + 1 + n) → ℝ) ×
            (Fin c'.data.1.bundle.rank → ℝ) × (Fin c'.data.2.stab → ℝ) from
        c'.data.2.framing.toFun (κ' (q, 0)))
      (faceDeriv (c := c'.reverse) κ' q t) (fun v u' => (hA t v u').symm) _ (hB t w' _)

end Novikov.WallSurgery.Tori
