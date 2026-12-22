module

public import Novikov.WallSurgery.Tori.AlignIso
public import Novikov.WallSurgery.Tori.AlignFormulas

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab)

variable {k n : ℕ} {y y' y'' : StructureRep k n}

theorem exists_alignExtension {c : Cobordism y y'} {c' : Cobordism y' y''}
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
    (θ : (Fin σ → ℝ) ≃L[ℝ] ((Fin (k + 1 + n) → ℝ) × (Fin c'.data.1.bundle.rank → ℝ) ×
      (Fin c'.data.2.stab → ℝ)) × (Fin c.data.2.stab → ℝ))
    (ι : (Fin extra → ℝ) ≃L[ℝ] (Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) ×
      (Fin c.data.2.stab → ℝ)) :
    ∃ (Ψ : PIso (stabProj c'.data.1.bundle.proj ((Fin c'.data.2.stab → ℝ) × (Fin extra → ℝ)))
        (stabProj c.data.1.reflect.bundle.proj (Fin σ → ℝ)))
      (u w : C(unitInterval × c'.data.2.manifold,
        ((Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) × (Fin σ → ℝ)) →L[ℝ]
          (Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) × (Fin σ → ℝ))),
      (∀ p z, u p (w p z) = z) ∧ (∀ p z, w p (u p z) = z) ∧ (∀ x z, u (0, x) z = z) ∧
      (∀ b₀ : collarDomain (k + 1) n (equatorBand k), (b₀.1.2.2 : ℝ) ≤ 1 / 2 →
        (-1 : ℝ) * (b₀.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ≤
          Real.sin (Real.pi / 16) →
        (∀ z₀, u (1, c'.data.2.collar.toFun b₀) z₀ = z₀) ∧
        ∃ (A : Frame (Fin (k + 1 + n) → ℝ) (Fin c'.data.1.bundle.amb → ℝ)
            (Fin c'.data.2.stab → ℝ) ((Fin (k + 1 + n) → ℝ) × (Fin c'.data.1.bundle.rank → ℝ) ×
              (Fin c'.data.2.stab → ℝ)))
          (B : Frame (Fin (k + 1 + n) → ℝ) (Fin c.data.1.bundle.amb → ℝ)
            (Fin c.data.2.stab → ℝ) ((Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) ×
              (Fin c.data.2.stab → ℝ))),
          (∀ t v u', A.toFun (t, v, u') =
            (t, c'.data.1.triv (c'.data.2.map (c'.data.2.collar.toFun b₀)) v, u')) ∧
          (∀ t w' u', B.toFun (t, w', u') =
            (t, c.data.1.reflect.triv (c'.data.2.map (c'.data.2.collar.toFun b₀)) w', u')) ∧
          Ψ.inv (c'.data.2.map (c'.data.2.collar.toFun b₀)) = A.swInv B θ ι) ∧
      ∀ q : y'.manifold, ∃ (A : Frame (FaceModel k n) (Fin c'.data.1.bundle.amb → ℝ)
            (Fin c'.data.2.stab → ℝ) ((Fin (k + 1 + n) → ℝ) × (Fin c'.data.1.bundle.rank → ℝ) ×
              (Fin c'.data.2.stab → ℝ)))
          (B : Frame (FaceModel k n) (Fin c.data.1.bundle.amb → ℝ)
            (Fin c.data.2.stab → ℝ) ((Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) ×
              (Fin c.data.2.stab → ℝ))),
          (∀ t v u', A.toFun (t, v, u') =
            c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, v, u')) ∧
          (∀ t w' u', B.toFun (t, w', u') =
            (faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k))
                (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w', u')).1,
              (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w', u')).2)) ∧
          ∀ t w' e, u (1, κ' (q, 0))
              ((Frame.idFrame (Fin (k + 1 + n) → ℝ) (Fin c'.data.1.bundle.rank → ℝ)
                  (Fin c'.data.2.stab → ℝ)).rotInv
                (Frame.idFrame (Fin (k + 1 + n) → ℝ) (Fin c.data.1.bundle.rank → ℝ)
                  (Fin c.data.2.stab → ℝ)) θ ι 0
                (A.ast (t, Ψ.inv (c'.data.2.map (κ' (q, 0))) (w', e)))) =
            (Frame.idFrame (Fin (k + 1 + n) → ℝ) (Fin c'.data.1.bundle.rank → ℝ)
                (Fin c'.data.2.stab → ℝ)).rotInv
              (Frame.idFrame (Fin (k + 1 + n) → ℝ) (Fin c.data.1.bundle.rank → ℝ)
                (Fin c.data.2.stab → ℝ)) θ ι (Real.pi / 2)
              (A.rot B θ ι (Real.pi / 2) (t, w', e)) := by
  obtain ⟨f, Af, Bf, As, Bs, Ψ, hh, hf, hAf, hP₁f, hBf, hchart, hAs, hBs, hΨτ, hh0, hh1, hhY,
    hstd⟩ := exists_alignIso hκ hκ' hfaces θ ι
  have hstd' : ∀ q ∈ {q : y'.manifold | 7 / 8 ≤ ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖},
      ∀ (s : ℝ) c₀, (Af q).rot (Bf q) θ ι s ((Af q).rotInv (Bf q) θ ι 0 c₀) =
        (Frame.idFrame (Fin (k + 1 + n) → ℝ) (Fin c'.data.1.bundle.rank → ℝ)
          (Fin c'.data.2.stab → ℝ)).rot
          (Frame.idFrame (Fin (k + 1 + n) → ℝ) (Fin c.data.1.bundle.rank → ℝ)
            (Fin c.data.2.stab → ℝ)) θ ι s
          ((Frame.idFrame (Fin (k + 1 + n) → ℝ) (Fin c'.data.1.bundle.rank → ℝ)
            (Fin c'.data.2.stab → ℝ)).rotInv
            (Frame.idFrame (Fin (k + 1 + n) → ℝ) (Fin c.data.1.bundle.rank → ℝ)
              (Fin c.data.2.stab → ℝ)) θ ι 0 c₀) := by
    exact fun q hq s c₀ => Frame.rot_rotInv_of_exists θ ι (Af q) (Bf q) (c'.data.1.triv (f q))
      (c.data.1.triv (targetReflection k n (f q))) (hstd q hq) s c₀
  have hic : Continuous fun q => κ' (q, 0) := hκ'.continuous.comp (Continuous.prodMk_left 0)
  obtain ⟨i, hi⟩ : ∃ i : C(y'.manifold, c'.data.2.manifold), ∀ q, i q = κ' (q, 0) :=
    ⟨⟨fun q => κ' (q, 0), hic⟩, fun _ => rfl⟩
  have hiinj : Injective i := fun a b hab => by
    rw [hi, hi] at hab
    exact m'.isSmoothEmbedding_lower.isEmbedding.injective
      ((hκ'.zero a).symm.trans (hab.trans (hκ'.zero b)))
  obtain ⟨Col, hCol⟩ : ∃ Col : Set c'.data.2.manifold, Col = closure (c'.data.2.collar.toFun ''
      {b | (b.1.2.2 : ℝ) ≤ 1 / 2 ∧
        (-1 : ℝ) * (b.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ≤
          Real.sin (Real.pi / 16)}) := ⟨_, rfl⟩
  have hColc : IsClosed Col := by
    rw [hCol]
    exact isClosed_closure
  have hColW : ∀ p ∈ Col, c'.data.2.map p ∈ alignRegion k n := by
    intro p hp
    rw [hCol] at hp
    exact mem_alignRegion_of_mem_collar c'.data.2 hp
  have hover : ∀ q, i q ∈ Col →
      q ∈ {q : y'.manifold | 7 / 8 ≤ ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖} := by
    intro q hq
    have h₁ := hColW _ hq
    rw [hi, ← hf] at h₁
    refine seven_eighths_le_of_mem_alignRegion ?_ h₁
    rw [hf, show κ' (q, 0) = m'.lower q from hκ'.zero q]
    exact (m'.map_lower q).1
  obtain ⟨u, w, huw, hwu, hu0, hui, huC⟩ := exists_extended_alpha Af Bf
    (Frame.idFrame (Fin (k + 1 + n) → ℝ) (Fin c'.data.1.bundle.rank → ℝ)
      (Fin c'.data.2.stab → ℝ))
    (Frame.idFrame (Fin (k + 1 + n) → ℝ) (Fin c.data.1.bundle.rank → ℝ)
      (Fin c.data.2.stab → ℝ)) θ ι rfl
    ((stabProj c'.data.1.bundle.proj ((Fin c'.data.2.stab → ℝ) × (Fin extra → ℝ))).comp f)
    ((stabProj c.data.1.reflect.bundle.proj (Fin σ → ℝ)).comp f) hP₁f hh hh1
    {q : y'.manifold | 7 / 8 ≤ ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖}
    (fun s q hq => hhY q hq s) hstd' hchart i hiinj Col hColc hover
  refine ⟨Ψ, u, w, huw, hwu, hu0, fun b₀ hb₀ hb₁ => ?_, fun q =>
    ⟨Af q, Bf q, fun t v u' => hAf q t v u', fun t w' u' => hBf q t w' u', fun t w' e => ?_⟩⟩
  · have hpC : c'.data.2.collar.toFun b₀ ∈ Col := by
      rw [hCol]
      exact subset_closure ⟨b₀, ⟨hb₀, hb₁⟩, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : alignRegion k n,
        (z : Target (k + 1) n) = c'.data.2.map (c'.data.2.collar.toFun b₀) :=
      ⟨⟨_, hColW _ hpC⟩, rfl⟩
    refine ⟨huC _ hpC, As z, Bs z, ?_⟩
    rw [← hz]
    exact ⟨hAs z, hBs z, hΨτ z⟩
  · have hp0 : Ψ.inv (c'.data.2.map (κ' (q, 0))) (w', e) = hh.inv (0, q) (w', e) := by
      rw [← hf, hh.inv_unique Ψ (x := (0, q)) (y := f q) rfl rfl (hh0 q)]
    rw [hp0, ← hi q]
    exact hui q t w' e

end Novikov.WallSurgery.Tori
