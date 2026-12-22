module

public import Novikov.WallSurgery.Tori.AlignData
public import Novikov.WallSurgery.Tori.AlignChoice

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (StableFraming appendStab)

variable {k n : ℕ} {y y' y'' : StructureRep k n}

theorem Cobordism.exists_aligned_of_faces {c : Cobordism y y'} {c' : Cobordism y' y''}
    (m : c.Marking) (m' : c'.Marking)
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
          c.data.1.triv (c.data.2.map (κ (q, 0))) w, u)) :
    ∃ (η : Coefficient (k + 1) n (equatorBand k)) (s : ℕ)
      (F : StableFraming (manifoldModel (k + 1 + n)) (η.bundle.pullback c.data.2.map) s)
      (F' : StableFraming (manifoldModel (k + 1 + n)) (η.reflect.bundle.pullback c'.data.2.map) s),
      StructureStandard c.data.2.collar η F 1 ∧
      StructureStandard c'.data.2.collar η.reflect F' (-1) ∧
      Nonempty (FramingIso c.data.2.framing F) ∧ Nonempty (FramingIso c'.data.2.framing F') ∧
      ∀ (q : y'.manifold) (a : TangentSpace (manifoldModel (k + n)) q) (r : ℝ) w u,
        let du : Fin (k + 1 + n) → ℝ :=
          mfderiv (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) (fun p => κ (p, 0)) q a
        let dl : Fin (k + 1 + n) → ℝ :=
          mfderiv (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) (fun p => κ' (p, 0)) q a
        let ν : Fin (k + 1 + n) → ℝ := m.faceNormal κ q
        let ν' : Fin (k + 1 + n) → ℝ := m'.reverse.faceNormal κ' q
        let z := F.toFun (κ (q, 0)) (du - r • ν, w, u)
        F'.toFun (κ' (q, 0)) (dl + r • ν', w, u) =
          (faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) z.1, z.2.1, z.2.2) := by
  obtain ⟨split, θ, ι, Λ, γa, γb, hsplit, hθ, hθ₁, hΛ, hγab, hγba, hγ0, hγ1⟩ :=
    exists_frameChoice (k + 1 + n) c.data.1.bundle.rank c'.data.1.bundle.rank c.data.2.stab
      c'.data.2.stab (c.data.2.stab + ((k + 1 + n) + (c'.data.1.bundle.rank + c'.data.2.stab)))
      ((k + 1 + n) + (c.data.1.bundle.rank + c.data.2.stab)) (by omega) rfl rfl (by omega)
  obtain ⟨Ψ, u, w, huw, hwu, hu0, hcol, hface⟩ :=
    exists_alignFraming hκ hκ' hfaces split θ ι hθ hθ₁
  obtain ⟨F₀, hF₀⟩ := exists_pullFraming c'.data.2 c.data.1.reflect.bundle
    (stabProj c'.data.1.bundle.proj ((Fin c'.data.2.stab → ℝ) ×
      (Fin ((k + 1 + n) + (c.data.1.bundle.rank + c.data.2.stab)) → ℝ)))
    (stabProj c.data.1.reflect.bundle.proj
      (Fin (c.data.2.stab + ((k + 1 + n) + (c'.data.1.bundle.rank + c'.data.2.stab))) → ℝ))
    (fun _ _ => rfl) (fun _ _ => rfl) Ψ Λ
  have hev1 : Continuous fun z : c'.data.2.manifold × ((Fin (k + 1 + n) → ℝ) ×
      (Fin c.data.1.bundle.rank → ℝ) × (Fin (c.data.2.stab + ((k + 1 + n) +
        (c'.data.1.bundle.rank + c'.data.2.stab))) → ℝ)) => u (1, z.1) z.2 :=
    (u.continuous.comp (continuous_const.prodMk continuous_fst)).clm_apply continuous_snd
  obtain ⟨F', hF'⟩ : ∃ F' : StableFraming (manifoldModel (k + 1 + n))
      (c.data.1.reflect.bundle.pullback c'.data.2.map)
      (c.data.2.stab + ((k + 1 + n) + (c'.data.1.bundle.rank + c'.data.2.stab))),
      ∀ p t w' e, F'.toFun p (t, w', e) = u (1, p) (F₀.toFun p (t, w', e)) :=
    ⟨{ toFun := fun p => (u (1, p)).comp (F₀.toFun p)
       continuous := hev1.comp (((FiberBundle.continuous_proj _ _).comp continuous_fst).prodMk
         F₀.continuous)
       apply_proj := fun p v w' e => congrArg (u (1, p)) (F₀.apply_proj p v w' e)
       bijOn := fun p => by
         have h : Bijective (u (1, p)) :=
           ⟨LeftInverse.injective (hwu (1, p)), RightInverse.surjective (huw (1, p))⟩
         exact h.bijOn_univ.comp (F₀.bijOn p) }, fun _ _ _ _ => rfl⟩
  have hF'v : ∀ p t w' e, F'.toFun p (t, w', e) = u (1, p)
      (Λ (c'.data.2.framing.toFun p (t, (Ψ.inv (c'.data.2.map p) (w', e)).1,
        (Ψ.inv (c'.data.2.map p) (w', e)).2.1), (Ψ.inv (c'.data.2.map p) (w', e)).2.2)) :=
    fun p t w' e => (hF' p t w' e).trans (congrArg (u (1, p)) (hF₀ p t w' e))
  obtain ⟨F, hF⟩ : ∃ F : StableFraming (manifoldModel (k + 1 + n))
      (c.data.1.bundle.pullback c.data.2.map)
      (c.data.2.stab + ((k + 1 + n) + (c'.data.1.bundle.rank + c'.data.2.stab))),
      F = c.data.2.framing.stabilize ((k + 1 + n) + (c'.data.1.bundle.rank + c'.data.2.stab)) :=
    ⟨_, rfl⟩
  have hsplit' : ∀ p, split.symm p = appendStab _ _ p := fun p => hsplit p
  have hFv : ∀ p (t : Fin (k + 1 + n) → ℝ) w' e, F.toFun p (t, w', e) =
      ((c.data.2.framing.toFun p (t, w', (split e).1)).1,
        (c.data.2.framing.toFun p (t, w', (split e).1)).2.1,
        split.symm ((c.data.2.framing.toFun p (t, w', (split e).1)).2.2, (split e).2)) := by
    intro p t w' e
    have h₁ : split e = (appendStab c.data.2.stab
        ((k + 1 + n) + (c'.data.1.bundle.rank + c'.data.2.stab))).symm e := by
      apply split.symm.injective
      rw [split.symm_apply_apply, hsplit', ContinuousLinearEquiv.apply_symm_apply]
    rw [hF, h₁, hsplit']
    rfl
  refine ⟨c.data.1, _, F, F', ?_, ?_, ?_, ?_, ?_⟩
  · intro b₀ hb₀ _ v w' e
    refine (hFv _ _ _ _).trans ?_
    erw [c.data.2.framing_collar b₀ hb₀ v w' (split e).1]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change split.symm ((split e).1, (split e).2) = e
    rw [Prod.mk.eta, split.symm_apply_apply]
  · intro b₀ hb₀ hb₁ v w' e
    refine (hF'v _ _ _ _).trans ?_
    rw [hΛ]
    exact hcol b₀ hb₀ hb₁ v w' e
  · exact ⟨{ extra := (k + 1 + n) + (c'.data.1.bundle.rank + c'.data.2.stab)
             middle := F
             homotopic := by
               rw [← hF]
               exact ⟨fun _ => F, rfl, rfl, F.continuous.comp continuous_snd⟩
             rank_add := rfl
             bundleMap := ContinuousMap.const _ (ContinuousLinearMap.id ℝ _)
             bijOn_bundleMap := fun _ => bijOn_id _
             framing_bundleMap := fun q v w' e => ⟨rfl, rfl⟩ }⟩
  · exact exists_framingIso_of_path c'.data.2 c.data.1.reflect.bundle
      (stabProj c'.data.1.bundle.proj ((Fin c'.data.2.stab → ℝ) ×
        (Fin ((k + 1 + n) + (c.data.1.bundle.rank + c.data.2.stab)) → ℝ)))
      (stabProj c.data.1.reflect.bundle.proj
        (Fin (c.data.2.stab + ((k + 1 + n) + (c'.data.1.bundle.rank + c'.data.2.stab))) → ℝ))
      (fun _ _ => rfl) (fun _ _ => rfl) Ψ Λ (by
        change c'.data.1.bundle.rank + (c'.data.2.stab + ((k + 1 + n) +
          (c.data.1.bundle.rank + c.data.2.stab))) = c.data.1.bundle.rank + _
        omega) F' u w huw hwu hu0 γa γb hγab hγba hγ0 hγ1 hF'v
  · intro q a₀ rr w' e du dl ν ν' z
    have h₁ : faceDeriv κ q (a₀, -rr) = du - rr • ν := by
      rw [hκ.faceDeriv_eq]
      change du + (-rr) • ν = du - rr • ν
      rw [neg_smul, ← sub_eq_add_neg]
    have h₂ : faceDeriv (c := c'.reverse) κ' q (a₀, rr) = dl + rr • ν' := by
      rw [hκ'.faceDeriv_eq]
      rfl
    change F'.toFun (κ' (q, 0)) (dl + rr • ν', w', e) = _
    rw [← h₂]
    refine (hF'v _ _ _ _).trans ?_
    rw [hΛ]
    refine (hface q (a₀, rr) w' e).trans ?_
    rw [h₁]
    have h₃ : z = ((c.data.2.framing.toFun (κ (q, 0)) (du - rr • ν, w', (split e).1)).1,
        (c.data.2.framing.toFun (κ (q, 0)) (du - rr • ν, w', (split e).1)).2.1,
        split.symm ((c.data.2.framing.toFun (κ (q, 0)) (du - rr • ν, w', (split e).1)).2.2,
          (split e).2)) := hFv _ _ _ _
    rw [h₃]

end Novikov.WallSurgery.Tori
