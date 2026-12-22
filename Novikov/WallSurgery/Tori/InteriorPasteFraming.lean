module

public import Novikov.WallSurgery.Tori.InteriorSurgery
public import Novikov.WallSurgery.Tori.FramingSteps

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

open SmoothCobordism (CompactManifold closedModel cobordismModel SurgeryTube Surgery HandleSphere
  handlePoint rimPoint)

universe u v

theorem NormalSurgery.exists_extendedFraming {X : Type v} [TopologicalSpace X]
    {ξ : ProjectionBundle X} {N : ℕ} {P P₁ : NormalMap.{u} ξ (N + 1)} {q : ℕ}
    (S : NormalSurgery P P₁ q)
    (j₀ : ℕ) (hj : P.stab + j₀ = S.bordism.stab)
    (hprod : ∀ a : S.trace.tube.complement,
      (∀ s v, a.1.1 = S.tube.toFun (s, v) → 2 ≤ modelRadius (clampBack a.1.2) v) →
        S.bordism.map (S.trace.handle.old a) = P.map a.1.1 ∧
          Represents (cobordismModel (N + 1)) (cobordismModel (N + 1)) S.trace.handle.old a
            (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.amb → ℝ) ×
                (Fin S.bordism.stab → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
                (Fin ξ.rank → ℝ) × (Fin S.bordism.stab → ℝ) from
              S.bordism.framing.toFun (S.trace.handle.old a))
            (cylinderFrame (η := ξ.pullback P.map) (hj ▸ P.framing.stabilize j₀) a.1))
    (hin : ∀ (x : P.manifold)
      (hx : (show (cylinder P.manifold).carrier from (x, 0)) ∈
        S.trace.tube.complement),
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from S.bordism.inward x) =
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) S.trace.handle.old ⟨_, hx⟩
          (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 0)))
    (hout : ∀ a : S.tube.complement, a.1 ∉ range S.tube.toFun →
      ∀ hx : (show (cylinder P.manifold).carrier from (a.1, 1)) ∈
        S.trace.tube.complement,
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          S.bordism.inward' (S.surgery.old a)) =
        (-(1 / 2) : ℝ) • (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) S.trace.handle.old ⟨_, hx⟩
            (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitTau 1))))
    (e : ℕ) (M : StableFraming (manifoldModel (N + 1)) (ξ.pullback P.map) (P.stab + e))
    (H : (P.framing.stabilize e).Homotopic M) :
    ∃ (m : ℕ) (_ : S.extra ≤ m)
      (M₁ : StableFraming (manifoldModel (N + 1)) (ξ.pullback P₁.map) (P.stab + e + m))
      (K : StableFraming (cobordismModel (N + 1)) (ξ.pullback S.bordism.map) (P.stab + e + j₀)),
      (P₁.framing.stabilize e).StablyHomotopic M₁ ∧
      (∀ a : S.tube.complement, a.1 ∉ range S.tube.toFun →
        ∀ (v : Fin (N + 1) → ℝ) (w : Fin ξ.amb → ℝ) (c : Fin (P.stab + e + m) → ℝ),
          (show ((Fin (N + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin (P.stab + e + m) → ℝ))
              →L[ℝ] (Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (P.stab + e + m) → ℝ) from
            M₁.toFun (S.surgery.old a))
            (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) S.surgery.old a v, w, c) =
          (show ((Fin (N + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin (P.stab + e + m) → ℝ))
              →L[ℝ] (Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (P.stab + e + m) → ℝ) from
            (M.stabilize m).toFun a.1) (v, w, c)) ∧
      (∀ a : S.trace.tube.complement, a.1.1 ∉ range S.tube.toFun →
          Represents (cobordismModel (N + 1)) (cobordismModel (N + 1)) S.trace.handle.old a
            (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.amb → ℝ) ×
                (Fin (P.stab + e + j₀) → ℝ)) →L[ℝ]
                ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) ×
                (Fin (P.stab + e + j₀) → ℝ) from K.toFun (S.trace.handle.old a))
            (cylinderFrame (η := ξ.pullback P.map) (M.stabilize j₀) a.1)) ∧
      (∃ F : StableFraming (manifoldModel (N + 1)) (ξ.pullback P.map) (P.stab + e + j₀ + 1),
        IsBoundaryRestriction (ψ := S.bordism.map) K S.total.lower S.bordism.inward F ∧
          ∃ (n : ℕ) (h₁ : P.stab + e ≤ n) (h₂ : P.stab + e + j₀ + 1 ≤ n),
            StableFraming.HomotopicAlong (M.extendTo n h₁) (F.extendTo n h₂)
              (range S.tube.toFun)ᶜ (fun _ => ContinuousLinearEquiv.refl ℝ (Fin n → ℝ))) ∧
      ∃ F : StableFraming (manifoldModel (N + 1)) (ξ.pullback P₁.map) (P.stab + e + j₀ + 1),
        IsBoundaryRestriction (ψ := S.bordism.map) K S.total.upper
          (fun x => -S.bordism.inward' x) F ∧
          ∃ (n : ℕ) (h₁ : P.stab + e + m ≤ n) (h₂ : P.stab + e + j₀ + 1 ≤ n),
            StableFraming.HomotopicAlong (M₁.extendTo n h₁) (F.extendTo n h₂)
              (S.surgery.old '' {a | a.1 ∉ range S.tube.toFun})
              (halfPath (⟨P.stab + e + j₀, h₂⟩ : Fin n)) := by
  classical
  let Pe : StableFraming (manifoldModel (N + 1)) (ξ.pullback P.map) (P.stab + e) :=
    P.framing.stabilize e
  have hblend : ∃ B : unitInterval × P.manifold →
      ((Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (P.stab + e) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (P.stab + e) → ℝ),
      Continuous B ∧ (∀ z, Bijective (B z)) ∧ (∀ x, B (0, x) = ContinuousLinearMap.id ℝ _) ∧
        ∀ x p, B (1, x) (Pe.toFun x p) = M.toFun x p := Pe.exists_blend M H
  obtain ⟨B, hBc, hBbij, hB0, hBM⟩ := hblend
  have ho := S.tube.isSmoothOpenEmbedding.isOpenEmbedding
  obtain ⟨lam, hlamc, hlamT, hlamO⟩ := exists_tubeExtension S.tube (X := PUnit.{1})
    (fun p => projIcc (0 : ℝ) 1 zero_le_one (‖p.2.2‖ - 2))
    (continuous_projIcc.comp ((continuous_snd.comp continuous_snd).norm.sub continuous_const))
    (1 : unitInterval) (fun U hU => ⟨3, fun _ p hp => by
      have h : projIcc (0 : ℝ) 1 zero_le_one (‖p.2‖ - 2) = 1 :=
        projIcc_of_right_le _ (by linarith)
      change projIcc (0 : ℝ) 1 zero_le_one (‖p.2‖ - 2) ∈ U
      rw [h]
      exact mem_of_mem_nhds hU⟩)
  have hlam0 : ∀ (a : HandleSphere q) v, ‖v‖ ≤ 2 → lam (PUnit.unit, S.tube.toFun (a, v)) = 0 :=
    fun a v hv => (hlamT _ _).trans (projIcc_of_le_left _ (by change ‖v‖ - 2 ≤ 0; linarith))
  have hlamv : Continuous fun x : P.manifold => lam (PUnit.unit, x) :=
    hlamc.comp (continuous_const.prodMk continuous_id)
  let mix : unitInterval × P.manifold → unitInterval := fun z =>
    ⟨(z.1 : ℝ) * (lam (PUnit.unit, z.2) : ℝ), unitInterval.mul_mem z.1.2 (lam (PUnit.unit, z.2)).2⟩
  have hmix : Continuous mix :=
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
      (hlamv.comp continuous_snd))).subtype_mk _
  let C : unitInterval × P.manifold →
      ((Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (P.stab + e) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (P.stab + e) → ℝ) :=
    fun z => B (mix z, z.2)
  have hCc : Continuous C := hBc.comp (hmix.prodMk continuous_snd)
  have hC0 : ∀ x, C (0, x) = ContinuousLinearMap.id ℝ _ := fun x => by
    have h : mix (0, x) = 0 := Subtype.ext (zero_mul _)
    change B (mix (0, x), x) = _
    rw [h, hB0]
  have hCtube : ∀ t (a : HandleSphere q) v, ‖v‖ ≤ 1 →
      C (t, S.tube.toFun (a, v)) = ContinuousLinearMap.id ℝ _ := fun t a v hv => by
    have h : mix (t, S.tube.toFun (a, v)) = 0 := Subtype.ext (by
      change (t : ℝ) * (lam (PUnit.unit, S.tube.toFun (a, v)) : ℝ) = 0
      rw [hlam0 a v (hv.trans one_le_two), Set.Icc.coe_zero, mul_zero])
    change B (mix (t, _), _) = _
    rw [h, hB0]
  obtain ⟨Ct, hCtc, hCtold, hCtoff⟩ := exists_handleExtension S.trace C hCc
    (ContinuousLinearMap.id ℝ _) hCtube
  have hCtbij : ∀ z, Bijective (Ct z) := fun ⟨t, y⟩ => by
    by_cases h : y ∈ range S.trace.handle.old
    · obtain ⟨a, rfl⟩ := h
      rw [hCtold]
      exact hBbij _
    · rw [hCtoff t y h]
      exact bijective_id
  let FC : StableFraming (manifoldModel (N + 1)) (ξ.pullback P.map) (P.stab + e) :=
    Pe.post (fun x => C (1, x)) (hCc.comp (continuous_const.prodMk continuous_id))
      (fun x => hBbij _)
  have hmix1 : ∀ x, mix (1, x) = lam (PUnit.unit, x) := fun x => Subtype.ext (one_mul _)
  have hFC : ∀ x p, FC.toFun x p = B (lam (PUnit.unit, x), x) (Pe.toFun x p) := fun x p => by
    change B (mix (1, x), x) (Pe.toFun x p) = _
    rw [hmix1]
  have hFCM : ∀ x, x ∉ range S.tube.toFun → ∀ p, FC.toFun x p = M.toFun x p := by
    intro x hx p
    rw [hFC, hlamO _ x hx, hBM]
  have hr2 : ∀ (t : unitInterval), (t : ℝ) ≤ 2 / 3 → ∀ v : EuclideanSpace ℝ (Fin (S.normalDim + 1)),
      2 ≤ modelRadius (clampBack t) v := fun t ht v => by
    rw [clampBack_of_le t ht]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖v‖])
  have hupc : Continuous S.total.upper := S.total.upper_isSmoothEmbedding.isEmbedding.continuous
  have htj : P.stab + e ≤ P.stab + e + j₀ := Nat.le_add_right _ _
  have htj' : P.stab + e ≤ P.stab + e + (j₀ + 1) := Nat.le_add_right _ _
  have hm0 : ∀ x : P.manifold,
      (show (cylinder P.manifold).carrier from (x, 0)) ∈ S.trace.tube.complement :=
    fun x => S.trace.mem_complement x 0 (by norm_num)
  have hm1 : ∀ a : S.tube.complement,
      (show (cylinder P.manifold).carrier from (a.1, 1)) ∈ S.trace.tube.complement := by
    rintro a ⟨b, hb⟩
    change S.trace.tube.toFun (b, SmoothCobordism.halfSpaceOrigin _) = (a.1, 1) at hb
    rw [S.trace.tube_apply] at hb
    exact a.2 ⟨b, congrArg Prod.fst hb⟩
  generalize S.bordism = b at hj hprod hin hout ⊢
  obtain ⟨ψ, hψl, hψu, hψs, gs, G0, ν, hν, hrl, ν', hν', ⟨F0', hF0', hF0s'⟩⟩ := b
  dsimp only at hprod hj hin hout ⊢
  subst hj
  let G1 := (G0.stabilize e).reindex (coordSwap P.stab j₀ e)
  let K := G1.post (fun y => liftLow (F := EuclideanSpace ℝ (Fin 1)) htj (Ct (1, y)))
    (continuous_liftLow htj (hCtc.comp (continuous_const.prodMk continuous_id)))
    (fun y => bijective_liftLow htj (hCtbij _))
  have hKrep : ∀ a : S.trace.tube.complement,
      (∀ s v, a.1.1 = S.tube.toFun (s, v) → 2 ≤ modelRadius (clampBack a.1.2) v) →
      ∀ (ζ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (w : Fin ξ.amb → ℝ)
        (c : Fin (P.stab + e + j₀) → ℝ),
        K.toFun (S.trace.handle.old a) (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) S.trace.handle.old a ζ, w, c) =
          cylinderFrame (η := ξ.pullback P.map) (FC.stabilize j₀) a.1 (ζ, w, c) := by
    intro a ha ζ w c
    have h₁ := insert_cylinderFrame (ψ := ψ) (φ := P.map) G0 P.framing e (S.trace.handle.old a)
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) S.trace.handle.old a ζ)
      a.1 ζ (fun w c => (hprod a ha).2 ζ w c) w c
    have hCa : Ct (1, S.trace.handle.old a) = C (1, a.1.1) := hCtold _ _
    change liftLow (F := EuclideanSpace ℝ (Fin 1)) htj (Ct (1, S.trace.handle.old a))
      (G1.toFun (S.trace.handle.old a) (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) S.trace.handle.old a ζ, w, c)) = _
    rw [hCa]
    refine (congrArg (liftLow (F := EuclideanSpace ℝ (Fin 1)) htj (C (1, a.1.1))) h₁).trans ?_
    exact liftLow_cylinderFrame Pe FC a.1 (C (1, a.1.1)) (fun _ => rfl) htj ζ w c
  have hFl : IsBoundaryRestriction (ψ := ψ) K S.total.lower ν (FC.stabilize (j₀ + 1)) :=
    S.trace.isBoundaryRestriction_lower K FC ν hm0 (fun x => hin x (hm0 x))
      (fun x => hKrep ⟨_, hm0 x⟩ (fun s v _ => hr2 0 (by norm_num) v))
  have hFu := isBoundaryRestriction_post (isBoundaryRestriction_insertStab hF0' e) htj
    (fun y => Ct (1, y)) (hCtc.comp (continuous_const.prodMk continuous_id))
    (fun y => hCtbij _) hupc
  let Cu : unitInterval × P₁.manifold →
      ((Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (P.stab + e) → ℝ)) →L[ℝ]
        (Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (P.stab + e) → ℝ) :=
    fun p => Ct (p.1, S.total.upper p.2)
  have hCuc : Continuous Cu := hCtc.comp (continuous_fst.prodMk (hupc.comp continuous_snd))
  have hCu0 : ∀ y, Cu (0, y) = ContinuousLinearMap.id ℝ _ := fun y => by
    change Ct (0, S.total.upper y) = _
    by_cases h : S.total.upper y ∈ range S.trace.handle.old
    · obtain ⟨a, ha⟩ := h
      rw [← ha, hCtold, hC0]
    · exact hCtoff _ _ h
  let Fu : StableFraming (manifoldModel (N + 1)) (ξ.pullback P₁.map) (P.stab + e + j₀ + 1) :=
    ((StableFraming.stabilize (s := P.stab + (j₀ + 1)) F0' e).reindex
      (coordSwap P.stab (j₀ + 1) e)).post
      (fun y => lowMap (Nat.le_succ_of_le htj) (Cu (1, y)))
      (continuous_lowMap _ (hCuc.comp (continuous_const.prodMk continuous_id)))
      (fun y => bijective_lowMap _ (hCtbij _))
  have hFuu : IsBoundaryRestriction (ψ := ψ) K S.total.upper (fun x => -ν' x) Fu := hFu
  have hst₁ : (P₁.framing.stabilize e).StablyHomotopic Fu :=
    P₁.framing.stablyHomotopic_insert_post F0' hF0s' e Cu hCuc (fun _ => hCtbij _) hCu0 htj'
      (continuous_lowMap _ (hCuc.comp (continuous_const.prodMk continuous_id)))
  let m : ℕ := S.extra + (j₀ + 1)
  have hn : P.stab + e + j₀ + 1 ≤ P.stab + e + m := by
    change P.stab + e + j₀ + 1 ≤ P.stab + e + (S.extra + (j₀ + 1))
    omega
  obtain ⟨hM₁st, hM₁up⟩ := Fu.exists_halfAdjust (Fin.last (P.stab + e + j₀)) hn
    (S.surgery.old '' {a | a.1 ∉ range S.tube.toFun})
  let M₁ := (Fu.outMap (scaleAt (Fin.last (P.stab + e + j₀)) 2 two_ne_zero)).extendTo
    (P.stab + e + m) hn
  have hM₁far : ∀ (a : S.tube.complement), a.1 ∉ range S.tube.toFun →
      ∀ (v : Fin (N + 1) → ℝ) (w : Fin ξ.amb → ℝ) (c : Fin (P.stab + e + m) → ℝ),
      M₁.toFun (S.surgery.old a)
        (show Fin (N + 1) → ℝ from
          mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) S.surgery.old a v, w, c) =
      (M.stabilize m).toFun a.1 (v, w, c) := by
    intro a ha v w c
    have e₁ : M.stabilize m = (M.stabilize (j₀ + 1)).extendTo (P.stab + e + m) hn := by
      rw [StableFraming.stabilize_eq_extendTo, StableFraming.stabilize_eq_extendTo,
        StableFraming.extendTo_extendTo]
    have h₁ : ∀ d : Fin (P.stab + e + j₀ + 1) → ℝ,
        (Fu.outMap (scaleAt (Fin.last (P.stab + e + j₀)) 2 two_ne_zero)).toFun (S.surgery.old a)
          (show Fin (N + 1) → ℝ from
            mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) S.surgery.old a v, w, d) =
        (M.stabilize (j₀ + 1)).toFun a.1 (v, w, d) := fun d => by
      refine (S.trace.apply_upper_old (ψ := ψ) K FC ν' Fu hFuu a hm1 (hout a ha (hm1 a))
        (hKrep ⟨_, hm1 a⟩ (fun s v h => (ha ⟨(s, v), h.symm⟩).elim)) v w d).trans ?_
      have h₂ : (FC.stabilize (j₀ + 1)).toFun a.1 = (M.stabilize (j₀ + 1)).toFun a.1 := by
        change FC.stabilizeAt (j₀ + 1) a.1 = M.stabilizeAt (j₀ + 1) a.1
        unfold StableFraming.stabilizeAt
        rw [show FC.toFun a.1 = M.toFun a.1 from ContinuousLinearMap.ext (hFCM _ ha)]
      exact DFunLike.congr_fun h₂ _
    change ((Fu.outMap (scaleAt (Fin.last (P.stab + e + j₀)) 2 two_ne_zero)).extendTo
      (P.stab + e + m) hn).toFun _ _ = _
    rw [e₁]
    erw [StableFraming.extendTo_apply, StableFraming.extendTo_apply]
    erw [h₁]
    rfl
  refine ⟨m, Nat.le_add_right _ _, M₁, K, hst₁.trans hM₁st, hM₁far, ?_, ?_, ?_⟩
  · intro a ha ζ w c
    have h := hKrep a (fun s v h => (ha ⟨(s, v), h.symm⟩).elim) ζ w c
    refine h.trans ?_
    have h₂ : FC.toFun a.1.1 = M.toFun a.1.1 := ContinuousLinearMap.ext (hFCM _ ha)
    have h₃ : (FC.stabilize j₀).toFun a.1.1 = (M.stabilize j₀).toFun a.1.1 := by
      change FC.stabilizeAt j₀ a.1.1 = M.stabilizeAt j₀ a.1.1
      unfold StableFraming.stabilizeAt
      rw [h₂]
    unfold cylinderFrame
    erw [h₃]
    rfl
  · have hlow : P.stab + e ≤ P.stab + e + j₀ + 1 := by omega
    refine ⟨FC.stabilize (j₀ + 1), hFl, P.stab + e + j₀ + 1, hlow, le_rfl, ?_⟩
    have hMx : M.extendTo (P.stab + e + j₀ + 1) hlow = M.stabilize (j₀ + 1) := by
      rw [StableFraming.stabilize_eq_extendTo]
      rfl
    have hFlx := StableFraming.extendTo_self (FC.stabilize (j₀ + 1))
    erw [hMx, hFlx]
    exact Pe.homotopicAlong_blend M B hBc hBbij hBM (fun x => lam (PUnit.unit, x)) hlamv
      (j₀ + 1) (range S.tube.toFun)ᶜ (fun x hx => hlamO _ x hx) FC hFC
  · exact ⟨Fu, hFuu, P.stab + e + m, le_rfl, hn, hM₁up⟩

end Novikov.WallSurgery.Normal
