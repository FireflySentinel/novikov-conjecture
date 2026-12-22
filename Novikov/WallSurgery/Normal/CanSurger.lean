module

public import Novikov.WallSurgery.Normal.LiftPaths

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel cobordismModel CompactManifold RelativeCobordism SurgeryTube
  Surgery HandleSphere openUnitBall handlePoint norm_le_of_mem_openUnitBall
  contMDiffAt_of_comp_isLocalDiffeomorphAt)

section Main

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k q m : ℕ}

theorem mfderiv_lower_eq {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} {T : SurgeryTube V q m} {S : Surgery T V'}
    {c : RelativeCobordism V V' B} (τ : SurgeryTrace T S c) {e0 : V × unitInterval → c.total}
    (he0 : ∀ a : τ.tube.complement, e0 a.1 = τ.handle.old a)
    (he0s : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ e0 a)
    (x : V) (hx : (show (cylinder V).carrier from (x, (0 : unitInterval))) ∈ τ.tube.complement)
    (u : Fin (k + 1) → ℝ) :
    (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.lower x u) =
      collarD e0 x 0 (u, 0) := by
  set I1 := cobordismModel (k + 1) with hI1
  have hOo : IsOpen {a : V × unitInterval |
      (show (cylinder V).carrier from a) ∈ τ.tube.complement} := τ.tube.complement.isOpen
  have h₁ := mfderiv_comp (I := manifoldModel (k + 1)) (I' := I1) (I'' := I1) x
    (g := e0) (f := fun x : V => (x, (0 : unitInterval)))
    ((he0s _ hx).mdifferentiableAt (by simp))
    ((contMDiff_id.prodMk contMDiff_const : ContMDiff (manifoldModel (k + 1)) I1 ∞
      fun x : V => (x, (0 : unitInterval))).contMDiffAt.mdifferentiableAt (by simp))
  have h₂ : (c.lower : V → c.total) =ᶠ[𝓝 x] e0 ∘ fun x : V => (x, (0 : unitInterval)) := by
    have hc : Continuous fun x : V => (x, (0 : unitInterval)) :=
      continuous_id.prodMk continuous_const
    filter_upwards [(hOo.preimage hc).mem_nhds hx] with y hy
    change c.lower y = e0 (y, 0)
    rw [show e0 (y, 0) = τ.handle.old ⟨(y, 0), hy⟩ from he0 ⟨(y, 0), hy⟩]
    exact τ.lower_eq y hy
  rw [h₂.mfderiv_eq, collarD_apply, zero_smul]
  refine (DFunLike.congr_fun h₁ u).trans ?_
  change mfderiv I1 I1 e0 (x, 0) (mfderiv (manifoldModel (k + 1)) I1
    (fun x : V => (x, (0 : unitInterval))) x u) = _
  rw [mfderiv_prod_left]
  rfl

theorem exists_inward_solution {P : NormalMap.{u} ξ (k + 1)}
    {P' : NormalMap.{u} ξ (k + 1)} {B : CompactManifold.{u} (closedModel k)}
    {T : SurgeryTube P.manifold q m} {S : Surgery T P'.manifold}
    {c : RelativeCobordism P.manifold P'.manifold B} (τ : SurgeryTrace T S c)
    (G : NormalBordism P P' c) {e0 : P.manifold × unitInterval → c.total}
    (he0 : ∀ a : τ.tube.complement, e0 a.1 = τ.handle.old a)
    (he0s : ∀ a : P.manifold × unitInterval,
      (show (cylinder P.manifold).carrier from a) ∈ τ.tube.complement →
      ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ e0 a)
    (de0i : ∀ a : P.manifold × unitInterval,
      (show (cylinder P.manifold).carrier from a) ∈ τ.tube.complement →
      Injective (show ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) e0 a))
    (z : HandleSphere q)
    (hm0 : (show (cylinder P.manifold).carrier from (T.toFun (z, 0), (0 : unitInterval))) ∈
      τ.tube.complement)
    (hlow : c.lower (T.toFun (z, 0)) = e0 (T.toFun (z, 0), 0)) :
    ∃ (u₁ : Fin (k + 1) → ℝ) (σ₁ : ℝ),
      collarD e0 (T.toFun (z, 0)) 0 (u₁, σ₁) =
        (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from G.inward (T.toFun (z, 0))) ∧
        0 < σ₁ := by
  set I1 := cobordismModel (k + 1) with hI1
  set ν : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := G.inward (T.toFun (z, 0)) with hν
  obtain ⟨⟨u₁, σ₁⟩, h₁⟩ := (bijective_collarD (de0i _ hm0)).surjective ν
  refine ⟨u₁, σ₁, h₁, pos_time_of_inward τ he0 he0s _ hm0 ν ?_ (fun v hv => ?_) u₁ σ₁ h₁⟩
  · have h₂ := G.isInwardNormal_inward.mem_cone (T.toFun (z, 0))
    have h₃ : ∀ y : c.total, y = e0 (T.toFun (z, 0), 0) →
        ∀ u : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
          u ∈ posTangentConeAt (range I1) (extChartAt I1 y y) →
          u ∈ posTangentConeAt (range I1)
            (extChartAt I1 (e0 (T.toFun (z, 0), 0)) (e0 (T.toFun (z, 0), 0))) :=
      fun y hy u hu => by
        subst hy
        exact hu
    exact h₃ _ hlow ν h₂
  · exact G.isInwardNormal_inward.notMem_range (T.toFun (z, 0))
      ⟨v, (mfderiv_lower_eq τ he0 he0s _ hm0 v).trans hv⟩

theorem inImmersionClass_of_canSurger (P : NormalMap.{u} ξ (k + 1)) (α : SphereDatum P.map q)
    (T : SurgeryTube P.manifold q m) (hcs : CanSurger P α T) :
    InImmersionClass P.framing α T.toFun := by
  obtain ⟨P', B, S, c, τ, G, β, hαβ, hβs, hβd⟩ := hcs
  have hT : IsTubeImmersion P.manifold T.toFun := isTubeImmersion_surgeryTube T
  rw [inImmersionClass_iff_germ]
  refine ⟨hT, ?_⟩
  obtain ⟨F', hF', hst⟩ := G.restrict_lower
  obtain ⟨N0, hF, hF'N, hhom⟩ := (StableFraming.stablyHomotopic_iff P.framing F').1 hst
  obtain ⟨j, rfl⟩ : ∃ j, N0 = P.stab + j := Nat.exists_eq_add_of_le hF
  obtain ⟨Φ, hΦ0, hΦ1, hΦc⟩ := hhom
  obtain ⟨e0, he0, he0s, de0i, -⟩ := exists_traceCollar τ
  have h : q + m = k + 1 := T.dim_eq
  set I1 := cobordismModel (k + 1) with hI1
  rcases isEmpty_or_nonempty (HandleSphere q) with hS | ⟨⟨s₀⟩⟩
  · have hq : q = 0 := by
      rcases q with _ | p
      · rfl
      · exact (hS.false ⟨EuclideanSpace.single 0 1, by simp⟩).elim
    have : Subsingleton (EuclideanSpace ℝ (Fin q)) := by
      subst hq
      infer_instance
    obtain ⟨Din, hDinb, -⟩ := exists_halfDiscFamily (q := q) (m := m) (s := P.stab) (j := j) τ
      G.framing hF'N he0 he0s P.framing
      ⟨5 / 6, by norm_num, by norm_num⟩ rfl
    refine ⟨β, hαβ, hβs, j, Din, fun x => ?_, fun z => (hS.false z).elim⟩
    have hx : x.1 = 0 := Subsingleton.elim _ _
    rw [hDinb, hβd]
    refine congrArg G.map ?_
    unfold SurgeryTrace.coreDisc
    rw [dite_eq_left (show ‖x.1‖ ≤ 1 / 2 by rw [hx, norm_zero]; norm_num)]
    refine congrArg τ.handle.disc (Prod.ext (Subtype.ext ?_) rfl)
    change (1 / 2 : ℝ) • x.1 = x.1
    rw [hx, smul_zero]
  have h00 : ((0 : unitInterval) : ℝ) < 1 := show (0 : ℝ) < 1 by norm_num
  have hm0 : ∀ z : HandleSphere q,
      (show (cylinder P.manifold).carrier from (T.toFun (z, 0), (0 : unitInterval))) ∈
        τ.tube.complement := fun z => τ.mem_complement _ _ h00
  have hlow : ∀ z : HandleSphere q, c.lower (T.toFun (z, 0)) = e0 (T.toFun (z, 0), 0) := fun z => by
    rw [show e0 (T.toFun (z, 0), 0) = τ.handle.old ⟨(T.toFun (z, 0), 0), hm0 z⟩ from
      he0 ⟨(T.toFun (z, 0), 0), hm0 z⟩]
    exact τ.lower_eq _ (hm0 z)
  set ψ : C(HandleSphere q, X) :=
    ⟨fun z => P.map (T.toFun (z, 0)), P.map.continuous.comp (hT.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))⟩ with hψ
  have hψG : ∀ z, G.map (e0 (T.toFun (z, 0), 0)) = ψ z := fun z => by
    rw [← hlow]
    exact G.map_lower _
  obtain ⟨D1, hD1b, hD1s⟩ := exists_collarExtension (q := q) (m := m) (s := P.stab) (j := j) τ
    G.framing hF'N he0 he0s de0i P.framing s₀
  have hD1x : (fun x => (D1 x).1.1) = β.disc := funext fun x => (hD1b x).trans (hβd x).symm
  have hsnd : ∀ x : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)),
      Continuous fun z : HandleSphere q => (tubeNormal T.toFun z x).2 := fun x =>
    (continuous_surgeryNormal T (y := fun z : HandleSphere q => z) continuous_id x).2
  have hfix : ∀ (x : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))
      (σ : HandleSphere q → ℝ), Continuous σ →
      Continuous fun z : HandleSphere q => (⟨e0 (T.toFun (z, 0), 0),
        collarD e0 (T.toFun (z, 0)) 0 ((tubeNormal T.toFun z x).1, σ z)⟩ :
          TangentBundle I1 c.total) := fun x σ hσ =>
    continuous_collarNormal τ he0s (y := fun z : HandleSphere q => z) continuous_id
      (t := fun _ => 0) (fun _ => h00) continuous_const x hσ
  have hNb : ∀ (z : HandleSphere q) (α β γ δ : ℝ), α * δ - β * γ ≠ 0 →
      Bijective (mixN (tubeNormal T.toFun z) (collarD e0 (T.toFun (z, 0)) 0) α β γ δ) :=
    fun z α β γ δ h => bijective_mixN (bijective_tubeNormal hT z)
      (bijective_collarD (de0i _ (hm0 z))) h
  have hsec : ∀ α β γ δ : ℝ, α * δ - β * γ ≠ 0 →
      ∃ L : GermSection ψ q m (k + 1) P.stab j ξ,
        ∀ z, L.1 z = liftGerm G.framing hF'N (e0 (T.toFun (z, 0), 0))
          (mixN (tubeNormal T.toFun z) (collarD e0 (T.toFun (z, 0)) 0) α β γ δ) :=
    fun α β γ δ h => exists_germSection_of G.framing hF'N (fun z => e0 (T.toFun (z, 0), 0)) ψ hψG
      _ (fun z => hNb z α β γ δ h)
      (fun x => hfix x.1 (fun z => α * x.2 + β * (tubeNormal T.toFun z x.1).2)
        (continuous_const.add (continuous_const.mul (hsnd x.1))))
      fun x => continuous_const.add (continuous_const.mul (hsnd x.1))
  obtain ⟨L0, hL0⟩ := hsec 0 (-1) 1 0 (by norm_num)
  obtain ⟨L1, hL1⟩ := hsec 1 0 0 1 (by norm_num)
  have hJ1 : Joined L0 L1 := joined_rotate τ G.framing hF'N he0s de0i ψ hψG L0 L1 hL0 hL1
  set ν : HandleSphere q → (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := fun z =>
    G.inward (T.toFun (z, 0)) with hν
  have hνc : Continuous fun z : HandleSphere q =>
      (⟨e0 (T.toFun (z, 0), 0), ν z⟩ : TangentBundle I1 c.total) := by
    have h₁ := G.isInwardNormal_inward.continuous.comp (hT.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const : Continuous fun z : HandleSphere q =>
        (z, (0 : EuclideanSpace ℝ (Fin (m + 1))))))
    refine h₁.congr fun z => ?_
    have h₂ : ∀ y : c.total, y = e0 (T.toFun (z, 0), 0) →
        ∀ u : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
          (⟨y, u⟩ : TangentBundle I1 c.total) = ⟨e0 (T.toFun (z, 0), 0), u⟩ := fun y hy u => by
      subst hy
      rfl
    exact h₂ _ (hlow z) (ν z)
  obtain ⟨L2, N2, hJ2, hL2, hN2⟩ := joined_normal τ G.framing hF'N he0s de0i ψ hψG ν hνc
    (fun z => exists_inward_solution τ G he0 he0s de0i z (hm0 z) (hlow z)) L1 hL1
  have hend : ∀ z, L2.1 z = tubeGerm (F'.extendTo (P.stab + j) hF'N) T.toFun z := fun z => by
    rw [hL2, ← hlow]
    refine liftGerm_eq_frameGerm G.framing hF'N F' (T.toFun (z, 0)) (c.lower (T.toFun (z, 0)))
      (mfderiv (manifoldModel (k + 1)) I1 c.lower (T.toFun (z, 0))) (ν z)
      (fun v w' cc => hF' (T.toFun (z, 0)) v w' cc) (tubeNormal T.toFun z) (N2 z) fun a ct => ?_
    rw [hN2]
    exact congrArg (fun y => (y + ct • ν z, (tubeNormal T.toFun z a).2))
      (mfderiv_lower_eq τ he0 he0s _ (hm0 z) _).symm
  have hFc : Continuous fun p : unitInterval × HandleSphere q =>
      tubeGerm (q := q) (m := m) (s := P.stab) (j := j) (Φ (unitInterval.symm p.1)) T.toFun p.2 := by
    refine continuous_clm_apply.2 fun x => ?_
    have h₁ := (continuous_surgeryNormal T (y := fun p : unitInterval × HandleSphere q => p.2)
      continuous_snd x.1).1
    have h₂ : Continuous fun p : unitInterval × HandleSphere q =>
        (Φ (unitInterval.symm p.1)).toFun (T.toFun (p.2, 0))
          ((tubeNormal T.toFun p.2 x.1).1, x.2.1, x.2.2) :=
      hΦc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (h₁.prodMk continuous_const))
    exact (insertStab (k + 1) ξ.rank P.stab j).continuous.comp (h₂.prodMk
      (continuous_surgeryNormal T (y := fun p : unitInterval × HandleSphere q => p.2)
        continuous_snd x.1).2)
  have hgood : ∀ (a : unitInterval) z, IsGoodGerm (ψ z)
      (tubeGerm (q := q) (m := m) (Φ (unitInterval.symm a)) T.toFun z) := fun a z =>
    isGoodGerm_tubeGerm (Φ (unitInterval.symm a)) hT z
  let L3 : GermSection ψ q m (k + 1) P.stab j ξ :=
    ⟨⟨fun z => tubeGerm (P.framing.extendTo (P.stab + j) hF) T.toFun z, by
      have h₁ := hFc.comp (continuous_const.prodMk continuous_id :
        Continuous fun z : HandleSphere q => ((1 : unitInterval), z))
      refine h₁.congr fun z => ?_
      change tubeGerm (Φ (unitInterval.symm 1)) T.toFun z = _
      rw [unitInterval.symm_one, hΦ0]⟩,
      fun z => isGoodGerm_tubeGerm _ hT z⟩
  have hJ3 : Joined L2 L3 := by
    refine joined_germSection (fun a z => tubeGerm (Φ (unitInterval.symm a)) T.toFun z) hFc hgood
      (fun z => ?_) fun z => ?_
    · rw [unitInterval.symm_zero, hΦ1, hend]
    · change tubeGerm (Φ (unitInterval.symm 1)) T.toFun z = tubeGerm _ T.toFun z
      rw [unitInterval.symm_one, hΦ0]
  obtain ⟨D2, hD2s, hD2b⟩ := exists_germ_extension_of_joined s₀ D1 (hJ1.trans (hJ2.trans hJ3))
    fun z => by
      rw [hD1s, hL0]
      exact Prod.ext (hψG z) rfl
  set Sc : C(unitInterval × HandleSphere q, P.manifold) :=
    ⟨fun p => β.sphere p.2, β.sphere.continuous.comp continuous_snd⟩ with hSc
  have hSc0 : ∀ z, Sc (0, z) = β.sphere z := fun _ => rfl
  refine ⟨β.follow s₀ Sc hSc0, hαβ.trans (SphereDatum.homotopic_follow β s₀ Sc hSc0), hβs, j,
    D2, fun x => ?_, fun z => ?_⟩
  · rw [hD2b]
    change _ = radialExt s₀ ((1 : unitInterval) : ℝ) β.disc
      (fun a z => P.map (Sc (projIcc 0 1 zero_le_one a, z))) x
    rw [Set.Icc.coe_one, hD1x]
    refine congrArg (fun σ => radialExt s₀ 1 β.disc σ x) (funext fun _ => funext fun z => ?_)
    exact congrArg P.map (hβs z).symm
  · rw [hD2s]
    change tubeGerm (P.framing.extendTo (P.stab + j) hF) T.toFun z = _
    rw [StableFraming.stabilize_eq_extendTo]

theorem canSurger_iff_inImmersionClass (P : NormalMap.{u} ξ (k + 1)) (α : SphereDatum P.map q)
    (T : SurgeryTube P.manifold q m) :
    CanSurger P α T ↔ InImmersionClass P.framing α T.toFun :=
  ⟨inImmersionClass_of_canSurger P α T, canSurger_of_inImmersionClass P α T⟩

end Main

end Novikov.WallSurgery.Normal
