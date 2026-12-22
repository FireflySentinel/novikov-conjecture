module

public import Novikov.WallSurgery.Normal.LiftNormal

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel cobordismModel CompactManifold RelativeCobordism SurgeryTube
  Surgery HandleSphere openUnitBall handlePoint norm_le_of_mem_openUnitBall
  contMDiffAt_of_comp_isLocalDiffeomorphAt)

section Pieces

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k q m s j t : ℕ}
  {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {T : SurgeryTube V q m} {S : Surgery T V'}
  {c : RelativeCobordism V V' B}

theorem disc_ballHalfPoint_eq (τ : SurgeryTrace T S c) {e0 : V × unitInterval → c.total}
    (he0 : ∀ a : τ.tube.complement, e0 a.1 = τ.handle.old a) (z : HandleSphere q)
    (t₀ : unitInterval) (ht₀ : (t₀ : ℝ) = 5 / 6) :
    τ.handle.disc (ballHalfPoint q m (sphereToBall z)) = e0 (T.toFun (z, 0), t₀) := by
  set w := ballHalfPoint q m with hw
  have hy₁ : ((w (sphereToBall z)).1 : EuclideanSpace ℝ (Fin q)) =
      (1 / 2 : ℝ) • (z : EuclideanSpace ℝ (Fin q)) := rfl
  have hm : (show (cylinder V).carrier from (T.toFun (z, 0), t₀)) ∈ τ.tube.complement :=
    τ.mem_complement _ _ (by rw [ht₀]; norm_num)
  rw [show e0 (T.toFun (z, 0), t₀) = τ.handle.old ⟨_, hm⟩ from he0 ⟨_, hm⟩]
  have hn : ‖((w (sphereToBall z)).1 : EuclideanSpace ℝ (Fin q))‖ = 1 / 2 := by
    rw [hy₁, norm_smul, norm_coe_handleSphere, mul_one,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hx0 : ((w (sphereToBall z)).1 : EuclideanSpace ℝ (Fin q)) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [hn]; norm_num)
  refine ((τ.handle.old_eq_disc ⟨_, hm⟩ (w (sphereToBall z)).1 (w (sphereToBall z)).2).2
    ⟨hx0, z, ?_, ?_⟩).symm
  · rw [hn, hy₁]
  · have hz : ‖((w (sphereToBall z)).2 : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 1 :=
      norm_le_of_mem_openUnitBall _
    change (T.toFun (z, 0), t₀) = τ.tube.toFun (z,
      handlePoint ‖((w (sphereToBall z)).1 : EuclideanSpace ℝ (Fin q))‖ (norm_nonneg _)
        ((w (sphereToBall z)).2 : EuclideanSpace ℝ (Fin (m + 1))) hz)
    rw [τ.tube_apply]
    refine Prod.ext (congrArg T.toFun (Prod.ext rfl (PiLp.ext fun i => ?_))) (Subtype.ext ?_)
    · change (0 : ℝ) = ‖((w (sphereToBall z)).1 : EuclideanSpace ℝ (Fin q))‖ *
        (2 * (0 : ℝ) / (1 + ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2))
      rw [mul_zero, zero_div, mul_zero]
    · have e₁ : ‖((w (sphereToBall z)).1 : EuclideanSpace ℝ (Fin q))‖ *
          ((1 - ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2) /
            (1 + ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2)) = 1 / 2 := by
        rw [hn, norm_zero]
        norm_num
      change (t₀ : ℝ) = 1 -
        (‖((w (sphereToBall z)).1 : EuclideanSpace ℝ (Fin q))‖ *
          ((1 - ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2) /
            (1 + ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2))) /
        (2 * (1 + ‖((w (sphereToBall z)).1 : EuclideanSpace ℝ (Fin q))‖ *
          ((1 - ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2) /
            (1 + ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2))))
      rw [e₁, ht₀]
      norm_num

theorem exists_halfDiscFamily (τ : SurgeryTrace T S c) {ψ : C(c.total, X)}
    (Gf : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t) (hsj : t + 1 ≤ s + j)
    {e0 : V × unitInterval → c.total}
    (he0 : ∀ a : τ.tube.complement, e0 a.1 = τ.handle.old a)
    (he0s : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ e0 a)
    {η : ProjectionBundle V} {r : ℕ} (F₀ : StableFraming (manifoldModel (k + 1)) η r)
    (t₀ : unitInterval) (ht₀ : (t₀ : ℝ) = 5 / 6) :
    ∃ Din : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
        Germ ξ (k + 1) q m s j (id : X → X)),
      (∀ x, (Din x).1.1 = ψ (τ.handle.disc (ballHalfPoint q m x))) ∧
      ∀ z, (Din (sphereToBall z)).1 = (ψ (e0 (T.toFun (z, 0), t₀)),
        liftGerm Gf hsj (e0 (T.toFun (z, 0), t₀))
          (mixN (tubeNormal T.toFun z) (collarD e0 (T.toFun (z, 0)) t₀) 0 (-1) 1 0)) := by
  obtain ⟨Dd, hDdb, hDdc, hDdx⟩ := exists_discNormal_of (k := k) τ (continuous_ballHalfPoint q m)
  have hdisc := τ.handle.disc_isSmoothOpenEmbedding
  set Nd : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 →
      ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × ℝ) →L[ℝ]
        ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × ℝ := fun y =>
    (Dd y).prodMap (ContinuousLinearMap.id ℝ ℝ) with hNd
  have hNdb : ∀ y, Bijective (Nd y) := fun y => (hDdb y).prodMap bijective_id
  have hDinc : Continuous fun y =>
      liftGerm (q := q) (m := m) (s := s) (j := j) Gf hsj (τ.handle.disc (ballHalfPoint q m y))
        (Nd y) :=
    continuous_liftGerm (p := fun y => τ.handle.disc (ballHalfPoint q m y)) (N := Nd) Gf hsj
      (fun x => hDdc x.1) fun x => continuous_const
  refine ⟨⟨fun y => ⟨(ψ (τ.handle.disc (ballHalfPoint q m y)),
      liftGerm (q := q) (m := m) (s := s) (j := j) Gf hsj (τ.handle.disc (ballHalfPoint q m y))
        (Nd y)), isGoodGerm_liftGerm Gf hsj _ (hNdb y)⟩,
    ((ψ.continuous.comp (hdisc.isLocalDiffeomorph.contMDiff.continuous.comp
      (continuous_ballHalfPoint q m))).prodMk hDinc).subtype_mk _⟩, fun _ => rfl, fun z => ?_⟩
  have hpt := disc_ballHalfPoint_eq (m := m) τ he0 z t₀ ht₀
  have hN : Nd (sphereToBall z) =
      mixN (tubeNormal T.toFun z) (collarD e0 (T.toFun (z, 0)) t₀) 0 (-1) 1 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨a, ct⟩ := x
    rw [mixN_apply]
    change (Dd (sphereToBall z) a, ct) = _
    refine Prod.ext ?_ (by ring)
    obtain ⟨ζ, hζ, hd⟩ := hDdx (sphereToBall z) a
    have he := mfderiv_disc_eq τ he0 he0s _ F₀ z (ballHalfPoint q m (sphereToBall z))
      (coe_ballHalfPoint_sphere q m z) rfl t₀ ht₀ ζ a hζ
    refine hd.symm.trans (he.trans
      (congrArg (collarD e0 (T.toFun (z, 0)) t₀) (Prod.ext rfl ?_)))
    change -(tubeNormal T.toFun z a).2 = 0 * ct + -1 * (tubeNormal T.toFun z a).2
    ring
  change (ψ (τ.handle.disc (ballHalfPoint q m (sphereToBall z))),
    liftGerm Gf hsj (τ.handle.disc (ballHalfPoint q m (sphereToBall z))) (Nd (sphereToBall z))) = _
  rw [hpt, hN]

theorem exists_collarExtension (τ : SurgeryTrace T S c) {ψ : C(c.total, X)}
    (Gf : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t) (hsj : t + 1 ≤ s + j)
    {e0 : V × unitInterval → c.total}
    (he0 : ∀ a : τ.tube.complement, e0 a.1 = τ.handle.old a)
    (he0s : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ e0 a)
    (de0i : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      Injective (show ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) e0 a))
    {η : ProjectionBundle V} {r : ℕ} (F₀ : StableFraming (manifoldModel (k + 1)) η r)
    (s₀ : HandleSphere q) :
    ∃ D1 : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Germ ξ (k + 1) q m s j (id : X → X)),
      (∀ x, (D1 x).1.1 = ψ (τ.coreDisc x)) ∧
      ∀ z, (D1 (sphereToBall z)).1 = (ψ (e0 (T.toFun (z, 0), 0)),
        liftGerm Gf hsj (e0 (T.toFun (z, 0), 0))
          (mixN (tubeNormal T.toFun z) (collarD e0 (T.toFun (z, 0)) 0) 0 (-1) 1 0)) := by
  set I1 := cobordismModel (k + 1) with hI1
  have htt : ∀ a : unitInterval, 5 / 6 * (1 - (a : ℝ)) ∈ Icc (0 : ℝ) 1 := fun a => by
    have h0 := a.2.1
    have h1 := a.2.2
    constructor <;> nlinarith
  set tt : unitInterval → unitInterval := fun a => ⟨5 / 6 * (1 - (a : ℝ)), htt a⟩ with htt'
  have httc : Continuous tt :=
    (continuous_const.mul (continuous_const.sub continuous_subtype_val)).subtype_mk _
  have httlt : ∀ a, ((tt a : unitInterval) : ℝ) < 1 := fun a => by
    change 5 / 6 * (1 - (a : ℝ)) < 1
    have h0 := a.2.1
    linarith
  have htt0 : ((tt 0 : unitInterval) : ℝ) = 5 / 6 := by
    change 5 / 6 * (1 - ((0 : unitInterval) : ℝ)) = 5 / 6
    rw [Set.Icc.coe_zero]
    norm_num
  have htt1 : tt 1 = 0 := by
    refine Subtype.ext ?_
    change 5 / 6 * (1 - ((1 : unitInterval) : ℝ)) = 0
    rw [Set.Icc.coe_one]
    norm_num
  obtain ⟨Din, hDinb, hDins⟩ := exists_halfDiscFamily (q := q) (m := m) τ Gf hsj he0 he0s F₀
    (tt 0) htt0
  set A : HandleSphere q → (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      (Fin (k + 1) → ℝ) × ℝ := fun z => tubeNormal T.toFun z with hA
  have hAb : ∀ z, Bijective (A z) := fun z =>
    bijective_tubeNormal (isTubeImmersion_surgeryTube T) z
  have hN1 : ∀ a : unitInterval × HandleSphere q, Bijective
      (mixN (A a.2) (collarD e0 (T.toFun (a.2, 0)) (tt a.1)) 0 (-1) 1 0) := fun a =>
    bijective_mixN (hAb _)
      (bijective_collarD (de0i _ (τ.mem_complement _ _ (httlt _)))) (by norm_num)
  have hsnd : ∀ x : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)),
      Continuous fun a : unitInterval × HandleSphere q => (A a.2 x).2 := fun x =>
    (continuous_surgeryNormal T (y := fun a : unitInterval × HandleSphere q => a.2)
      continuous_snd x).2
  have hcol : ∀ (x : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))
      (σ : unitInterval × HandleSphere q → ℝ), Continuous σ →
      Continuous fun a : unitInterval × HandleSphere q => (⟨e0 (T.toFun (a.2, 0), tt a.1),
        collarD e0 (T.toFun (a.2, 0)) (tt a.1) ((A a.2 x).1, σ a)⟩ : TangentBundle I1 c.total) :=
    fun x σ hσ => continuous_collarNormal τ he0s
      (y := fun a : unitInterval × HandleSphere q => a.2) continuous_snd
      (t := fun a => tt a.1) (fun a => httlt _) (httc.comp continuous_fst) x hσ
  have hH1c : Continuous fun a : unitInterval × HandleSphere q =>
      liftGerm (q := q) (m := m) (s := s) (j := j) Gf hsj
        (e0 (T.toFun (a.2, 0), tt a.1))
        (mixN (A a.2) (collarD e0 (T.toFun (a.2, 0)) (tt a.1)) 0 (-1) 1 0) := by
    refine continuous_liftGerm (p := fun a : unitInterval × HandleSphere q =>
      e0 (T.toFun (a.2, 0), tt a.1)) (N := fun a =>
        mixN (A a.2) (collarD e0 (T.toFun (a.2, 0)) (tt a.1)) 0 (-1) 1 0) Gf hsj
      (fun x => ?_) fun x => ?_
    · exact hcol x.1 (fun a => 0 * x.2 + -1 * (A a.2 x.1).2)
        (continuous_const.add (continuous_const.mul (hsnd x.1)))
    · exact continuous_const.add (continuous_const.mul (hsnd x.1))
  have hpc : Continuous fun a : unitInterval × HandleSphere q => e0 (T.toFun (a.2, 0), tt a.1) :=
    (FiberBundle.continuous_proj _ _).comp (hcol 0 (fun _ => 0) continuous_const)
  set H1 : C(unitInterval × HandleSphere q, Germ ξ (k + 1) q m s j (id : X → X)) :=
    ⟨fun a => ⟨(ψ (e0 (T.toFun (a.2, 0), tt a.1)),
        liftGerm (q := q) (m := m) (s := s) (j := j) Gf hsj (e0 (T.toFun (a.2, 0), tt a.1))
          (mixN (A a.2) (collarD e0 (T.toFun (a.2, 0)) (tt a.1)) 0 (-1) 1 0)),
        isGoodGerm_liftGerm Gf hsj _ (hN1 a)⟩,
      ((ψ.continuous.comp hpc).prodMk hH1c).subtype_mk _⟩ with hH1
  obtain ⟨D1, hD1s, hD1b⟩ := exists_germ_extension s₀ (ψ := (id : X → X)) continuous_id Din H1
    fun z => Subtype.ext (hDins z).symm
  refine ⟨D1, fun x => ?_, fun z => ?_⟩
  · rw [hD1b]
    change radialExt s₀ 1 (fun x => (Din x).1.1)
      (fun a z => ψ (e0 (T.toFun (z, 0), tt (projIcc 0 1 zero_le_one a)))) x = ψ (τ.coreDisc x)
    rw [show (fun x => (Din x).1.1) = fun x => ψ (τ.handle.disc (ballHalfPoint q m x))
      from funext hDinb]
    unfold radialExt SurgeryTrace.coreDisc
    have hx1 : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    by_cases hx : ‖x.1‖ ≤ 1 / 2
    · have hx' : (1 + 1) * ‖x.1‖ ≤ 1 := by linarith
      rw [ite_eq_left hx', dite_eq_left hx]
      refine congrArg (fun y => ψ (τ.handle.disc y)) (Prod.ext (Subtype.ext ?_) rfl)
      change (1 / 2 : ℝ) • (ballRetract ((1 + 1 : ℝ) • x.1)).1 = x.1
      rw [ballRetract_of_norm_le (by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1)]
        exact hx'), smul_smul]
      norm_num
    · have hx' : ¬(1 + 1) * ‖x.1‖ ≤ 1 := fun h => hx (by linarith)
      rw [ite_eq_right hx', dite_eq_right hx]
      have hx0 : x.1 ≠ 0 := fun h => by
        rw [h, norm_zero] at hx
        exact hx (by norm_num)
      have hpr : ((projIcc (0 : ℝ) 1 zero_le_one ((1 + 1) * ‖x.1‖ - 1) : unitInterval) : ℝ) =
          (1 + 1) * ‖x.1‖ - 1 := by
        rw [projIcc_of_mem]
        exact ⟨by linarith [not_le.1 hx'], by linarith⟩
      have ht : ((tt (projIcc 0 1 zero_le_one ((1 + 1) * ‖x.1‖ - 1)) : unitInterval) : ℝ) =
          5 / 6 * (2 - 2 * ‖x.1‖) := by
        change 5 / 6 * (1 - ((projIcc (0 : ℝ) 1 zero_le_one ((1 + 1) * ‖x.1‖ - 1) :
          unitInterval) : ℝ)) = _
        rw [hpr]
        ring
      have hz : (normalizeTo s₀ x.1 : EuclideanSpace ℝ (Fin q)) = ‖x.1‖⁻¹ • x.1 :=
        coe_normalizeTo s₀ hx0
      dsimp only
      rw [he0 ⟨_, τ.mem_complement _ _ (httlt _)⟩]
      refine congrArg (fun a => ψ (τ.handle.old a)) (Subtype.ext ?_)
      refine Prod.ext (congrArg T.toFun (Prod.ext (Subtype.ext hz) rfl)) (Subtype.ext ht)
  · rw [hD1s]
    change (ψ (e0 (T.toFun (z, 0), tt 1)), liftGerm Gf hsj (e0 (T.toFun (z, 0), tt 1))
      (mixN (A z) (collarD e0 (T.toFun (z, 0)) (tt 1)) 0 (-1) 1 0)) = _
    rw [htt1]

end Pieces

end Novikov.WallSurgery.Normal
