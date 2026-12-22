module

public import Novikov.SmoothCobordism.HandleSlide.SlideModel

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Slide.Inverse Whitney
  HandleHomology Novikov.Fibering SphereSum

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem slide_square_path {a₀ : ℝ} (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a₀)
    (E₀ : C(unitInterval, c.total)) (hE₀ : ∀ l, E₀ l ∈ levelDomain ξ a₀) {p : c.total} {n : ℕ}
    (D : ModelDisc ξ p n) {e : EuclideanSpace ℝ (Fin (k + 2 - n))} (he : ‖e‖ = 1) {ρ δ μ : ℝ}
    (hρ0 : 0 < ρ) (h5ρ : 5 * ρ ≤ δ) (hδr : δ ≤ D.radius)
    (y : ℝ → EuclideanSpace ℝ (Fin (k + 2 - n))) (hyc : Continuous y) (hy0 : y 0 = 0)
    (hyμ : y μ = ρ • e) (hyb : ∀ t ∈ Icc (0 : ℝ) 1, ‖y (t * μ)‖ ≤ δ)
    (u₀ : EuclideanSpace ℝ (Fin n)) (hu₀ : ‖u₀‖ = 1)
    (htube : ∀ z : EuclideanSpace ℝ (Fin (k + 2 - n)), ‖z‖ ≤ δ →
      pushOffPoint D u₀ z ∈ Level.hitSet ξ a₀)
    (hhit : ∀ l : unitInterval, levelPush ξ a₀ (E₀ l) =
      Level.hitPoint ξ a₀ (pushOffPoint D u₀ (((l : ℝ) * ρ) • e)))
    {b₀ a₁ d₀ d₁ : c.total} (hb₀ : levelPush ξ a₀ (E₀ 0) = b₀) (ha₁ : levelPush ξ a₀ (E₀ 1) = a₁)
    (hd₀ : E₀ 0 = d₀) (hd₁ : E₀ 1 = d₁)
    (pM : Path b₀ d₀) (pE : Path d₀ d₁) (up : Path a₁ d₁) (Gp : Path b₀ a₁)
    (hpM : ∀ t : unitInterval, pM t =
      flow ξ (((unitInterval.symm t : unitInterval) : ℝ) * levelTime ξ a₀ (E₀ 0)) (E₀ 0))
    (hpE : ∀ t, pE t = E₀ t)
    (hup : ∀ t : unitInterval, up t = flow ξ ((1 - (t : ℝ)) * levelTime ξ a₀ (E₀ 1)) (E₀ 1))
    (hGp : ∀ t : unitInterval, Gp t =
      Level.hitPoint ξ a₀ (pushOffPoint D u₀ (y ((t : ℝ) * μ)))) :
    (pM.trans pE).Homotopic (Gp.trans up) := by
  subst hd₀ hd₁ hb₀ ha₁
  have hTc : Continuous fun l => levelTime ξ a₀ (E₀ l) :=
    continuous_levelTime_comp ξ hreg E₀.continuous hE₀
  set Sg : C(unitInterval × unitInterval, c.total) :=
    ⟨fun a => flow ξ ((a.2 : ℝ) * levelTime ξ a₀ (E₀ a.1)) (E₀ a.1),
      (continuous_flow ξ).comp (((continuous_subtype_val.comp continuous_snd).mul
        (hTc.comp continuous_fst)).prodMk (E₀.continuous.comp continuous_fst))⟩ with hSg
  have hb0 : Sg (0, 1) = levelPush ξ a₀ (E₀ 0) := by
    change flow ξ (((1 : unitInterval) : ℝ) * _) _ = _
    rw [Set.Icc.coe_one, one_mul]
    rfl
  have hb1 : Sg (1, 1) = levelPush ξ a₀ (E₀ 1) := by
    change flow ξ (((1 : unitInterval) : ℝ) * _) _ = _
    rw [Set.Icc.coe_one, one_mul]
    rfl
  set p1 : Path ((0 : unitInterval), (1 : unitInterval)) (0, 0) :=
    (Path.refl (0 : unitInterval)).prod
      { toFun := unitInterval.symm
        continuous_toFun := unitInterval.continuous_symm
        source' := unitInterval.symm_zero
        target' := unitInterval.symm_one } with hp1
  set idp : Path (0 : unitInterval) 1 :=
    { toFun := id
      continuous_toFun := continuous_id
      source' := rfl
      target' := rfl } with hidp
  set p2 : Path ((0 : unitInterval), (0 : unitInterval)) (1, 0) :=
    idp.prod (Path.refl 0) with hp2
  set p3 : Path ((0 : unitInterval), (1 : unitInterval)) (1, 1) :=
    idp.prod (Path.refl 1) with hp3
  set p4 : Path ((1 : unitInterval), (1 : unitInterval)) (1, 0) :=
    (Path.refl (1 : unitInterval)).prod
      { toFun := unitInterval.symm
        continuous_toFun := unitInterval.continuous_symm
        source' := unitInterval.symm_zero
        target' := unitInterval.symm_one } with hp4
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace
    ⟨0, left_mem_Icc.2 zero_le_one⟩
  have : SimplyConnectedSpace (unitInterval × unitInterval) := LevelGroup.simplyConnectedSpace_prod
  have hsq : ((p1.trans p2).map Sg.continuous).Homotopic ((p3.trans p4).map Sg.continuous) :=
    (SimplyConnectedSpace.paths_homotopic (p1.trans p2) (p3.trans p4)).map Sg
  have h00 : Sg (0, 0) = E₀ 0 := by
    change flow ξ (((0 : unitInterval) : ℝ) * _) _ = _
    rw [Set.Icc.coe_zero, zero_mul, flow_zero]
  have h10 : Sg (1, 0) = E₀ 1 := by
    change flow ξ (((0 : unitInterval) : ℝ) * _) _ = _
    rw [Set.Icc.coe_zero, zero_mul, flow_zero]
  set bb : Path (levelPush ξ a₀ (E₀ 0)) (levelPush ξ a₀ (E₀ 1)) :=
    (p3.map Sg.continuous).cast hb0.symm hb1.symm with hbb
  have e1 : pM = (p1.map Sg.continuous).cast hb0.symm h00.symm :=
    Path.ext (funext fun t => hpM t)
  have e2 : pE = (p2.map Sg.continuous).cast h00.symm h10.symm := by
    refine Path.ext (funext fun t => ?_)
    rw [hpE]
    change _ = flow ξ (((0 : unitInterval) : ℝ) * _) _
    rw [Set.Icc.coe_zero, zero_mul, flow_zero]
    rfl
  have e4 : up = (p4.map Sg.continuous).cast hb1.symm h10.symm := by
    refine Path.ext (funext fun t => ?_)
    rw [hup]
    change _ = flow ξ (((unitInterval.symm t : unitInterval) : ℝ) *
      levelTime ξ a₀ (E₀ 1)) (E₀ 1)
    rw [unitInterval.coe_symm_eq]
  have h12 : (pM.trans pE).Homotopic (bb.trans up) := by
    have h := hsq.pathCast hb0.symm h10.symm
    have a1 : ((p1.trans p2).map Sg.continuous).cast hb0.symm h10.symm = pM.trans pE := by
      rw [e1, e2, Path.map_trans]
      rfl
    have a2 : ((p3.trans p4).map Sg.continuous).cast hb0.symm h10.symm = bb.trans up := by
      rw [e4, Path.map_trans]
      rfl
    rwa [a1, a2] at h
  have hbG : bb.Homotopic Gp := by
    set fib : unitInterval × unitInterval → EuclideanSpace ℝ (Fin (k + 2 - n)) :=
      fun a => (1 - (a.1 : ℝ)) • (((a.2 : ℝ) * ρ) • e) + (a.1 : ℝ) • y ((a.2 : ℝ) * μ) with hfib
    have hfibc : Continuous fib := by
      have h1 : Continuous fun a : unitInterval × unitInterval => (a.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have h2 : Continuous fun a : unitInterval × unitInterval => (a.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      exact ((continuous_const.sub h1).smul ((h2.mul continuous_const).smul
        continuous_const)).add (h1.smul (hyc.comp (h2.mul continuous_const)))
    have hlρ : ∀ l : unitInterval, ‖((l : ℝ) * ρ) • e‖ ≤ δ := fun l => by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (mul_nonneg l.2.1 hρ0.le)]
      exact (mul_le_of_le_one_left hρ0.le l.2.2).trans (by linarith only [h5ρ, hρ0])
    have hfibn : ∀ a, ‖fib a‖ ≤ δ := fun a => by
      have h := convex_closedBall (0 : EuclideanSpace ℝ (Fin (k + 2 - n))) δ
        (mem_closedBall_zero_iff.2 (hlρ a.2))
        (mem_closedBall_zero_iff.2 (hyb _ a.2.2))
        (sub_nonneg.2 a.1.2.2) a.1.2.1 (by ring)
      exact mem_closedBall_zero_iff.1 h
    have hPc : Continuous fun a => pushOffPoint D u₀ (fib a) := by
      refine D.contMDiffOn.continuousOn.comp_continuous
        (((Real.continuous_sqrt.comp (continuous_const.add (hfibc.norm.pow 2))).smul
          continuous_const).prodMk hfibc) fun a => ?_
      exact pushOff_mem_domain D hu₀ ((hfibn a).trans hδr)
    have hhc : Continuous fun a => Level.hitPoint ξ a₀ (pushOffPoint D u₀ (fib a)) :=
      (Level.contMDiffOn_hitPoint ξ a₀).continuousOn.comp_continuous hPc fun a =>
        htube _ (hfibn a)
    have hf0 : ∀ a : unitInterval, fib (0, a) = ((a : ℝ) * ρ) • e := fun a => by
      change (1 - ((0 : unitInterval) : ℝ)) • _ + ((0 : unitInterval) : ℝ) • _ = _
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    have hf1 : ∀ a : unitInterval, fib (1, a) = y ((a : ℝ) * μ) := fun a => by
      change (1 - ((1 : unitInterval) : ℝ)) • _ + ((1 : unitInterval) : ℝ) • _ = _
      rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
    have hbv : ∀ a : unitInterval, bb a = levelPush ξ a₀ (E₀ a) := fun a => by
      change flow ξ (((1 : unitInterval) : ℝ) * _) _ = _
      rw [Set.Icc.coe_one, one_mul]
      rfl
    refine ⟨{ toFun := fun a => Level.hitPoint ξ a₀ (pushOffPoint D u₀ (fib a))
              continuous_toFun := hhc
              map_zero_left := fun a => ?_
              map_one_left := fun a => ?_
              prop' := fun t a ha => ?_ }⟩
    · change _ = bb a
      rw [hbv, hf0]
      exact (hhit a).symm
    · change _ = Gp a
      rw [hf1, hGp]
    · have hfa : fib (t, a) = fib (0, a) := by
        rw [hf0]
        rcases ha with rfl | ha
        · change (1 - (t : ℝ)) • ((((0 : unitInterval) : ℝ) * ρ) • e) +
            (t : ℝ) • y (((0 : unitInterval) : ℝ) * μ) = _
          rw [Set.Icc.coe_zero, zero_mul, zero_mul, zero_smul, hy0, smul_zero, smul_zero,
            add_zero]
        · rw [mem_singleton_iff] at ha
          subst ha
          change (1 - (t : ℝ)) • ((((1 : unitInterval) : ℝ) * ρ) • e) +
            (t : ℝ) • y (((1 : unitInterval) : ℝ) * μ) = _
          rw [Set.Icc.coe_one, one_mul, one_mul, hyμ, ← add_smul, sub_add_cancel, one_smul]
      change Level.hitPoint ξ a₀ (pushOffPoint D u₀ (fib (t, a))) = bb a
      rw [hbv, hfa, hf0]
      exact (hhit a).symm
  exact h12.trans (hbG.hcomp (Path.Homotopic.refl up))

theorem slide_square_loop (m : Marking ξ q s α β x) {i j : Fin α}
    (G : ℝ → HandleSphere (q + 3) → m.level.manifold) (μ : ℝ) (hGc : Continuous (uncurry G))
    (hG0 : G 0 = m.sphere j) (S' : C(HandleSphere (q + 3), m.level.manifold))
    (hS'sp : S' m.spherePoint = m.sphere i m.spherePoint) (θ₀ θh : HandleSphere (q + 3))
    (hGμ : S' θ₀ = G μ θh)
    (hloopQ : ∀ (a : Path m.spherePoint θ₀) (b : Path m.spherePoint θh)
      (Hp : Path (m.level.incl (m.sphere j m.spherePoint)) (m.level.incl (G μ m.spherePoint))),
      (∀ t : unitInterval, Hp t = m.level.incl (G ((t : ℝ) * μ) m.spherePoint)) →
      ∀ bs : Path (m.level.incl (G μ m.spherePoint)) (m.level.incl (S' θ₀)),
        (∀ t, bs t = m.level.incl (G μ (b t))) →
        Path.Homotopic.Quotient.mk (((m.arc i).cast rfl (congrArg m.level.incl hS'sp)).trans
            (a.map (m.continuous_incl.comp S'.continuous))) =
          Path.Homotopic.Quotient.mk (((m.arc j).trans Hp).trans bs))
    (Gp : Path (m.level.incl (m.sphere j θh)) (m.level.incl (S' θ₀)))
    (hGpv : ∀ t : unitInterval, Gp t = m.level.incl (G ((t : ℝ) * μ) θh))
    (ρi : Path m.spherePoint θ₀) (ρj : Path m.spherePoint θh) :
    Path.Homotopic.Quotient.mk (((m.arc i).cast rfl (congrArg m.level.incl hS'sp)).trans
        (ρi.map (m.continuous_incl.comp S'.continuous))) =
      Path.Homotopic.Quotient.mk (((m.arc j).trans
        (ρj.map (m.continuous_incl_sphere j))).trans Gp) := by
  have hGsc : ∀ θ : HandleSphere (q + 3), Continuous fun t : ℝ => m.level.incl (G t θ) :=
    fun θ => m.continuous_incl.comp (hGc.comp (continuous_id.prodMk continuous_const))
  have hGμc : Continuous fun θ => m.level.incl (G μ θ) :=
    m.continuous_incl.comp (hGc.comp (continuous_const.prodMk continuous_id))
  set Hp : Path (m.level.incl (m.sphere j m.spherePoint)) (m.level.incl (G μ m.spherePoint)) :=
    { toFun := fun t => m.level.incl (G ((t : ℝ) * μ) m.spherePoint)
      continuous_toFun := (hGsc m.spherePoint).comp (continuous_subtype_val.mul continuous_const)
      source' := by rw [Set.Icc.coe_zero, zero_mul, hG0]
      target' := by rw [Set.Icc.coe_one, one_mul] } with hHp
  set bs : Path (m.level.incl (G μ m.spherePoint)) (m.level.incl (S' θ₀)) :=
    (ρj.map hGμc).cast rfl (by rw [hGμ]) with hbs
  rw [hloopQ ρi ρj Hp (fun _ => rfl) bs (fun _ => rfl)]
  set Sq : C(unitInterval × HandleSphere (q + 3), c.total) :=
    ⟨fun a => m.level.incl (G ((a.1 : ℝ) * μ) a.2),
      m.continuous_incl.comp (hGc.comp (((continuous_subtype_val.comp continuous_fst).mul
        continuous_const).prodMk continuous_snd))⟩ with hSq
  set idp : Path (0 : unitInterval) 1 :=
    { toFun := id
      continuous_toFun := continuous_id
      source' := rfl
      target' := rfl } with hidp
  set p1 : Path ((0 : unitInterval), m.spherePoint) (0, θh) :=
    (Path.refl (0 : unitInterval)).prod ρj with hp1
  set p2 : Path ((0 : unitInterval), θh) (1, θh) := idp.prod (Path.refl θh) with hp2
  set p3 : Path ((0 : unitInterval), m.spherePoint) (1, m.spherePoint) :=
    idp.prod (Path.refl m.spherePoint) with hp3
  set p4 : Path ((1 : unitInterval), m.spherePoint) (1, θh) :=
    (Path.refl (1 : unitInterval)).prod ρj with hp4
  have : SimplyConnectedSpace (unitInterval × HandleSphere (q + 3)) := by
    have : SimplyConnectedSpace (HandleSphere (q + 3)) :=
      simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
    have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace
      ⟨0, left_mem_Icc.2 zero_le_one⟩
    exact LevelGroup.simplyConnectedSpace_prod
  have hsq : ((p3.trans p4).map Sq.continuous).Homotopic ((p1.trans p2).map Sq.continuous) :=
    (SimplyConnectedSpace.paths_homotopic (p3.trans p4) (p1.trans p2)).map Sq
  have h0 : ∀ θ, Sq (0, θ) = m.level.incl (m.sphere j θ) := fun θ => by
    change m.level.incl (G (((0 : unitInterval) : ℝ) * μ) θ) = _
    rw [Set.Icc.coe_zero, zero_mul, hG0]
  have h1 : ∀ θ, Sq (1, θ) = m.level.incl (G μ θ) := fun θ => by
    change m.level.incl (G (((1 : unitInterval) : ℝ) * μ) θ) = _
    rw [Set.Icc.coe_one, one_mul]
  have h1' : Sq (1, θh) = m.level.incl (S' θ₀) := by rw [h1, hGμ]
  have e1 : ρj.map (m.continuous_incl_sphere j) =
      (p1.map Sq.continuous).cast (h0 m.spherePoint).symm (h0 θh).symm :=
    Path.ext (funext fun t => (h0 _).symm)
  have e2 : Gp = (p2.map Sq.continuous).cast (h0 θh).symm h1'.symm :=
    Path.ext (funext fun t => hGpv t)
  have e3 : Hp = (p3.map Sq.continuous).cast (h0 m.spherePoint).symm (h1 m.spherePoint).symm :=
    Path.ext (funext fun t => rfl)
  have e4 : bs = (p4.map Sq.continuous).cast (h1 m.spherePoint).symm h1'.symm :=
    Path.ext (funext fun t => (h1 _).symm)
  have h := hsq.pathCast (h0 m.spherePoint).symm h1'.symm
  have a1 : ((p3.trans p4).map Sq.continuous).cast (h0 m.spherePoint).symm h1'.symm =
      Hp.trans bs := by
    rw [e3, e4, Path.map_trans]
    rfl
  have a2 : ((p1.trans p2).map Sq.continuous).cast (h0 m.spherePoint).symm h1'.symm =
      (ρj.map (m.continuous_incl_sphere j)).trans Gp := by
    rw [e1, e2, Path.map_trans]
    rfl
  rw [a1, a2] at h
  have h' := Path.Homotopic.Quotient.eq.mpr h
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans (ρj.map _)] at h'
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans (m.arc j),
    Path.Homotopic.Quotient.trans_assoc, h', Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans (m.arc j), Path.Homotopic.Quotient.trans_assoc]

end Novikov.SmoothCobordism.HandleSlide
