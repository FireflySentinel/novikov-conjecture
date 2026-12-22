module

public import Novikov.SmoothStructure.Handle.TorusDomain
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Metric Filter
open scoped Real unitInterval

namespace Novikov

open HandleDomain

variable {k n q : ℕ}

def circleCoords (n : ℕ) : EuclideanSpace ℝ (Fin n) →+ Additive (Fin n → Circle) where
  toFun y := Additive.ofMul fun i => Circle.exp (y i * (π / 4))
  map_zero' := by
    refine Additive.toMul.injective (funext fun i => ?_)
    change Circle.exp ((0 : ℝ) * (π / 4)) = 1
    rw [zero_mul, Circle.exp_zero]
  map_add' a b := by
    refine Additive.toMul.injective (funext fun i => ?_)
    change Circle.exp ((a i + b i) * (π / 4)) = _
    rw [add_mul, Circle.exp_add]
    rfl

theorem isOpenQuotientMap_circleCoords (n : ℕ) : IsOpenQuotientMap (circleCoords n) := by
  have q : π / 4 ≠ 0 := div_ne_zero Real.pi_ne_zero four_ne_zero
  have s : ∀ _ : Fin n, Surjective fun t : ℝ => Circle.exp (t * (π / 4)) := by
    intro _ z
    refine ⟨Complex.arg z / (π / 4), ?_⟩
    change Circle.exp (Complex.arg z / (π / 4) * (π / 4)) = z
    rw [div_mul_cancel₀ _ q, Circle.exp_arg]
  have o : ∀ _ : Fin n, IsOpenMap fun t : ℝ => Circle.exp (t * (π / 4)) := fun _ =>
    isLocalHomeomorph_circleExp.isOpenMap.comp (Homeomorph.mulRight₀ (π / 4) q).isOpenMap
  have m : IsOpenMap (Pi.map fun (_ : Fin n) (t : ℝ) => Circle.exp (t * (π / 4))) :=
    IsOpenMap.piMap o (Eventually.of_forall s)
  have c : Continuous (circleCoords n) := by
    refine continuous_ofMul.comp (continuous_pi fun i => ?_)
    exact Circle.exp.continuous.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul continuous_const)
  refine ⟨?_, c, ?_⟩
  · intro z
    choose y hy using fun i => s i (Additive.toMul z i)
    refine ⟨WithLp.toLp 2 y, Additive.toMul.injective (funext fun i => ?_)⟩
    exact hy i
  · exact isOpenMap_ofMul.comp
      (m.comp (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).toHomeomorph.isOpenMap)

abbrev LiftTotal (k n : ℕ) := (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × ℝ

abbrev LiftBase (k n : ℕ) := (EuclideanSpace ℝ (Fin k) × Additive (Fin n → Circle)) × ℝ

def liftProj (k n : ℕ) : LiftTotal k n →+ LiftBase k n :=
  ((AddMonoidHom.id (EuclideanSpace ℝ (Fin k))).prodMap (circleCoords n)).prodMap
    (AddMonoidHom.id ℝ)

theorem isCoveringMap_liftProj (k n : ℕ) : IsCoveringMap (liftProj k n) := by
  have o : IsOpenQuotientMap (liftProj k n) :=
    (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_circleCoords n)).prodMap IsOpenQuotientMap.id
  refine (IsQuotientMap.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (f := liftProj k n) o.isQuotientMap ?_).isCoveringMap
  have d : DiscreteTopology (liftProj k n).ker := by
    refine discreteTopology_of_isOpen_singleton_zero ?_
    have e : ({0} : Set (liftProj k n).ker) = Subtype.val ⁻¹' {p : LiftTotal k n | ‖p.1.2‖ < 8} := by
      ext p
      constructor
      · rintro rfl
        change ‖(0 : EuclideanSpace ℝ (Fin n))‖ < 8
        rw [norm_zero]
        norm_num
      · intro hp
        have z : liftProj k n p.1 = 0 := p.2
        have a : p.1.1.1 = 0 := congrArg (fun w : LiftBase k n => w.1.1) z
        have c : p.1.2 = 0 := congrArg (fun w : LiftBase k n => w.2) z
        have b : circleCoords n p.1.1.2 = 0 := congrArg (fun w : LiftBase k n => w.1.2) z
        have y : p.1.1.2 = 0 := by
          refine PiLp.ext fun i => ?_
          have ci : Circle.exp (p.1.1.2 i * (π / 4)) = 1 :=
            congrFun (congrArg Additive.toMul b) i
          obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 ci
          have e8 : p.1.1.2 i = 8 * m := by
            have pos := Real.pi_pos
            have : p.1.1.2 i * (π / 4) = 8 * m * (π / 4) := by
              rw [hm]
              ring
            exact mul_right_cancel₀ (div_pos pos four_pos).ne' this
          have lt : |p.1.1.2 i| < 8 := by
            have le := PiLp.norm_apply_le p.1.1.2 i
            rw [Real.norm_eq_abs] at le
            exact le.trans_lt hp
          rw [e8, abs_mul] at lt
          have m0 : m = 0 := by
            have q : |(m : ℝ)| < 1 := by
              rw [abs_of_pos (show (0 : ℝ) < 8 by norm_num)] at lt
              linarith
            have r : |m| < 1 := by exact_mod_cast q
            exact Int.abs_lt_one_iff.1 r
          change p.1.1.2 i = 0
          rw [e8, m0, Int.cast_zero, mul_zero]
        refine Subtype.ext (Prod.ext (Prod.ext a y) c)
    rw [e]
    exact (isOpen_lt (continuous_snd.comp continuous_fst).norm continuous_const).preimage
      continuous_subtype_val
  exact ⟨d⟩

theorem exists_torus_lift {k n q : ℕ} (h : k + n = q + 1)
    (g : TorusDomain h × unitInterval ≃ₜ TorusDomain h × unitInterval)
    (W : Set (TorusDomain h × unitInterval)) (Wo : IsOpen W)
    (We : ∀ p : TorusDomain h × unitInterval,
      ‖first (torusConstraint h) p.1‖ = 1 ∨ p.2 = 0 → p ∈ W)
    (gW : EqOn g id W) (gtop : ∀ p, (g p).2 = 1 ↔ p.2 = 1) :
    ∃ G : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval ≃ₜ
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
      (∀ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n), ∀ t : unitInterval,
        ‖z.1‖ ≤ 2 → ‖(G (z, t)).1.1‖ ≤ 2 ∧
          g (cover h z, t) = (cover h (G (z, t)).1, (G (z, t)).2)) ∧
      (∃ δ > 0, ∀ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n), ∀ t : unitInterval,
        2 - δ ≤ ‖z.1‖ ∨ (t : ℝ) ≤ δ → G (z, t) = (z, t)) ∧
      (∀ w, (G w).2 = 1 ↔ w.2 = 1) ∧
      (∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
        ‖w.1.1‖ < 2 ↔ ‖(G w).1.1‖ < 2) ∧
      (∃ C, ∀ w, ‖(G w).1 - w.1‖ ≤ C) := by
  classical
  set f := liftProj k n with hf
  have cov : IsCoveringMap f := isCoveringMap_liftProj k n
  set S : Set (LiftBase k n) :=
    (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ univ) ×ˢ Icc (0 : ℝ) 1 with hS
  set D : Set (LiftTotal k n) := f ⁻¹' S with hD
  let P : D → S := S.restrictPreimage f
  have Pc : IsCoveringMap P :=
    isCoveringMap_iff_isCoveringMapOn_univ.2 (by simpa using cov.isCoveringMapOn.restrictPreimage S)
  have Dc : Convex ℝ D := by
    have e : D = (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ univ) ×ˢ Icc (0 : ℝ) 1 := by
      ext p
      exact ⟨fun hp => ⟨⟨hp.1.1, mem_univ _⟩, hp.2⟩, fun hp => ⟨⟨hp.1.1, mem_univ _⟩, hp.2⟩⟩
    rw [e]
    exact ((convex_closedBall _ _).prod convex_univ).prod (convex_Icc _ _)
  have d0D : (0 : LiftTotal k n) ∈ D := by
    change f 0 ∈ S
    rw [map_zero]
    refine ⟨⟨mem_closedBall_self zero_le_one, mem_univ _⟩, ?_⟩
    exact ⟨le_rfl, zero_le_one⟩
  have : ContractibleSpace D := Dc.contractibleSpace ⟨0, d0D⟩
  have : LocallyPathConnectedSpace D := Dc.locallyPathConnectedSpace
  set d0 : D := ⟨0, d0D⟩ with hd0
  let Φ : S ≃ₜ TorusDomain h × unitInterval :=
    { toFun := fun s => (torusHomeomorph h (⟨s.1.1.1, s.2.1.1⟩, Additive.toMul s.1.1.2),
        ⟨s.1.2, s.2.2⟩)
      invFun := fun p => ⟨((((torusHomeomorph h).symm p.1).1.1,
          Additive.ofMul ((torusHomeomorph h).symm p.1).2), (p.2 : ℝ)),
        ⟨⟨((torusHomeomorph h).symm p.1).1.2, mem_univ _⟩, p.2.2⟩⟩
      left_inv := fun s => by
        refine Subtype.ext ?_
        dsimp only
        rw [Homeomorph.symm_apply_apply]
        rfl
      right_inv := fun p => by
        refine Prod.ext ?_ rfl
        exact (torusHomeomorph h).apply_symm_apply p.1
      continuous_toFun := by
        refine ((torusHomeomorph h).continuous.comp ?_).prodMk ?_
        · refine Continuous.prodMk ?_ ?_
          · exact (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
          · exact continuous_toMul.comp
              (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
        · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        have a : Continuous fun p : TorusDomain h × unitInterval =>
            (torusHomeomorph h).symm p.1 := (torusHomeomorph h).symm.continuous.comp continuous_fst
        refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_) _
        · exact continuous_subtype_val.comp (continuous_fst.comp a)
        · exact continuous_ofMul.comp (continuous_snd.comp a)
        · exact continuous_subtype_val.comp continuous_snd }
  set gS : S ≃ₜ S := (Φ.trans g).trans Φ.symm with hgS
  have ΦgS : ∀ s, Φ (gS s) = g (Φ s) := fun s => Φ.apply_symm_apply _
  have xD : ∀ d : D, ‖d.1.1.1‖ ≤ 1 := fun d => mem_closedBall_zero_iff.1 d.2.1.1
  have tD : ∀ d : D, d.1.2 ∈ Icc (0 : ℝ) 1 := fun d => d.2.2
  have Pv : ∀ d : D, (P d).1 = f d.1 := fun _ => rfl
  have th1 : ∀ p, first (torusConstraint h) (torusHomeomorph h p) = p.1.1 := fun p =>
    congrArg (fun r => r.1.1) ((torusHomeomorph h).symm_apply_apply p)
  have th2 : ∀ p i, second (torusConstraint h) (torusHomeomorph h p) i = (p.2 i : ℂ) := fun p i =>
    congrArg (fun r => ((r.2 i : Circle) : ℂ)) ((torusHomeomorph h).symm_apply_apply p)
  have Φx : ∀ s : S, first (torusConstraint h) (Φ s).1 = s.1.1.1 := fun s => th1 _
  have Φt : ∀ s : S, ((Φ s).2 : ℝ) = s.1.2 := fun _ => rfl
  have Kc : IsCompact Wᶜ := Wo.isClosed_compl.isCompact
  obtain ⟨δ₀, δ0, δ1, hδ⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ p : TorusDomain h × unitInterval,
      1 - δ₀ ≤ ‖first (torusConstraint h) p.1‖ ∨ (p.2 : ℝ) ≤ δ₀ → p ∈ W := by
    set φ : TorusDomain h × unitInterval → ℝ :=
      fun p => min (1 - ‖first (torusConstraint h) p.1‖) (p.2 : ℝ) with hφ
    have φc : Continuous φ := (continuous_const.sub
      ((continuous_first (torusConstraint h)).comp continuous_fst).norm).min
      (continuous_subtype_val.comp continuous_snd)
    have pos : ∀ p ∈ Wᶜ, 0 < φ p := by
      intro p hp
      refine lt_min ?_ ?_
      · refine sub_pos.2 (lt_of_le_of_ne (norm_first_le (torusConstraint h) p.1) fun e => ?_)
        exact hp (We p (Or.inl e))
      · refine lt_of_le_of_ne p.2.2.1 fun e => ?_
        exact hp (We p (Or.inr (Subtype.ext e.symm)))
    obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ Wᶜ, c ≤ φ p := by
      rcases (Wᶜ).eq_empty_or_nonempty with e | e
      · exact ⟨1, one_pos, fun p hp => by
          rw [e] at hp
          exact hp.elim⟩
      obtain ⟨p, hp, mn⟩ := Kc.exists_isMinOn e φc.continuousOn
      exact ⟨φ p, pos p hp, fun p' hp' => mn hp'⟩
    refine ⟨min (c / 2) 1, lt_min (half_pos c0) one_pos, min_le_right _ _, fun p hp => ?_⟩
    by_contra k
    have a := hc p k
    have b : min (c / 2) 1 ≤ c / 2 := min_le_left _ _
    rcases hp with hp | hp
    · have := a.trans (min_le_left _ _)
      linarith
    · have := a.trans (min_le_right _ _)
      linarith
  set Rg : Set D := {d | 1 - δ₀ ≤ ‖d.1.1.1‖ ∨ d.1.2 ≤ δ₀} with hRg
  have gfix : ∀ d ∈ Rg, gS (P d) = P d ∧ gS.symm (P d) = P d := by
    intro d hd
    have w : Φ (P d) ∈ W := by
      refine hδ _ ?_
      rcases hd with hd | hd
      · refine Or.inl ?_
        rw [Φx]
        exact hd
      · exact Or.inr hd
    have e : gS (P d) = P d := by
      refine Φ.injective ?_
      rw [ΦgS]
      exact gW w
    refine ⟨e, ?_⟩
    conv_lhs => rw [← e]
    exact gS.symm_apply_apply _
  have d0R : d0 ∈ Rg := Or.inr (show (0 : ℝ) ≤ δ₀ from δ0.le)
  have Rp : IsPreconnected Rg := by
    set Bt : Set D := {d | d.1.2 ≤ δ₀} with hBt
    have val : IsInducing (Subtype.val : D → LiftTotal k n) := IsInducing.subtypeVal
    have Btp : IsPreconnected Bt := by
      refine val.isPreconnected_image.1 ?_
      have e : Subtype.val '' Bt = D ∩ {p | p.2 ≤ δ₀} := by
        ext p
        exact ⟨fun ⟨d, hd, e⟩ => e ▸ ⟨d.2, hd⟩, fun hp => ⟨⟨p, hp.1⟩, hp.2, rfl⟩⟩
      rw [e]
      exact (Dc.inter (convex_halfSpace_le (LinearMap.snd ℝ _ ℝ).isLinear δ₀)).isPreconnected
    refine isPreconnected_of_forall d0 fun d hd => ?_
    have seg : ∀ s : unitInterval, (d.1.1, (s : ℝ) * d.1.2) ∈ D := by
      intro s
      refine ⟨⟨d.2.1.1, mem_univ _⟩, mul_nonneg s.2.1 (tD d).1, ?_⟩
      exact (mul_le_mul s.2.2 (tD d).2 (tD d).1 zero_le_one).trans_eq (one_mul 1)
    set γ : unitInterval → D := fun s => ⟨(d.1.1, (s : ℝ) * d.1.2), seg s⟩ with hγ
    have γc : Continuous γ := (continuous_const.prodMk
      (continuous_subtype_val.mul continuous_const)).subtype_mk _
    have γ1 : γ 1 = d := Subtype.ext (Prod.ext rfl (one_mul _))
    have γ0 : γ 0 ∈ Bt := by
      change ((0 : unitInterval) : ℝ) * d.1.2 ≤ δ₀
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_mul]
      exact δ0.le
    rcases hd with hd | hd
    swap
    · exact ⟨Bt, fun x hx => Or.inr hx, show (0 : ℝ) ≤ δ₀ from δ0.le, hd, Btp⟩
    refine ⟨Bt ∪ range γ, ?_, Or.inl (show (0 : ℝ) ≤ δ₀ from δ0.le),
      Or.inr ⟨1, γ1⟩, ?_⟩
    · rintro x (hx | ⟨s, rfl⟩)
      · exact Or.inr hx
      · exact Or.inl hd
    · exact Btp.union (γ 0) γ0 (mem_range_self _) (isPreconnected_range γc)
  have lift : ∀ u : S ≃ₜ S, (∀ d ∈ Rg, u (P d) = P d) →
      ∃ F : C(D, D), (∀ d, P (F d) = u (P d)) ∧ ∀ d ∈ Rg, F d = d := by
    intro u hu
    have e0 : P d0 = (⟨u ∘ P, u.continuous.comp Pc.continuous⟩ : C(D, S)) d0 :=
      (hu d0 d0R).symm
    obtain ⟨F, ⟨F0, FP⟩, -⟩ := Pc.existsUnique_continuousMap_lifts
      (⟨u ∘ P, u.continuous.comp Pc.continuous⟩ : C(D, S)) d0 d0 e0
    have FP' : ∀ d, P (F d) = u (P d) := fun d => congrFun FP d
    refine ⟨F, FP', fun d hd => ?_⟩
    have : PreconnectedSpace Rg := isPreconnected_iff_preconnectedSpace.1 Rp
    have k := Pc.eq_of_comp_eq (A := Rg) (g₁ := fun x => F x.1) (g₂ := fun x => x.1)
      (F.continuous.comp continuous_subtype_val) continuous_subtype_val
      (funext fun x => (FP' x.1).trans (hu x.1 x.2)) ⟨d0, d0R⟩ F0
    exact congrFun k ⟨d, hd⟩
  obtain ⟨F, FP, FR⟩ := lift gS fun d hd => (gfix d hd).1
  obtain ⟨F', FP', FR'⟩ := lift gS.symm fun d hd => (gfix d hd).2
  have : PreconnectedSpace D := inferInstance
  have inv : ∀ a b : C(D, D), ∀ u v : S → S, (∀ d, P (a d) = u (P d)) → (∀ d, P (b d) = v (P d)) →
      (∀ s, u (v s) = s) → a d0 = d0 → b d0 = d0 → ∀ d, a (b d) = d := by
    intro a b u v ha hb uv a0 b0 d
    have k := Pc.eq_of_comp_eq (A := D) (g₁ := fun x => a (b x)) (g₂ := id)
      (a.continuous.comp b.continuous) continuous_id
      (funext fun x => by
        change P (a (b x)) = P x
        rw [ha, hb, uv]) d0 (by
        change a (b d0) = d0
        rw [b0, a0])
    exact congrFun k d
  have FF' : ∀ d, F (F' d) = d :=
    inv F F' gS gS.symm FP FP' gS.apply_symm_apply (FR _ d0R) (FR' _ d0R)
  have F'F : ∀ d, F' (F d) = d :=
    inv F' F gS.symm gS FP' FP gS.symm_apply_apply (FR' _ d0R) (FR _ d0R)
  have dom : ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
      ((clampBall ((2 : ℝ)⁻¹ • w.1.1), w.1.2), (w.2 : ℝ)) ∈ D := fun w =>
    ⟨⟨mem_closedBall_zero_iff.2 (norm_clampBall _), mem_univ _⟩, w.2.2⟩
  set inD : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval → D :=
    fun w => ⟨((clampBall ((2 : ℝ)⁻¹ • w.1.1), w.1.2), (w.2 : ℝ)), dom w⟩ with hinD
  set out : D → (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval :=
    fun d => (((2 : ℝ) • d.1.1.1, d.1.1.2), ⟨d.1.2, tD d⟩) with hout
  have inDc : Continuous inD := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_) _
    · exact continuous_clampBall.comp
        ((continuous_fst.comp continuous_fst).const_smul (2 : ℝ)⁻¹)
    · exact continuous_snd.comp continuous_fst
    · exact continuous_subtype_val.comp continuous_snd
  have outc : Continuous out := by
    refine Continuous.prodMk (Continuous.prodMk ?_ ?_) (Continuous.subtype_mk ?_ _)
    · exact (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).const_smul (2 : ℝ)
    · exact continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
    · exact continuous_snd.comp continuous_subtype_val
  have io : ∀ d, inD (out d) = d := by
    intro d
    refine Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl)
    change clampBall ((2 : ℝ)⁻¹ • (2 : ℝ) • d.1.1.1) = d.1.1.1
    rw [inv_smul_smul₀ two_ne_zero, clampBall_of_le (xD d)]
  have oi : ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
      ‖w.1.1‖ ≤ 2 → out (inD w) = w := by
    intro w hw
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    change (2 : ℝ) • clampBall ((2 : ℝ)⁻¹ • w.1.1) = w.1.1
    rw [clampBall_of_le (norm_half_le hw), smul_inv_smul₀ two_ne_zero]
  have onB : ∀ d, ‖(out d).1.1‖ ≤ 2 := by
    intro d
    change ‖(2 : ℝ) • d.1.1.1‖ ≤ 2
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith [xD d]
  have nx : ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
      ‖w.1.1‖ ≤ 2 → ‖(inD w).1.1.1‖ = ‖w.1.1‖ / 2 := by
    intro w hw
    change ‖clampBall ((2 : ℝ)⁻¹ • w.1.1)‖ = _
    rw [clampBall_of_le (norm_half_le hw), norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    ring
  set ext : C(D, D) → (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval →
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval :=
    fun a w => if ‖w.1.1‖ ≤ 2 then out (a (inD w)) else w with hext
  have edge : ∀ a : C(D, D), (∀ d ∈ Rg, a d = d) →
      ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
      ‖w.1.1‖ ≤ 2 → 2 - δ₀ ≤ ‖w.1.1‖ ∨ (w.2 : ℝ) ≤ δ₀ → out (a (inD w)) = w := by
    intro a ha w hw c
    have m : inD w ∈ Rg := by
      rcases c with c | c
      · refine Or.inl ?_
        rw [nx w hw]
        linarith
      · exact Or.inr c
    rw [ha _ m, oi w hw]
  have extc : ∀ a : C(D, D), (∀ d ∈ Rg, a d = d) → Continuous (ext a) := by
    intro a ha
    refine Continuous.if_le (outc.comp (a.continuous.comp inDc)) continuous_id
      (continuous_fst.comp continuous_fst).norm continuous_const fun w hw => ?_
    exact edge a ha w hw.le (Or.inl (by rw [hw]; linarith))
  have extin : ∀ a : C(D, D), ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      × unitInterval, ‖w.1.1‖ ≤ 2 → ext a w = out (a (inD w)) := fun a w hw => ite_eq_left hw
  have extout : ∀ a : C(D, D), ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      × unitInterval, ¬‖w.1.1‖ ≤ 2 → ext a w = w := fun a w hw => ite_eq_right hw
  have extinv : ∀ a b : C(D, D), (∀ d, a (b d) = d) → ∀ w, ext a (ext b w) = w := by
    intro a b ab w
    by_cases hw : ‖w.1.1‖ ≤ 2
    · rw [extin b w hw, extin a _ (onB _), io, ab, oi w hw]
    · rw [extout b w hw, extout a w hw]
  let G : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval ≃ₜ
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval :=
    { toFun := ext F
      invFun := ext F'
      left_inv := extinv F' F F'F
      right_inv := extinv F F' FF'
      continuous_toFun := extc F FR
      continuous_invFun := extc F' FR' }
  have Ge : ∀ w, G w = ext F w := fun _ => rfl
  have cv : ∀ d : D, cover h (out d).1 = (Φ (P d)).1 := by
    intro d
    refine ext_first_second (torusConstraint h) ?_ (funext fun i => ?_)
    · rw [first_cover h (onB d), Φx]
      change (2 : ℝ)⁻¹ • (2 : ℝ) • d.1.1.1 = d.1.1.1
      rw [inv_smul_smul₀ two_ne_zero]
    · rw [second_cover]
      exact (th2 (⟨(P d).1.1.1, (P d).2.1.1⟩, Additive.toMul (P d).1.1.2) i).symm
  have ct : ∀ d : D, (out d).2 = (Φ (P d)).2 := fun _ => rfl
  refine ⟨G, fun z t hz => ?_, ⟨δ₀, δ0, fun z t c => ?_⟩, fun w => ?_, fun w => ?_, ?_⟩
  · have e : G (z, t) = out (F (inD (z, t))) := extin F _ hz
    rw [e]
    refine ⟨onB _, ?_⟩
    have a : (cover h z, t) = Φ (P (inD (z, t))) := by
      have b := cv (inD (z, t))
      rw [oi (z, t) hz] at b
      refine Prod.ext b ?_
      rw [← ct, oi (z, t) hz]
    rw [a, ← ΦgS, ← FP, cv]
    exact Prod.ext rfl (ct _).symm
  · rw [Ge]
    by_cases hz : ‖z.1‖ ≤ 2
    · rw [extin F (z, t) hz]
      exact edge F FR (z, t) hz c
    · exact extout F (z, t) hz
  · rw [Ge]
    by_cases hw : ‖w.1.1‖ ≤ 2
    · rw [extin F w hw]
      have a : ((out (F (inD w))).2 : ℝ) = ((g (Φ (P (inD w)))).2 : ℝ) := by
        rw [ct, FP, ΦgS]
      have b : ((Φ (P (inD w))).2) = w.2 := by
        rw [← ct, oi w hw]
      constructor
      · intro k
        have c : (g (Φ (P (inD w)))).2 = 1 := Subtype.ext (a.symm.trans (congrArg Subtype.val k))
        rw [← b]
        exact (gtop _).1 c
      · intro k
        have c := (gtop (Φ (P (inD w)))).2 (b.trans k)
        exact Subtype.ext (a.trans (congrArg Subtype.val c))
    · rw [extout F w hw]
  · have fix : ∀ v : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
        ‖v.1.1‖ = 2 → G v = v := by
      intro v hv
      rw [Ge, extin F v hv.le]
      exact edge F FR v hv.le (Or.inl (by rw [hv]; linarith))
    have le : ∀ v, ‖v.1.1‖ ≤ 2 → ‖(G v).1.1‖ ≤ 2 := by
      intro v hv
      rw [Ge, extin F v hv]
      exact onB _
    constructor
    · intro k
      refine lt_of_le_of_ne (le w k.le) fun e => ?_
      have a := G.injective (fix (G w) e)
      rw [a] at e
      exact k.ne e
    · intro k
      by_cases hw : ‖w.1.1‖ ≤ 2
      · refine lt_of_le_of_ne hw fun e => ?_
        rw [fix w e] at k
        exact k.ne e
      · rw [Ge, extout F w hw] at k
        exact absurd k.le hw
  · set τ : (Fin n → ℤ) → LiftTotal k n :=
      fun m => ((0, WithLp.toLp 2 fun i => 8 * (m i : ℝ)), 0) with hτ
    have fτ : ∀ m, f (τ m) = 0 := by
      intro m
      refine Prod.ext (Prod.ext rfl ?_) rfl
      refine Additive.toMul.injective (funext fun i => ?_)
      change Circle.exp (8 * (m i : ℝ) * (π / 4)) = 1
      exact Circle.exp_eq_one.2 ⟨m i, by ring⟩
    have addD : ∀ m, ∀ d : D, d.1 + τ m ∈ D := by
      intro m d
      change f (d.1 + τ m) ∈ S
      rw [map_add, fτ, add_zero]
      exact d.2
    set T : (Fin n → ℤ) → D → D := fun m d => ⟨d.1 + τ m, addD m d⟩ with hT
    have Tc : ∀ m, Continuous (T m) := fun m =>
      (continuous_subtype_val.add continuous_const).subtype_mk _
    have PT : ∀ m d, P (T m d) = P d := by
      intro m d
      refine Subtype.ext ?_
      change f (d.1 + τ m) = f d.1
      rw [map_add, fτ, add_zero]
    have equi : ∀ m d, F (T m d) = T m (F d) := by
      intro m d
      have a : T m d0 ∈ Rg := by
        refine Or.inr ?_
        change (0 : ℝ) + 0 ≤ δ₀
        rw [add_zero]
        exact δ0.le
      have k := Pc.eq_of_comp_eq (A := D) (g₁ := fun x => F (T m x)) (g₂ := fun x => T m (F x))
        (F.continuous.comp (Tc m)) ((Tc m).comp F.continuous)
        (funext fun x => by
          change P (F (T m x)) = P (T m (F x))
          rw [FP, PT, PT, FP]) d0 (by
          rw [FR _ a, FR _ d0R])
      exact congrFun k d
    set K : Set D := Subtype.val ⁻¹' ((closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ
      (WithLp.toLp 2 '' univ.pi fun _ : Fin n => Icc (0 : ℝ) 8)) ×ˢ Icc (0 : ℝ) 1) with hK
    have Kc' : IsCompact K := by
      have c : IsCompact ((closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ
          (WithLp.toLp 2 '' univ.pi fun _ : Fin n => Icc (0 : ℝ) 8)) ×ˢ Icc (0 : ℝ) 1) :=
        ((isCompact_closedBall _ _).prod ((isCompact_univ_pi fun _ => isCompact_Icc).image
          (PiLp.continuous_toLp 2 _))).prod isCompact_Icc
      refine IsInducing.subtypeVal.isCompact_preimage' c fun p hp => ?_
      refine ⟨⟨p, ⟨⟨hp.1.1, mem_univ _⟩, hp.2⟩⟩, rfl⟩
    have disp : Continuous fun d : D => ‖(out (F d)).1 - (out d).1‖ :=
      ((continuous_fst.comp (outc.comp F.continuous)).sub (continuous_fst.comp outc)).norm
    obtain ⟨C, hC⟩ := Kc'.exists_bound_of_continuousOn disp.continuousOn
    refine ⟨max C 0, fun w => ?_⟩
    by_cases hw : ‖w.1.1‖ ≤ 2
    swap
    · rw [Ge, extout F w hw, sub_self, norm_zero]
      exact le_max_right _ _
    set d := inD w with hd
    set m : Fin n → ℤ := fun i => -⌊d.1.1.2 i / 8⌋ with hm
    have dK : T m d ∈ K := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change d.1.1.1 + 0 ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1
        rw [add_zero]
        exact d.2.1.1
      · refine ⟨fun i => d.1.1.2 i + 8 * (m i : ℝ), fun i _ => ?_, rfl⟩
        have a := Int.floor_le (d.1.1.2 i / 8)
        have b := Int.lt_floor_add_one (d.1.1.2 i / 8)
        change d.1.1.2 i + 8 * ((-⌊d.1.1.2 i / 8⌋ : ℤ) : ℝ) ∈ Icc (0 : ℝ) 8
        rw [Int.cast_neg]
        constructor <;> linarith
      · change d.1.2 + 0 ∈ Icc (0 : ℝ) 1
        rw [add_zero]
        exact tD d
    have shift : ∀ x : D, (out (T m x)).1 = (out x).1 + (0, (τ m).1.2) := by
      intro x
      refine Prod.ext ?_ rfl
      change (2 : ℝ) • (x.1.1.1 + 0) = (2 : ℝ) • x.1.1.1 + 0
      rw [add_zero, add_zero]
    have b := hC _ dK
    rw [equi, shift, shift, add_sub_add_right_eq_sub, Real.norm_of_nonneg (norm_nonneg _)] at b
    have e : (G w).1 - w.1 = (out (F d)).1 - (out d).1 := by
      rw [Ge, extin F w hw, hd, oi w hw]
    rw [e]
    exact b.trans (le_max_left _ _)

end Novikov
