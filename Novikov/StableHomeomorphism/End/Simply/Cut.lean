module

public import Novikov.StableHomeomorphism.End.Cut.Level
public import Novikov.StableHomeomorphism.End.Simply.Connected
public import Novikov.StableHomeomorphism.End.Simply.Pushout
public import Novikov.StableHomeomorphism.End.Simply.Span
public import Novikov.StableHomeomorphism.End.Simply.VanKampen
public import Novikov.Fibering.SimplyConnected.Finite

@[expose] public section

noncomputable section

open Set Function Topology Metric Filter
open Novikov.SmoothCobordism Novikov.SmoothCobordism.Whitney
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]
  [IsManifold (closedModel (m + 2)) ∞ W] [T2Space W] [SecondCountableTopology W]

theorem Cut.exists_disc (c : Cut m W) (hm : 4 ≤ m) {V : Set W} (hV : IsOpen V)
    (hK : c.level ⊆ V) {x : W} (hx : x ∈ c.level) (g : FundamentalGroup c.level ⟨x, hx⟩)
    (hg : FundamentalGroup.map (toPart c.level_subset_side hK) ⟨x, hx⟩ g = 1) :
    ∃ j : Plane → W, ContMDiff 𝓘(ℝ, Plane) (closedModel (m + 2)) ∞ j ∧ Injective j ∧
      (∀ v, Injective (mfderiv 𝓘(ℝ, Plane) (closedModel (m + 2)) j v)) ∧
      j ⁻¹' c.side = closedBall 0 1 ∧ (∀ v, ‖v‖ < 1 → j v ∉ c.level) ∧
      (∀ v, ‖v‖ = 1 → fderiv ℝ (c.defining ∘ j) v ≠ 0) ∧ (∀ v, ‖v‖ ≤ 1 → j v ∈ V \ {x}) ∧
      ∃ (y : c.level) (α : Path ⟨x, hx⟩ y) (β : Path y y) (w : C(I, sphere (0 : Plane) 1)),
        (∀ t, (β t).1 = j (w t).1) ∧
          g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (α.trans (β.trans α.symm))) := by
  have : Nonempty W := ⟨x⟩
  set h := c.levelSetHomeomorph with hh
  let x' : c.level := ⟨x, hx⟩
  set s₀ : c.S := h.symm x' with hs₀
  have hs₀x : c.map (s₀, 0) = x := congrArg Subtype.val (h.apply_symm_apply x')
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  have hg' : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
    (congrArg FundamentalGroup.fromPath hp).symm
  set ℓ : Path s₀ s₀ := p.map h.symm.continuous with hℓ
  obtain ⟨b, τ, hb, hbinj, hℓb⟩ := c.exists_circle hm s₀ ℓ
  obtain ⟨ε, hε, hεV⟩ := c.exists_push hV hK
  set ε' : ℝ := min ε (1 / 4) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 4 := min_le_right _ _
  have hε'V (s : c.S) (t : ℝ) (ht : |t| ≤ 2 * ε') : c.map (s, t) ∈ V :=
    hεV s t (ht.trans (by linarith [min_le_left ε (1 / 4)]))
  have hmapc : Continuous c.map := c.smooth.isOpenEmbedding.continuous
  have hcirc (t : I) : ‖(circleLoop t).1‖ = 1 := norm_circlePoint _
  have hbc : Continuous fun t : I => b (circleLoop t).1 := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact ContinuousAt.comp (g := b) (f := fun t : I => (circleLoop t).1) (x := t)
      (hb _ (hcirc t)).1.continuousAt
      (continuous_subtype_val.comp circleLoop.continuous).continuousAt
  have hb01 : b (circleLoop 1).1 = b (circleLoop 0).1 := by rw [circleLoop_zero_one]
  set βS : Path (b (circleLoop 0).1) (b (circleLoop 0).1) :=
    ⟨⟨fun t => b (circleLoop t).1, hbc⟩, rfl, hb01⟩ with hβS
  have hhom := hℓb βS fun _ => rfl
  set y : c.level := h (b (circleLoop 0).1) with hy
  have e0 : h s₀ = x' := h.apply_symm_apply x'
  set α : Path x' y := (τ.map h.continuous).cast e0.symm rfl with hα
  set β : Path y y := βS.map h.continuous with hβ
  have hpαβ : p.Homotopic (α.trans (β.trans α.symm)) := by
    have h1 := hhom.map ⟨h, h.continuous⟩
    have e1 : (ℓ.map h.continuous).cast e0.symm e0.symm = p := by
      ext t
      exact congrArg Subtype.val (h.apply_symm_apply (p t))
    have e2 : ((τ.trans (βS.trans τ.symm)).map h.continuous).cast e0.symm e0.symm =
        α.trans (β.trans α.symm) := by
      ext t
      simp only [Path.cast_coe, Path.map_trans, Path.trans_apply, Path.symm_apply,
        Path.map_coe, Function.comp_apply, hα, hβ]
    obtain ⟨H⟩ := h1
    rw [← e1, ← e2]
    exact ⟨{ toFun := H, continuous_toFun := H.continuous
             map_zero_left := H.apply_zero
             map_one_left := H.apply_one
             prop' := fun s t ht => H.eq_fst s ht }⟩
  have hgαβ : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (α.trans (β.trans α.symm))) :=
    hg'.trans (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hpαβ))
  have hxV : x ∈ V := hK hx
  set z₀ : ↥(c.side ∩ V) := ⟨x, c.level_subset_side hx, hxV⟩ with hz₀
  set incl := toPart (A := c.side) (V := V) c.level_subset_side hK with hincl
  have hβnull : (β.map incl.continuous).Homotopic (Path.refl (incl y)) := by
    have h1 : (p.map incl.continuous).Homotopic (Path.refl z₀) :=
      Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath
        ((congrArg (FundamentalGroup.map incl x') hg').symm.trans hg))
    have h2 : Path.Homotopic.Quotient.mk ((α.trans (β.trans α.symm)).map incl.continuous) =
        Path.Homotopic.Quotient.refl (incl x') :=
      (Path.Homotopic.Quotient.eq.2 (hpαβ.symm.map incl)).trans
        (Path.Homotopic.Quotient.eq.2 h1)
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h2
    refine Path.Homotopic.Quotient.eq.1 ?_
    rw [Path.Homotopic.Quotient.mk_refl]
    have h3 := congrArg (fun q => (Path.Homotopic.Quotient.mk (α.map incl.continuous)).symm.trans
      (q.trans (Path.Homotopic.Quotient.mk (α.map incl.continuous)))) h2
    simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans,
      OAI.Topology.VanKampen.symm_trans_cancel] using h3
  have hlow (t : I) : c.map (b (circleLoop t).1, ε') ∈ c.side ∩ V :=
    ⟨(c.mem_side _ _).2 hε'0.le, hε'V _ _ (by rw [abs_of_pos hε'0]; linarith)⟩
  set γ : Path (⟨_, hlow 0⟩ : ↥(c.side ∩ V)) ⟨_, hlow 0⟩ :=
    { toFun := fun t => ⟨c.map (b (circleLoop t).1, ε'), hlow t⟩
      continuous_toFun := (hmapc.comp (hbc.prodMk continuous_const)).subtype_mk _
      source' := rfl
      target' := Subtype.ext (by
        change c.map (b (circleLoop 1).1, ε') = c.map (b (circleLoop 0).1, ε')
        rw [hb01]) } with hγ
  have hγnull : γ.Homotopic (Path.refl _) := by
    have hmem (z : I × I) : c.map (b (circleLoop z.2).1, (z.1 : ℝ) * ε') ∈ c.side ∩ V := by
      have h0 : 0 ≤ (z.1 : ℝ) * ε' := mul_nonneg z.1.2.1 hε'0.le
      refine ⟨(c.mem_side _ _).2 h0, hε'V _ _ ?_⟩
      rw [abs_of_nonneg h0]
      have := mul_le_of_le_one_left hε'0.le z.1.2.2
      linarith
    set F : C(I × I, ↥(c.side ∩ V)) :=
      ⟨fun z => ⟨c.map (b (circleLoop z.2).1, (z.1 : ℝ) * ε'), hmem z⟩,
        (hmapc.comp ((hbc.comp continuous_snd).prodMk
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const))).subtype_mk _⟩
      with hF
    have hF01 (s : I) : F (s, 0) = F (s, 1) := by
      refine Subtype.ext ?_
      change c.map (b (circleLoop 0).1, (s : ℝ) * ε') = c.map (b (circleLoop 1).1, (s : ℝ) * ε')
      rw [hb01]
    have hF0 : F (0, 0) = incl y := by
      refine Subtype.ext ?_
      change c.map (b (circleLoop 0).1, (0 : ℝ) * ε') = c.map (b (circleLoop 0).1, 0)
      rw [zero_mul]
    have hF1 : F (1, 0) = ⟨_, hlow 0⟩ := by
      refine Subtype.ext ?_
      change c.map (b (circleLoop 0).1, (1 : ℝ) * ε') = c.map (b (circleLoop 0).1, ε')
      rw [one_mul]
    have h1 := homotopic_conj_of_square F hF01 (a := (β.map incl.continuous).cast hF0 hF0)
      (τ := ⟨⟨fun s => F (s, 0), F.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        rfl, rfl⟩) (b := γ.cast hF1 hF1) (fun t => by
        refine Subtype.ext ?_
        change c.map (b (circleLoop t).1, 0) = c.map (b (circleLoop t).1, (0 : ℝ) * ε')
        rw [zero_mul]) (fun _ => rfl) (fun t => by
        refine Subtype.ext ?_
        change c.map (b (circleLoop t).1, ε') = c.map (b (circleLoop t).1, (1 : ℝ) * ε')
        rw [one_mul])
    have h2 : Path.Homotopic.Quotient.mk ((β.map incl.continuous).cast hF0 hF0) =
        Path.Homotopic.Quotient.refl (F (0, 0)) := by
      have key : ∀ (a : ↥(c.side ∩ V)) (ha : a = incl y),
          Path.Homotopic.Quotient.mk ((β.map incl.continuous).cast ha ha) =
            Path.Homotopic.Quotient.refl a := by
        rintro a rfl
        exact Path.Homotopic.Quotient.eq.2 hβnull
      exact key _ hF0
    rw [Path.Homotopic.Quotient.eq.2 h1, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h2
    have key : ∀ (a : ↥(c.side ∩ V)) (ha : a = ⟨_, hlow 0⟩),
        Path.Homotopic.Quotient.mk (γ.cast ha ha) = Path.Homotopic.Quotient.refl a →
          γ.Homotopic (Path.refl _) := by
      rintro a rfl h
      exact Path.Homotopic.Quotient.eq.1 h
    refine key _ hF1 ?_
    set τ' := Path.Homotopic.Quotient.mk (X := ↥(c.side ∩ V))
      ⟨⟨fun s => F (s, 0), F.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        (rfl : F (0, 0) = F (0, 0)), (rfl : F (1, 0) = F (1, 0))⟩ with hτ'
    have h3 := congrArg (fun q => τ'.symm.trans (q.trans τ')) h2
    simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans,
      OAI.Topology.VanKampen.symm_trans_cancel] using h3
  obtain ⟨P, hPi, hP1, hP2⟩ := c.exists_inward hε'0
  have hPV (z : c.side) (hz : z.1 ∈ V) : (P z).1 ∈ V := by
    by_cases hc : ∃ s : c.S, ∃ t ≤ ε', c.map (s, t) = z.1
    · obtain ⟨s, t, ht, hst⟩ := hc
      have e : z = ⟨c.map (s, t), hst ▸ z.2⟩ := Subtype.ext hst.symm
      rw [e, hP1 s t _ ht]
      exact hε'V _ _ (by rw [abs_of_pos hε'0]; linarith)
    · rw [hP2 z fun s t ht hst => hc ⟨s, t, ht, hst⟩]
      exact hz
  set O : Set W := interior c.side ∩ V with hO
  have hOo : IsOpen O := isOpen_interior.inter hV
  set PV : C(↥(c.side ∩ V), O) :=
    ⟨fun z => ⟨(P ⟨z.1, z.2.1⟩).1, hPi _, hPV _ z.2.2⟩,
      (continuous_subtype_val.comp (P.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩ with hPV'
  have hPγ (t : I) : (PV (γ t)).1 = c.map (b (circleLoop t).1, ε') :=
    hP1 _ _ (hlow t).1 le_rfl
  obtain ⟨H⟩ := hγnull.map PV
  have hH0 (t : I) : (H (0, t)).1 = c.map (b (circleLoop t).1, ε') :=
    (congrArg Subtype.val (H.apply_zero t)).trans (hPγ t)
  have hH1 (t : I) : H (1, t) = PV ⟨_, hlow 0⟩ := H.apply_one t
  have hHend (s : I) : H (s, 0) = H (s, 1) :=
    (H.eq_fst s (Or.inl rfl)).trans ((congrArg PV γ.source).trans
      ((congrArg PV γ.target).symm.trans (H.eq_fst s (Or.inr rfl)).symm))
  set r₁ : ℝ := 1 - ε' with hr₁
  have hr₁0 : 0 < r₁ := by rw [hr₁]; linarith
  have hr₁1 : r₁ < 1 := by rw [hr₁]; linarith
  set D : Set Plane := closedBall 0 r₁ with hD
  have hmem (z : I × I) : ((1 - (z.1 : ℝ)) * r₁) • (circleLoop z.2).1 ∈ D := by
    have h0 : 0 ≤ (1 - (z.1 : ℝ)) * r₁ := mul_nonneg (sub_nonneg.2 z.1.2.2) hr₁0.le
    rw [hD, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h0, hcirc, mul_one]
    exact mul_le_of_le_one_left hr₁0.le (by linarith [z.1.2.1])
  set Q : C(I × I, D) := ⟨fun z => ⟨((1 - (z.1 : ℝ)) * r₁) • (circleLoop z.2).1, hmem z⟩,
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const).smul (continuous_subtype_val.comp
        (circleLoop.continuous.comp continuous_snd))).subtype_mk _⟩ with hQ
  have hQs : Surjective Q := by
    rintro ⟨v, hv⟩
    have hv' : ‖v‖ ≤ r₁ := mem_closedBall_zero_iff.1 hv
    have hs : 1 - ‖v‖ / r₁ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨sub_nonneg.2 ((div_le_one hr₁0).2 hv'), ?_⟩
      have := div_nonneg (norm_nonneg v) hr₁0.le
      linarith
    obtain ⟨t, ht⟩ : ∃ t : I, ‖v‖ • (circleLoop t).1 = v := by
      rcases eq_or_ne v 0 with h0 | h0
      · exact ⟨0, by rw [h0, norm_zero, zero_smul]⟩
      obtain ⟨t, ht⟩ := surjective_circleLoop
        ⟨radial v, mem_sphere_zero_iff_norm.2 (norm_radial h0)⟩
      exact ⟨t, by rw [ht]; exact norm_smul_radial v⟩
    refine ⟨(⟨_, hs⟩, t), Subtype.ext ?_⟩
    change ((1 - (1 - ‖v‖ / r₁)) * r₁) • (circleLoop t).1 = v
    rw [sub_sub_cancel, div_mul_cancel₀ _ hr₁0.ne', ht]
  have : CompactSpace D := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hQq : IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous hQs
  set HC : C(I × I, O) := ⟨H, H.continuous⟩ with hHC
  have hfac : FactorsThrough HC Q := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ he
    have he' : ((1 - (s : ℝ)) * r₁) • (circleLoop t).1 =
        ((1 - (s' : ℝ)) * r₁) • (circleLoop t').1 := congrArg Subtype.val he
    have hn (s : I) (t : I) : ‖((1 - (s : ℝ)) * r₁) • (circleLoop t).1‖ = (1 - (s : ℝ)) * r₁ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) hr₁0.le), hcirc, mul_one]
    have hs : s = s' := by
      have h1 := congrArg norm he'
      rw [hn, hn] at h1
      have h2 := mul_right_cancel₀ hr₁0.ne' h1
      exact Subtype.ext (by linarith)
    subst hs
    change H (s, t) = H (s, t')
    rcases eq_or_ne s 1 with h1 | h1
    · rw [h1, hH1, hH1]
    have h2 : (1 - (s : ℝ)) * r₁ ≠ 0 := by
      refine mul_ne_zero (sub_ne_zero.2 fun h => h1 (Subtype.ext h.symm)) hr₁0.ne'
    have h3 : circleLoop t = circleLoop t' := Subtype.ext (smul_right_injective Plane h2 he')
    rcases circleLoop_eq h3 with rfl | ⟨h4, h5⟩
    · rfl
    have h6 : ∀ u : I, u = 0 ∨ u = 1 → H (s, u) = H (s, 0) := by
      rintro u (rfl | rfl)
      · rfl
      · exact (hHend s).symm
    rw [h6 t h4, h6 t' h5]
  set HD : C(D, O) := hQq.lift HC hfac with hHD
  have hHDQ (z : I × I) : HD (Q z) = H z := DFunLike.congr_fun (hQq.lift_comp HC hfac) z
  set g2 : Plane → W := fun v => c.map (b (radial v), 1 - ‖v‖) with hg2
  have hg2v (v : Plane) (hv : v ≠ 0) :
      ContMDiffAt 𝓘(ℝ, Plane) (closedModel (m + 2)) ∞ g2 v ∧
        Injective (mfderiv 𝓘(ℝ, Plane) (closedModel (m + 2)) g2 v) := by
    have hbr := hb (radial v) (norm_radial hv)
    have hr : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ radial v :=
      (contDiffAt_radial hv).contMDiffAt
    have hn : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun v : Plane => 1 - ‖v‖) v :=
      (contDiffAt_const.sub (contDiffAt_norm ℝ hv)).contMDiffAt
    have h1 : ContMDiffAt 𝓘(ℝ, Plane) (closedModel (m + 1)) ∞ (b ∘ radial) v :=
      hbr.1.comp v hr
    have h2 : ContMDiffAt 𝓘(ℝ, Plane) ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) ∞
        (fun v => (b (radial v), 1 - ‖v‖)) v := h1.prodMk hn
    have hl := c.smooth.isLocalDiffeomorph (b (radial v), 1 - ‖v‖)
    refine ⟨(c.smooth.isLocalDiffeomorph.contMDiff.contMDiffAt).comp v h2, ?_⟩
    have h3 := mfderiv_comp v (g := c.map) (f := fun v => (b (radial v), 1 - ‖v‖))
      (hl.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))
    change Injective (mfderiv 𝓘(ℝ, Plane) (closedModel (m + 2))
      (c.map ∘ fun v => (b (radial v), 1 - ‖v‖)) v)
    rw [h3]
    have h4 : Injective (mfderiv 𝓘(ℝ, Plane) ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ))
        (fun v => (b (radial v), 1 - ‖v‖)) v) := by
      change Injective (mfderiv 𝓘(ℝ, Plane) ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ))
        (fun v => ((b ∘ radial) v, 1 - ‖v‖)) v)
      rw [mfderiv_prodMk (h1.mdifferentiableAt (by simp)) (hn.mdifferentiableAt (by simp))]
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have h5 := congrArg Prod.fst hw
      have h6 := congrArg Prod.snd hw
      change mfderiv 𝓘(ℝ, Plane) (closedModel (m + 1)) (b ∘ radial) v w = 0 at h5
      change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) (fun v : Plane => 1 - ‖v‖) v w = 0 at h6
      rw [mfderiv_comp v (hbr.1.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))]
        at h5
      have h7 : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) radial v w = 0 :=
        (injective_iff_map_eq_zero _).1 hbr.2.1 _ h5
      rw [mfderiv_eq_fderiv] at h6 h7
      have h8 : fderiv ℝ (fun v : Plane => ‖v‖) v w = 0 := by
        rw [fderiv_const_sub] at h6
        exact neg_eq_zero.1 h6
      exact eq_zero_of_fderiv_radial hv h7 h8
    exact (hl.isInvertible_mfderiv (by simp)).bijective.injective.comp h4
  have hg2inj : InjOn g2 {0}ᶜ := by
    intro v hv w hw h
    have h1 := c.smooth.isOpenEmbedding.injective h
    have h2 : b (radial v) = b (radial w) := congrArg Prod.fst h1
    have h3 : ‖v‖ = ‖w‖ := by
      have := congrArg Prod.snd h1
      exact sub_right_injective this
    have h4 := hbinj (mem_sphere_zero_iff_norm.2 (norm_radial hv))
      (mem_sphere_zero_iff_norm.2 (norm_radial hw)) h2
    rw [← norm_smul_radial v, ← norm_smul_radial w, h3, h4]
  have hne (v : Plane) (hv : r₁ ≤ ‖v‖) : v ≠ 0 :=
    norm_pos_iff.1 (hr₁0.trans_le hv)
  classical
  set f : Plane → W := fun v => if h : v ∈ D then (HD ⟨v, h⟩).1 else g2 v with hf
  have hfD (v : Plane) (hv : v ∈ D) : f v = (HD ⟨v, hv⟩).1 := dite_eq_left hv
  have hfg (v : Plane) (hv : r₁ ≤ ‖v‖) : f v = g2 v := by
    by_cases h : v ∈ D
    · have h1 : ‖v‖ = r₁ := le_antisymm (mem_closedBall_zero_iff.1 h) hv
      obtain ⟨t, ht⟩ := surjective_circleLoop
        ⟨radial v, mem_sphere_zero_iff_norm.2 (norm_radial (hne v hv))⟩
      have e : Q (0, t) = ⟨v, h⟩ := by
        refine Subtype.ext ?_
        change ((1 - (0 : ℝ)) * r₁) • (circleLoop t).1 = v
        rw [sub_zero, one_mul, ← h1, ht]
        exact norm_smul_radial v
      rw [hfD v h, ← e, hHDQ, hH0, hg2]
      have e2 : (circleLoop t).1 = radial v := congrArg Subtype.val ht
      have e3 : 1 - ‖v‖ = ε' := by rw [h1, hr₁, sub_sub_cancel]
      change _ = c.map (b (radial v), 1 - ‖v‖)
      rw [e2, e3]
    · exact dite_eq_right h
  set K : Set Plane := closedBall 0 (1 + ε') with hKd
  have hfc : ContinuousOn f K := by
    have h1 : ContinuousOn f D := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : D.domRestrict f = fun v : D => (HD v).1 := funext fun v => hfD v.1 v.2
      rw [e]
      exact continuous_subtype_val.comp HD.continuous
    have h2 : ContinuousOn f {v | r₁ ≤ ‖v‖} :=
      ContinuousOn.congr (fun v hv => (hg2v v (hne v hv)).1.continuousAt.continuousWithinAt)
        hfg
    refine (h1.union_of_isClosed h2 isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)).mono fun v _ => ?_
    rcases le_total ‖v‖ r₁ with h | h
    · exact Or.inl (mem_closedBall_zero_iff.2 h)
    · exact Or.inr h
  set L : (ℝ × ℝ) ≃L[ℝ] Plane := ContinuousLinearEquiv.ofFinrankEq (by simp) with hL
  obtain ⟨A⟩ := nonempty_ambient (EV := Fin (m + 2) → ℝ) (V := W)
  obtain ⟨AM⟩ := nonempty_ambient (EV := EuclideanSpace ℝ (Fin 0))
    (V := EuclideanSpace ℝ (Fin 0))
  set Lset : Set Plane := closedBall 0 (1 + ε') ∩ {v | r₁ ≤ ‖v‖} with hLset
  have hLc : IsCompact Lset :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hpre (S : Set Plane) (hS : IsCompact S) : IsCompact (L ⁻¹' S) :=
    L.toHomeomorph.isCompact_preimage.2 hS
  have hsmg (z : ℝ × ℝ) (hz : L z ≠ 0) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (closedModel (m + 2)) ∞ (g2 ∘ L) z ∧
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (closedModel (m + 2)) (g2 ∘ L) z) := by
    have h1 := hg2v (L z) hz
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Plane) ∞ L z :=
      (L.contDiff (n := ∞)).contMDiff.contMDiffAt
    refine ⟨h1.1.comp z h2, ?_⟩
    rw [mfderiv_comp z (h1.1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv (f := L), L.fderiv]
    exact h1.2.comp L.injective
  have himg (S : Set Plane) (z : ℝ × ℝ) : z ∈ L ⁻¹' S ↔ L z ∈ S := Iff.rfl
  obtain ⟨a, ha, hai, haj, hag, -, haO⟩ := exists_disk_embedding (V := W) A AM
    (r := fun _ => x) contMDiff_const (by simp; omega) (by simp; omega)
    (hpre _ (isCompact_closedBall 0 (1 + ε'))) (hpre _ hLc) (f := f ∘ L) (g := g2 ∘ L)
    (hfc.comp L.continuous.continuousOn fun _ h => h) (U := L ⁻¹' {0}ᶜ)
    (isOpen_compl_singleton.preimage L.continuous) (fun z hz => hne _ hz.2)
    (fun z hz => (hsmg z hz).1.contMDiffWithinAt) (fun z hz => (hsmg z (hne _ hz.2)).2)
    (fun z hz w hw h => L.injective (hg2inj (hne _ hz.2) (hne _ hw.2) h))
    (fun z hz => (hfg _ hz.1.2).symm) (ι := Unit)
    (C := fun _ => L ⁻¹' closedBall 0 (1 - ε' / 2)) (O := fun _ => O)
    (fun _ => hpre _ (isCompact_closedBall _ _))
    (fun _ z hz => mem_closedBall_zero_iff.2
      ((mem_closedBall_zero_iff.1 hz).trans (by linarith)))
    (fun _ => hOo) (fun _ z hz => by
      have hz' : ‖L z‖ ≤ 1 - ε' / 2 := mem_closedBall_zero_iff.1 hz
      change f (L z) ∈ O
      by_cases h : L z ∈ D
      · rw [hfD _ h]
        exact (HD _).2
      have h1 : r₁ < ‖L z‖ := not_le.1 fun h' => h (mem_closedBall_zero_iff.2 h')
      rw [hfg _ h1.le]
      rw [hr₁] at h1
      have h2 : 0 < 1 - ‖L z‖ := by linarith
      exact ⟨(c.mem_interior_side _ _).2 h2, hε'V _ _ (by rw [abs_of_pos h2]; linarith)⟩)
  set j : Plane → W := fun v => if ‖v‖ ≤ 1 then a (L.symm v) else g2 v with hj
  have hLL (v : Plane) : L (L.symm v) = v := L.apply_symm_apply v
  have haL (v : Plane) (h1 : r₁ ≤ ‖v‖) (h2 : ‖v‖ ≤ 1 + ε') : a (L.symm v) = g2 v := by
    have h : L.symm v ∈ L ⁻¹' Lset := by
      rw [himg, hLL]
      exact ⟨mem_closedBall_zero_iff.2 h2, h1⟩
    have := hag h
    rwa [comp_apply, hLL] at this
  have hja (v : Plane) (hv : ‖v‖ ≤ 1 + ε') : j v = a (L.symm v) := by
    by_cases h : ‖v‖ ≤ 1
    · exact ite_eq_left h
    · exact (ite_eq_right h).trans (haL v (by linarith [not_le.1 h]) hv).symm
  have hjg (v : Plane) (hv : r₁ ≤ ‖v‖) : j v = g2 v := by
    by_cases h : ‖v‖ ≤ 1
    · exact (ite_eq_left h).trans (haL v hv (by linarith))
    · exact ite_eq_right h
  have haK (v : Plane) (hv : ‖v‖ ≤ 1 + ε') : L.symm v ∈ L ⁻¹' closedBall 0 (1 + ε') := by
    rw [himg, hLL]
    exact mem_closedBall_zero_iff.2 hv
  have haC (v : Plane) (hv : ‖v‖ ≤ 1 - ε' / 2) : a (L.symm v) ∈ O := by
    refine haO () ?_
    rw [himg, hLL]
    exact mem_closedBall_zero_iff.2 hv
  have hjnhds (v : Plane) :
      (‖v‖ < 1 + ε' ∧ j =ᶠ[𝓝 v] a ∘ L.symm) ∨ (r₁ < ‖v‖ ∧ j =ᶠ[𝓝 v] g2) := by
    by_cases h : ‖v‖ < 1 + ε'
    · refine Or.inl ⟨h, ?_⟩
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
      exact hja w (le_of_lt hw)
    · have h1 : r₁ < ‖v‖ := by linarith [not_lt.1 h]
      refine Or.inr ⟨h1, ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with w hw
      exact hjg w (le_of_lt hw)
  have hjs : ContMDiff 𝓘(ℝ, Plane) (closedModel (m + 2)) ∞ j ∧
      ∀ v, Injective (mfderiv 𝓘(ℝ, Plane) (closedModel (m + 2)) j v) := by
    refine ⟨fun v => ?_, fun v => ?_⟩
    all_goals
      rcases hjnhds v with ⟨hv, he⟩ | ⟨hv, he⟩
    · have h1 := (ha _ (haK v hv.le)).self_of_nhds
      exact (h1.comp v (L.symm.contDiff (n := ∞)).contMDiff.contMDiffAt).congr_of_eventuallyEq he
    · exact (hg2v v (hne v hv.le)).1.congr_of_eventuallyEq he
    · have h1 := (ha _ (haK v hv.le)).self_of_nhds
      have h2 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ × ℝ) ∞ L.symm v :=
        (L.symm.contDiff (n := ∞)).contMDiff.contMDiffAt
      rw [he.mfderiv_eq, mfderiv_comp v (h1.mdifferentiableAt (by simp))
        (h2.mdifferentiableAt (by simp)), mfderiv_eq_fderiv (f := L.symm), L.symm.fderiv]
      exact (hai _ (haK v hv.le)).comp L.symm.injective
    · rw [he.mfderiv_eq]
      exact (hg2v v (hne v hv.le)).2
  have hjin (v : Plane) (hv : ‖v‖ ≤ r₁) : j v ∈ O := by
    have h : ‖v‖ ≤ 1 - ε' / 2 := by rw [hr₁] at hv; linarith
    rw [hja v (by linarith)]
    exact haC v h
  have hjout (v : Plane) (hv : r₁ ≤ ‖v‖) : j v = c.map (b (radial v), 1 - ‖v‖) := hjg v hv
  have hjinj : Injective j := by
    have key (u v : Plane) (hu : 1 + ε' < ‖u‖) (h : j u = j v) : u = v := by
      have hu1 : r₁ ≤ ‖u‖ := by linarith
      rcases le_or_gt r₁ ‖v‖ with hv | hv
      · rw [hjg u hu1, hjg v hv] at h
        exact hg2inj (hne u hu1) (hne v hv) h
      · have h1 : j v ∈ c.side := interior_subset (hjin v hv.le).1
        rw [← h, hjout u hu1, c.mem_side] at h1
        linarith
    intro u v h
    by_cases hu : ‖u‖ ≤ 1 + ε'
    swap
    · exact key u v (not_le.1 hu) h
    by_cases hv : ‖v‖ ≤ 1 + ε'
    swap
    · exact (key v u (not_le.1 hv) h.symm).symm
    rw [hja u hu, hja v hv] at h
    exact L.symm.injective (haj (haK u hu) (haK v hv) h)
  have hjside : j ⁻¹' c.side = closedBall 0 1 := by
    ext v
    rw [mem_preimage, mem_closedBall_zero_iff]
    rcases le_or_gt ‖v‖ r₁ with h | h
    · exact iff_of_true (interior_subset (hjin v h).1) (by linarith)
    · rw [hjout v h.le, c.mem_side, sub_nonneg]
  refine ⟨j, hjs.1, hjinj, hjs.2, hjside, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_,
    y, α, β, circleLoop, fun t => ?_, hgαβ⟩
  · rcases le_or_gt ‖v‖ r₁ with h | h
    · rintro ⟨s, hs⟩
      have h1 := (hjin v h).1
      rw [← hs, c.mem_interior_side] at h1
      exact lt_irrefl _ h1
    · rw [hjout v h.le]
      rintro ⟨s, hs⟩
      have h1 := congrArg Prod.snd (c.smooth.isOpenEmbedding.injective hs)
      change (0 : ℝ) = 1 - ‖v‖ at h1
      linarith
  · have hv1 : r₁ < ‖v‖ := by rw [hv]; exact hr₁1
    have he : c.defining ∘ j =ᶠ[𝓝 v] fun w => 1 - ‖w‖ := by
      have ho : IsOpen {w : Plane | r₁ < ‖w‖ ∧ ‖w‖ < 2} :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      filter_upwards [ho.mem_nhds ⟨hv1, by rw [hv]; norm_num⟩] with w hw
      have h1 : r₁ < ‖w‖ := hw.1
      have h2 : ‖w‖ < 2 := hw.2
      rw [comp_apply, hjout w h1.le, c.defining_map]
      refine collarProfile_of_abs_le (abs_le.2 ⟨by linarith, ?_⟩)
      linarith
    have hv0 : v ≠ 0 := hne v hv1.le
    rw [he.fderiv_eq, fderiv_const_sub]
    intro h0
    have h1 := DFunLike.congr_fun (neg_eq_zero.1 h0) v
    have h2 : DifferentiableAt ℝ (fun w : Plane => ‖w‖) v :=
      (contDiffAt_norm ℝ hv0 (n := ∞)).differentiableAt (by simp)
    rw [h2.fderiv_norm_self, zero_apply] at h1
    exact norm_ne_zero_iff.2 hv0 h1
  · rcases le_or_gt ‖v‖ r₁ with h | h
    · refine ⟨(hjin v h).2, fun e => ?_⟩
      have h1 := (hjin v h).1
      rw [mem_singleton_iff.1 e, ← hs₀x, c.mem_interior_side] at h1
      exact lt_irrefl _ h1
    · have h0 : 0 ≤ 1 - ‖v‖ := by linarith
      rw [hjout v h.le]
      refine ⟨hε'V _ _ ?_, fun e => ?_⟩
      · rw [abs_of_nonneg h0]
        rw [hr₁] at h
        linarith
      · have h1 := c.smooth.isOpenEmbedding.injective ((mem_singleton_iff.1 e).trans hs₀x.symm)
        exact (hb _ (norm_radial (hne v h.le))).2.2 (congrArg Prod.fst h1)
  · change c.map (b (circleLoop t).1, 0) = j (circleLoop t).1
    have h1 : r₁ ≤ ‖(circleLoop t).1‖ := by rw [hcirc]; exact hr₁1.le
    rw [hjout _ h1, radial_of_norm_eq_one (hcirc t), hcirc, sub_self]

omit [IsManifold (closedModel (m + 2)) ∞ W] [T2Space W] [SecondCountableTopology W] in
theorem Cut.fg_level (c : Cut m W) {x : W} (hx : x ∈ c.level)
    (hc : IsPathConnected c.level) : Group.FG (FundamentalGroup c.level ⟨x, hx⟩) := by
  set h := c.levelSetHomeomorph with hh
  set x' : c.level := ⟨x, hx⟩ with hx'
  set s₀ : c.S := h.symm x' with hs₀
  have : PathConnectedSpace c.level := isPathConnected_iff_pathConnectedSpace.1 hc
  have : PathConnectedSpace c.S := h.symm.surjective.pathConnectedSpace h.symm.continuous
  let _ : MetricSpace c.S := TopologicalSpace.metrizableSpaceMetric c.S
  have hN : Novikov.Fibering.SimplyConnected.Nice (univ : Set c.S) := by
    refine ⟨dense_univ, fun s U hU => ?_⟩
    set e := chartAt (Fin (m + 1) → ℝ) s with he
    have hs : s ∈ e.source := mem_chart_source _ s
    have h1 : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e s) := by
      refine inter_mem (e.open_target.mem_nhds (e.map_source hs)) ?_
      exact (e.continuousAt_symm (e.map_source hs)).preimage_mem_nhds (by rwa [e.left_inv hs])
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h1
    have hsub : ball (e s) r ⊆ e.target := hball.trans inter_subset_left
    have : ContractibleSpace (ball (e s) r) :=
      (convex_ball _ _).contractibleSpace ⟨e s, mem_ball_self hr⟩
    set g : ball (e s) r → c.S := fun v => e.symm v.1 with hg
    have hge : IsOpenEmbedding g :=
      e.symm.isOpenEmbedding_restrict.comp
        (IsOpenEmbedding.inclusion hsub (isOpen_ball.preimage continuous_subtype_val))
    have hrange : range g = e.symm '' ball (e s) r := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨v.1, v.2, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, rfl⟩
    have hsV : s ∈ range g := by
      rw [hrange]
      exact ⟨e s, mem_ball_self hr, e.left_inv hs⟩
    refine ⟨range g, hge.isOpen_range.mem_nhds hsV, ?_,
      hge.isEmbedding.toHomeomorph.symm.contractibleSpace, fun a ha b hb => ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact (hball v.2).2
    · have h2 : IsPathConnected (range g) := by
        rw [← image_univ]
        have : PathConnectedSpace (ball (e s) r) := by
          infer_instance
        exact isPathConnected_univ.image hge.continuous
      rw [inter_univ] at ha hb ⊢
      exact h2.joinedIn a ha b hb
  obtain ⟨S, hS, hcl, -⟩ := Novikov.Fibering.SimplyConnected.exists_loop_generators hN
    isPathConnected_univ (mem_univ s₀)
  have h1 : Group.FG (OAI.Topology.VanKampen.Loops c.S s₀) := Group.fg_iff.2 ⟨S, hcl, hS⟩
  have h2 : Group.FG (FundamentalGroup c.S s₀) :=
    Group.fg_of_surjective (f := (MulEquiv.inv' (FundamentalGroup c.S s₀)).symm.toMonoidHom)
      (MulEquiv.surjective _)
  have e0 : h s₀ = x' := h.apply_symm_apply x'
  refine Group.fg_of_surjective (f := FundamentalGroup.mapOfEq ⟨h, h.continuous⟩ e0) fun g => ?_
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  set q : Path s₀ s₀ := p.map h.symm.continuous with hq
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q), ?_⟩
  have e1 : (q.map h.continuous).cast e0.symm e0.symm = p := by
    ext t
    exact congrArg Subtype.val (h.apply_symm_apply (p t))
  rw [FundamentalGroup.mapOfEq_apply]
  have e2 : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
    (congrArg FundamentalGroup.fromPath hp).symm
  rw [e2]
  exact congrArg (fun z => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk z)) e1

def CutState {G A B : Type u} [Group G] [Group A] [Group B] (f : G →* A) (g : G →* B) (V : Set W)
    (x : W) (l : List G) (K P Q : Set W) : Prop :=
  ∃ (hKP : K ⊆ P) (hKQ : K ⊆ Q) (hKV : K ⊆ V) (hx : x ∈ K), IsPathConnected K ∧
    ∃ (ψ : G →* FundamentalGroup K ⟨x, hx⟩)
      (α : A →* FundamentalGroup ↥(P ∩ V) ⟨x, hKP hx, hKV hx⟩)
      (β : B →* FundamentalGroup ↥(Q ∩ V) ⟨x, hKQ hx, hKV hx⟩),
      Surjective ψ ∧
        (∀ a, FundamentalGroup.map (toPart hKP hKV) ⟨x, hx⟩ (ψ a) = α (f a)) ∧
        (∀ a, FundamentalGroup.map (toPart hKQ hKV) ⟨x, hx⟩ (ψ a) = β (g a)) ∧
        ∀ a ∈ l, ψ a = 1

omit [T2Space W] [SecondCountableTopology W] in
theorem CutState.symm {G A B : Type u} [Group G] [Group A] [Group B] {f : G →* A} {g : G →* B}
    {V : Set W} {x : W} {l : List G} {K P Q : Set W} (h : CutState f g V x l K P Q) :
    CutState g f V x l K Q P := by
  obtain ⟨hKP, hKQ, hKV, hx, hK, ψ, α, β, hψ, hα, hβ, hl⟩ := h
  exact ⟨hKQ, hKP, hKV, hx, hK, ψ, β, α, hψ, hβ, hα, hl⟩

theorem Cut.exists_next (d : Cut m W) (hm : 4 ≤ m) {G A B : Type u} [Group G] [Group A] [Group B]
    {f : G →* A} {g : G →* B} {V : Set W} (hV : IsOpen V) (hVc : IsPathConnected V) {x : W}
    {l : List G} {r : G} (hr : f r ∈ Subgroup.normalClosure (f '' {a | a ∈ l}))
    (hd : CutState f g V x l d.level d.side d.coside) :
    ∃ (d' : Cut m W) (T : Set W), IsCompact T ∧ T ⊆ V ∧ d'.side ⊆ d.side ∧ d.side \ T ⊆ d'.side ∧
      d.coside ⊆ d'.coside ∧ CutState f g V x (l ++ [r]) d'.level d'.side d'.coside := by
  obtain ⟨hKP, hKQ, hKV, hx, hK, ψ, α, β, hψ, hα, hβ, hl⟩ := hd
  have hαl : Subgroup.normalClosure (f '' {a | a ∈ l}) ≤ α.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨a, ha, rfl⟩
    change α (f a) = 1
    rw [← hα, hl a ha]
    exact map_one _
  have hnull : FundamentalGroup.map (toPart d.level_subset_side hKV) ⟨x, hx⟩ (ψ r) = 1 :=
    (hα r).trans (hαl hr)
  obtain ⟨j, hj, hjinj, himm, hside, hint, htrans, hjO, y, a, b, w, hbw, hψr⟩ :=
    d.exists_disc hm hV hKV hx (ψ r) hnull
  obtain ⟨φ, d', hφ, e, hφj, hbox, hφs, hd'⟩ := d.exists_exchange (k := 2) (l := m) two_pos
    (by omega) j hj hjinj himm hside hint htrans (hV.sdiff isClosed_singleton) hjO
  have hxφ : x ∉ φ '' (closedBall 0 1 ×ˢ univ) := fun h => (hbox h).2 rfl
  obtain ⟨hx', hKV', hK', χ, i, j', hχ, hi, hiA, hjB, hkill⟩ := d.exists_step d' hφ le_rfl
    (by omega) hφs (hbox.trans sdiff_subset) hd' e hx hxφ hKV hK hVc
  set T : Set W := φ '' (closedBall 0 1 ×ˢ closedBall 0 1) with hT
  have hTc : IsCompact T := isCompact_handleBox hφ.isOpenEmbedding.continuous 1 1
  have hTV : T ⊆ V := (image_mono (Set.prod_mono Subset.rfl (subset_univ _))).trans
    (hbox.trans sdiff_subset)
  have h1 : d'.side ⊆ d.side := hd' ▸ sdiff_subset
  have h2 : d.side \ T ⊆ d'.side := by
    rintro z ⟨hz, hzT⟩
    rw [hd']
    refine ⟨hz, ?_⟩
    rintro ⟨p, hp, rfl⟩
    have hp1 : ‖p.1‖ ≤ 1 := (mem_of_preimage_handle hφs p).1 hz
    exact hzT ⟨p, ⟨mem_closedBall_zero_iff.2 hp1,
      mem_closedBall_zero_iff.2 (norm_snd_lt_of_one_lt_handleDefect hp1 hp).le⟩, rfl⟩
  refine ⟨d', T, hTc, hTV, h1, h2, compl_subset_compl.2 (interior_mono h1),
    d'.level_subset_side, d'.level_subset_coside, hKV', hx', hK', χ.comp ψ, ?_⟩
  set E := MulEquiv.ofBijective i hi with hE
  refine ⟨E.symm.toMonoidHom.comp α, j'.comp β, hχ.comp hψ, fun z => ?_, fun z => ?_,
    fun z hz => ?_⟩
  · refine hi.injective ?_
    change i (FundamentalGroup.map (toPart d'.level_subset_side hKV') ⟨x, hx'⟩ (χ (ψ z))) =
      E (E.symm (α (f z)))
    rw [E.apply_symm_apply, hiA, hα]
  · change FundamentalGroup.map (toPart d'.level_subset_coside hKV') ⟨x, hx'⟩ (χ (ψ z)) =
      j' (β (g z))
    rw [hjB, hβ]
  · change χ (ψ z) = 1
    rcases List.mem_append.1 hz with hz | hz
    · rw [hl z hz, map_one]
    · rw [List.mem_singleton.1 hz, hψr]
      refine hkill y a b w fun t => ?_
      rw [hbw t, hφj]
      exact (mem_sphere_zero_iff_norm.1 (w t).2).le

omit [T2Space W] [SecondCountableTopology W] in
theorem exists_simplyConnected_cut (h : W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ)
    (hm : 4 ≤ m) (r : ℝ) :
    ∃ c : Cut m W, c.IsEnd (fun x => (h x).2) r ∧ c.IsSimplyConnected := by
  have : T2Space W := h.symm.t2Space
  have : SecondCountableTopology W := h.secondCountableTopology
  have : SimplyConnectedSpace W := simplyConnectedSpace_of_homeomorph hm h
  set p : W → ℝ := fun x => (h x).2 with hp
  have hpc : Continuous p := continuous_snd.comp h.continuous
  have hsph : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) := by
    have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) := by
      refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < m + 2)
    exact Novikov.SmoothCobordism.Slide.simplyConnectedSpace_sphere
      (by rw [finrank_euclideanSpace_fin]; omega)
  have hpre (J : Set ℝ) :
      Nonempty (↥(p ⁻¹' J) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × J) := by
    have e : p ⁻¹' J = h ⁻¹' (univ ×ˢ J) := by
      ext x
      exact ⟨fun hx => ⟨trivial, hx⟩, fun hx => hx.2⟩
    rw [e]
    exact ⟨(h.sets rfl).trans ((Homeomorph.Set.prod univ J).trans
      ((Homeomorph.Set.univ _).prodCongr (.refl _)))⟩
  have hcontr (J : Set ℝ) (hJ : Convex ℝ J) (hne : J.Nonempty) :
      SimplyConnectedSpace (↥(p ⁻¹' J)) := by
    have : ContractibleSpace J := hJ.contractibleSpace hne
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × J) :=
      Novikov.SmoothCobordism.LevelGroup.simplyConnectedSpace_prod
    obtain ⟨e⟩ := hpre J
    exact e.toHomotopyEquiv.simplyConnectedSpace
  have hconn (J : Set ℝ) (hJ : Convex ℝ J) (hne : J.Nonempty) : IsConnected (p ⁻¹' J) := by
    have := hcontr J hJ hne
    exact (isPathConnected_iff_pathConnectedSpace.2 inferInstance).isConnected
  set V : Set W := p ⁻¹' Ioi r with hVd
  have hVo : IsOpen V := isOpen_Ioi.preimage hpc
  have : SimplyConnectedSpace V := hcontr _ (convex_Ioi r) nonempty_Ioi
  have hVc : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  obtain ⟨S, βc, side, hβc, hcl, hpreim, hfr, hr, b, hb⟩ := exists_initial_level h (r + 1)
  set c₀ : Cut m W := ⟨S, βc, hβc, side, hcl, hpreim, hfr⟩ with hc₀
  set u : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 :=
    ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    with hu
  have hne : ∃ x, b + 1 ≤ p x := ⟨h.symm (u, b + 1), by
    change b + 1 ≤ (h (h.symm (u, b + 1))).2
    rw [h.apply_symm_apply]⟩
  obtain ⟨c₁, h1r, h1b, h1s, h1c, hS⟩ := c₀.exists_connected_sides p hpc (r + 1) b hr hb
    (hconn _ (convex_Iio (r + 1)) nonempty_Iio) (hconn _ (convex_Ioi b) nonempty_Ioi) hne
  have hsideV : c₁.side ⊆ V := fun z hz => show r < p z by
    have : r + 1 ≤ p z := h1r hz
    linarith
  have hKV : c₁.level ⊆ V := c₁.level_subset_side.trans hsideV
  obtain ⟨ε, hε, hεV⟩ := c₁.exists_push hVo hKV
  have hεV' (s : c₁.S) (t : ℝ) (ht : |t| ≤ ε) : c₁.map (s, t) ∈ V := hεV s t (by linarith)
  have hmapc : Continuous c₁.map := c₁.smooth.isOpenEmbedding.continuous
  obtain ⟨s₀⟩ := hS
  set x : W := c₁.map (s₀, 0) with hx
  have hxK : x ∈ c₁.level := ⟨s₀, rfl⟩
  have : LocallyConnectedSpace W := ChartedSpace.locallyConnectedSpace (Fin (m + 2) → ℝ) W
  have : LocallyPathConnectedSpace W :=
    ChartedSpace.locallyPathConnectedSpace (Fin (m + 2) → ℝ) W
  have hray (s : c₁.S) (J : Set ℝ) (hJ : IsPreconnected J) :
      IsPreconnected ((fun t => c₁.map (s, t)) '' J) :=
    hJ.image _ (hmapc.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hthick (D : Set W) (hD : IsConnected D) (J : Set ℝ) (hJ : IsPreconnected J) (h0 : (0 : ℝ) ∈ J)
      (hKD : c₁.level ⊆ D) (hUo : IsOpen (D ∪ c₁.bicollar J)) :
      IsPathConnected (D ∪ c₁.bicollar J) := by
    refine (hUo.isConnected_iff_isPathConnected).1 ⟨hD.nonempty.mono subset_union_left, ?_⟩
    obtain ⟨z, hz⟩ := hD.nonempty
    refine isPreconnected_of_forall z fun y hy => ?_
    rcases hy with hy | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    · exact ⟨D, subset_union_left, hz, hy, hD.isPreconnected⟩
    refine ⟨D ∪ (fun t => c₁.map (s, t)) '' J, union_subset_union_right _ ?_, Or.inl hz,
      Or.inr ⟨t, ht, rfl⟩, ?_⟩
    · rintro _ ⟨t', ht', rfl⟩
      exact ⟨(s, t'), ⟨trivial, ht'⟩, rfl⟩
    · exact hD.isPreconnected.union (c₁.map (s, 0)) (hKD ⟨s, rfl⟩) ⟨0, h0, rfl⟩ (hray s J hJ)
  have hK : IsPathConnected c₁.level := by
    have hU := c₁.isOpen_side_union_bicollar (a := -1) (by norm_num)
    have hV' := c₁.isOpen_coside_union_bicollar (b := 1) one_pos
    have hUc := hthick c₁.side h1s (Ioi (-1)) isPreconnected_Ioi (by norm_num)
      c₁.level_subset_side hU
    have hVc' := hthick c₁.coside h1c (Iio 1) isPreconnected_Iio (by norm_num)
      c₁.level_subset_coside hV'
    have h1 := isPathConnected_inter_of_cover hU hV' (fun y => by
      have hy : y ∈ c₁.side ∪ c₁.coside := by
        rw [c₁.side_union_coside]
        trivial
      exact hy.imp Or.inl Or.inl) hUc hVc' (x := x) (Or.inl (c₁.level_subset_side hxK))
      (Or.inl (c₁.level_subset_coside hxK))
    rw [c₁.inter_union_bicollar (by norm_num) one_pos] at h1
    have : Nonempty (c₁.S × ℝ) := ⟨(s₀, 0)⟩
    set e := c₁.smooth.isOpenEmbedding.toOpenPartialHomeomorph c₁.map with he
    have h2 : ContinuousOn (fun z => c₁.map ((e.symm z).1, 0)) (c₁.bicollar (Ioo (-1) 1)) := by
      refine c₁.continuous_level.comp_continuousOn (continuous_fst.comp_continuousOn
        (e.continuousOn_symm.mono ?_))
      rintro _ ⟨q, -, rfl⟩
      exact e.map_source (by simp [he])
    have h3 : (fun z => c₁.map ((e.symm z).1, 0)) '' c₁.bicollar (Ioo (-1) 1) = c₁.level := by
      have h4 (q : c₁.S × ℝ) : e.symm (c₁.map q) = q :=
        c₁.smooth.isOpenEmbedding.toOpenPartialHomeomorph_left_inv c₁.map
      ext z
      constructor
      · rintro ⟨w, -, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨s, rfl⟩
        refine ⟨c₁.map (s, 0), ⟨(s, 0), ⟨trivial, by norm_num⟩, rfl⟩, ?_⟩
        change c₁.map ((e.symm (c₁.map (s, 0))).1, 0) = c₁.map (s, 0)
        rw [h4]
    exact h3 ▸ h1.image' h2
  have hfg := c₁.fg_level hxK hK
  set fA := FundamentalGroup.map (toPart c₁.level_subset_side hKV) ⟨x, hxK⟩ with hfA
  set fB := FundamentalGroup.map (toPart c₁.level_subset_coside hKV) ⟨x, hxK⟩ with hfB
  have htriv : ∀ (H : Type u) [Group H]
      (α : FundamentalGroup ↥(c₁.side ∩ V) ⟨x, c₁.level_subset_side hxK, hKV hxK⟩ →* H)
      (β : FundamentalGroup ↥(c₁.coside ∩ V) ⟨x, c₁.level_subset_coside hxK, hKV hxK⟩ →* H),
      α.comp fA = β.comp fB → ∀ z, α (fA z) = 1 := by
    intro H _ α β hαβ z
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath z)
    have hz : z = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) :=
      (congrArg FundamentalGroup.fromPath hq).symm
    set ε' : ℝ := min ε (1 / 2) with hε'
    have hε'0 : 0 < ε' := lt_min hε (by norm_num)
    have hε'V (s : c₁.S) (t : ℝ) (ht : |t| < ε') : c₁.map (s, t) ∈ V :=
      hεV' s t (ht.le.trans (min_le_left _ _))
    set U₀ : Set W := c₁.side ∪ c₁.bicollar (Ioi (-ε')) with hU₀
    set V₀ : Set W := c₁.coside ∪ c₁.bicollar (Iio ε') with hV₀
    have hU₀o : IsOpen U₀ := c₁.isOpen_side_union_bicollar (by linarith)
    have hV₀o : IsOpen V₀ := c₁.isOpen_coside_union_bicollar hε'0
    set U : Set V := Subtype.val ⁻¹' U₀ with hUd
    set V₁ : Set V := Subtype.val ⁻¹' V₀ with hV₁d
    have hU₀V : U₀ ⊆ V := by
      rintro y (hy | ⟨⟨s, t⟩, ⟨-, ht : -ε' < t⟩, rfl⟩)
      · exact hsideV hy
      rcases lt_or_ge t 0 with h | h
      · exact hε'V s t (abs_lt.2 ⟨ht, by linarith⟩)
      · exact hsideV ((c₁.mem_side s t).2 h)
    have hinter : U₀ ∩ V₀ = c₁.bicollar (Ioo (-ε') ε') :=
      c₁.inter_union_bicollar (by linarith) hε'0
    have hbiV : c₁.bicollar (Ioo (-ε') ε') ⊆ V := by
      rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact hε'V s t (abs_lt.2 ⟨ht.1, ht.2⟩)
    have hxV : x ∈ V := hKV hxK
    have hxU : (⟨x, hxV⟩ : V) ∈ U := Or.inl (c₁.level_subset_side hxK)
    have hxV₁ : (⟨x, hxV⟩ : V) ∈ V₁ := Or.inl (c₁.level_subset_coside hxK)
    have hUV : IsPathConnected (U ∩ V₁) := by
      have h1 : IsPathConnected (c₁.bicollar (Ioo (-ε') ε')) := by
        have : PathConnectedSpace c₁.level := isPathConnected_iff_pathConnectedSpace.1 hK
        have : PathConnectedSpace c₁.S :=
          c₁.levelSetHomeomorph.symm.surjective.pathConnectedSpace c₁.levelSetHomeomorph.symm.continuous
        have h2 : IsPathConnected (Ioo (-ε') ε') :=
          (convex_Ioo _ _).isPathConnected ⟨0, by linarith, hε'0⟩
        have h3 : IsPathConnected ((univ : Set c₁.S) ×ˢ Ioo (-ε') ε') := by
          have : PathConnectedSpace (Ioo (-ε') ε') := isPathConnected_iff_pathConnectedSpace.1 h2
          have h4 := isPathConnected_range (X := c₁.S × Ioo (-ε') ε')
            (f := fun q => (q.1, (q.2 : ℝ)))
            (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
          have e : range (fun q : c₁.S × Ioo (-ε') ε' => (q.1, (q.2 : ℝ))) =
              univ ×ˢ Ioo (-ε') ε' := by
            ext q
            constructor
            · rintro ⟨w, rfl⟩
              exact ⟨trivial, w.2.2⟩
            · rintro ⟨-, hq⟩
              exact ⟨(q.1, ⟨q.2, hq⟩), rfl⟩
          rwa [e] at h4
        exact h3.image hmapc
      have h2 : U ∩ V₁ = Subtype.val ⁻¹' c₁.bicollar (Ioo (-ε') ε') := by
        rw [hUd, hV₁d, ← preimage_inter, hinter]
      rw [h2]
      exact h1.preimage_coe hbiV
    obtain ⟨ρA, hρA, -⟩ := c₁.exists_retraction c₁.isClosed c₁.isClosed_coside
      (J := Ioi (-ε')) (fun y _ => by
        change y ∈ c₁.side ∪ c₁.coside
        rw [c₁.side_union_coside]
        trivial) (fun s => (c₁.mem_side s 0).2 le_rfl) c₁.frontier_side_subset
    obtain ⟨ρB, hρB, hρB'⟩ := c₁.exists_retraction c₁.isClosed_coside c₁.isClosed
      (J := Iio ε') (fun y _ => by
        change y ∈ c₁.coside ∪ c₁.side
        rw [union_comm, c₁.side_union_coside]
        trivial) (fun s => (c₁.mem_coside s 0).2 le_rfl) c₁.frontier_coside_subset
    have hρBV (y : (c₁.coside ∪ c₁.bicollar (Iio ε') : Set W)) (hy : y.1 ∈ V) : (ρB y).1 ∈ V := by
      by_cases hc : y.1 ∈ c₁.coside
      · have e : y = ⟨y.1, Or.inl hc⟩ := rfl
        rw [e, hρB y.1 hc]
        exact hy
      · obtain ⟨s, hs⟩ := hρB' y hc
        exact hs ▸ hKV ⟨s, rfl⟩
    set rA : C(U, ↥(c₁.side ∩ V)) :=
      ⟨fun y => ⟨(ρA ⟨y.1.1, y.2⟩).1, (ρA ⟨y.1.1, y.2⟩).2, hsideV (ρA ⟨y.1.1, y.2⟩).2⟩,
        (continuous_subtype_val.comp (ρA.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _⟩
      with hrA
    set rB : C(V₁, ↥(c₁.coside ∩ V)) :=
      ⟨fun y => ⟨(ρB ⟨y.1.1, y.2⟩).1, (ρB ⟨y.1.1, y.2⟩).2, hρBV ⟨y.1.1, y.2⟩ y.1.2⟩,
        (continuous_subtype_val.comp (ρB.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _⟩
      with hrB
    have hrAx : rA ⟨⟨x, hxV⟩, hxU⟩ = ⟨x, c₁.level_subset_side hxK, hxV⟩ := by
      have h1 := congrArg Subtype.val (hρA x (c₁.level_subset_side hxK))
      exact Subtype.ext h1
    have hrBx : rB ⟨⟨x, hxV⟩, hxV₁⟩ = ⟨x, c₁.level_subset_coside hxK, hxV⟩ := by
      have h1 := congrArg Subtype.val (hρB x (c₁.level_subset_coside hxK))
      exact Subtype.ext h1
    set toV : C(c₁.level, V) := ⟨inclusion hKV, continuous_inclusion _⟩ with htoV
    have hclassA (ℓ : Path (⟨x, hxK⟩ : c₁.level) ⟨x, hxK⟩)
        (ℓ' : Path (⟨x, hxV⟩ : V) ⟨x, hxV⟩) (hℓ : ∀ t, (ℓ' t).1 = (ℓ t).1) (hℓU : ∀ t, ℓ' t ∈ U) :
        FundamentalGroup.mapOfEq rA hrAx (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (OAI.Topology.VanKampen.restrictPath ℓ' U hℓU))) =
          fA (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) := by
      rw [FundamentalGroup.mapOfEq_apply]
      refine congrArg (fun w => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk w)) ?_
      ext t
      change (ρA ⟨(ℓ' t).1, hℓU t⟩).1 = (ℓ t).1
      have h1 : (ℓ' t).1 ∈ c₁.side := by
        rw [hℓ t]
        exact c₁.level_subset_side (ℓ t).2
      exact (congrArg Subtype.val (hρA _ h1)).trans (hℓ t)
    have hclassB (ℓ : Path (⟨x, hxK⟩ : c₁.level) ⟨x, hxK⟩)
        (ℓ' : Path (⟨x, hxV⟩ : V) ⟨x, hxV⟩) (hℓ : ∀ t, (ℓ' t).1 = (ℓ t).1) (hℓV : ∀ t, ℓ' t ∈ V₁) :
        FundamentalGroup.mapOfEq rB hrBx (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (OAI.Topology.VanKampen.restrictPath ℓ' V₁ hℓV))) =
          fB (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) := by
      rw [FundamentalGroup.mapOfEq_apply]
      refine congrArg (fun w => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk w)) ?_
      ext t
      change (ρB ⟨(ℓ' t).1, hℓV t⟩).1 = (ℓ t).1
      have h1 : (ℓ' t).1 ∈ c₁.coside := by
        rw [hℓ t]
        exact c₁.level_subset_coside (ℓ t).2
      exact (congrArg Subtype.val (hρB _ h1)).trans (hℓ t)
    have hlevel (ℓ : Path (⟨x, hxK⟩ : c₁.level) ⟨x, hxK⟩) :
        α (fA (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))) =
          β (fB (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))) :=
      DFunLike.congr_fun hαβ _
    have hmain := eq_one_of_cover (X := V) (U := U) (V := V₁)
      (hU₀o.preimage continuous_subtype_val) (hV₀o.preimage continuous_subtype_val) (fun y => by
        have hy : y.1 ∈ c₁.side ∪ c₁.coside := by
          rw [c₁.side_union_coside]
          trivial
        exact hy.imp Or.inl Or.inl) hxU hxV₁ hUV (α.comp (FundamentalGroup.mapOfEq rA hrAx))
      (β.comp (FundamentalGroup.mapOfEq rB hrBx)) (fun ℓ h₁ h₂ => ?_) (q.map toV.continuous)
      (fun t => Or.inl (c₁.level_subset_side (q t).2))
    · rw [MonoidHom.comp_apply, hclassA q (q.map toV.continuous) (fun _ => rfl)
        (fun t => Or.inl (c₁.level_subset_side (q t).2))] at hmain
      rwa [hz]
    have hbi (t : I) : (ℓ t).1 ∈ c₁.bicollar (Ioo (-ε') ε') :=
      hinter ▸ ⟨h₁ t, h₂ t⟩
    have : Nonempty (c₁.S × ℝ) := ⟨(s₀, 0)⟩
    set e := c₁.smooth.isOpenEmbedding.toOpenPartialHomeomorph c₁.map with he
    have hinv (w : c₁.S × ℝ) : e.symm (c₁.map w) = w :=
      c₁.smooth.isOpenEmbedding.toOpenPartialHomeomorph_left_inv c₁.map
    set co : I → c₁.S × ℝ := fun t => e.symm (ℓ t).1 with hco
    have hcoc : Continuous co := by
      refine e.continuousOn_symm.comp_continuous
        (continuous_subtype_val.comp ℓ.continuous) fun t => ?_
      obtain ⟨w, -, hw⟩ := hbi t
      rw [← hw]
      exact e.map_source (by simp [he])
    have hcomap (t : I) : c₁.map (co t) = (ℓ t).1 ∧ (co t).2 ∈ Ioo (-ε') ε' := by
      obtain ⟨w, ⟨-, hw⟩, hwt⟩ := hbi t
      have : co t = w := by
        change e.symm (ℓ t).1 = w
        rw [← hwt, hinv]
      rw [this]
      exact ⟨hwt, hw⟩
    have hco0 (t : I) (ht : t = 0 ∨ t = 1) : co t = (s₀, 0) := by
      have h1 : (ℓ t).1 = x := by
        rcases ht with rfl | rfl
        · exact congrArg Subtype.val ℓ.source
        · exact congrArg Subtype.val ℓ.target
      change e.symm (ℓ t).1 = (s₀, 0)
      rw [h1, hx, hinv]
    set q' : Path (⟨x, hxK⟩ : c₁.level) ⟨x, hxK⟩ :=
      { toFun := fun t => ⟨c₁.map ((co t).1, 0), ⟨_, rfl⟩⟩
        continuous_toFun := (c₁.continuous_level.comp (continuous_fst.comp hcoc)).subtype_mk _
        source' := Subtype.ext (by
          change c₁.map ((co 0).1, 0) = x
          rw [hco0 0 (Or.inl rfl)])
        target' := Subtype.ext (by
          change c₁.map ((co 1).1, 0) = x
          rw [hco0 1 (Or.inr rfl)]) } with hq'
    set F : I × I → W := fun w => c₁.map ((co w.2).1, (1 - (w.1 : ℝ)) * (co w.2).2) with hF
    have hFc : Continuous F := hmapc.comp ((continuous_fst.comp (hcoc.comp continuous_snd)).prodMk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_snd.comp (hcoc.comp continuous_snd))))
    have hFbi (w : I × I) : F w ∈ c₁.bicollar (Ioo (-ε') ε') := by
      refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
      have h1 := (hcomap w.2).2
      have h0 : 0 ≤ 1 - (w.1 : ℝ) := sub_nonneg.2 w.1.2.2
      have h2 : |(1 - (w.1 : ℝ)) * (co w.2).2| < ε' := by
        rw [abs_mul, abs_of_nonneg h0]
        refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (by linarith [w.1.2.1])) ?_
        exact abs_lt.2 ⟨h1.1, h1.2⟩
      exact abs_lt.1 h2
    have hF0 (t : I) : F (0, t) = (ℓ t).1 := by
      change c₁.map ((co t).1, (1 - (0 : ℝ)) * (co t).2) = (ℓ t).1
      rw [sub_zero, one_mul]
      exact (hcomap t).1
    have hF1 (t : I) : F (1, t) = (q' t).1 := by
      change c₁.map ((co t).1, (1 - (1 : ℝ)) * (co t).2) = c₁.map ((co t).1, 0)
      rw [sub_self, zero_mul]
    have hFx (s : I) (t : I) (ht : t = 0 ∨ t = 1) : F (s, t) = x := by
      change c₁.map ((co t).1, (1 - (s : ℝ)) * (co t).2) = x
      rw [hco0 t ht, mul_zero]
    set ℓ₁ : Path (⟨x, hxV⟩ : V) ⟨x, hxV⟩ := q'.map toV.continuous with hℓ₁
    have hhomU : (OAI.Topology.VanKampen.restrictPath ℓ U h₁).Homotopic
        (OAI.Topology.VanKampen.restrictPath ℓ₁ U
          fun t => Or.inl (c₁.level_subset_side (q' t).2)) :=
      ⟨{ toFun := fun w => ⟨⟨F w, hbiV (hFbi w)⟩, (hinter.symm ▸ hFbi w : F w ∈ U₀ ∩ V₀).1⟩
         continuous_toFun := (hFc.subtype_mk _).subtype_mk _
         map_zero_left := fun t => Subtype.ext (Subtype.ext (hF0 t))
         map_one_left := fun t => Subtype.ext (Subtype.ext (hF1 t))
         prop' := fun s t ht => Subtype.ext (Subtype.ext
           ((hFx s t ht).trans ((hFx 0 t ht).symm.trans (hF0 t)))) }⟩
    have hhomV : (OAI.Topology.VanKampen.restrictPath ℓ V₁ h₂).Homotopic
        (OAI.Topology.VanKampen.restrictPath ℓ₁ V₁
          fun t => Or.inl (c₁.level_subset_coside (q' t).2)) :=
      ⟨{ toFun := fun w => ⟨⟨F w, hbiV (hFbi w)⟩, (hinter.symm ▸ hFbi w : F w ∈ U₀ ∩ V₀).2⟩
         continuous_toFun := (hFc.subtype_mk _).subtype_mk _
         map_zero_left := fun t => Subtype.ext (Subtype.ext (hF0 t))
         map_one_left := fun t => Subtype.ext (Subtype.ext (hF1 t))
         prop' := fun s t ht => Subtype.ext (Subtype.ext
           ((hFx s t ht).trans ((hFx 0 t ht).symm.trans (hF0 t)))) }⟩
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Path.Homotopic.Quotient.eq.2 hhomU,
      Path.Homotopic.Quotient.eq.2 hhomV]
    exact (congrArg α (hclassA q' ℓ₁ (fun _ => rfl) _)).trans
      ((hlevel q').trans (congrArg β (hclassB q' ℓ₁ (fun _ => rfl) _)).symm)
  obtain ⟨l, hl, hltop⟩ := exists_killList fA fB htriv
  have key : ∀ l, KillList fA fB l → ∃ d : Cut m W, d.side ⊆ V ∧ (∃ b', {z | b' ≤ p z} ⊆ d.side) ∧
      CutState fA fB V x l d.level d.side d.coside := by
    intro l hl
    induction hl with
    | nil =>
      refine ⟨c₁, hsideV, ⟨b + 1, h1b⟩, c₁.level_subset_side, c₁.level_subset_coside, hKV, hxK, hK,
        MonoidHom.id _, MonoidHom.id _, MonoidHom.id _, surjective_id, fun _ => rfl, fun _ => rfl,
        fun a ha => (List.not_mem_nil ha).elim⟩
    | @concat l s _ hs ih =>
      obtain ⟨d, hdV, ⟨b', hb'⟩, hd⟩ := ih
      have hbound (T : Set W) (hT : IsCompact T) (D : Set W) (hD : d.side \ T ⊆ D) :
          ∃ b'', {z | b'' ≤ p z} ⊆ D := by
        obtain ⟨M, hM⟩ := hT.bddAbove_image hpc.continuousOn
        refine ⟨max b' (M + 1), fun z (hz : max b' (M + 1) ≤ p z) =>
          hD ⟨hb' (show b' ≤ p z from (le_max_left _ _).trans hz), fun hzT => ?_⟩⟩
        have h1 : p z ≤ M := hM (mem_image_of_mem p hzT)
        have h2 := (le_max_right b' (M + 1)).trans hz
        linarith
      rcases hs with hs | hs
      · obtain ⟨d', T, hT, -, h1, h2, -, hd'⟩ := d.exists_next hm hVo hVc hs hd
        exact ⟨d', h1.trans hdV, hbound T hT _ h2, hd'⟩
      · have hf : CutState fB fA V x l d.flip.level d.flip.side d.flip.coside := by
          rw [d.flip_level, d.flip_coside, d.flip_side]
          exact hd.symm
        obtain ⟨d'', T, hT, hTV, h1, h2, h3, hd''⟩ := d.flip.exists_next hm hVo hVc hs hf
        have h4 : d''.flip.side ⊆ d.side ∪ T := by
          intro z hz
          by_contra hn
          rw [mem_union, not_or] at hn
          refine hz (interior_maximal (fun w hw => h2 ⟨interior_subset (s := d.coside) hw.1, hw.2⟩)
            (isOpen_interior.inter hT.isClosed.isOpen_compl) ⟨?_, hn.2⟩)
          have h5 : z ∈ d.flip.side := by
            by_contra h6
            rw [d.flip_side] at h6
            exact hn.1 (by
              have h7 : z ∈ d.sideᶜ → z ∈ d.coside := fun h8 h9 => h8 (interior_subset h9)
              exact by_contra fun h10 => h6 (h7 h10))
          have h6 : z ∈ interior d.coside := by
            rw [d.interior_coside]
            exact hn.1
          exact h6
        have h5 : d.side ⊆ d''.flip.side := by
          rw [d''.flip_side, ← d.flip_coside]
          exact h3
        refine ⟨d''.flip, h4.trans (union_subset hdV hTV), ⟨b', hb'.trans h5⟩, ?_⟩
        rw [d''.flip_level, d''.flip_coside, d''.flip_side]
        exact hd''.symm
  obtain ⟨d, hdV, hdb, hKP, hKQ, hKV', hx', hK', ψ, α, β, hψ, -, -, hkill⟩ := key l hl
  have htrivial (z : FundamentalGroup d.level ⟨x, hx'⟩) : z = 1 := by
    obtain ⟨a, rfl⟩ := hψ z
    have h1 : Subgroup.normalClosure {a | a ∈ l} ≤ ψ.ker :=
      Subgroup.normalClosure_le_normal fun a ha => hkill a ha
    exact h1 (hltop ▸ Subgroup.mem_top a)
  have : PathConnectedSpace d.level := isPathConnected_iff_pathConnectedSpace.1 hK'
  have hsc : SimplyConnectedSpace d.level := by
    refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun y γ => ?_⟩
    set τ : Path (⟨x, hx'⟩ : d.level) y := PathConnectedSpace.somePath _ _ with hτ
    have h1 := htrivial (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (τ.trans (γ.trans τ.symm))))
    have h2 : Path.Homotopic.Quotient.mk (τ.trans (γ.trans τ.symm)) =
        Path.Homotopic.Quotient.refl _ :=
      congrArg FundamentalGroup.toPath h1
    refine Path.Homotopic.Quotient.eq.1 ?_
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm] at h2
    have h3 := congrArg (fun q => (Path.Homotopic.Quotient.mk τ).symm.trans
      (q.trans (Path.Homotopic.Quotient.mk τ))) h2
    simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans,
      OAI.Topology.VanKampen.symm_trans_cancel, Path.Homotopic.Quotient.mk_refl] using h3
  have : SimplyConnectedSpace d.S := d.levelSetHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  refine ⟨d, ⟨fun z hz => ?_, hdb⟩, d.isSimplyConnected_of_level⟩
  have : r < p z := hdV hz
  exact this.le

end Novikov.EndCollar
