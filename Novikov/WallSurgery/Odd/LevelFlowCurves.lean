module

public import Novikov.WallSurgery.Odd.LevelFlowInvariance
public import Novikov.SmoothCobordism.LevelGroup.Basic
public import Novikov.SmoothCobordism.Rearrange.Orbits
public import Novikov.SmoothCobordism.Slide.Critical
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric MeasureTheory
open scoped Manifold ContDiff NNReal

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism Novikov.SmoothCobordism.Rearrange
  Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {g : c.MorseFunction}
  {N : ℕ} {e : c.total → EuclideanSpace ℝ (Fin N)}

def velocity (η : g.GradientLikeField) (e : c.total → EuclideanSpace ℝ (Fin N)) (x : c.total) :
    EuclideanSpace ℝ (Fin N) :=
  (rate η x)⁻¹ • (show EuclideanSpace ℝ (Fin N) from
    mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x (η.toFun x))

structure IsLevelCurve (η : g.GradientLikeField) (e : c.total → EuclideanSpace ℝ (Fin N))
    (x : c.total) (m M : ℝ) (δ : ℝ → c.total) : Prop where
  low : m ≤ 0
  high : 0 ≤ M
  zero : δ 0 = x
  regular : ∀ τ ∈ Icc m M, δ τ ∉ g.criticalPoints
  value : ∀ τ ∈ Icc m M, g (δ τ) = g x + τ
  deriv : ∀ τ ∈ Icc m M, HasDerivWithinAt (fun r => e (δ r)) (velocity η e (δ τ)) (Icc m M) τ

theorem IsLevelCurve.continuousOn {η : g.GradientLikeField} (hemb : IsClosedEmbedding e)
    {x : c.total} {m M : ℝ} {δ : ℝ → c.total} (h : IsLevelCurve η e x m M δ) :
    ContinuousOn δ (Icc m M) := by
  refine hemb.isEmbedding.continuousOn_iff.2 fun t ht => ?_
  exact (h.deriv t ht).continuousWithinAt

theorem isLevelCurve_const (η : g.GradientLikeField) {x : c.total}
    (hx : x ∉ g.criticalPoints) : IsLevelCurve η e x 0 0 fun _ => x where
  low := le_rfl
  high := le_rfl
  zero := rfl
  regular _ _ := hx
  value τ hτ := by
    have : τ = 0 := le_antisymm hτ.2 hτ.1
    rw [this, add_zero]
  deriv τ _ := by
    rw [Icc_self, hasDerivWithinAt_iff_hasFDerivWithinAt]
    exact HasFDerivWithinAt.of_subsingleton subsingleton_singleton

theorem exists_level_bump {K : Set c.total} (hK : IsClosed K)
    (hd : Disjoint K g.criticalPoints) (η : g.GradientLikeField) :
    ∃ φ : c.total → ℝ, ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ φ ∧
      (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ K, φ x = 0) ∧
      (∀ x, (cobordismModel (k + 1)).IsBoundaryPoint x → φ x = 0) ∧
      ∀ x ∈ g.criticalPoints, φ x = 1 := by
  have hb : IsClosed ((cobordismModel (k + 1)).boundary c.total) := by
    rw [c.boundary_total]
    exact (((isCompact_range c.lower_isSmoothEmbedding.contMDiff.continuous).isClosed.union
      (isCompact_range c.side_isSmoothEmbedding.contMDiff.continuous).isClosed).union
      (isCompact_range c.upper_isSmoothEmbedding.contMDiff.continuous).isClosed)
  obtain ⟨φ, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (cobordismModel (k + 1)) (n := (⊤ : ℕ∞)) (hK.union hb) (isClosed_criticalPoints η)
    (disjoint_union_left.2 ⟨hd, disjoint_left.2 fun x hx hc =>
      ((cobordismModel (k + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1
        (g.isInteriorPoint_of_isCriticalPoint x hc) hx⟩)
  exact ⟨φ, φ.contMDiff, h01, fun x hx => h0 (Or.inl hx), fun x hx => h0 (Or.inr hx),
    fun x hx => h1 hx⟩

theorem rate_side (η : g.GradientLikeField) (β : B) (t : unitInterval) :
    rate η (c.side (β, t)) = 1 := by
  have hcurve := LevelGroup.isMIntegralCurveOn_side_curve (ξ := η) β (t : ℝ) t.2
  have hf : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ) g
      (c.side (β, projIcc (0 : ℝ) 1 zero_le_one t)) := g.contMDiff.mdifferentiableAt (by simp)
  have h := hf.hasMFDerivAt.comp_hasMFDerivWithinAt (t : ℝ) hcurve
  have h' : HasFDerivWithinAt (𝕜 := ℝ)
      (fun r : ℝ => (show ℝ from g (c.side (β, projIcc (0 : ℝ) 1 zero_le_one r))))
      (show ℝ →L[ℝ] ℝ from (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g
        (c.side (β, projIcc (0 : ℝ) 1 zero_le_one t))).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (η.toFun (c.side (β, projIcc (0 : ℝ) 1 zero_le_one t)))))
      (Icc 0 1) t := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h
  have h1 := h'.hasDerivWithinAt
  have h2 : HasDerivWithinAt
      (fun r : ℝ => (show ℝ from g (c.side (β, projIcc (0 : ℝ) 1 zero_le_one r)))) 1
      (Icc 0 1) t := by
    refine (hasDerivWithinAt_id (t : ℝ) (Icc 0 1)).congr_of_mem (fun r hr => ?_) t.2
    change g (c.side (β, projIcc (0 : ℝ) 1 zero_le_one r)) = r
    rw [g.apply_side, projIcc_of_mem zero_le_one hr]
  have h3 := (uniqueDiffOn_Icc (zero_lt_one' ℝ) (t : ℝ) t.2).eq_deriv _ h1 h2
  change (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g
    (c.side (β, projIcc (0 : ℝ) 1 zero_le_one t)) ((1 : ℝ) •
      η.toFun (c.side (β, projIcc (0 : ℝ) 1 zero_le_one t)))) = 1 at h3
  rw [one_smul, projIcc_val] at h3
  exact h3

structure BumpFlow (η : g.GradientLikeField) (e : c.total → EuclideanSpace ℝ (Fin N))
    (φ : c.total → ℝ) where
  Φ : c.total → ℝ → c.total
  F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  K : ℝ≥0
  lipschitz : LipschitzWith K F
  velocity_eq : ∀ x, φ x = 0 → F (e x) = velocity η e x
  Θ : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)
  smooth : ContDiff ℝ ∞ (uncurry Θ)
  zero : ∀ q, Θ q 0 = q
  deriv : ∀ q t, HasDerivAt (Θ q) (F (Θ q t)) t
  spec : ∀ x t, t ∈ Icc (-g x) (1 - g x) → e (Φ x t) = Θ (e x) t
  mono : ∀ x s t, s ∈ Icc (-g x) (1 - g x) → t ∈ Icc (-g x) (1 - g x) → s ≤ t →
    g (Φ x t) - g (Φ x s) ∈ Icc 0 (t - s)
  unit : ∀ x m M, -g x ≤ m → m ≤ 0 → 0 ≤ M → M ≤ 1 - g x →
    (∀ τ ∈ Icc m M, φ (Φ x τ) = 0) → IsLevelCurve η e x m M (Φ x)

theorem nonempty_bumpFlow (η : g.GradientLikeField)
    (he : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hemb : IsClosedEmbedding e)
    (hinj : ∀ x, Injective (mfderiv (cobordismModel (k + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x))
    {φ : c.total → ℝ} (hφ : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ φ)
    (h01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hbd : ∀ x, (cobordismModel (k + 1)).IsBoundaryPoint x → φ x = 0)
    (hcr : ∀ x ∈ g.criticalPoints, φ x = 1) : Nonempty (BumpFlow η e φ) := by
  rcases isEmpty_or_nonempty c.total with hE | hE
  · exact ⟨{ Φ := fun x _ => x, F := fun _ => 0, K := 0,
             lipschitz := LipschitzWith.const 0, velocity_eq := fun x => isEmptyElim x,
             Θ := fun q _ => q, smooth := contDiff_fst, zero := fun _ => rfl,
             deriv := fun q t => hasDerivAt_const t q, spec := fun x => isEmptyElim x,
             mono := fun x => isEmptyElim x, unit := fun x => isEmptyElim x }⟩
  have hden : ∀ x, 0 < rate η x + φ x := by
    intro x
    by_cases hx : x ∈ g.criticalPoints
    · rw [rate_eq_zero η hx, hcr x hx, zero_add]
      exact one_pos
    · exact add_pos_of_pos_of_nonneg (rate_pos η hx) (h01 x).1
  set W : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x :=
    fun x => (rate η x + φ x)⁻¹ • η.toFun x with hWd
  have hW : ContMDiff (cobordismModel (k + 1)) (cobordismModel (k + 1)).tangent ∞
      fun x => (⟨x, W x⟩ : TangentBundle (cobordismModel (k + 1)) c.total) :=
    (((contMDiff_rate η).add hφ).inv₀ fun x => (hden x).ne').smul_section η.contMDiff
  have hsm : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
      fun x => (show EuclideanSpace ℝ (Fin N) from mfderiv (cobordismModel (k + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x (W x)) := by
    have h1 := he.contMDiff_tangentMap (m := ∞) (by simp)
    exact contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin N))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) |>.comp (h1.comp hW)
  obtain ⟨F, hF, hFc, hFe⟩ := exists_ambient_extension he hemb hinj _ hsm
  obtain ⟨K, hK⟩ := (hF.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).lipschitzWith_of_hasCompactSupport
    hFc one_ne_zero
  obtain ⟨Θ, hΘs, hΘ0, hΘ⟩ := Novikov.SmoothCobordism.Whitney.exists_global_flow hF hFc
  have hrateW : ∀ x, (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g x (W x)) =
      rate η x / (rate η x + φ x) := by
    intro x
    change (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g x
      ((rate η x + φ x)⁻¹ • η.toFun x)) = _
    rw [map_smul, div_eq_inv_mul]
    rfl
  have hr01 : ∀ x, rate η x / (rate η x + φ x) ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨div_nonneg (rate_nonneg η x) (hden x).le,
      (div_le_one (hden x)).2 (le_add_of_nonneg_right (h01 x).1)⟩
  have hgint : ∀ x, (cobordismModel (k + 1)).IsInteriorPoint x → g x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    have hnb := ((cobordismModel (k + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
    refine ⟨lt_of_le_of_ne (g.mem_Icc x).1 fun h => hnb ?_,
      lt_of_le_of_ne (g.mem_Icc x).2 fun h => hnb ?_⟩
    · change x ∈ (cobordismModel (k + 1)).boundary c.total
      rw [c.boundary_total]
      exact Or.inl (Or.inl ((g.eq_zero_iff x).1 h.symm))
    · change x ∈ (cobordismModel (k + 1)).boundary c.total
      rw [c.boundary_total]
      exact Or.inr ((g.eq_one_iff x).1 h)
  have hgbd : ∀ x, (cobordismModel (k + 1)).IsBoundaryPoint x → g x ∈ Ioo (0 : ℝ) 1 →
      x ∈ range c.side := by
    intro x hx hg
    have h : x ∈ range c.lower ∪ range c.side ∪ range c.upper := by
      rw [← c.boundary_total]
      exact hx
    rcases h with (h | h) | h
    · exact absurd ((g.eq_zero_iff x).2 h) hg.1.ne'
    · exact h
    · exact absurd ((g.eq_one_iff x).2 h) hg.2.ne
  have hφs : ∀ β (t : unitInterval), W (c.side (β, t)) = η.toFun (c.side (β, t)) := by
    intro β t
    have hb : φ (c.side (β, t)) = 0 := by
      refine hbd _ ?_
      change c.side (β, t) ∈ (cobordismModel (k + 1)).boundary c.total
      rw [c.boundary_total]
      exact Or.inl (Or.inr (mem_range_self _))
    change (rate η (c.side (β, t)) + φ (c.side (β, t)))⁻¹ • η.toFun (c.side (β, t)) = _
    rw [rate_side, hb, add_zero, inv_one, one_smul]
  have hsidecurve : ∀ β, IsMIntegralCurveOn
      (fun r : ℝ => c.side (β, projIcc (0 : ℝ) 1 zero_le_one r)) W (Icc 0 1) := by
    intro β r hr
    have h := LevelGroup.isMIntegralCurveOn_side_curve (ξ := η) β r hr
    change HasMFDerivWithinAt 𝓘(ℝ) (cobordismModel (k + 1))
      (fun r : ℝ => c.side (β, projIcc (0 : ℝ) 1 zero_le_one r)) (Icc 0 1) r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (W (c.side (β, projIcc (0 : ℝ) 1 zero_le_one r))))
    rw [hφs]
    exact h
  have hΘc : ∀ t, Continuous fun q => Θ q t := fun t =>
    hΘs.continuous.comp (continuous_id.prodMk continuous_const)
  have fwd : ∀ x, ∀ t ∈ Icc 0 (1 - g x), Θ (e x) t ∈ range e := by
    refine fun x t ht => flow_mem_range_of_rate he hemb hinj W hW g g.contMDiff hgint hgbd
      (fun x => by rw [hrateW]; exact hr01 x) (fun y hy hy1 => ?_) hK hFe
      (Θ := Θ) hΘc hΘ0 hΘ x ht
    obtain ⟨⟨β, s⟩, rfl⟩ := hy
    have hs : g (c.side (β, s)) = s := g.apply_side β s
    refine ⟨fun r => c.side (β, projIcc (0 : ℝ) 1 zero_le_one (r + s)), ?_, ?_⟩
    · change c.side (β, projIcc (0 : ℝ) 1 zero_le_one (0 + s)) = c.side (β, s)
      rw [zero_add, projIcc_val]
    · rw [hs]
      have h := (hsidecurve β).comp_add (dt := (s : ℝ))
      refine h.mono fun r hr => ?_
      change r + s ∈ Icc (0 : ℝ) 1
      exact ⟨by linarith [hr.1, s.2.1], by linarith [hr.2]⟩
  have bwd : ∀ x, ∀ t ∈ Icc 0 (g x), Θ (e x) (-t) ∈ range e := by
    intro x t ht
    have hneg : ∀ q r, HasDerivAt (fun r => Θ q (-r)) (-F (Θ q (-r))) r := by
      intro q r
      have h := (hΘ q (-r)).scomp r (hasDerivAt_neg r)
      rwa [neg_one_smul] at h
    have hgr : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ fun x => 1 - g x :=
      (contDiff_const.sub contDiff_id).contMDiff.comp g.contMDiff
    have hmd : ∀ x (v : TangentSpace (cobordismModel (k + 1)) x),
        (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) (fun x => 1 - g x) x v) =
          -(show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g x v) := by
      intro x v
      have h := ((hasMFDerivAt_const (I := cobordismModel (k + 1)) (I' := 𝓘(ℝ)) (1 : ℝ) x).sub
        (g.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
      exact (DFunLike.congr_fun h v).trans (zero_sub _)
    have hW' : ContMDiff (cobordismModel (k + 1)) (cobordismModel (k + 1)).tangent ∞
        fun x => (⟨x, -W x⟩ : TangentBundle (cobordismModel (k + 1)) c.total) := hW.neg_section
    refine flow_mem_range_of_rate he hemb hinj (fun x => -W x) hW' (fun x => 1 - g x) hgr
      (fun x hx => ?_) (fun x hx hg => hgbd x hx ?_) (fun x => ?_) (fun y hy hy1 => ?_)
      (F := fun q => -F q) hK.neg (fun x => ?_) (Θ := fun q r => Θ q (-r))
      (fun t => hΘc (-t))
      (fun q => by rw [neg_zero]; exact hΘ0 q) hneg x (t := t) ?_
    · have h := hgint x hx
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · exact ⟨by linarith [hg.2], by linarith [hg.1]⟩
    · have h1 : (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g x (-W x)) =
          -(show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g x (W x)) :=
        ContinuousLinearMap.map_neg (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g x) (W x)
      rw [hmd, h1, neg_neg, hrateW]
      exact hr01 x
    · obtain ⟨⟨β, s⟩, rfl⟩ := hy
      have hs : g (c.side (β, s)) = s := g.apply_side β s
      refine ⟨fun r => c.side (β, projIcc (0 : ℝ) 1 zero_le_one (s - r)), ?_, ?_⟩
      · change c.side (β, projIcc (0 : ℝ) 1 zero_le_one (s - 0)) = c.side (β, s)
        rw [sub_zero, projIcc_val]
      · intro r hr
        rw [hs, sub_sub_cancel] at hr ⊢
        have hm : MapsTo (fun r : ℝ => (s : ℝ) - r) (Icc 0 (s : ℝ)) (Icc 0 1) := fun u hu =>
          ⟨by linarith [hu.2], by linarith [hu.1, s.2.2]⟩
        have h1 := hsidecurve β (s - r) (hm hr)
        have h2 : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ => (s : ℝ) - r) (Icc 0 (s : ℝ)) r
            (-(1 : ℝ →L[ℝ] ℝ)) :=
          ((hasFDerivAt_id r).const_sub (s : ℝ)).hasFDerivWithinAt.hasMFDerivWithinAt
        refine (h1.comp r h2 hm).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
        change (-(1 : ℝ)) • W (c.side (β, projIcc (0 : ℝ) 1 zero_le_one (s - r))) =
          (1 : ℝ) • -W (c.side (β, projIcc (0 : ℝ) 1 zero_le_one (s - r)))
        rw [neg_one_smul, one_smul]
    · rw [hFe, map_neg]
      rfl
    · rw [sub_sub_cancel]
      exact ht
  have hmem : ∀ x t, t ∈ Icc (-g x) (1 - g x) → Θ (e x) t ∈ range e := by
    intro x t ht
    rcases le_total 0 t with h | h
    · exact fwd x t ⟨h, ht.2⟩
    · have h' := bwd x (-t) ⟨by linarith, by linarith [ht.1]⟩
      rwa [neg_neg] at h'
  set Φ : c.total → ℝ → c.total := fun x t => invFun e (Θ (e x) t) with hΦ
  have hspec : ∀ x t, t ∈ Icc (-g x) (1 - g x) → e (Φ x t) = Θ (e x) t := fun x t ht =>
    invFun_eq (hmem x t ht)
  obtain ⟨H, hH, -, hHe⟩ := exists_ambient_extension he hemb hinj g g.contMDiff
  have hdH : ∀ z, fderiv ℝ H (e z) (F (e z)) = rate η z / (rate η z + φ z) := by
    intro z
    have e1 : H ∘ e = g := funext hHe
    have h1 := mfderiv_comp z (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (g := H) (f := e)
      ((hH.contMDiff).mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
    rw [e1, mfderiv_eq_fderiv] at h1
    rw [hFe, ← hrateW]
    exact (DFunLike.congr_fun h1 (W z)).symm
  have hder : ∀ x r, r ∈ Icc (-g x) (1 - g x) → HasDerivAt (fun r => H (Θ (e x) r))
      (rate η (Φ x r) / (rate η (Φ x r) + φ (Φ x r))) r := by
    intro x r hr
    have h := ((hH.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r (hΘ (e x) r)
    rw [← hspec x r hr, hdH] at h
    exact h
  have hHg : ∀ x r, r ∈ Icc (-g x) (1 - g x) → H (Θ (e x) r) = g (Φ x r) := fun x r hr => by
    rw [← hspec x r hr, hHe]
  refine ⟨{ Φ := Φ, F := F, K := K, lipschitz := hK, velocity_eq := fun x hx => ?_, Θ := Θ,
            smooth := hΘs, zero := hΘ0, deriv := hΘ, spec := hspec,
            mono := fun x s t hs ht hst => ?_, unit := fun x m M hm hm0 hM0 hM hz => ?_ }⟩
  · rw [hFe]
    change (show EuclideanSpace ℝ (Fin N) from mfderiv (cobordismModel (k + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x ((rate η x + φ x)⁻¹ • η.toFun x)) = _
    rw [hx, add_zero, map_smul]
    rfl
  · have hsub : Icc s t ⊆ Icc (-g x) (1 - g x) := Icc_subset_Icc hs.1 ht.2
    have hcont : ContinuousOn (fun r => H (Θ (e x) r)) (Icc s t) := fun r hr =>
      (hder x r (hsub hr)).continuousAt.continuousWithinAt
    have m1 : MonotoneOn (fun r => H (Θ (e x) r)) (Icc s t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont
        (fun r hr => (hder x r (hsub (interior_subset hr))).hasDerivWithinAt)
        fun r _ => (hr01 _).1
    have m2 : MonotoneOn (fun r => r - H (Θ (e x) r)) (Icc s t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (continuousOn_id.sub hcont)
        (fun r hr => ((hasDerivAt_id r).sub
          (hder x r (hsub (interior_subset hr)))).hasDerivWithinAt)
        fun r _ => sub_nonneg.2 (hr01 _).2
    have h1 := m1 (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
    have h2 := m2 (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
    simp only [hHg x s hs, hHg x t ht] at h1 h2
    exact ⟨sub_nonneg.2 h1, by linarith⟩
  · have hsub : Icc m M ⊆ Icc (-g x) (1 - g x) := Icc_subset_Icc hm hM
    have h0m : (0 : ℝ) ∈ Icc m M := ⟨hm0, hM0⟩
    have hΦ0 : Φ x 0 = x := by
      change invFun e (Θ (e x) 0) = x
      rw [hΘ0, leftInverse_invFun hemb.injective x]
    have hreg : ∀ τ ∈ Icc m M, Φ x τ ∉ g.criticalPoints := by
      intro τ hτ hc
      have h := hcr _ hc
      rw [hz τ hτ] at h
      exact zero_ne_one h
    have hone : ∀ τ ∈ Icc m M, rate η (Φ x τ) / (rate η (Φ x τ) + φ (Φ x τ)) = 1 := by
      intro τ hτ
      rw [hz τ hτ, add_zero]
      exact div_self (rate_pos η (hreg τ hτ)).ne'
    refine ⟨hm0, hM0, hΦ0, hreg, fun τ hτ => ?_, fun τ hτ => ?_⟩
    · have hd : ∀ r ∈ Icc m M, HasDerivWithinAt (fun r => H (Θ (e x) r) - r) 0 (Icc m M) r := by
        intro r hr
        have h := (hder x r (hsub hr)).sub (hasDerivAt_id r)
        rw [hone r hr, sub_self] at h
        exact h.hasDerivWithinAt
      have h := (convex_Icc m M).norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0)
        (fun _ _ => by simp) h0m hτ
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
      rw [hHg x τ (hsub hτ), hHg x 0 (hsub h0m), hΦ0, sub_zero] at h
      linarith
    · have h := (hΘ (e x) τ).hasDerivWithinAt (s := Icc m M)
      have hv : F (Θ (e x) τ) = velocity η e (Φ x τ) := by
        rw [← hspec x τ (hsub hτ), hFe]
        change (show EuclideanSpace ℝ (Fin N) from mfderiv (cobordismModel (k + 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e (Φ x τ)
          ((rate η (Φ x τ) + φ (Φ x τ))⁻¹ • η.toFun (Φ x τ))) = _
        rw [hz τ hτ, add_zero, map_smul]
        rfl
      rw [hv] at h
      exact h.congr_of_mem (fun r hr => hspec x r (hsub hr)) hτ

end Novikov.WallSurgery.Odd
