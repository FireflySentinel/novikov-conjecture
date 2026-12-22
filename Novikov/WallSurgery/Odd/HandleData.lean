module

public import Novikov.WallSurgery.Odd.HandleFlow
public import Novikov.WallSurgery.Odd.HandleShape
public import Novikov.SmoothCobordism.Basic
public import Novikov.SmoothCobordism.Rearrange.Local
public import Novikov.SmoothCobordism.Slide.Critical
public import Novikov.SmoothCobordism.Slide.Remove
public import Novikov.SmoothCobordism.Uniqueness

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  HandleSphere)

open Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
  (hasMFDerivAt_opens_val)

universe u

variable {k : ℕ} {V₀ V₁ : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B₀ : CompactManifold.{u} (closedModel (2 * k))} {c : RelativeCobordism V₀ V₁ B₀}

abbrev HandleSpace (k : ℕ) := EuclideanSpace ℝ (Fin (k + 1))

abbrev handleBox (k : ℕ) : Set (HandleSpace k × HandleSpace k) :=
  ball (0 : HandleSpace k) 4 ×ˢ ball (0 : HandleSpace k) 4

structure SlabData (g : c.MorseFunction) (η : g.GradientLikeField) (a b : ℝ) where
  p : c.total
  d : ℝ
  d_pos : 0 < d
  low : a < g p - 16 * d
  high : g p + 16 * d < b
  nonneg : 0 ≤ a
  le_one : b ≤ 1
  Ψ : c.total × ℝ → c.total
  H : HandleSpace k × HandleSpace k → c.total
  K : c.total → HandleSpace k × HandleSpace k
  O : Set c.total
  isOpen_O : IsOpen O
  smooth_Ψ : ContMDiffOn ((cobordismModel (2 * k + 1)).prod 𝓘(ℝ)) (cobordismModel (2 * k + 1))
    ∞ Ψ (levelFlowDomain g η a b p)
  value_Ψ : ∀ z ∈ levelFlowDomain g η a b p, g (Ψ z) = z.2
  Ψ_self : ∀ z ∈ levelFlowDomain g η a b p, Ψ (z.1, g z.1) = z.1
  mem_Ψ : ∀ z ∈ levelFlowDomain g η a b p, ∀ s,
    (Ψ z, s) ∈ levelFlowDomain g η a b p ↔ (z.1, s) ∈ levelFlowDomain g η a b p
  Ψ_Ψ : ∀ z ∈ levelFlowDomain g η a b p, ∀ s, (z.1, s) ∈ levelFlowDomain g η a b p →
    Ψ (Ψ z, s) = Ψ (z.1, s)
  Ψ_side : ∀ β s t, (c.side (β, s), t) ∈ levelFlowDomain g η a b p →
    ∃ s', Ψ (c.side (β, s), t) = c.side (β, s')
  smooth_H : ContMDiffOn 𝓘(ℝ, HandleSpace k × HandleSpace k) (cobordismModel (2 * k + 1)) ∞ H
    (handleBox k)
  map_H : MapsTo H (handleBox k) O
  K_H : ∀ q ∈ handleBox k, K (H q) = q
  smooth_K : ContMDiffOn (cobordismModel (2 * k + 1)) 𝓘(ℝ, HandleSpace k × HandleSpace k) ∞ K O
  H_K : ∀ y ∈ O, H (K y) = y ∧ K y ∈ handleBox k
  value_H : ∀ q ∈ handleBox k, g (H q) = g p + d * (‖q.2‖ ^ 2 - ‖q.1‖ ^ 2)
  H_zero : H 0 = p
  interior_H : ∀ q ∈ handleBox k, (cobordismModel (2 * k + 1)).IsInteriorPoint (H q)
  orbit : ∀ q q' : HandleSpace k × HandleSpace k, ∀ τ : ℝ, q ∈ handleBox k → q' ∈ handleBox k →
    q' = (Real.exp (-τ) • q.1, Real.exp τ • q.2) → q ≠ 0 → Ψ (H q, g (H q')) = H q'
  left : ∀ y, y ∈ η.leftHandSet p → g y = a →
    ∃ s : HandleSphere (k + 1), Ψ (y, g p - d) = H (s.1, 0)
  mem_left : ∀ X : HandleSpace k, X ≠ 0 → ‖X‖ < 4 → H (X, 0) ∈ η.leftHandSet p
  right : ∀ y, y ∈ η.rightHandSet p → g y = b →
    ∃ s : HandleSphere (k + 1), Ψ (y, g p + d) = H (0, s.1)
  mem_right : ∀ Y : HandleSpace k, Y ≠ 0 → ‖Y‖ < 4 → H (0, Y) ∈ η.rightHandSet p
  not_left : ∀ q ∈ handleBox k, q.2 ≠ 0 → H q ∈ η.leftHandSet p → False

theorem nonempty_slabData (g : c.MorseFunction) (η : g.GradientLikeField)
    (hind : ∀ l, l ≠ k + 1 → η.criticalOfIndex l = ∅) {a b : ℝ} (ha₀ : 0 ≤ a) (hb₁ : b ≤ 1)
    (ha : ∀ p ∈ g.criticalPoints, g p ≠ a) (hb : ∀ p ∈ g.criticalPoints, g p ≠ b)
    (hone : ∃! p, p ∈ g.criticalPoints ∧ g p ∈ Ioo a b) : Nonempty (SlabData g η a b) := by
  classical
  obtain ⟨p, ⟨hp, hpab⟩, huniq⟩ := hone
  have honly : ∀ q ∈ g.criticalPoints, g q ∈ Icc a b → q = p := fun q hq h =>
    huniq q ⟨hq, lt_of_le_of_ne h.1 (ha q hq).symm, lt_of_le_of_ne h.2 (hb q hq)⟩
  obtain ⟨Ψ, hΨs, hΨv, hΨself, hΨmem, hΨΨ, hΨc, hΨside⟩ :=
    exists_levelFlow g η ha₀ hb₁ p hp hpab honly
  have hidx : η.index p hp = k + 1 := by
    by_contra h
    exact (hind _ h ▸ ⟨hp, rfl⟩ : p ∈ (∅ : Set c.total))
  set C := Classical.choice (η.criticalChart p hp) with hC
  have hCi : C.index = k + 1 := hidx
  have hfp : g p ∈ Ioo (0 : ℝ) 1 := Novikov.SmoothCobordism.Rearrange.mem_Ioo_of_mem_criticalPoints
      hp
  obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.mp C.domain.isOpen _ C.zero_mem
  set m := min (g p - a) (b - g p) with hm
  have hm0 : 0 < m := lt_min (sub_pos.2 hpab.1) (sub_pos.2 hpab.2)
  set r := min (ρ / 8) (Real.sqrt (m / 32)) with hr
  have hr0 : 0 < r := lt_min (by positivity) (Real.sqrt_pos.2 (by positivity))
  have hr4 : 4 * r < ρ := by
    have := min_le_left (ρ / 8) (Real.sqrt (m / 32))
    rw [← hr] at this
    linarith
  have hd0 : (0 : ℝ) < r ^ 2 := by positivity
  have h16 : 16 * r ^ 2 < m := by
    have h₁ : r ^ 2 ≤ Real.sqrt (m / 32) ^ 2 :=
      pow_le_pow_left₀ hr0.le (min_le_right _ _) 2
    rw [Real.sq_sqrt (by positivity)] at h₁
    linarith
  have hlow : a < g p - 16 * r ^ 2 := by linarith [min_le_left (g p - a) (b - g p)]
  have hhigh : g p + 16 * r ^ 2 < b := by linarith [min_le_right (g p - a) (b - g p)]
  have h₁ : k + 1 = C.index := hCi.symm
  have h₂ : k + 1 = 2 * k + 2 - C.index := by omega
  set e₁ : HandleSpace k ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin C.index) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h₁) with he₁
  set e₂ : HandleSpace k ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * k + 2 - C.index)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h₂) with he₂
  set S : (HandleSpace k × HandleSpace k) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (2 * k + 2 - C.index))) :=
    (e₁.toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr0.ne'))).prodCongr
      (e₂.toContinuousLinearEquiv.trans
        (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr0.ne'))) with hS
  have hS₁ : ∀ q, (S q).1 = r • e₁ q.1 := fun q => rfl
  have hS₂ : ∀ q, (S q).2 = r • e₂ q.2 := fun q => rfl
  have hn₁ : ∀ q, ‖(S q).1‖ = r * ‖q.1‖ := fun q => by
    rw [hS₁, norm_smul, Real.norm_of_nonneg hr0.le, e₁.norm_map]
  have hn₂ : ∀ q, ‖(S q).2‖ = r * ‖q.2‖ := fun q => by
    rw [hS₂, norm_smul, Real.norm_of_nonneg hr0.le, e₂.norm_map]
  have hbox : ∀ q ∈ handleBox k, ‖q.1‖ < 4 ∧ ‖q.2‖ < 4 := fun q hq =>
    ⟨mem_ball_zero_iff.1 hq.1, mem_ball_zero_iff.1 hq.2⟩
  have hdom : ∀ q ∈ handleBox k, S q ∈ C.domain := fun q hq => by
    refine hρball ?_
    rw [mem_ball_zero_iff, Prod.norm_def, hn₁, hn₂, max_lt_iff]
    have h := hbox q hq
    have h₁ := mul_lt_mul_of_pos_left h.1 hr0
    have h₂ := mul_lt_mul_of_pos_left h.2 hr0
    exact ⟨by linarith, by linarith⟩
  set point : EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (2 * k + 2 - C.index)) →
      c.total := fun z => if h : z ∈ C.domain then C.toFun ⟨z, h⟩ else p with hpoint
  have hpm : ∀ z (h : z ∈ C.domain), point z = C.toFun ⟨z, h⟩ := fun z h => dite_eq_left h
  have hpv : point ∘ (Subtype.val : C.domain → _) = C.toFun :=
    funext fun z => hpm z.1 z.2
  have hps : ∀ z ∈ C.domain,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) ×
        EuclideanSpace ℝ (Fin (2 * k + 2 - C.index))) (cobordismModel (2 * k + 1)) ∞
        point z := by
    intro z hz
    have h : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) ×
        EuclideanSpace ℝ (Fin (2 * k + 2 - C.index))) (cobordismModel (2 * k + 1)) ∞
        (fun w : C.domain => point w) ⟨z, hz⟩ := by
      rw [show (fun w : C.domain => point w) = C.toFun from hpv]
      exact C.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff _
    exact contMDiffAt_subtype_iff.mp h
  set H : HandleSpace k × HandleSpace k → c.total := fun q => point (S q) with hH
  have hHs : ContMDiffOn 𝓘(ℝ, HandleSpace k × HandleSpace k) (cobordismModel (2 * k + 1)) ∞ H
      (handleBox k) := fun q hq =>
    ((hps _ (hdom q hq)).comp q S.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt
  have hinj : ∀ z (hz : z ∈ C.domain) z' (hz' : z' ∈ C.domain), point z = point z' → z = z' := by
    intro z hz z' hz' h
    rw [hpm z hz, hpm z' hz'] at h
    exact congrArg Subtype.val (C.isSmoothOpenEmbedding.isOpenEmbedding.injective h)
  set K : c.total → HandleSpace k × HandleSpace k := fun y =>
    invFunOn H (handleBox k) y with hK
  have hHinj : InjOn H (handleBox k) := fun q hq q' hq' h =>
    S.injective (hinj _ (hdom q hq) _ (hdom q' hq') h)
  have hKH : ∀ q ∈ handleBox k, K (H q) = q := fun q hq => hHinj.leftInvOn_invFunOn hq
  set O := H '' handleBox k with hO
  have hboxo : IsOpen (handleBox k) := isOpen_ball.prod isOpen_ball
  have hOo : IsOpen O := by
    have e : O = C.toFun '' (Subtype.val ⁻¹' (S '' handleBox k)) := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨S q, hdom q hq⟩, ⟨q, hq, rfl⟩, (hpm _ _).symm⟩
      · rintro ⟨z, ⟨q, hq, hz⟩, rfl⟩
        refine ⟨q, hq, ?_⟩
        change point (S q) = C.toFun z
        rw [hz]
        exact hpm z.1 z.2
    rw [e]
    exact C.isSmoothOpenEmbedding.isOpenEmbedding.isOpenMap _
      ((S.toHomeomorph.isOpenMap _ hboxo).preimage continuous_subtype_val)
  have hKs : ContMDiffOn (cobordismModel (2 * k + 1)) 𝓘(ℝ, HandleSpace k × HandleSpace k) ∞ K
      O := by
    rintro _ ⟨q, hq, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    set z₀ : C.domain := ⟨S q, hdom q hq⟩ with hz₀
    have hloc := C.isSmoothOpenEmbedding.isLocalDiffeomorph z₀
    set inv := hloc.localInverse with hinv
    have hmem := hloc.localInverse_mem_source
    have hHq : H q = C.toFun z₀ := hpm _ _
    have hsm : ContMDiffAt (cobordismModel (2 * k + 1))
        𝓘(ℝ, HandleSpace k × HandleSpace k) ∞ (fun y => S.symm (inv y).1) (C.toFun z₀) := by
      have hi : ContMDiffAt (cobordismModel (2 * k + 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (2 * k + 2 - C.index)))
          ∞ inv (C.toFun z₀) :=
        hloc.contMDiffOn_localInverse.contMDiffAt (inv.open_source.mem_nhds hmem)
      exact S.symm.contDiff.contMDiff.contMDiffAt.comp _
        (contMDiff_subtype_val.contMDiffAt.comp _ hi)
    rw [hHq]
    refine hsm.congr_of_eventuallyEq ?_
    have h₀ : inv (C.toFun z₀) = z₀ := hloc.localInverse_left_inv hloc.localInverse_mem_target
    have hc : ContinuousAt (fun y => S.symm (inv y).1) (C.toFun z₀) := hsm.continuousAt
    have hev : ∀ᶠ y in 𝓝 (C.toFun z₀), S.symm (inv y).1 ∈ handleBox k := by
      refine hc.eventually (hboxo.mem_nhds ?_)
      change S.symm (inv (C.toFun z₀)).1 ∈ handleBox k
      rw [h₀]
      change S.symm (S q) ∈ handleBox k
      rwa [S.symm_apply_apply]
    filter_upwards [inv.open_source.mem_nhds hmem, hev] with y hy hy'
    have h₁ : H (S.symm (inv y).1) = y := by
      change point (S (S.symm (inv y).1)) = y
      rw [S.apply_symm_apply, hpm _ (inv y).2]
      exact hloc.localInverse_right_inv hy
    conv_lhs => rw [← h₁]
    exact hKH _ hy'
  have hHK : ∀ y ∈ O, H (K y) = y ∧ K y ∈ handleBox k := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hKH q hq]
    exact ⟨rfl, hq⟩
  have hval : ∀ q ∈ handleBox k, g (H q) = g p + r ^ 2 * (‖q.2‖ ^ 2 - ‖q.1‖ ^ 2) := by
    intro q hq
    change g (point (S q)) = _
    rw [hpm _ (hdom q hq), C.value, hn₁, hn₂]
    ring
  have hH0 : H 0 = p := by
    change point (S 0) = p
    rw [map_zero, hpm _ C.zero_mem]
    exact C.apply_zero
  have hint : ∀ q ∈ handleBox k, (cobordismModel (2 * k + 1)).IsInteriorPoint (H q) := by
    intro q hq
    change (cobordismModel (2 * k + 1)).IsInteriorPoint (point (S q))
    rw [hpm _ (hdom q hq)]
    exact ((C.isSmoothOpenEmbedding.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint
  have hfield : ∀ z ∈ C.domain,
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) ×
          EuclideanSpace ℝ (Fin (2 * k + 2 - C.index))) (cobordismModel (2 * k + 1)) point z
        (show TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) ×
            EuclideanSpace ℝ (Fin (2 * k + 2 - C.index))) z from
          ((-z.1, z.2) : EuclideanSpace ℝ (Fin C.index) ×
            EuclideanSpace ℝ (Fin (2 * k + 2 - C.index)))) = η.toFun (point z) := by
    intro z hz
    have h₁ := (((hps z hz).mdifferentiableAt (by simp)).hasMFDerivAt)
    have h₂ := h₁.comp (⟨z, hz⟩ : C.domain)
        (hasMFDerivAt_opens_val C.domain ⟨z, hz⟩)
    rw [hpv] at h₂
    have h₃ := C.field ⟨z, hz⟩
    rw [h₂.mfderiv] at h₃
    rw [hpm z hz] at h₃ ⊢
    exact h₃
  have hcurve : ∀ (q : HandleSpace k × HandleSpace k) (t : ℝ),
      (Real.exp (-t) • q.1, Real.exp t • q.2) ∈ handleBox k →
      HasMFDerivAt 𝓘(ℝ) (cobordismModel (2 * k + 1))
        (fun t => H (Real.exp (-t) • q.1, Real.exp t • q.2)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (η.toFun (H (Real.exp (-t) • q.1, Real.exp t • q.2)))) := by
    intro q t ht
    set z := S (Real.exp (-t) • q.1, Real.exp t • q.2) with hz
    have hzd : z ∈ C.domain := hdom _ ht
    have d₁ : HasDerivAt (fun t : ℝ => Real.exp (-t) • q.1) (-(Real.exp (-t) • q.1)) t := by
      have h := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).smul_const q.1
      rw [mul_neg_one, neg_smul] at h
      exact h
    have d₂ : HasDerivAt (fun t : ℝ => Real.exp t • q.2) (Real.exp t • q.2) t :=
      (Real.hasDerivAt_exp t).smul_const q.2
    have d₃ : HasDerivAt (fun t : ℝ => S (Real.exp (-t) • q.1, Real.exp t • q.2))
        (S (-(Real.exp (-t) • q.1), Real.exp t • q.2)) t :=
      S.hasFDerivAt.comp_hasDerivAt t (d₁.prodMk d₂)
    have e : S (-(Real.exp (-t) • q.1), Real.exp t • q.2) = (-z.1, z.2) := by
      refine Prod.ext ?_ rfl
      rw [hz, hS₁, hS₁]
      change r • e₁ (-(Real.exp (-t) • q.1)) = -(r • e₁ (Real.exp (-t) • q.1))
      rw [map_neg, smul_neg]
    rw [e] at d₃
    have h₁ := (((hps z hzd).mdifferentiableAt (by simp)).hasMFDerivAt)
    have h₂ := h₁.comp t d₃.hasFDerivAt.hasMFDerivAt
    refine h₂.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    have h₃ := hfield z hzd
    refine Eq.trans ?_ (h₃.trans (one_smul ℝ _).symm)
    exact congrArg _ (one_smul ℝ _)
  have hexp : ∀ (X : HandleSpace k) (s t₀ t₁ : ℝ), s ∈ uIcc t₀ t₁ → ‖Real.exp t₀ • X‖ < 4 →
      ‖Real.exp t₁ • X‖ < 4 → ‖Real.exp s • X‖ < 4 := by
    intro X s t₀ t₁ hs h₀ h₁
    have hn : ∀ t : ℝ, ‖Real.exp t • X‖ = Real.exp t * ‖X‖ := fun t => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le]
    rw [hn] at h₀ h₁ ⊢
    have h : Real.exp s ≤ max (Real.exp t₀) (Real.exp t₁) := by
      rcases mem_uIcc.1 hs with h | h
      · exact (Real.exp_le_exp.2 h.2).trans (le_max_right _ _)
      · exact (Real.exp_le_exp.2 h.2).trans (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_right h (norm_nonneg X)).trans_lt ?_
    rw [max_mul_of_nonneg _ _ (norm_nonneg X)]
    exact max_lt h₀ h₁
  have hrange : ∀ q ∈ handleBox k, g (H q) ∈ Icc a b := by
    intro q hq
    have h := hbox q hq
    have h₁ : ‖q.1‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg q.1]
    have h₂ : ‖q.2‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg q.2]
    rw [hval q hq]
    have h₃ := mul_le_mul_of_nonneg_left h₁ hd0.le
    have h₄ := mul_le_mul_of_nonneg_left h₂ hd0.le
    have h₅ := mul_nonneg hd0.le (sq_nonneg ‖q.1‖)
    have h₆ := mul_nonneg hd0.le (sq_nonneg ‖q.2‖)
    constructor <;> nlinarith
  have h0box : (0 : HandleSpace k × HandleSpace k) ∈ handleBox k :=
    ⟨mem_ball_self (by norm_num), mem_ball_self (by norm_num)⟩
  have hne : ∀ q ∈ handleBox k, q ≠ 0 → H q ≠ p := fun q hq h e =>
    h (hHinj hq h0box (e.trans hH0.symm))
  have horbit : ∀ q q' : HandleSpace k × HandleSpace k, ∀ τ : ℝ, q ∈ handleBox k →
      q' ∈ handleBox k → q' = (Real.exp (-τ) • q.1, Real.exp τ • q.2) → q ≠ 0 →
      Ψ (H q, g (H q')) = H q' := by
    intro q q' τ hq hq' e hq0
    have hin : ∀ t ∈ uIcc (0 : ℝ) τ,
        (Real.exp (-t) • q.1, Real.exp t • q.2) ∈ handleBox k := by
      intro t ht
      have h₀ := hbox q hq
      have h₁ := hbox q' hq'
      rw [e] at h₁
      refine ⟨mem_ball_zero_iff.2 (hexp q.1 (-t) (-0) (-τ) ?_ ?_ h₁.1),
        mem_ball_zero_iff.2 (hexp q.2 t 0 τ ht ?_ h₁.2)⟩
      · rcases mem_uIcc.1 ht with h | h
        · exact mem_uIcc.2 (Or.inr ⟨neg_le_neg h.2, neg_le_neg h.1⟩)
        · exact mem_uIcc.2 (Or.inl ⟨neg_le_neg h.2, neg_le_neg h.1⟩)
      · rw [neg_zero, Real.exp_zero, one_smul]
        exact h₀.1
      · rw [Real.exp_zero, one_smul]
        exact h₀.2
    set γ : ℝ → c.total := fun t => H (Real.exp (-t) • q.1, Real.exp t • q.2) with hγ
    have hγ0 : γ 0 = H q := by
      change H (Real.exp (-0) • q.1, Real.exp 0 • q.2) = H q
      rw [neg_zero, Real.exp_zero, one_smul, one_smul]
    have hγτ : γ τ = H q' := by rw [e]
    have h := hΨc γ τ (fun t ht => (hcurve q t (hin t ht)).hasMFDerivWithinAt)
      (fun t ht => hrange _ (hin t ht)) (hγ0 ▸ hne q hq hq0)
    rwa [hγ0, hγτ] at h
  have hsmul : ∀ (X : HandleSpace k) (t : ℝ), t ≤ 0 → ‖X‖ < 4 → ‖Real.exp t • X‖ < 4 := by
    intro X t ht h
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ht)).trans_lt h
  have h4 : ‖(0 : HandleSpace k)‖ < 4 := by
    rw [norm_zero]
    norm_num
  have hcont : ContinuousAt H 0 :=
    (hHs.continuousOn.continuousAt (hboxo.mem_nhds h0box))
  have hmleft : ∀ X : HandleSpace k, X ≠ 0 → ‖X‖ < 4 → H (X, 0) ∈ η.leftHandSet p := by
    intro X _ hX
    refine ⟨fun t => H (Real.exp (-t) • X, Real.exp t • (0 : HandleSpace k)), ?_, ?_, ?_⟩
    · change H (Real.exp (-0) • X, Real.exp 0 • (0 : HandleSpace k)) = H (X, 0)
      rw [neg_zero, Real.exp_zero, one_smul, one_smul]
    · intro t ht
      refine (hcurve (X, 0) t ⟨mem_ball_zero_iff.2 (hsmul X (-t) (neg_nonpos.2 ht) hX),
        mem_ball_zero_iff.2 ?_⟩).hasMFDerivWithinAt
      rw [smul_zero]
      exact h4
    · have h : Tendsto (fun t : ℝ => (Real.exp (-t) • X, Real.exp t • (0 : HandleSpace k)))
          atTop (𝓝 0) := by
        simp only [smul_zero]
        have h₁ := (Real.tendsto_exp_neg_atTop_nhds_zero).smul_const X
        rw [zero_smul] at h₁
        exact h₁.prodMk_nhds tendsto_const_nhds
      rw [← hH0]
      exact hcont.tendsto.comp h
  have hmright : ∀ Y : HandleSpace k, Y ≠ 0 → ‖Y‖ < 4 → H (0, Y) ∈ η.rightHandSet p := by
    intro Y _ hY
    refine ⟨fun t => H (Real.exp (-t) • (0 : HandleSpace k), Real.exp t • Y), ?_, ?_, ?_⟩
    · change H (Real.exp (-0) • (0 : HandleSpace k), Real.exp 0 • Y) = H (0, Y)
      rw [neg_zero, Real.exp_zero, one_smul, one_smul]
    · intro t ht
      refine (hcurve (0, Y) t ⟨mem_ball_zero_iff.2 ?_,
        mem_ball_zero_iff.2 (hsmul Y t ht hY)⟩).hasMFDerivWithinAt
      rw [smul_zero]
      exact h4
    · have h : Tendsto (fun t : ℝ => (Real.exp (-t) • (0 : HandleSpace k), Real.exp t • Y))
          atBot (𝓝 0) := by
        simp only [smul_zero]
        have h₁ := Real.tendsto_exp_atBot.smul_const Y
        rw [zero_smul] at h₁
        exact tendsto_const_nhds.prodMk_nhds h₁
      rw [← hH0]
      exact hcont.tendsto.comp h
  have hηs := η.contMDiff
  have hηn : ContMDiff (cobordismModel (2 * k + 1)) (cobordismModel (2 * k + 1)).tangent ∞
      fun x => (⟨x, ((-1 : ℝ) • η.toFun) x⟩ :
        TangentBundle (cobordismModel (2 * k + 1)) c.total) :=
    η.contMDiff.const_smul_section (a := (-1 : ℝ))
  have hflip : ∀ (γ : ℝ → c.total) (s : Set ℝ) (s' : Set ℝ) (T : ℝ),
      IsMIntegralCurveOn γ η.toFun s → (∀ t ∈ s', T - t ∈ s) →
      IsMIntegralCurveOn (fun t => γ (T - t)) ((-1 : ℝ) • η.toFun) s' := by
    intro γ s s' T hγ hs
    have h := (hγ.comp_add T).comp_mul (-1)
    have e : ((γ ∘ (· + T)) ∘ (· * (-1 : ℝ))) = fun t => γ (T - t) := by
      funext t
      change γ (t * -1 + T) = γ (T - t)
      rw [mul_neg_one, neg_add_eq_sub]
    rw [e] at h
    refine h.mono fun t ht => ?_
    change t * (-1) + T ∈ s
    rw [mul_neg_one, neg_add_eq_sub]
    exact hs t ht
  have hsmall : ∀ᶠ y in 𝓝 p, ∃ q : HandleSpace k × HandleSpace k,
      ‖q.1‖ < 1 ∧ ‖q.2‖ < 1 ∧ H q = y := by
    have h1 : p ∈ O := ⟨0, h0box, hH0⟩
    have hK0 : K p = 0 := by rw [← hH0, hKH 0 h0box]
    have hc : ContinuousAt K p := (hKs.continuousOn.continuousAt (hOo.mem_nhds h1))
    have hb : ball (0 : HandleSpace k) 1 ×ˢ ball (0 : HandleSpace k) 1 ∈ 𝓝 (K p) := by
      rw [hK0]
      exact (isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨mem_ball_self one_pos, mem_ball_self one_pos⟩
    filter_upwards [hOo.mem_nhds h1, hc.eventually hb] with y hy hy'
    exact ⟨K y, mem_ball_zero_iff.1 hy'.1, mem_ball_zero_iff.1 hy'.2, (hHK y hy).1⟩
  have hsub : ∀ q : HandleSpace k × HandleSpace k, ‖q.1‖ < 1 → ‖q.2‖ < 1 → q ∈ handleBox k :=
    fun q h₁ h₂ => ⟨mem_ball_zero_iff.2 (h₁.trans (by norm_num)),
      mem_ball_zero_iff.2 (h₂.trans (by norm_num))⟩
  have hunit : ∀ (X : HandleSpace k), X ≠ 0 → Real.exp (-Real.log ‖X‖) • X = ‖X‖⁻¹ • X := by
    intro X hX
    rw [Real.exp_neg, Real.exp_log (norm_pos_iff.2 hX)]
  have hunorm : ∀ (X : HandleSpace k), X ≠ 0 → ‖‖X‖⁻¹ • X‖ = 1 := by
    intro X hX
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hX)]
  have hleft : ∀ y, y ∈ η.leftHandSet p → g y = a →
      ∃ s : HandleSphere (k + 1), Ψ (y, g p - r ^ 2) = H (s.1, 0) := by
    intro y hy hya
    have hy' := hy
    obtain ⟨γ, hγ0, hγ, hlim⟩ := hy'
    obtain ⟨T, hT, q, hq1, hq2, hqT⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and (hlim.eventually hsmall)).exists
    have hqb := hsub q hq1 hq2
    have hq20 : q.2 = 0 := by
      by_contra h2
      have hn := norm_pos_iff.2 h2
      set τ := -Real.log ‖q.2‖ with hτ
      have hτ0 : 0 ≤ τ := neg_nonneg.2 (Real.log_nonpos hn.le hq2.le)
      have hexp2 : Real.exp τ • q.2 = ‖q.2‖⁻¹ • q.2 := by
        rw [hτ, Real.exp_neg, Real.exp_log hn]
      have hin : ∀ t ∈ Icc (0 : ℝ) τ,
          (Real.exp (-t) • q.1, Real.exp t • q.2) ∈ handleBox k := by
        intro t ht
        refine ⟨mem_ball_zero_iff.2 (hsmul q.1 (-t) (neg_nonpos.2 ht.1)
          (hq1.trans (by norm_num))), mem_ball_zero_iff.2 ?_⟩
        refine hexp q.2 t 0 τ (Icc_subset_uIcc ht) ?_ ?_
        · rw [Real.exp_zero, one_smul]
          exact hq2.trans (by norm_num)
        · rw [hexp2, hunorm _ h2]
          norm_num
      have h₁ : IsMIntegralCurveOn (fun t => γ (t + T)) η.toFun (Icc 0 τ) := by
        refine (hγ.comp_add T).mono fun t ht => ?_
        change 0 ≤ t + T
        exact add_nonneg ht.1 hT
      have h₂ : IsMIntegralCurveOn (fun t => H (Real.exp (-t) • q.1, Real.exp t • q.2))
          η.toFun (Icc 0 τ) := fun t ht => (hcurve q t (hin t ht)).hasMFDerivWithinAt
      have h₃ := Novikov.SmoothCobordism.eqOn_Icc_of_isMIntegralCurveOn hηs h₁ h₂ (by
        change γ (0 + T) = H (Real.exp (-0) • q.1, Real.exp 0 • q.2)
        rw [zero_add, neg_zero, Real.exp_zero, one_smul, one_smul, hqT])
      have h₄ : γ (τ + T) = H (Real.exp (-τ) • q.1, Real.exp τ • q.2) :=
        h₃ (right_mem_Icc.2 hτ0)
      have h₅ := η.apply_le_of_mem_leftHandSet hγ hlim (add_nonneg hτ0 hT)
      rw [h₄, hval _ (hin τ (right_mem_Icc.2 hτ0))] at h₅
      change g p + r ^ 2 * (‖Real.exp τ • q.2‖ ^ 2 - ‖Real.exp (-τ) • q.1‖ ^ 2) ≤ g p at h₅
      have hn1 : ‖Real.exp (-τ) • q.1‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine (mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.2 (neg_nonpos.2 hτ0))).trans_lt hq1
      rw [hexp2, hunorm _ h2] at h₅
      have h₆ : ‖Real.exp (-τ) • q.1‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg (Real.exp (-τ) • q.1)]
      have h₇ := mul_pos hd0 (sub_pos.2 h₆)
      linarith
    have hq10 : q.1 ≠ 0 := by
      intro h1
      have hq0 : q = 0 := Prod.ext h1 hq20
      have h₁ : IsMIntegralCurveOn (fun t => γ (T - t)) ((-1 : ℝ) • η.toFun) (Icc 0 T) :=
        hflip γ (Ici 0) (Icc 0 T) T hγ fun t ht => sub_nonneg.2 ht.2
      have h₂ : IsMIntegralCurveOn (fun _ : ℝ => p) ((-1 : ℝ) • η.toFun) (Icc 0 T) := by
        refine (isMIntegralCurve_const (I := cobordismModel (2 * k + 1)) ?_).isMIntegralCurveOn _
        change (-1 : ℝ) • η.toFun p = 0
        rw [η.field_eq_zero_of_mem_criticalPoints hp, smul_zero]
      have h₃ := Novikov.SmoothCobordism.eqOn_Icc_of_isMIntegralCurveOn hηn h₁ h₂ (by
        change γ (T - 0) = p
        rw [sub_zero, ← hqT, hq0, hH0])
      have h₄ : γ (T - T) = p := h₃ (right_mem_Icc.2 hT)
      rw [sub_self, hγ0] at h₄
      rw [h₄] at hya
      exact (sub_pos.2 (lt_of_le_of_lt (by linarith) hpab.1 : a < g p)).ne' (by rw [hya, sub_self])
    have hn := norm_pos_iff.2 hq10
    have hay : a < g p := hpab.1
    have hyp : y ≠ p := fun h => hay.ne' (h ▸ hya)
    have hgT : g (γ T) = g p - r ^ 2 * ‖q.1‖ ^ 2 := by
      rw [← hqT, hval _ hqb, hq20, norm_zero]
      ring
    have hgTlt : g (γ T) < g p := by
      rw [hgT]
      have := mul_pos hd0 (pow_pos hn 2)
      linarith
    have hmono := η.monotoneOn_comp_integralCurve (convex_Ici 0) hγ
    have hin : ∀ t ∈ uIcc (0 : ℝ) T, g (γ t) ∈ Icc a b := by
      intro t ht
      rw [uIcc_of_le hT] at ht
      have h₁ : g (γ 0) ≤ g (γ t) := hmono (self_mem_Ici) ht.1 ht.1
      have h₂ := η.apply_le_of_mem_leftHandSet hγ hlim ht.1
      rw [hγ0, hya] at h₁
      exact ⟨h₁, h₂.trans hpab.2.le⟩
    have hΨ₁ : Ψ (y, g (γ T)) = γ T := by
      have h := hΨc γ T (fun t ht => by
        rw [uIcc_of_le hT] at ht ⊢
        exact (hγ t ht.1).mono Icc_subset_Ici_self) hin (hγ0 ▸ hyp)
      rwa [hγ0] at h
    have hab : a < b := hpab.1.trans hpab.2
    have hgTI : g (γ T) ∈ Icc a b := hin T (right_mem_uIcc)
    have hyR : y ∉ η.rightHandSet p := fun h => by
      have := Novikov.SmoothCobordism.Slide.le_apply_of_mem_rightHandSet' η h
      rw [hya] at this
      exact hay.not_ge this
    have hD₁ : (y, g (γ T)) ∈ levelFlowDomain g η a b p :=
      ⟨⟨hya.ge, hya.le.trans hab.le⟩, hgTI, hyp, fun _ => hgTlt, fun h => absurd h hyR⟩
    have hD₂ : (y, a) ∈ levelFlowDomain g η a b p :=
      ⟨⟨hya.ge, hya.le.trans hab.le⟩, left_mem_Icc.2 hab.le, hyp, fun _ => hay,
        fun h => absurd h hyR⟩
    have hDq : (H q, a) ∈ levelFlowDomain g η a b p := by
      have h := (hΨmem _ hD₁ a).2 hD₂
      rwa [hΨ₁, ← hqT] at h
    have hback : Ψ (H q, a) = y := by
      have h := hΨΨ _ hD₁ a hD₂
      rw [hΨ₁, ← hqT] at h
      rw [h]
      exact (congrArg (fun s => Ψ (y, s)) hya.symm).trans (hΨself _ hD₂)
    have hq0 : q ≠ 0 := fun h => hq10 (by rw [h]; rfl)
    set s : HandleSphere (k + 1) := ⟨‖q.1‖⁻¹ • q.1, mem_sphere_zero_iff_norm.2 (hunorm _ hq10)⟩
      with hs
    have hsb : (s.1, (0 : HandleSpace k)) ∈ handleBox k := by
      refine ⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 h4⟩
      rw [hs, hunorm _ hq10]
      norm_num
    have horb := horbit q (s.1, 0) (Real.log ‖q.1‖) hqb hsb
      (Prod.ext (hunit _ hq10).symm (by change 0 = _ • q.2; rw [hq20, smul_zero])) hq0
    have hgs : g (H (s.1, 0)) = g p - r ^ 2 := by
      rw [hval _ hsb]
      change g p + r ^ 2 * (‖(0 : HandleSpace k)‖ ^ 2 - ‖‖q.1‖⁻¹ • q.1‖ ^ 2) = _
      rw [hunorm _ hq10, norm_zero]
      ring
    rw [hgs] at horb
    have h16' : a ≤ g p - r ^ 2 := by linarith
    have hDm : (H q, g p - r ^ 2) ∈ levelFlowDomain g η a b p := by
      refine ⟨hrange q hqb, ⟨h16', by linarith [hpab.2]⟩, hne q hqb hq0, fun _ => by linarith,
        fun h => ?_⟩
      have h₁ := Novikov.SmoothCobordism.Slide.le_apply_of_mem_rightHandSet' η h
      rw [hqT] at h₁
      exact absurd hgTlt h₁.not_gt
    refine ⟨s, ?_⟩
    rw [← hback, hΨΨ _ hDq _ hDm, horb]
  have hright : ∀ y, y ∈ η.rightHandSet p → g y = b →
      ∃ s : HandleSphere (k + 1), Ψ (y, g p + r ^ 2) = H (0, s.1) := by
    intro y hy hyb
    have hy' := hy
    obtain ⟨γ, hγ0, hγ, hlim⟩ := hy'
    obtain ⟨T, hT, q, hq1, hq2, hqT⟩ :=
      ((eventually_le_atBot (0 : ℝ)).and (hlim.eventually hsmall)).exists
    have hqb := hsub q hq1 hq2
    have hq10 : q.1 = 0 := by
      by_contra h1
      have hn := norm_pos_iff.2 h1
      set τ := -Real.log ‖q.1‖ with hτ
      have hτ0 : 0 ≤ τ := neg_nonneg.2 (Real.log_nonpos hn.le hq1.le)
      have hexp1 : Real.exp τ • q.1 = ‖q.1‖⁻¹ • q.1 := by
        rw [hτ, Real.exp_neg, Real.exp_log hn]
      have hin : ∀ t ∈ Icc (0 : ℝ) τ,
          (Real.exp (- -t) • q.1, Real.exp (-t) • q.2) ∈ handleBox k := by
        intro t ht
        rw [neg_neg]
        refine ⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 (hsmul q.2 (-t)
          (neg_nonpos.2 ht.1) (hq2.trans (by norm_num)))⟩
        refine hexp q.1 t 0 τ (Icc_subset_uIcc ht) ?_ ?_
        · rw [Real.exp_zero, one_smul]
          exact hq1.trans (by norm_num)
        · rw [hexp1, hunorm _ h1]
          norm_num
      have h₁ : IsMIntegralCurveOn (fun t => γ (T - t)) ((-1 : ℝ) • η.toFun) (Icc 0 τ) :=
        hflip γ (Iic 0) (Icc 0 τ) T hγ fun t ht => by
          change T - t ≤ 0
          linarith [ht.1]
      have h₂ : IsMIntegralCurveOn (fun t => H (Real.exp (- -t) • q.1, Real.exp (-t) • q.2))
          ((-1 : ℝ) • η.toFun) (Icc 0 τ) := by
        have h : IsMIntegralCurveOn (fun t => H (Real.exp (-t) • q.1, Real.exp t • q.2))
            η.toFun (Icc (-τ) 0) := fun t ht => by
          refine (hcurve q t ?_).hasMFDerivWithinAt
          have := hin (-t) ⟨neg_nonneg.2 ht.2, by linarith [ht.1]⟩
          simpa only [neg_neg] using this
        have h' := hflip _ (Icc (-τ) 0) (Icc 0 τ) 0 h fun t ht =>
          ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simpa only [zero_sub] using h'
      have h₃ := Novikov.SmoothCobordism.eqOn_Icc_of_isMIntegralCurveOn hηn h₁ h₂ (by
        change γ (T - 0) = H (Real.exp (- -0) • q.1, Real.exp (-0) • q.2)
        rw [sub_zero, neg_neg, neg_zero, Real.exp_zero, one_smul, one_smul, hqT])
      have h₄ : γ (T - τ) = H (Real.exp (- -τ) • q.1, Real.exp (-τ) • q.2) :=
        h₃ (right_mem_Icc.2 hτ0)
      have h₅ := η.le_apply_of_mem_rightHandSet hγ hlim (show T - τ ≤ 0 by linarith)
      rw [h₄, hval _ (hin τ (right_mem_Icc.2 hτ0)), neg_neg] at h₅
      change g p ≤ g p + r ^ 2 * (‖Real.exp (-τ) • q.2‖ ^ 2 - ‖Real.exp τ • q.1‖ ^ 2) at h₅
      have hn2 : ‖Real.exp (-τ) • q.2‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine (mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.2 (neg_nonpos.2 hτ0))).trans_lt hq2
      rw [hexp1, hunorm _ h1] at h₅
      have h₆ : ‖Real.exp (-τ) • q.2‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg (Real.exp (-τ) • q.2)]
      have h₇ := mul_pos hd0 (sub_pos.2 h₆)
      linarith
    have hq20 : q.2 ≠ 0 := by
      intro h2
      have hq0 : q = 0 := Prod.ext hq10 h2
      have h₁ : IsMIntegralCurveOn (fun t => γ (t + T)) η.toFun (Icc 0 (-T)) := by
        refine (hγ.comp_add T).mono fun t ht => ?_
        change t + T ≤ 0
        linarith [ht.2]
      have h₂ : IsMIntegralCurveOn (fun _ : ℝ => p) η.toFun (Icc 0 (-T)) :=
        (isMIntegralCurve_const (I := cobordismModel (2 * k + 1))
          (η.field_eq_zero_of_mem_criticalPoints hp)).isMIntegralCurveOn _
      have h₃ := Novikov.SmoothCobordism.eqOn_Icc_of_isMIntegralCurveOn hηs h₁ h₂ (by
        change γ (0 + T) = p
        rw [zero_add, ← hqT, hq0, hH0])
      have h₄ : γ (-T + T) = p := h₃ (right_mem_Icc.2 (neg_nonneg.2 hT))
      rw [neg_add_cancel, hγ0] at h₄
      rw [h₄] at hyb
      exact hpab.2.ne hyb
    have hn := norm_pos_iff.2 hq20
    have hbp : g p < b := hpab.2
    have hyp : y ≠ p := fun h => hbp.ne (h ▸ hyb)
    have hgT : g (γ T) = g p + r ^ 2 * ‖q.2‖ ^ 2 := by
      rw [← hqT, hval _ hqb, hq10, norm_zero]
      ring
    have hgTgt : g p < g (γ T) := by
      rw [hgT]
      have := mul_pos hd0 (pow_pos hn 2)
      linarith
    have hmono := η.monotoneOn_comp_integralCurve (convex_Iic 0) hγ
    have hin : ∀ t ∈ uIcc (0 : ℝ) T, g (γ t) ∈ Icc a b := by
      intro t ht
      rw [uIcc_of_ge hT] at ht
      have h₁ : g (γ t) ≤ g (γ 0) := hmono ht.2 self_mem_Iic ht.2
      have h₂ := η.le_apply_of_mem_rightHandSet hγ hlim ht.2
      rw [hγ0, hyb] at h₁
      exact ⟨hpab.1.le.trans h₂, h₁⟩
    have hΨ₁ : Ψ (y, g (γ T)) = γ T := by
      have h := hΨc γ T (fun t ht => by
        rw [uIcc_of_ge hT] at ht ⊢
        exact (hγ t ht.2).mono Icc_subset_Iic_self) hin (hγ0 ▸ hyp)
      rwa [hγ0] at h
    have hab : a < b := hpab.1.trans hpab.2
    have hgTI : g (γ T) ∈ Icc a b := hin T (right_mem_uIcc)
    have hyL : y ∉ η.leftHandSet p := fun h => by
      have := Novikov.SmoothCobordism.Slide.apply_le_of_mem_leftHandSet' η h
      rw [hyb] at this
      exact hbp.not_ge this
    have hD₁ : (y, g (γ T)) ∈ levelFlowDomain g η a b p :=
      ⟨⟨hab.le.trans hyb.ge, hyb.le⟩, hgTI, hyp, fun h => absurd h hyL, fun _ => hgTgt⟩
    have hD₂ : (y, b) ∈ levelFlowDomain g η a b p :=
      ⟨⟨hab.le.trans hyb.ge, hyb.le⟩, right_mem_Icc.2 hab.le, hyp, fun h => absurd h hyL,
        fun _ => hbp⟩
    have hDq : (H q, b) ∈ levelFlowDomain g η a b p := by
      have h := (hΨmem _ hD₁ b).2 hD₂
      rwa [hΨ₁, ← hqT] at h
    have hback : Ψ (H q, b) = y := by
      have h := hΨΨ _ hD₁ b hD₂
      rw [hΨ₁, ← hqT] at h
      rw [h]
      exact (congrArg (fun s => Ψ (y, s)) hyb.symm).trans (hΨself _ hD₂)
    have hq0 : q ≠ 0 := fun h => hq20 (by rw [h]; rfl)
    set s : HandleSphere (k + 1) := ⟨‖q.2‖⁻¹ • q.2, mem_sphere_zero_iff_norm.2 (hunorm _ hq20)⟩
      with hs
    have hsb : ((0 : HandleSpace k), s.1) ∈ handleBox k := by
      refine ⟨mem_ball_zero_iff.2 h4, mem_ball_zero_iff.2 ?_⟩
      rw [hs, hunorm _ hq20]
      norm_num
    have horb := horbit q (0, s.1) (-Real.log ‖q.2‖) hqb hsb
      (Prod.ext (by change 0 = _ • q.1; rw [hq10, smul_zero]) (hunit _ hq20).symm) hq0
    have hgs : g (H (0, s.1)) = g p + r ^ 2 := by
      rw [hval _ hsb]
      change g p + r ^ 2 * (‖‖q.2‖⁻¹ • q.2‖ ^ 2 - ‖(0 : HandleSpace k)‖ ^ 2) = _
      rw [hunorm _ hq20, norm_zero]
      ring
    rw [hgs] at horb
    have h16' : g p + r ^ 2 ≤ b := by linarith
    have hDm : (H q, g p + r ^ 2) ∈ levelFlowDomain g η a b p := by
      refine ⟨hrange q hqb, ⟨by linarith [hpab.1], h16'⟩, hne q hqb hq0, fun h => ?_,
        fun _ => by linarith⟩
      have h₁ := Novikov.SmoothCobordism.Slide.apply_le_of_mem_leftHandSet' η h
      rw [hqT] at h₁
      exact absurd hgTgt h₁.not_gt
    refine ⟨s, ?_⟩
    rw [← hback, hΨΨ _ hDq _ hDm, horb]
  have hnleft : ∀ q ∈ handleBox k, q.2 ≠ 0 → H q ∈ η.leftHandSet p → False := by
    intro q hq h2 hL
    obtain ⟨γ, hγ0, hγ, hlim⟩ := hL
    have h := hbox q hq
    have hn := norm_pos_iff.2 h2
    set m' := max ‖q.1‖ ‖q.2‖ with hm'
    have hm4 : m' < 4 := max_lt h.1 h.2
    have hm2 : ‖q.2‖ ≤ m' := le_max_right _ _
    have hm1 : ‖q.1‖ ≤ m' := le_max_left _ _
    set σ := (m' + 4) / 2 with hσ
    have hσ0 : 0 < σ := by
      have := norm_nonneg q.1
      linarith
    have hσ2 : ‖q.2‖ ≤ σ := by linarith
    set τ := Real.log (σ / ‖q.2‖) with hτ
    have hτ0 : 0 ≤ τ := Real.log_nonneg ((one_le_div hn).2 hσ2)
    have hexp2 : ‖Real.exp τ • q.2‖ = σ := by
      rw [hτ, Real.exp_log (div_pos hσ0 hn), norm_smul, Real.norm_of_nonneg
        (div_pos hσ0 hn).le, div_mul_cancel₀ _ hn.ne']
    have hin : ∀ t ∈ Icc (0 : ℝ) τ,
        (Real.exp (-t) • q.1, Real.exp t • q.2) ∈ handleBox k := by
      intro t ht
      refine ⟨mem_ball_zero_iff.2 (hsmul q.1 (-t) (neg_nonpos.2 ht.1) h.1),
        mem_ball_zero_iff.2 ?_⟩
      refine hexp q.2 t 0 τ (Icc_subset_uIcc ht) ?_ ?_
      · rw [Real.exp_zero, one_smul]
        exact h.2
      · rw [hexp2]
        linarith
    have h₁ : IsMIntegralCurveOn γ η.toFun (Icc 0 τ) := hγ.mono Icc_subset_Ici_self
    have h₂ : IsMIntegralCurveOn (fun t => H (Real.exp (-t) • q.1, Real.exp t • q.2))
        η.toFun (Icc 0 τ) := fun t ht => (hcurve q t (hin t ht)).hasMFDerivWithinAt
    have h₃ := Novikov.SmoothCobordism.eqOn_Icc_of_isMIntegralCurveOn hηs h₁ h₂ (by
      change γ 0 = H (Real.exp (-0) • q.1, Real.exp 0 • q.2)
      rw [neg_zero, Real.exp_zero, one_smul, one_smul, hγ0])
    have h₄ : γ τ = H (Real.exp (-τ) • q.1, Real.exp τ • q.2) := h₃ (right_mem_Icc.2 hτ0)
    have h₅ := η.apply_le_of_mem_leftHandSet hγ hlim hτ0
    rw [h₄, hval _ (hin τ (right_mem_Icc.2 hτ0))] at h₅
    change g p + r ^ 2 * (‖Real.exp τ • q.2‖ ^ 2 - ‖Real.exp (-τ) • q.1‖ ^ 2) ≤ g p at h₅
    have hn1 : ‖Real.exp (-τ) • q.1‖ < σ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 hτ0))).trans_lt ?_
      linarith
    rw [hexp2] at h₅
    have h₆ : ‖Real.exp (-τ) • q.1‖ ^ 2 < σ ^ 2 :=
      pow_lt_pow_left₀ hn1 (norm_nonneg _) two_ne_zero
    have h₇ := mul_pos hd0 (sub_pos.2 h₆)
    linarith
  exact ⟨{
    p := p, d := r ^ 2, d_pos := hd0, low := hlow, high := hhigh, nonneg := ha₀, le_one := hb₁,
    Ψ := Ψ, H := H, K := K, O := O, isOpen_O := hOo, smooth_Ψ := hΨs, value_Ψ := hΨv,
    Ψ_self := hΨself, mem_Ψ := hΨmem, Ψ_Ψ := hΨΨ, Ψ_side := hΨside, smooth_H := hHs,
    map_H := fun q hq => mem_image_of_mem H hq, K_H := hKH, smooth_K := hKs, H_K := hHK,
    value_H := hval, H_zero := hH0, interior_H := hint, orbit := horbit, left := hleft,
    mem_left := hmleft, right := hright, mem_right := hmright, not_left := hnleft }⟩

end Novikov.WallSurgery.Odd
