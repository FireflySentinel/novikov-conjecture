module

public import Novikov.WallSurgery.Odd.TrackFingerBuild
public import Novikov.WallSurgery.Odd.FingerChoose

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y] [CWComplex (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "S" => HandleSphere (k + 1)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "V" => FingerSpace k

omit [CWComplex (univ : Set Y)] in
theorem exists_deck {M : Type u} [TopologicalSpace M] {π : Type} [Group π]
    {U' : UniversalCover π Y} {φ : C(M, Y)} (p q : Cover U' φ) (h : p.1.1 = q.1.1) :
    ∃ a : π, p = a⁻¹ • q := by
  have hp : U'.proj p.1.2 = U'.proj q.1.2 := by rw [← p.2, ← q.2, h]
  obtain ⟨g, hg⟩ := U'.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 hp
  refine ⟨g⁻¹, ?_⟩
  rw [inv_inv]
  exact Subtype.ext (Prod.ext h hg.symm)

theorem exists_fingerStraight (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    {ι : Type} [Fintype ι] {K : ι → TubeTrack U P.map k} {i j : ι} {α β : F₂ → S}
    {Θ : V → P.manifold} {N : ℕ} (C : CrossData K i j α β Θ N)
    (h : ι → FramedTube U P.map k) (hh : P.IsTubeSystem h) (h0 : ∀ l p, K l (0, p) = h l p)
    {Z : ι → ℝ → S × F₁ → S × F₁} {γ : ι → ℝ → S → S} {Ξ : ℝ × (S × F₁) → S × F₁}
    {ℓ : (F₂ × ℝ) ≃L[ℝ] F₁} {m : F₁ ≃L[ℝ] ℝ × F₂} {f : ι → FramedTube U P.map k}
    {lam ε₀ ρf ρj : ℝ}
    (hZ : ∀ l, IsSourceMove (Z l) (γ l)) (hΞ : IsSourceMove (fun τ p => Ξ (τ, p)) (fun _ a => a))
    (hΞo : ∀ τ a v, a ∉ capSphere' true '' closedBall (0 : F₂) (1 / 4) → Ξ (τ, (a, v)) = (a, v))
    (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 100) (hε : 0 < ε₀) (hε4 : ε₀ ≤ 1 / 4) (hρf : 0 < ρf)
    (hρj : 0 < ρj)
    (hup : ∀ x : F₂, ‖x‖ ≤ 1 / 4 → γ j 1 (capSphere' true x) = β (lam • x))
    (hlow : ∀ y : F₂, ‖y‖ ≤ 1 → γ i 1 (capSphere' false y) = α (ε₀ • y))
    (hgf : ∀ (x u : F₂) (s : ℝ), ‖x‖ ≤ 1 → ‖u‖ ≤ ρf → |s| ≤ 6 →
      (f i (capSphere' false u, ℓ (x, s))).1.1 = Θ (ε₀ • u, lam * s, lam • x))
    (hgj : ∀ (x : F₂) (v : F₁), ‖x‖ ≤ ρj → ‖v‖ ≤ ρj →
      (K j (0, Z j 1 (Ξ (1, (capSphere' true x, v))))).1.1 =
        Θ (ε₀ • (m v).2, -1 + lam * (m v).1, lam • x))
    (hcore : ∀ l, l ≠ j → ∀ s, f l (s, 0) = K l (0, (γ l 1 s, 0)))
    (hnear : ∀ (y : F₂) (v : F₁), ‖y‖ ≤ 1 → ‖v‖ ≤ 1 →
      f i (capSphere' false y, v) = K i (0, Z i 1 (capSphere' false y, lam • v))) :
    ∃ (H : ι → FramedTube U P.map k) (hH : P.IsTubeSystem H)
      (a : Multiplicative (Fin d → ℤ)) (r : ℝ) (Z' : ι → ℝ → S × F₁ → S × F₁) (ψ : F₁ → F₁)
      (L : C(ℝ × Cover U P.map, Cover U P.map)),
      hH.relations = hh.relations ∧ IsStraightened f H i j a ℓ m r ∧
      IsFingerOffset f H i j ℓ r 0 0 (r / 2) ∧ r ≤ ρf ∧ r ≤ 1 / 8 ∧
      (∀ l, IsSourceMove (Z' l) (γ l)) ∧ IsRadial ψ ∧ IsPushLift Θ N L ∧
      (∀ l p, l = j → γ l 1 p.1 ∈ β '' closedBall 0 20 →
        H l p = L ((1 - 3 * lam) / 2, K l (0, Z' l 1 (p.1, ψ p.2)))) ∧
      (∀ l p, ¬(l = j ∧ γ l 1 p.1 ∈ β '' closedBall 0 20) →
        H l p = K l (0, Z' l 1 (p.1, ψ p.2))) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (p : S × F₁) (x : F₂), 10 ≤ ‖x‖ → ‖x‖ ≤ 20 → γ j 1 p.1 = β x →
        (K j (τ, Z' j 1 (p.1, ψ p.2))).1.1 ∉ Θ '' shearBox k := by
  classical
  set μ : S → ℝ := fun a =>
    if i = j then lam + (1 - lam) * Real.smoothTransition (2 * lastCoord k a.1) else lam with hμ
  have hμs : ContMDiff (𝓡 k) 𝓘(ℝ) ∞ μ := by
    by_cases hij : i = j
    · have e : μ = fun a : S => lam + (1 - lam) * Real.smoothTransition (2 * lastCoord k a.1) :=
        funext fun a => ite_eq_left hij
      rw [e]
      have h₁ : ContMDiff (𝓡 k) 𝓘(ℝ) ∞ fun a : S => 2 * lastCoord k a.1 := by
        have h₂ : ContDiff ℝ ∞ fun x : F₁ => 2 * lastCoord k x :=
          contDiff_const.mul (lastCoord k).contDiff
        exact h₂.contMDiff.comp (contMDiff_coe_sphere : ContMDiff (𝓡 k) 𝓘(ℝ, F₁) ∞
          (fun a : sphere (0 : F₁) 1 => (a : F₁)))
      exact contMDiff_const.add (contMDiff_const.mul
        (Real.smoothTransition.contDiff.contMDiff.comp h₁))
    · have e : μ = fun _ => lam := funext fun a => ite_eq_right hij
      rw [e]
      exact contMDiff_const
  have hμp : ∀ a, 0 < μ a := by
    intro a
    change 0 < if i = j then lam + (1 - lam) * _ else lam
    split_ifs
    · exact add_pos_of_pos_of_nonneg hlam
        (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))
    · exact hlam
  have hμup : ∀ x : F₂, i = j → ‖x‖ ≤ 1 / 2 → μ (capSphere' true x) = 1 := by
    intro x hij hx
    have h₁ := le_lastCoord_capSphere_true (k := k) hx
    have e : μ (capSphere' true x) = lam + (1 - lam) * Real.smoothTransition
        (2 * lastCoord k (capSphere' (d := k) true x).1) := ite_eq_left hij
    rw [e, Real.smoothTransition.one_of_one_le (by linarith), mul_one, add_sub_cancel]
  have hμlow : ∀ y : F₂, ‖y‖ ≤ 1 → μ (capSphere' false y) = lam := by
    intro y hy
    have h₁ := lastCoord_capSphere_false_nonpos (k := k) hy
    change (if i = j then lam + (1 - lam) * Real.smoothTransition
      (2 * lastCoord k (capSphere' (d := k) false y).1) else lam) = lam
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero, ite_self]
  set Ξ' : ι → ℝ → S × F₁ → S × F₁ := fun l =>
    if l = j then fun τ p => Ξ (τ, p) else fun _ p => p with hΞ'
  have hΞ'm : ∀ l, IsSourceMove (Ξ' l) (fun _ a => a) := by
    intro l
    by_cases hl : l = j
    · have e : Ξ' l = fun τ p => Ξ (τ, p) := ite_eq_left hl
      rw [e]
      exact hΞ
    · have e : Ξ' l = fun _ p => p := ite_eq_right hl
      rw [e]
      exact isSourceMove_id
  set Mv : ι → ℝ → S × F₁ → S × F₁ := fun l =>
    if l = i then fun τ p => (p.1,
      ((1 - Real.smoothTransition τ) + Real.smoothTransition τ * μ p.1) • p.2)
    else fun _ p => p with hMv
  have hMm : ∀ l, IsSourceMove (Mv l) (fun _ a => a) := by
    intro l
    by_cases hl : l = i
    · have e : Mv l = fun τ p => (p.1,
          ((1 - Real.smoothTransition τ) + Real.smoothTransition τ * μ p.1) • p.2) :=
        ite_eq_left hl
      rw [e]
      exact isSourceMove_scale μ hμs hμp
    · have e : Mv l = fun _ p => p := ite_eq_right hl
      rw [e]
      exact isSourceMove_id
  have hM1 : ∀ (a : S) (v : F₁), Mv i 1 (a, v) = (a, μ a • v) := by
    intro a v
    have e : Mv i = fun τ p => (p.1,
        ((1 - Real.smoothTransition τ) + Real.smoothTransition τ * μ p.1) • p.2) := ite_eq_left rfl
    rw [e]
    change (a, ((1 - Real.smoothTransition 1) + Real.smoothTransition 1 * μ a) • v) = _
    rw [Real.smoothTransition.one_of_one_le le_rfl, sub_self, zero_add, one_mul]
  have hM0 : ∀ (l : ι) (τ : ℝ) (a : S), Mv l τ (a, 0) = (a, 0) := fun l τ a => (hMm l).core τ a
  set Z' : ι → ℝ → S × F₁ → S × F₁ := fun l τ p => Z l τ (Ξ' l τ (Mv l τ p)) with hZ'
  have hZ'm : ∀ l, IsSourceMove (Z' l) (γ l) := fun l => ((hZ l).comp (hΞ'm l)).comp (hMm l)
  obtain ⟨rg₀, hrg₀, hstep⟩ := exists_move_step P C h hh h0 Z' γ hZ'm
  have hγc : Continuous (γ j 1) := by
    have h₁ : Continuous fun a : S => (Z j 1 (a, (0 : F₁))).1 :=
      continuous_fst.comp ((hZ j).continuous.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    have e : (fun a : S => (Z j 1 (a, (0 : F₁))).1) = γ j 1 := funext fun a => by
      rw [(hZ j).core]
    rwa [e] at h₁
  have houtbox : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x : F₂, 10 ≤ ‖x‖ → ‖x‖ ≤ 20 →
      trackCore K (j, β x) τ ∉ Θ '' shearBox k := by
    rintro τ hτ x h10 h20 ⟨v, hv, e⟩
    rw [C.inside τ hτ x h20, fingerHeight_eq_zero (le_trans (by norm_num) h10)] at e
    have h₁ := C.chart.isOpenEmbedding.injective e
    have h₂ := hv.2.2
    rw [h₁] at h₂
    change ‖x‖ ≤ 1 at h₂
    linarith
  obtain ⟨rt, hrt, hrtv⟩ := exists_thin_radius (X := ℝ × S) (E := F₁)
    (Icc (0 : ℝ) 1 ×ˢ (γ j 1 ⁻¹' (β '' (closedBall 0 20 \ ball 0 10))))
    (isCompact_Icc.prod ((((isCompact_closedBall (0 : F₂) 20).diff isOpen_ball).image
      C.isOpenEmbedding_sheetZ.continuous).isClosed.preimage hγc).isCompact)
    (fun q => (K j (q.1.1, Z' j 1 (q.1.2, q.2))).1.1)
    ((C.track.smooth j).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (((hZ'm j).continuous.comp (continuous_const.prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))))
    (Θ '' shearBox k) (isClosed_image_shearBox C.chart) (by
      rintro ⟨τ, a⟩ ⟨hτ, x, ⟨hx₁, hx₂⟩, e⟩
      change (K j (τ, Z' j 1 (a, 0))).1.1 ∉ _
      rw [(hZ'm j).core, ← e]
      exact houtbox τ hτ x (not_lt.1 fun hc => hx₂ (mem_ball_zero_iff.2 hc))
        (mem_closedBall_zero_iff.1 hx₁))
  set rg : ℝ := min rg₀ (rt / 4) with hrg
  have hrg0 : 0 < rg := lt_min hrg₀ (by positivity)
  obtain ⟨g, hg, hge, hgr⟩ := hstep rg hrg0 (min_le_left _ _)
  have hthin : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (a : S) (v : F₁) (x : F₂), 10 ≤ ‖x‖ → ‖x‖ ≤ 20 →
      γ j 1 a = β x → (K j (τ, Z' j 1 (a, linShrink 1 rg v))).1.1 ∉ Θ '' shearBox k := by
    intro τ hτ a v x h10 h20 e
    have h₁ : ‖linShrink 1 rg v‖ < rt := by
      refine (norm_linShrink_le zero_le_one hrg0.le v).trans_lt ?_
      have h₂ : rg ≤ rt / 4 := min_le_right _ _
      linarith
    exact hrtv (τ, a) ⟨hτ, x, ⟨mem_closedBall_zero_iff.2 h20,
      fun hc => (mem_ball_zero_iff.1 hc).not_ge h10⟩, e.symm⟩ _ h₁
  obtain ⟨L, hL⟩ := exists_pushLift (U := U) (φ := P.map) C.chart
  have hgl : ∀ l, IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (g l p).1.1 := fun l => (hg.framed l).isSmoothOpenEmbedding.isLocalDiffeomorph
  set q : ι → TubeTrack U P.map k := fun l => (g l).comp ⟨Prod.snd, continuous_snd⟩ with hq
  have hqt : IsTubeTrack q :=
    ⟨fun l => (hgl l).contMDiff.comp contMDiff_snd, fun l _ => hgl l⟩
  set σa : ℝ := (1 - 3 * lam) / 2 with hσa
  have hσ0 : 0 ≤ σa := by
    rw [hσa]
    linarith
  have hσ2 : σa ≤ 1 / 2 := by
    rw [hσa]
    linarith
  set μt : ℝ → ℝ := fun θ => Real.smoothTransition θ * σa with hμt
  have hμt0 : ∀ θ, 0 ≤ μt θ := fun θ => mul_nonneg (Real.smoothTransition.nonneg _) hσ0
  have hμtσ : ∀ θ, μt θ ≤ σa := fun θ =>
    mul_le_of_le_one_left hσ0 (Real.smoothTransition.le_one _)
  have hμt1 : ∀ θ, |μt θ| ≤ 1 := fun θ => by
    rw [abs_of_nonneg (hμt0 θ)]
    exact (hμtσ θ).trans (hσ2.trans (by norm_num))
  obtain ⟨Λm, hms, hmd, hmin, hmout⟩ := exists_maskedPush C.chart hL β
    C.isOpenEmbedding_sheetZ (γ j 1) hγc (q j) (hqt.smooth j) (hqt.isLocalDiffeomorph j) μt
    (Real.smoothTransition.contDiff.mul contDiff_const) hμt1 fun _ p x h10 h20 e => by
      change (g j p).1.1 ∉ _
      rw [hge]
      exact hthin 0 (left_mem_Icc.2 zero_le_one) p.1 p.2 x h10 h20 e
  set Λ : ι → TubeTrack U P.map k := fun l => if l = j then Λm else q l with hΛ
  have hΛj : Λ j = Λm := ite_eq_left rfl
  have hΛl : ∀ l, l ≠ j → Λ l = q l := fun l hl => ite_eq_right hl
  have hΛt : IsTubeTrack Λ := by
    refine ⟨fun l => ?_, fun l => ?_⟩
    · by_cases hl : l = j
      · rw [hl, hΛj]
        exact hms
      · rw [hΛl l hl]
        exact hqt.smooth l
    · by_cases hl : l = j
      · rw [hl, hΛj]
        exact hmd
      · rw [hΛl l hl]
        exact hqt.isLocalDiffeomorph l
  have hΛ0 : ∀ l p, Λ l (0, p) = g l p := by
    intro l p
    by_cases hl : l = j
    · rw [hl, hΛj]
      by_cases hp : γ j 1 p.1 ∈ β '' closedBall 0 20
      · rw [hmin 0 p hp]
        have e : μt 0 = 0 := by
          change Real.smoothTransition 0 * σa = 0
          rw [Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul]
        rw [e, hL.zero]
        rfl
      · rw [hmout 0 p hp]
        rfl
    · rw [hΛl l hl]
      rfl
  have hgc : ∀ (l : ι) (a : S), (g l (a, 0)).1.1 = trackCore K (l, γ l 1 a) 0 := by
    intro l a
    rw [hge]
    have e : linShrink 1 rg (0 : F₁) = 0 := (isRadial_linShrink one_pos hrg0).zero
    rw [e, (hZ'm l).core]
    rfl
  have hinj : ∀ τ ∈ Icc (0 : ℝ) 1, Injective fun q' : ι × S => trackCore Λ q' τ := by
    intro τ _
    refine injective_family C (fun l => γ l 1)
      (fun l => (hZ l).injective 1 (right_mem_Icc.2 zero_le_one)) _
      (fun x => -1 + μt τ * (fingerHeight x / 2)) ?_ (fun x _ => ?_) (fun a x hx e => ?_)
      (fun l a hla => ?_)
    · rw [fingerHeight_eq_four (by rw [norm_zero]; norm_num)]
      have h₁ := hμtσ τ
      rw [hσa] at h₁
      intro hc
      linarith
    · have h₁ := isFingerHeight.le_four (k := k) x
      have h₂ := isFingerHeight.nonneg (k := k) x
      have h₃ := mul_le_mul ((hμtσ τ).trans hσ2) (show fingerHeight x / 2 ≤ 2 by linarith)
        (by positivity) (by norm_num)
      have h₄ := mul_nonneg (hμt0 τ) (show 0 ≤ fingerHeight x / 2 by positivity)
      rw [abs_le]
      constructor <;> linarith
    · change (Λ j (τ, (a, 0))).1.1 = _
      have hmem : γ j 1 a ∈ β '' closedBall 0 20 := ⟨x, mem_closedBall_zero_iff.2 hx, e.symm⟩
      rw [hΛj, hmin τ (a, 0) hmem, hL.val]
      change ambientPush Θ N (μt τ) (g j (a, 0)).1.1 = _
      rw [hgc, e, C.inside 0 (left_mem_Icc.2 zero_le_one) x hx, zero_mul, zero_div, zero_sub,
        ambientPush_chart C.chart]
      have h₁ := isFingerHeight.le_four (k := k) x
      have h₂ := isFingerHeight.nonneg (k := k) x
      have h₃ := mul_le_mul ((hμtσ τ).trans hσ2) (show fingerHeight x / 2 ≤ 2 by linarith)
        (by positivity) (by norm_num)
      have h₄ := mul_nonneg (hμt0 τ) (show 0 ≤ fingerHeight x / 2 by positivity)
      rw [shear_axis k N C.chart.pos x (by rw [norm_zero]; norm_num) (by norm_num)
        (by rw [abs_le]; constructor <;> linarith)]
    · change (Λ l (τ, (a, 0))).1.1 = _
      rw [← hgc]
      by_cases hl : l = j
      · subst hl
        rw [hΛj, hmout τ (a, 0) fun hc => hla ⟨rfl, hc⟩]
        rfl
      · rw [hΛl l hl]
        rfl
  obtain ⟨rH₀, hrH₀, hstepH⟩ := exists_step P g hg Λ hΛt hΛ0 hinj
  obtain ⟨H, hH, hHe, hHr⟩ := hstepH rH₀ hrH₀ le_rfl
  set ψ : F₁ → F₁ := linShrink 1 rg ∘ linShrink 1 rH₀ with hψ
  have hψr : IsRadial ψ :=
    (isRadial_linShrink one_pos hrg0).comp (isRadial_linShrink one_pos hrH₀)
  have hgψ : ∀ (l : ι) (a : S) (v : F₁),
      g l (a, linShrink 1 rH₀ v) = K l (0, Z' l 1 (a, ψ v)) := fun l a v => hge l a _
  have hHin : ∀ l p, l = j → γ l 1 p.1 ∈ β '' closedBall 0 20 →
      H l p = L (σa, K l (0, Z' l 1 (p.1, ψ p.2))) := by
    intro l p hl hp
    have e₀ : H l p = Λ l (1, (p.1, linShrink 1 rH₀ p.2)) := hHe l p.1 p.2
    have e : μt 1 = σa := by
      change Real.smoothTransition 1 * σa = σa
      rw [Real.smoothTransition.one_of_one_le le_rfl, one_mul]
    subst hl
    rw [e₀, hΛj, hmin 1 (p.1, linShrink 1 rH₀ p.2) hp, e, ← hgψ]
    rfl
  have hHout : ∀ l p, ¬(l = j ∧ γ l 1 p.1 ∈ β '' closedBall 0 20) →
      H l p = K l (0, Z' l 1 (p.1, ψ p.2)) := by
    intro l p hp
    have e₀ : H l p = Λ l (1, (p.1, linShrink 1 rH₀ p.2)) := hHe l p.1 p.2
    rw [e₀, ← hgψ]
    by_cases hl : l = j
    · subst hl
      rw [hΛj, hmout 1 (p.1, linShrink 1 rH₀ p.2) fun hc => hp ⟨rfl, hc⟩]
      rfl
    · rw [hΛl l hl]
      rfl
  set μn : ℝ := ‖(m : F₁ →L[ℝ] ℝ × F₂)‖ + 1 with hμn
  have hμn0 : 0 < μn := by positivity
  set r : ℝ := min (min rg rH₀) (min ρj (min (1 / 8) (min (1 / μn) (ρf / μn)))) with hr
  have hr0 : 0 < r := lt_min (lt_min hrg0 hrH₀) (lt_min hρj (lt_min (by norm_num)
    (lt_min (by positivity) (by positivity))))
  have hrrg : r ≤ rg := (min_le_left _ _).trans (min_le_left _ _)
  have hrrH : r ≤ rH₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hrj : r ≤ ρj := (min_le_right _ _).trans (min_le_left _ _)
  have hr8 : r ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrm : r ≤ 1 / μn := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrmf : r ≤ ρf / μn := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hm : ∀ v : F₁, ‖v‖ < r → ‖m v‖ ≤ 1 ∧ ‖m v‖ ≤ ρf := by
    intro v hv
    have h₁ : ‖m v‖ ≤ μn * r := by
      refine ((m : F₁ →L[ℝ] ℝ × F₂).le_opNorm v).trans ?_
      exact mul_le_mul (by rw [hμn]; linarith) hv.le (norm_nonneg _) hμn0.le
    refine ⟨h₁.trans ?_, h₁.trans ?_⟩
    · have h₂ := (le_div_iff₀ hμn0).1 hrm
      linarith
    · have h₂ := (le_div_iff₀ hμn0).1 hrmf
      linarith
  have hrρf : r ≤ ρf := by
    refine hrmf.trans (div_le_self hρf.le ?_)
    rw [hμn]
    linarith [norm_nonneg (m : F₁ →L[ℝ] ℝ × F₂)]
  have hψv : ∀ v : F₁, ‖v‖ ≤ r → ψ v = v := by
    intro v hv
    change linShrink 1 rg (linShrink 1 rH₀ v) = v
    rw [linShrink_one_of_le hrH₀ (hv.trans hrrH), linShrink_one_of_le hrg0 (hv.trans hrrg)]
  have hupmem : ∀ x : F₂, ‖x‖ ≤ 1 / 4 → γ j 1 (capSphere' true x) ∈ β '' closedBall 0 20 := by
    intro x hx
    refine ⟨lam • x, mem_closedBall_zero_iff.2 ?_, (hup x hx).symm⟩
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
    have h₁ := mul_le_mul hlam1 hx (norm_nonneg x) (by norm_num)
    linarith
  have hgerm : ∀ (x : F₂) (v : F₁), ‖x‖ < r → ‖v‖ < r →
      (H j (capSphere' true x, v)).1.1 =
        (f i (capSphere' false (m v).2, ℓ (x, (m v).1 - 3))).1.1 := by
    intro x v hx hv
    have hx4 : ‖x‖ ≤ 1 / 4 := hx.le.trans (hr8.trans (by norm_num))
    have hx2 : ‖x‖ ≤ 1 / 2 := hx4.trans (by norm_num)
    obtain ⟨hm1, hmf⟩ := hm v hv
    have ht : |(m v).1| ≤ 1 := (norm_fst_le (m v)).trans hm1
    have hu1 : ‖(m v).2‖ ≤ 1 := (norm_snd_le (m v)).trans hm1
    have huf : ‖(m v).2‖ ≤ ρf := (norm_snd_le (m v)).trans hmf
    have hMj : Mv j 1 (capSphere' true x, v) = (capSphere' true x, v) := by
      by_cases hji : j = i
      · rw [hji, hM1, hμup x hji.symm hx2, one_smul]
      · have e : Mv j = fun _ p => p := ite_eq_right hji
        rw [e]
    have hΞj : Ξ' j = fun τ p => Ξ (τ, p) := ite_eq_left rfl
    rw [hHin j (capSphere' true x, v) rfl (hupmem x hx4), hL.val]
    change ambientPush Θ N σa (K j (0, Z' j 1 (capSphere' true x, ψ v))).1.1 = _
    have e₁ : Z' j 1 (capSphere' true x, v) = Z j 1 (Ξ (1, (capSphere' true x, v))) := by
      change Z j 1 (Ξ' j 1 (Mv j 1 (capSphere' true x, v))) = _
      rw [hMj, hΞj]
    rw [hψv v hv.le, e₁, hgj x v (hx.le.trans hrj) (hv.le.trans hrj),
      ambientPush_chart C.chart]
    have hlx : ‖lam • x‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le]
      have h₁ := mul_le_mul hlam1 hx2 (norm_nonneg x) (by norm_num)
      linarith
    have h₄ : fingerHeight (lam • x) = 4 := by
      refine fingerHeight_eq_four ?_
      have h₅ := pow_le_pow_left₀ (norm_nonneg _) hlx 2
      linarith
    have htb := abs_le.1 ht
    have hlt : |lam * (m v).1| ≤ 1 / 100 := by
      rw [abs_mul, abs_of_pos hlam]
      have h₁ := mul_le_mul hlam1 ht (abs_nonneg _) (by norm_num)
      linarith
    have hlt' := abs_le.1 hlt
    have hsum : -1 + lam * (m v).1 + σa * (fingerHeight (lam • x) / 2) =
        lam * ((m v).1 - 3) := by
      rw [h₄, hσa]
      ring
    have hu : ‖ε₀ • (m v).2‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      have h₁ := mul_le_mul hε4 hu1 (norm_nonneg _) (by norm_num)
      linarith
    have hc₁ : |-1 + lam * (m v).1| ≤ 4 := by
      rw [abs_le]
      constructor <;> linarith [hlt'.1, hlt'.2]
    have hlt3 : |lam * ((m v).1 - 3)| ≤ 4 := by
      rw [abs_le]
      constructor <;> linarith [hlt'.1, hlt'.2]
    rw [shear_axis k N C.chart.pos (lam • x) hu hc₁ (by rw [hsum]; exact hlt3), hsum]
    refine (hgf x (m v).2 ((m v).1 - 3) (hx2.trans (by norm_num)) huf ?_).symm
    rw [abs_le]
    constructor <;> linarith [htb.1, htb.2]
  have hm0 : m (0 : F₁) = 0 := map_zero m
  obtain ⟨a, ha⟩ := exists_deck (H j (capSphere' true (0 : F₂), 0))
    (f i (capSphere' false (m (0 : F₁)).2, ℓ ((0 : F₂), (m (0 : F₁)).1 - 3)))
    (hgerm 0 0 (by rw [norm_zero]; exact hr0) (by rw [norm_zero]; exact hr0))
  have hstr : IsStraightened f H i j a ℓ m r := by
    refine ⟨hr0, fun x v hx hv => ?_, fun l hl s => ?_, fun y v hy hv => ?_⟩
    · set X : Set (F₂ × F₁) := ball (0 : F₂) r ×ˢ ball (0 : F₁) r with hX
      have : PreconnectedSpace X := Subtype.preconnectedSpace
        ((convex_ball _ _).isPreconnected.prod (convex_ball _ _).isPreconnected)
      have hc₁ : Continuous fun q' : X => H j (capSphere' true q'.1.1, q'.1.2) :=
        (H j).continuous.comp (((contMDiff_capSphere' true).continuous.comp
          (continuous_fst.comp continuous_subtype_val)).prodMk
            (continuous_snd.comp continuous_subtype_val))
      have hmv : Continuous fun q' : X => m q'.1.2 :=
        m.continuous.comp (continuous_snd.comp continuous_subtype_val)
      have hc₂ : Continuous fun q' : X =>
          a⁻¹ • f i (capSphere' false (m q'.1.2).2, ℓ (q'.1.1, (m q'.1.2).1 - 3)) := by
        refine (continuous_const_smul a⁻¹).comp ((f i).continuous.comp ?_)
        refine ((contMDiff_capSphere' false).continuous.comp
          (continuous_snd.comp hmv)).prodMk (ℓ.continuous.comp ?_)
        exact (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_fst.comp hmv).sub continuous_const)
      have h0r : ((0 : F₂), (0 : F₁)) ∈ X :=
        ⟨mem_ball_self hr0, mem_ball_self hr0⟩
      exact cover_eq_of_fst ⟨_, hc₁⟩ ⟨_, hc₂⟩ (fun q' => hgerm q'.1.1 q'.1.2
        (mem_ball_zero_iff.1 q'.2.1) (mem_ball_zero_iff.1 q'.2.2)) ⟨_, h0r⟩ ha
        ⟨(x, v), mem_ball_zero_iff.2 hx, mem_ball_zero_iff.2 hv⟩
    · rw [hHout l (s, 0) fun hc => hl hc.1, hcore l hl, hψr.zero]
      have e : Ξ' l = fun _ p => p := ite_eq_right hl
      change K l (0, Z l 1 (Ξ' l 1 (Mv l 1 (s, 0)))) = _
      rw [hM0, e, (hZ l).core]
    · have hv1 : ‖v‖ ≤ 1 := hv.le.trans (hr8.trans (by norm_num))
      have hout : ¬(i = j ∧ γ i 1 (capSphere' false y) ∈ β '' closedBall 0 20) := by
        rintro ⟨hij, hm'⟩
        rw [hlow y hy] at hm'
        refine Set.disjoint_left.1 (C.separate hij) ⟨ε₀ • y, ?_, rfl⟩ hm'
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]
        have h₁ := mul_le_mul hε4 hy (norm_nonneg _) (by norm_num)
        linarith
      rw [hHout i (capSphere' false y, v) hout, hnear y v hy hv1, hψv v hv.le]
      have e₁ : Ξ' i 1 (capSphere' false y, lam • v) = (capSphere' false y, lam • v) := by
        by_cases hij : i = j
        · have e : Ξ' i = fun τ p => Ξ (τ, p) := ite_eq_left hij
          rw [e]
          refine hΞo 1 _ _ fun hc => capSphere_false_notMem_true hy ?_
          exact image_mono (closedBall_subset_closedBall (by norm_num)) hc
        · have e : Ξ' i = fun _ p => p := ite_eq_right hij
          rw [e]
      change K i (0, Z i 1 (Ξ' i 1 (Mv i 1 (capSphere' false y, v)))) = _
      rw [hM1, hμlow y hy, e₁]
  have hoff : IsFingerOffset f H i j ℓ r 0 0 (r / 2) := by
    have hhalf : r / 2 < r := half_lt_self hr0
    have h4 : r / 2 < 1 / 4 := by linarith
    refine ⟨half_pos hr0, ?_, ?_, ?_, ?_, ?_, fun s hs hs' v e => ?_⟩
    · rw [norm_zero, zero_add]
      exact hhalf
    · rw [norm_zero, zero_add]
      exact h4
    · rw [norm_zero, zero_add]
      exact h4
    · rw [norm_zero]
      norm_num
    · rw [norm_zero, mul_zero, zero_add]
      exact hhalf
    set x' : F₂ := (r / 2) • ballSquash v.1 with hx'
    set y' : F₂ := (r / 2) • ballSquash v.2.2 with hy'
    have hbs : ∀ x : F₂, ‖(r / 2) • ballSquash x‖ < r / 2 := by
      intro x
      rw [norm_smul, Real.norm_of_nonneg (half_pos hr0).le]
      exact mul_lt_of_lt_one_right (half_pos hr0) (norm_ballSquash_lt_one x)
    have hx'n : ‖x'‖ < r / 2 := hbs _
    have hy'n : ‖y'‖ < r / 2 := hbs _
    have hT := fingerTime_mem v.2.1
    have hbase : chartBase (f i) ℓ (r / 2) 0 0 v =
        Θ (ε₀ • y', lam * (fingerTime v.2.1 - 3), lam • x') := by
      have e₀ : chartShift (r / 2) (0 : F₂) 0 v = (x', fingerTime v.2.1, y') := by
        unfold chartShift
        rw [smul_zero, smul_zero, add_zero, add_zero]
      unfold chartBase
      rw [e₀]
      refine hgf x' y' (fingerTime v.2.1 - 3) (hx'n.le.trans (by linarith))
        (hy'n.le.trans (hhalf.le.trans hrρf)) ?_
      rw [abs_le]
      constructor <;> linarith [hT.1, hT.2]
    rw [hbase] at e
    by_cases hmem : γ j 1 s ∈ β '' closedBall 0 20
    · obtain ⟨x, hx, ex⟩ := hmem
      have hx20 := mem_closedBall_zero_iff.1 hx
      rw [hHin j (s, 0) rfl ⟨x, hx, ex⟩, hL.val] at e
      change ambientPush Θ N σa (K j (0, Z' j 1 (s, ψ 0))).1.1 = _ at e
      rw [hψr.zero, (hZ'm j).core] at e
      change ambientPush Θ N σa (trackCore K (j, γ j 1 s) 0) = _ at e
      have h₁ := isFingerHeight.le_four (k := k) x
      have h₂ := isFingerHeight.nonneg (k := k) x
      have h₃ := mul_le_mul hσ2 (show fingerHeight x / 2 ≤ 2 by linarith) (by positivity)
        (by norm_num)
      have h₄ := mul_nonneg hσ0 (show 0 ≤ fingerHeight x / 2 by positivity)
      rw [← ex, C.inside 0 (left_mem_Icc.2 zero_le_one) x hx20, zero_mul, zero_div, zero_sub,
        ambientPush_chart C.chart, shear_axis k N C.chart.pos x (by rw [norm_zero]; norm_num)
          (by norm_num) (by rw [abs_le]; constructor <;> linarith)] at e
      have e₂ := congrArg (fun y : V => y.2.2) (C.chart.isOpenEmbedding.injective e)
      change x = lam • x' at e₂
      have hx'4 : ‖x'‖ ≤ 1 / 4 := hx'n.le.trans h4.le
      have e₃ : γ j 1 (capSphere' true x') = γ j 1 s := by
        rw [hup x' hx'4, ← ex, e₂]
      have e₄ := (hZ j).injective 1 (right_mem_Icc.2 zero_le_one) e₃
      exact hs (e₄ ▸ capSphere_mem_germBall true (hx'n.trans hhalf))
    · rw [hHout j (s, 0) fun hc => hmem hc.2, hψr.zero, (hZ'm j).core] at e
      change trackCore K (j, γ j 1 s) 0 = _ at e
      have hb : trackCore K (j, γ j 1 s) 0 ∈ Θ '' closedBall 0 20 := by
        refine ⟨_, mem_closedBall_zero_iff.2 ?_, e.symm⟩
        have h₁ : ‖ε₀ • y'‖ ≤ 20 := by
          rw [norm_smul, Real.norm_of_nonneg hε.le]
          have h₂ := mul_le_mul hε4 (hy'n.le.trans h4.le) (norm_nonneg _) (by norm_num)
          linarith
        have h₃ : ‖lam * (fingerTime v.2.1 - 3)‖ ≤ 20 := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
          have h₂ : |fingerTime v.2.1 - 3| ≤ 6 := by
            rw [abs_le]
            constructor <;> linarith [hT.1, hT.2]
          have h₄ := mul_le_mul hlam1 h₂ (abs_nonneg _) (by norm_num)
          linarith
        have h₅ : ‖lam • x'‖ ≤ 20 := by
          rw [norm_smul, Real.norm_of_nonneg hlam.le]
          have h₂ := mul_le_mul hlam1 (hx'n.le.trans h4.le) (norm_nonneg _) (by norm_num)
          linarith
        rw [Prod.norm_def, Prod.norm_def]
        exact max_le h₁ (max_le h₃ h₅)
      rcases C.avoid _ hb with ⟨hji, u, hu, eu⟩ | ⟨-, hc⟩
      swap
      · exact hmem hc
      change j = i at hji
      change α u = γ j 1 s at eu
      rw [← eu, hji, C.sheetX u (mem_closedBall_zero_iff.1 hu)] at e
      have e₂ := congrArg (fun y : V => y.1) (C.chart.isOpenEmbedding.injective e)
      change u = ε₀ • y' at e₂
      have hy'1 : ‖y'‖ ≤ 1 := hy'n.le.trans (h4.le.trans (by norm_num))
      have e₃ : γ i 1 (capSphere' false y') = γ i 1 s := by
        rw [hlow y' hy'1, ← e₂, eu, hji]
      have e₄ := (hZ i).injective 1 (right_mem_Icc.2 zero_le_one) e₃
      exact hs' hji.symm (e₄ ▸ capSphere_mem_germBall false
        (hy'n.trans (h4.trans (by norm_num))))
  refine ⟨H, hH, a, r, Z', ψ, L, hHr.trans hgr, hstr, hoff, hrρf, hr8, hZ'm, hψr, hL, hHin,
    hHout, fun τ hτ p x h10 h20 e => ?_⟩
  exact hthin τ hτ p.1 (linShrink 1 rH₀ p.2) x h10 h20 e

end Novikov.WallSurgery.Odd
