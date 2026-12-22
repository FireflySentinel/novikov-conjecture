module

public import Novikov.WallSurgery.Odd.TrackFingerStraight
public import Novikov.WallSurgery.Odd.TrackFingerSlide
public import Novikov.WallSurgery.Odd.FingerShrink
public import Novikov.WallSurgery.Odd.FingerTubes
public import Novikov.WallSurgery.Tori.Signature.ClosureSpace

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
theorem CrossData.injective_time {M : Type u} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
    {U' : UniversalCover (Multiplicative (Fin d → ℤ)) Y} {φ : C(M, Y)} {ι : Type*}
    {K : ι → TubeTrack U' φ k} {i j : ι} {α β : F₂ → S} {Θ : V → M} {N : ℕ}
    (C : CrossData K i j α β Θ N) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (h2 : 2 * τ ≠ 1) :
    Injective fun q : ι × S => trackCore K q τ := by
  refine C.injective_of _ (fun x => τ * fingerHeight x / 2 - 1) ?_ (fun x _ => ?_)
    (fun x hx => C.inside τ hτ x hx) fun q hq => C.outside τ hτ q hq
  · rw [fingerHeight_eq_four (by rw [norm_zero]; norm_num)]
    intro h
    exact h2 (by linarith)
  · have h₁ := mul_le_mul hτ.2 (isFingerHeight.le_four (k := k) x) (isFingerHeight.nonneg x)
      zero_le_one
    have h₃ := mul_nonneg hτ.1 (isFingerHeight.nonneg (k := k) x)
    rw [abs_le]
    constructor <;> linarith

theorem relations_eq_of_end (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) {ι : Type}
    [Fintype ι] (K : ι → TubeTrack U P.map k) (hK : IsTubeTrack K)
    {K₀ : ι → TubeTrack U P.map k} {i j : ι} {α β : F₂ → S} {Θ : V → P.manifold} {N : ℕ}
    (C : CrossData K₀ i j α β Θ N) {s t : ℝ} {β₀ : ι → F₁ → F₁}
    (hK₀v : ∀ l τ a v, K₀ l (τ, (a, v)) = K l (s + τ * (t - s), (a, β₀ l v)))
    (hβ₀ : ∀ l, ∃ sf : F₁ → ℝ, Continuous sf ∧ (∀ v, 0 < sf v) ∧ ∀ v, β₀ l v = sf v • v)
    (h' : ι → FramedTube U P.map k) (hh' : P.IsTubeSystem h') (ht : IsShrinking K h' t)
    (g : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g) {Φ : F₁ → F₁} (hΦ : IsRadial Φ)
    (hgv : ∀ l a v, g l (a, v) = K₀ l (1, (a, Φ v))) : hg.relations = hh'.relations := by
  set K1 : ι → TubeTrack U P.map k := fun l =>
    (K l).comp ⟨fun q : ℝ × (S × F₁) => (t, q.2), continuous_const.prodMk continuous_snd⟩ with hK1
  have htr : IsTubeTrack K1 := by
    refine ⟨fun l => ?_, fun l _ => hK.isLocalDiffeomorph l t⟩
    exact (hK.smooth l).comp
      ((contMDiff_const : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ) ∞
        fun _ : ℝ × (S × F₁) => t).prodMk contMDiff_snd)
  have hcore : ∀ q : ι × S, trackCore K1 q 0 = trackCore K₀ q 1 := by
    intro q
    obtain ⟨sf, -, -, hsf⟩ := hβ₀ q.1
    change (K q.1 (t, (q.2, 0))).1.1 = (K₀ q.1 (1, (q.2, 0))).1.1
    rw [hK₀v, hsf, smul_zero, one_mul, add_sub_cancel]
  have hfree : ∀ τ ∈ Icc (0 : ℝ) 0, τ ∉ crossingTimes K1 := by
    rintro τ hτ ⟨-, p, q, hpq, e⟩
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
    change trackCore K1 p τ = trackCore K1 q τ at e
    rw [hτ0, hcore, hcore] at e
    exact hpq (C.injective_time (right_mem_Icc.2 zero_le_one) (by norm_num) e)
  obtain ⟨c, hc, hcp, hcv⟩ := hΦ.factor
  refine relations_eq_of_isShrinking P K1 htr 0 0 le_rfl le_rfl zero_le_one hfree g h' hg hh'
    (fun l => ?_) ht
  obtain ⟨sf, hsc, hsp, hsf⟩ := hβ₀ l
  refine ⟨fun v => sf (Φ v) * c v, (hsc.comp hΦ.smooth.continuous).mul hc,
    fun v => mul_pos (hsp _) (hcp v), fun a v => ?_⟩
  change g l (a, v) = K l (t, (a, (sf (Φ v) * c v) • v))
  rw [hgv, hK₀v, one_mul, add_sub_cancel, hsf, mul_smul, ← hcv]

theorem exists_radial_step (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) {ι : Type}
    [Fintype ι] (g : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g)
    (Λ : ι → TubeTrack U P.map k) (hΛ : IsTubeTrack Λ) (h0 : ∀ l p, Λ l (0, p) = g l p)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, Injective fun q : ι × S => trackCore Λ q τ) :
    ∃ (g' : ι → FramedTube U P.map k) (hg' : P.IsTubeSystem g') (ψ : F₁ → F₁),
      IsRadial ψ ∧ (∀ l a v, g' l (a, v) = Λ l (1, (a, ψ v))) ∧ hg'.relations = hg.relations := by
  obtain ⟨r₀, hr₀, h⟩ := exists_step P g hg Λ hΛ h0 hinj
  obtain ⟨g', hg', he, hr⟩ := h r₀ hr₀ le_rfl
  exact ⟨g', hg', _, isRadial_linShrink one_pos hr₀, he, hr⟩

theorem relations_eq_of_pushed (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) {ι : Type}
    [Fintype ι] (K : ι → TubeTrack U P.map k) (hK : IsTubeTrack K)
    {K₀ : ι → TubeTrack U P.map k} {i j : ι} {α β : F₂ → S} {Θ : V → P.manifold} {N : ℕ}
    (C : CrossData K₀ i j α β Θ N) {s t : ℝ} {β₀ : ι → F₁ → F₁}
    (hK₀v : ∀ l τ a v, K₀ l (τ, (a, v)) = K l (s + τ * (t - s), (a, β₀ l v)))
    (hβ₀ : ∀ l, ∃ sf : F₁ → ℝ, Continuous sf ∧ (∀ v, 0 < sf v) ∧ ∀ v, β₀ l v = sf v • v)
    (h' : ι → FramedTube U P.map k) (hh' : P.IsTubeSystem h') (ht : IsShrinking K h' t)
    {Z : ι → ℝ → S × F₁ → S × F₁} {γ : ι → ℝ → S → S} (hZ : ∀ l, IsSourceMove (Z l) (γ l))
    {L : C(ℝ × Cover U P.map, Cover U P.map)} (hL : IsPushLift Θ N L) {lam : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 100) {Φ : F₁ → F₁} (hΦ : IsRadial Φ)
    (thin : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (p : S × F₁) (x : F₂), 10 ≤ ‖x‖ → ‖x‖ ≤ 20 →
      γ j 1 p.1 = β x → (K₀ j (τ, Z j 1 (p.1, Φ p.2))).1.1 ∉ Θ '' shearBox k)
    (g : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g)
    (hgin : ∀ l p, l = j → γ l 1 p.1 ∈ β '' closedBall 0 20 → g l p =
      L (2 * lam, L ((1 - 3 * lam) / 2, K₀ l (0, Z l 1 (p.1, Φ p.2)))))
    (hgout : ∀ l p, ¬(l = j ∧ γ l 1 p.1 ∈ β '' closedBall 0 20) →
      g l p = K₀ l (0, Z l 1 (p.1, Φ p.2))) : hg.relations = hh'.relations := by
  classical
  set σa : ℝ := (1 - 3 * lam) / 2 with hσa
  set σb : ℝ := (1 + lam) / 2 with hσb
  have hsum : σa + 2 * lam = σb := by
    rw [hσa, hσb]
    ring
  have hσb0 : 0 ≤ σb := by
    rw [hσb]
    linarith
  have hσb1 : σb ≤ 1 := by
    rw [hσb]
    linarith
  have hσa0 : 0 ≤ σa := by
    rw [hσa]
    linarith
  have hσa1 : σa ≤ 1 := by
    rw [hσa]
    linarith
  set st : ℝ → ℝ := Real.smoothTransition with hst
  have hst0 : ∀ θ, 0 ≤ st θ := Real.smoothTransition.nonneg
  have hst1 : ∀ θ, st θ ≤ 1 := Real.smoothTransition.le_one
  have hsts : ContDiff ℝ ∞ st := Real.smoothTransition.contDiff
  have hstz : st 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hsto : st 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hZs : ∀ l, ContMDiff (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞
      fun p : S × F₁ => Z l 1 (p.1, Φ p.2) := by
    intro l
    have h₁ : ContMDiff (tubeModel (k + 1) k) (𝓘(ℝ).prod (tubeModel (k + 1) k)) ∞
        fun p : S × F₁ => ((1 : ℝ), ((p.1, Φ p.2) : S × F₁)) :=
      contMDiff_const.prodMk (contMDiff_fst.prodMk (hΦ.smooth.contMDiff.comp contMDiff_snd))
    exact (hZ l).smooth.comp h₁
  have hZd : ∀ l, IsLocalDiffeomorph (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞
      fun p : S × F₁ => Z l 1 (p.1, Φ p.2) := by
    intro l p
    have h₁ : IsLocalDiffeomorphAt (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞
        (fun p : S × F₁ => (p.1, Φ p.2)) p :=
      isLocalDiffeomorphAt_prodMap ((Diffeomorph.refl (𝓡 k) S ∞).isLocalDiffeomorph p.1)
        (hΦ.isLocalDiffeomorph p.2)
    exact IsLocalDiffeomorphAt.comp (hf := h₁) (hg := (hZ l).isLocalDiffeomorph 1 _)
  have hΦ0 := hΦ.zero
  have hcoreZ : ∀ (l : ι) (a : S), Z l 1 (a, Φ 0) = (γ l 1 a, 0) := fun l a => by
    rw [hΦ0, (hZ l).core]
  obtain ⟨q0, hq0, hq0v⟩ := exists_sourceTrack K₀ C.track (fun θ => st θ * σb)
    (hsts.mul contDiff_const) (fun l _ p => Z l 1 (p.1, Φ p.2))
    (fun l => (hZs l).comp contMDiff_snd) (fun l _ => hZd l)
  have hτm : ∀ θ, st θ * σb ∈ Icc (0 : ℝ) 1 := fun θ =>
    ⟨mul_nonneg (hst0 θ) hσb0, (mul_le_of_le_one_left hσb0 (hst1 θ)).trans hσb1⟩
  have hγc : Continuous (γ j 1) := by
    have h₁ : Continuous fun a : S => (Z j 1 (a, (0 : F₁))).1 :=
      continuous_fst.comp ((hZ j).continuous.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    have e : (fun a : S => (Z j 1 (a, (0 : F₁))).1) = γ j 1 := funext fun a => by
      rw [(hZ j).core]
    rwa [e] at h₁
  have h1st : ∀ θ, 0 ≤ 1 - st θ ∧ 1 - st θ ≤ 1 := fun θ =>
    ⟨sub_nonneg.2 (hst1 θ), by linarith [hst0 θ]⟩
  have hthin0 : ∀ θ (p : S × F₁) (x : F₂), 10 ≤ ‖x‖ → ‖x‖ ≤ 20 → γ j 1 p.1 = β x →
      (q0 j (θ, p)).1.1 ∉ Θ '' shearBox k := by
    intro θ p x h10 h20 e
    rw [hq0v]
    exact thin _ (hτm θ) p x h10 h20 e
  obtain ⟨m1, hm1s, hm1d, hm1in, hm1out⟩ := exists_maskedPush C.chart hL β
    C.isOpenEmbedding_sheetZ (γ j 1) hγc (q0 j) (hq0.smooth j) (hq0.isLocalDiffeomorph j)
    (fun θ => (1 - st θ) * σa) ((contDiff_const.sub hsts).mul contDiff_const)
    (fun θ => by
      rw [abs_of_nonneg (mul_nonneg (h1st θ).1 hσa0)]
      exact (mul_le_of_le_one_left hσa0 (h1st θ).2).trans hσa1) hthin0
  have hthin1 : ∀ θ (p : S × F₁) (x : F₂), 10 ≤ ‖x‖ → ‖x‖ ≤ 20 → γ j 1 p.1 = β x →
      (m1 (θ, p)).1.1 ∉ Θ '' shearBox k := by
    intro θ p x h10 h20 e
    have hmem : γ j 1 p.1 ∈ β '' closedBall 0 20 := ⟨x, mem_closedBall_zero_iff.2 h20, e.symm⟩
    rw [hm1in θ p hmem, hL.fixed _ _ (hthin0 θ p x h10 h20 e)]
    exact hthin0 θ p x h10 h20 e
  have h2l : 0 ≤ 2 * lam ∧ 2 * lam ≤ 1 := ⟨by positivity, by linarith⟩
  obtain ⟨m2, hm2s, hm2d, hm2in, hm2out⟩ := exists_maskedPush C.chart hL β
    C.isOpenEmbedding_sheetZ (γ j 1) hγc m1 hm1s hm1d
    (fun θ => (1 - st θ) * (2 * lam)) ((contDiff_const.sub hsts).mul contDiff_const)
    (fun θ => by
      rw [abs_of_nonneg (mul_nonneg (h1st θ).1 h2l.1)]
      exact (mul_le_of_le_one_left h2l.1 (h1st θ).2).trans h2l.2) hthin1
  set F : ι → TubeTrack U P.map k := fun l => if l = j then m2 else q0 l with hF
  have hFj : F j = m2 := ite_eq_left rfl
  have hFl : ∀ l, l ≠ j → F l = q0 l := fun l hl => ite_eq_right hl
  have hFt : IsTubeTrack F := by
    refine ⟨fun l => ?_, fun l => ?_⟩
    · by_cases hl : l = j
      · rw [hl, hFj]
        exact hm2s
      · rw [hFl l hl]
        exact hq0.smooth l
    · by_cases hl : l = j
      · rw [hl, hFj]
        exact hm2d
      · rw [hFl l hl]
        exact hq0.isLocalDiffeomorph l
  have hq00 : ∀ l p, q0 l (0, p) = K₀ l (0, Z l 1 (p.1, Φ p.2)) := fun l p => by
    rw [hq0v, hstz, zero_mul]
  have hF0 : ∀ l p, F l (0, p) = g l p := by
    intro l p
    by_cases hl : l = j
    · by_cases hp : γ l 1 p.1 ∈ β '' closedBall 0 20
      · rw [hgin l p hl hp]
        subst hl
        rw [hFj, hm2in 0 p hp, hm1in 0 p hp, hq00, hstz, sub_zero, one_mul, one_mul]
      · rw [hgout l p fun h => hp h.2]
        subst hl
        rw [hFj, hm2out 0 p hp, hm1out 0 p hp, hq00]
    · rw [hgout l p fun h => hl h.1, hFl l hl, hq00]
  have houtF : ∀ θ (l : ι) (a : S), ¬(l = j ∧ γ l 1 a ∈ β '' closedBall 0 20) →
      trackCore F (l, a) θ = trackCore K₀ (l, γ l 1 a) 0 := by
    intro θ l a hla
    have e : F l (θ, (a, 0)) = q0 l (θ, (a, 0)) := by
      by_cases hl : l = j
      · subst hl
        have hp : γ l 1 a ∉ β '' closedBall 0 20 := fun h => hla ⟨rfl, h⟩
        rw [hFj, hm2out θ (a, 0) hp, hm1out θ (a, 0) hp]
      · rw [hFl l hl]
    change (F l (θ, (a, 0))).1.1 = _
    rw [e, hq0v]
    change (K₀ l (st θ * σb, Z l 1 (a, Φ 0))).1.1 = _
    rw [hcoreZ]
    exact C.outside _ (hτm θ) (l, γ l 1 a) hla
  have hinF : ∀ θ (a : S) (x : F₂), ‖x‖ ≤ 20 → γ j 1 a = β x →
      trackCore F (j, a) θ = Θ (0, -1 + σb * (fingerHeight x / 2), x) := by
    intro θ a x hx e
    have hmem : γ j 1 a ∈ β '' closedBall 0 20 := ⟨x, mem_closedBall_zero_iff.2 hx, e.symm⟩
    change (F j (θ, (a, 0))).1.1 = _
    rw [hFj, hm2in θ (a, 0) hmem, hm1in θ (a, 0) hmem, hL.val, hL.val, hq0v]
    change ambientPush Θ N _ (ambientPush Θ N _
      (K₀ j (st θ * σb, Z j 1 (a, Φ 0))).1.1) = _
    rw [hcoreZ]
    change ambientPush Θ N _ (ambientPush Θ N _ (trackCore K₀ (j, γ j 1 a) (st θ * σb))) = _
    have h₁ := isFingerHeight.le_four (k := k) x
    have h₂ := isFingerHeight.nonneg (k := k) x
    set H := fingerHeight x / 2 with hH
    have hH0 : 0 ≤ H := by positivity
    have hH2 : H ≤ 2 := by
      rw [hH]
      linarith
    have hb : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → |-1 + c * H| ≤ 4 := by
      intro c hc₀ hc₁
      have h₃ := mul_le_mul hc₁ hH2 hH0 zero_le_one
      have h₄ := mul_nonneg hc₀ hH0
      rw [abs_le]
      constructor <;> linarith
    have e₁ : st θ * σb * fingerHeight x / 2 - 1 = -1 + (st θ * σb) * H := by
      rw [hH]
      ring
    have e₂ : -1 + (st θ * σb) * H + (1 - st θ) * σa * H =
        -1 + (st θ * σb + (1 - st θ) * σa) * H := by ring
    have e₃ : -1 + (st θ * σb + (1 - st θ) * σa) * H + (1 - st θ) * (2 * lam) * H =
        -1 + σb * H := by
      rw [← hsum]
      ring
    have hc₁ : 0 ≤ st θ * σb + (1 - st θ) * σa ∧ st θ * σb + (1 - st θ) * σa ≤ 1 := by
      have h₃ := mul_le_mul_of_nonneg_left hσb1 (hst0 θ)
      have h₄ := mul_le_mul_of_nonneg_left hσa1 (h1st θ).1
      exact ⟨add_nonneg (mul_nonneg (hst0 θ) hσb0) (mul_nonneg (h1st θ).1 hσa0), by linarith⟩
    rw [e, C.inside _ (hτm θ) x hx, e₁, ambientPush_chart C.chart,
      shear_axis k N C.chart.pos x (by rw [norm_zero]; norm_num)
        (hb _ (hτm θ).1 (hτm θ).2) (by rw [← hH, e₂]; exact hb _ hc₁.1 hc₁.2), ← hH, e₂,
      ambientPush_chart C.chart,
      shear_axis k N C.chart.pos x (by rw [norm_zero]; norm_num)
        (hb _ hc₁.1 hc₁.2) (by rw [← hH, e₃]; exact hb _ hσb0 hσb1), ← hH, e₃]
  have hγi : ∀ l, Injective (γ l 1) := fun l => (hZ l).injective 1 (right_mem_Icc.2 zero_le_one)
  have hFinj : ∀ τ ∈ Icc (0 : ℝ) 1, Injective fun q : ι × S => trackCore F q τ := by
    intro θ _
    refine injective_family C (fun l => γ l 1) hγi _
      (fun x => -1 + σb * (fingerHeight x / 2)) ?_ (fun x _ => ?_) (fun a x hx e => hinF θ a x hx e)
      (fun l a hla => houtF θ l a hla)
    · rw [fingerHeight_eq_four (by rw [norm_zero]; norm_num), hσb]
      intro h
      linarith
    · have h₁ := isFingerHeight.le_four (k := k) x
      have h₂ := isFingerHeight.nonneg (k := k) x
      have h₃ := mul_le_mul hσb1 (show fingerHeight x / 2 ≤ 2 by linarith) (by positivity)
        zero_le_one
      have h₄ := mul_nonneg hσb0 (show 0 ≤ fingerHeight x / 2 by positivity)
      rw [abs_le]
      constructor <;> linarith
  obtain ⟨g4, hg4, ψ4, hψ4, hg4v, hr4⟩ := exists_radial_step P g hg F hFt hF0 hFinj
  have hF1 : ∀ l p, F l (1, p) = K₀ l (σb, Z l 1 (p.1, Φ p.2)) := by
    intro l p
    have hq1 : q0 l (1, p) = K₀ l (σb, Z l 1 (p.1, Φ p.2)) := by
      rw [hq0v, hsto, one_mul]
    by_cases hl : l = j
    · subst hl
      rw [hFj, ← hq1]
      by_cases hp : γ l 1 p.1 ∈ β '' closedBall 0 20
      · rw [hm2in 1 p hp, hm1in 1 p hp, hsto, sub_self, zero_mul, zero_mul, hL.zero, hL.zero]
      · rw [hm2out 1 p hp, hm1out 1 p hp]
    · rw [hFl l hl, hq1]
  have hΦ4 : IsRadial (Φ ∘ ψ4) := hΦ.comp hψ4
  have hZΦ : ∀ (Ψ : F₁ → F₁), IsRadial Ψ → ∀ l, (∀ τ, ContMDiff (tubeModel (k + 1) k)
      (tubeModel (k + 1) k) ∞ fun p : S × F₁ => Z l τ (p.1, Ψ p.2)) := by
    intro Ψ hΨ l τ
    have h₁ : ContMDiff (tubeModel (k + 1) k) (𝓘(ℝ).prod (tubeModel (k + 1) k)) ∞
        fun p : S × F₁ => (τ, ((p.1, Ψ p.2) : S × F₁)) :=
      contMDiff_const.prodMk (contMDiff_fst.prodMk (hΨ.smooth.contMDiff.comp contMDiff_snd))
    exact (hZ l).smooth.comp h₁
  have hZΦd : ∀ (Ψ : F₁ → F₁), IsRadial Ψ → ∀ l τ, IsLocalDiffeomorph (tubeModel (k + 1) k)
      (tubeModel (k + 1) k) ∞ fun p : S × F₁ => Z l τ (p.1, Ψ p.2) := by
    intro Ψ hΨ l τ p
    have h₁ : IsLocalDiffeomorphAt (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞
        (fun p : S × F₁ => (p.1, Ψ p.2)) p :=
      isLocalDiffeomorphAt_prodMap ((Diffeomorph.refl (𝓡 k) S ∞).isLocalDiffeomorph p.1)
        (hΨ.isLocalDiffeomorph p.2)
    exact IsLocalDiffeomorphAt.comp (hf := h₁) (hg := (hZ l).isLocalDiffeomorph τ _)
  obtain ⟨E, hE, hEv⟩ := exists_sourceTrack K₀ C.track (fun θ => σb + st θ * (1 - σb))
    (contDiff_const.add (hsts.mul contDiff_const)) (fun l _ p => Z l 1 (p.1, (Φ ∘ ψ4) p.2))
    (fun l => (hZΦ _ hΦ4 l 1).comp contMDiff_snd) (fun l _ => hZΦd _ hΦ4 l 1)
  have hE0 : ∀ l p, E l (0, p) = g4 l p := by
    intro l p
    rw [hEv, hstz, zero_mul, add_zero, show p = (p.1, p.2) from rfl, hg4v, hF1]
    rfl
  have hτE : ∀ θ, σb + st θ * (1 - σb) ∈ Icc (0 : ℝ) 1 ∧ 2 * (σb + st θ * (1 - σb)) ≠ 1 := by
    intro θ
    have h₁ := mul_nonneg (hst0 θ) (sub_nonneg.2 hσb1)
    have h₂ := mul_le_of_le_one_left (sub_nonneg.2 hσb1) (hst1 θ)
    have h₃ : 1 < 2 * σb := by
      rw [hσb]
      linarith
    refine ⟨⟨by linarith, by linarith⟩, fun h => ?_⟩
    linarith
  have hcoreΨ : ∀ (Ψ : F₁ → F₁), IsRadial Ψ → ∀ (l : ι) (τ : ℝ) (a : S),
      Z l τ (a, Ψ 0) = (γ l τ a, 0) := fun Ψ hΨ l τ a => by
    rw [hΨ.zero, (hZ l).core]
  have hpair : ∀ τ ∈ Icc (0 : ℝ) 1, Injective fun q : ι × S => (q.1, γ q.1 τ q.2) := by
    intro τ hτ q q' e
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
    change q.1 = q'.1 at h₁
    change γ q.1 τ q.2 = γ q'.1 τ q'.2 at h₂
    rw [← h₁] at h₂
    exact Prod.ext h₁ ((hZ q.1).injective τ hτ h₂)
  have hEinj : ∀ τ ∈ Icc (0 : ℝ) 1, Injective fun q : ι × S => trackCore E q τ := by
    intro θ _
    have e : (fun q : ι × S => trackCore E q θ) =
        (fun q => trackCore K₀ q (σb + st θ * (1 - σb))) ∘ fun q => (q.1, γ q.1 1 q.2) := by
      funext q
      change (E q.1 (θ, (q.2, 0))).1.1 = _
      rw [hEv]
      change (K₀ q.1 (_, Z q.1 1 (q.2, (Φ ∘ ψ4) 0))).1.1 = _
      rw [hcoreΨ _ hΦ4]
      rfl
    rw [e]
    exact (C.injective_time (hτE θ).1 (hτE θ).2).comp (hpair 1 (right_mem_Icc.2 zero_le_one))
  obtain ⟨g5, hg5, ψ5, hψ5, hg5v, hr5⟩ := exists_radial_step P g4 hg4 E hE hE0 hEinj
  have hΦ5 : IsRadial ((Φ ∘ ψ4) ∘ ψ5) := hΦ4.comp hψ5
  set B : ι → ℝ → S × F₁ → S × F₁ := fun l θ p =>
    Z l (1 - st θ) (p.1, ((Φ ∘ ψ4) ∘ ψ5) p.2) with hB
  have hBs : ∀ l, ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) (tubeModel (k + 1) k) ∞
      fun x : ℝ × (S × F₁) => B l x.1 x.2 := by
    intro l
    have h₁ : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) (𝓘(ℝ).prod (tubeModel (k + 1) k)) ∞
        fun x : ℝ × (S × F₁) => (1 - st x.1, ((x.2.1, ((Φ ∘ ψ4) ∘ ψ5) x.2.2) : S × F₁)) :=
      (((contDiff_const.sub hsts).contMDiff).comp contMDiff_fst).prodMk
        ((contMDiff_fst.comp contMDiff_snd).prodMk
          (hΦ5.smooth.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))
    exact (hZ l).smooth.comp h₁
  obtain ⟨G, hG, hGv⟩ := exists_sourceTrack K₀ C.track (fun _ => 1) contDiff_const B hBs
    (fun l θ => hZΦd _ hΦ5 l (1 - st θ))
  have hG0 : ∀ l p, G l (0, p) = g5 l p := by
    intro l p
    rw [hGv, show p = (p.1, p.2) from rfl, hg5v, hEv, hsto, one_mul,
      add_sub_cancel]
    change K₀ l (1, Z l (1 - st 0) (p.1, ((Φ ∘ ψ4) ∘ ψ5) p.2)) =
      K₀ l (1, Z l 1 (p.1, (Φ ∘ ψ4) (ψ5 p.2)))
    rw [hstz, sub_zero]
    rfl
  have hGinj : ∀ τ ∈ Icc (0 : ℝ) 1, Injective fun q : ι × S => trackCore G q τ := by
    intro θ _
    have hθ : 1 - st θ ∈ Icc (0 : ℝ) 1 := ⟨(h1st θ).1, (h1st θ).2⟩
    have e : (fun q : ι × S => trackCore G q θ) =
        (fun q => trackCore K₀ q 1) ∘ fun q => (q.1, γ q.1 (1 - st θ) q.2) := by
      funext q
      change (G q.1 (θ, (q.2, 0))).1.1 = _
      rw [hGv]
      change (K₀ q.1 (1, Z q.1 (1 - st θ) (q.2, ((Φ ∘ ψ4) ∘ ψ5) 0))).1.1 = _
      rw [hcoreΨ _ hΦ5]
      rfl
    rw [e]
    exact (C.injective_time (right_mem_Icc.2 zero_le_one) (by norm_num)).comp (hpair _ hθ)
  obtain ⟨g6, hg6, ψ6, hψ6, hg6v, hr6⟩ := exists_radial_step P g5 hg5 G hG hG0 hGinj
  have hfin : ∀ l a v, g6 l (a, v) = K₀ l (1, (a, (((Φ ∘ ψ4) ∘ ψ5) ∘ ψ6) v)) := by
    intro l a v
    rw [hg6v, hGv]
    change K₀ l (1, Z l (1 - st 1) (a, ((Φ ∘ ψ4) ∘ ψ5) (ψ6 v))) = _
    rw [hsto, sub_self, (hZ l).zero]
    rfl
  rw [← hr4, ← hr5, ← hr6]
  exact relations_eq_of_end P K hK C hK₀v hβ₀ h' hh' ht g6 hg6 (hΦ5.comp hψ6) hfin

end Novikov.WallSurgery.Odd
