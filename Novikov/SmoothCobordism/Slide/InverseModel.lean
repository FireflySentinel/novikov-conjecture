module

public import Novikov.SmoothCobordism.Slide.InverseBasic
public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.HandleHomology

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange

universe u

section Flow

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}
  {f g : c.MorseFunction} {ξ : f.GradientLikeField} (η : g.GradientLikeField)

theorem hasDerivAt_other (h : η.toFun = ξ.toFun) (y : c.total) (t : ℝ) :
    HasDerivAt (fun s => f (flow η s y)) ((g (flow η t y) * (1 - g (flow η t y))) *
      (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f (flow η t y)
        (ξ.toFun (flow η t y)))) t := by
  have hd := η.speedFlow.hasDerivAt_comp (G := f) (x := y) (t := t)
    (f.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  rw [h] at hd
  exact hd

theorem strictMono_other (h : η.toFun = ξ.toFun) (hc : g.criticalPoints = f.criticalPoints)
    {y : c.total} (hy : g y ∈ Ioo (0 : ℝ) 1) (hn : y ∉ g.criticalPoints) :
    StrictMono fun t => f (flow η t y) := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(hasDerivAt_other η h y t).deriv]
  have hg := value_flow_mem_Ioo η hy t
  have hnt := flow_notMem_criticalPoints η hn t
  rw [hc] at hnt
  exact mul_pos (mul_pos hg.1 (sub_pos.mpr hg.2)) (ξ.pos _ hnt)

theorem mfderiv_flow_field (t : ℝ) (x : c.total) :
    (show cobordismSpace (k + 1) from mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1))
      (flow η t) x (field η x)) = field η (flow η t x) := by
  have hsm : ContMDiff (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ (flow η t) :=
    (contMDiff_flow η).comp (contMDiff_const.prodMk contMDiff_id)
  have h₁ := isMIntegralCurve_flow η x 0
  have h₂ : HasMFDerivAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) (flow η t)
      (flow η 0 x) (mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) (flow η t) x) := by
    rw [flow_zero]
    exact (hsm.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h₃ := h₂.comp (0 : ℝ) h₁
  have e : flow η t ∘ (fun s => flow η s x) = fun s => flow η s (flow η t x) := by
    funext s
    change flow η t (flow η s x) = flow η s (flow η t x)
    rw [flow_flow, flow_flow, add_comm t s]
  rw [e] at h₃
  have h₄ := isMIntegralCurve_flow η (flow η t x) 0
  have h₅ := DFunLike.congr_fun (hasMFDerivAt_unique h₃ h₄) (1 : ℝ)
  change mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) (flow η t) x
    ((1 : ℝ) • field η (flow η 0 x)) = (1 : ℝ) • field η (flow η 0 (flow η t x)) at h₅
  rw [one_smul, one_smul, flow_zero, flow_zero] at h₅
  exact h₅

def attracted (P : Set c.total) : Set c.total :=
  {y | ∃ p ∈ P, Tendsto (fun t => flow η (-t) y) atTop (𝓝 p)}

theorem mem_attracted_flow (P : Set c.total) (s : ℝ) (y : c.total) :
    flow η s y ∈ attracted η P ↔ y ∈ attracted η P := by
  refine exists_congr fun p => and_congr_right fun _ => ?_
  have e : (fun t => flow η (-t) (flow η s y)) =
      (fun t => flow η (-t) y) ∘ fun t => t + -s := by
    funext t
    change flow η (-t) (flow η s y) = flow η (-(t + -s)) y
    rw [flow_flow]
    congr 1
    ring
  rw [e]
  refine ⟨fun h => ?_, fun h => h.comp (tendsto_atTop_add_const_right _ _ tendsto_id)⟩
  have h' := h.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
  refine h'.congr fun t => ?_
  change flow η (-(t + s + -s)) y = flow η (-t) y
  congr 1
  ring

theorem notMem_attracted {P : Set c.total} {ℓ : ℝ} (hP : ∀ p ∈ P, g p = ℓ) {y : c.total} {s : ℝ}
    (h : g (flow η (-s) y) < ℓ) : y ∉ attracted η P := by
  rintro ⟨p, hp, ht⟩
  have h₁ : Tendsto (fun t => g (flow η (-t) y)) atTop (𝓝 (g p)) :=
    (g.contMDiff.continuous.tendsto p).comp ht
  have h₂ : g p ≤ g (flow η (-s) y) := by
    refine le_of_tendsto h₁ ((eventually_ge_atTop s).mono fun t ht' => ?_)
    exact monotone_value_flow η y (neg_le_neg ht')
  rw [hP p hp] at h₂
  exact (h₂.trans_lt h).false

theorem exists_value_lt {P : Set c.total} {U a : ℝ} (hP : ∀ p ∈ g.criticalPoints, g p < U → p ∈ P)
    (hU : U ≤ 1) {y : c.total} (hy : g y < U) (hA : y ∉ attracted η P) (ha : 0 < a) :
    ∃ s, 0 ≤ s ∧ g (flow η (-s) y) < a := by
  rcases (g.mem_Icc y).1.eq_or_lt with h0 | h0
  · refine ⟨0, le_rfl, ?_⟩
    rw [neg_zero, flow_zero, ← h0]
    exact ha
  have hy1 : g y ∈ Ioo (0 : ℝ) 1 := ⟨h0, hy.trans_le hU⟩
  rcases tendsto_criticalPoint_or_tendsto_zero η hy1 with ⟨p, hp, ht⟩ | ht
  · refine (hA ⟨p, hP p hp ?_, ?_⟩).elim
    · have h₁ : Tendsto (fun t => g (flow η t y)) atBot (𝓝 (g p)) :=
        (g.contMDiff.continuous.tendsto p).comp ht
      have h₂ : g p ≤ g y := by
        refine le_of_tendsto h₁ ((eventually_le_atBot (0 : ℝ)).mono fun t ht' => ?_)
        simpa using monotone_value_flow η y ht'
      exact h₂.trans_lt hy
    · exact ht.comp tendsto_neg_atTop_atBot
  · have h₁ := ht.comp tendsto_neg_atTop_atBot
    obtain ⟨s, hs, hs'⟩ := ((h₁.eventually_lt_const ha).and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨s, hs', hs⟩

end Flow

section Chart

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}
  {g : c.MorseFunction} (η : g.GradientLikeField) {l : ℕ} (χ : Model k l → c.total) {ℓ ε : ℝ}

structure IsModel (ℓ ε : ℝ) : Prop where
  pos : 0 < ε
  low : 2 * ε < ℓ
  high : ℓ + 2 * ε < 1
  smooth : ∀ z ∈ modelBall k l ε,
    ContMDiffAt 𝓘(ℝ, Model k l) (cobordismModel (k + 1)) ∞ χ z
  field : ∀ z ∈ modelBall k l ε, (show (cobordismSpace (k + 1)) from
      mfderiv 𝓘(ℝ, Model k l) (cobordismModel (k + 1)) χ z ((-z.1, z.2) : Model k l)) =
    η.toFun (χ z)
  value : ∀ z ∈ modelBall k l ε, g (χ z) = ℓ - ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

variable {η χ}

theorem mem_modelBall_iff {z : Model k l} :
    z ∈ modelBall k l ε ↔ ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2 < 2 * ε := Iff.rfl

theorem zero_mem_modelBall (hε : 0 < ε) : (0 : Model k l) ∈ modelBall k l ε := by
  rw [mem_modelBall_iff]
  simp [hε]

theorem IsModel.value_mem (h : IsModel η χ ℓ ε) {z : Model k l} (hz : z ∈ modelBall k l ε) :
    g (χ z) ∈ Ioo (0 : ℝ) 1 := by
  rw [h.value z hz]
  rw [mem_modelBall_iff] at hz
  have h₁ := sq_nonneg ‖z.1‖
  have h₂ := sq_nonneg ‖z.2‖
  have h₃ := h.low
  have h₄ := h.high
  have h₅ := h.pos
  exact ⟨by linarith, by linarith⟩

theorem IsModel.flow_down (h : IsModel η χ ℓ ε) (z : Model k l) {t : ℝ} (ht : 0 ≤ t)
    (hmem : ∀ s ∈ Icc 0 t,
      ((Real.exp s • z.1, Real.exp (-s) • z.2) : Model k l) ∈ modelBall k l ε) :
    ∃ τ, t ≤ τ ∧ flow η (-τ) (χ z) = χ (Real.exp t • z.1, Real.exp (-t) • z.2) := by
  have e : ∀ s : ℝ, ((Real.exp (-((-1) * s)) • z.1, Real.exp ((-1) * s) • z.2) : Model k l) =
      (Real.exp s • z.1, Real.exp (-s) • z.2) := by
    intro s
    rw [neg_one_mul, neg_neg]
  obtain ⟨τ, hτ, hf⟩ := exists_flow_chart η χ (modelBall k l ε) h.smooth h.field (-1) z ht
    (fun s hs => by rw [e]; exact hmem s hs)
    fun s hs => by rw [e]; exact h.value_mem (hmem s hs)
  rw [neg_one_mul, e] at hf
  exact ⟨τ, hτ, hf⟩

theorem IsModel.flow_up (h : IsModel η χ ℓ ε) (z : Model k l) {t : ℝ} (ht : 0 ≤ t)
    (hmem : ∀ s ∈ Icc 0 t,
      ((Real.exp (-s) • z.1, Real.exp s • z.2) : Model k l) ∈ modelBall k l ε) :
    ∃ τ, t ≤ τ ∧ flow η τ (χ z) = χ (Real.exp (-t) • z.1, Real.exp t • z.2) := by
  have e : ∀ s : ℝ, ((Real.exp (-(1 * s)) • z.1, Real.exp (1 * s) • z.2) : Model k l) =
      (Real.exp (-s) • z.1, Real.exp s • z.2) := by
    intro s
    rw [one_mul]
  obtain ⟨τ, hτ, hf⟩ := exists_flow_chart η χ (modelBall k l ε) h.smooth h.field 1 z ht
    (fun s hs => by rw [e]; exact hmem s hs)
    fun s hs => by rw [e]; exact h.value_mem (hmem s hs)
  rw [one_mul, e] at hf
  exact ⟨τ, hτ, hf⟩

theorem norm_exp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ) (v : E) :
    ‖Real.exp s • v‖ ^ 2 = Real.exp (2 * s) * ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le, mul_pow, two_mul, Real.exp_add, sq,
    sq]

theorem tendsto_exp_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    Tendsto (fun t => Real.exp (-t) • v) atTop (𝓝 0) := by
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const v

theorem IsModel.tendsto_up (h : IsModel η χ ℓ ε) {u : EuclideanSpace ℝ (Fin l)}
    (hu : ‖u‖ ^ 2 < 2 * ε) : Tendsto (fun t => flow η t (χ (u, 0))) atTop (𝓝 (χ 0)) := by
  have hmem : ∀ s : ℝ, 0 ≤ s →
      ((Real.exp (-s) • u, 0) : Model k l) ∈ modelBall k l ε := by
    intro s hs
    rw [mem_modelBall_iff, norm_zero, norm_exp_smul]
    have h₁ : Real.exp (2 * -s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h₂ := mul_le_of_le_one_left (sq_nonneg ‖u‖) h₁
    linarith
  have h0 : ((u, 0) : Model k l) ∈ modelBall k l ε := by
    simpa using hmem 0 le_rfl
  have hex : ∀ t : ℝ, ∃ τ : ℝ, 0 ≤ t → t ≤ τ ∧
      flow η τ (χ (u, 0)) = χ (Real.exp (-t) • u, 0) := by
    intro t
    by_cases ht : 0 ≤ t
    · obtain ⟨τ, hτ, hf⟩ := h.flow_up (u, 0) ht (fun s hs => by
        change ((Real.exp (-s) • u, Real.exp s • 0) : Model k l) ∈ _
        rw [smul_zero]
        exact hmem s hs.1)
      refine ⟨τ, fun _ => ⟨hτ, ?_⟩⟩
      change _ = χ (Real.exp (-t) • u, Real.exp t • 0) at hf
      rwa [smul_zero] at hf
    · exact ⟨0, fun h' => (ht h').elim⟩
  choose τ hτ using hex
  have hτt : Tendsto τ atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun t ht => (hτ t ht).1) tendsto_id
  have hχ : Tendsto (fun t => χ (Real.exp (-t) • u, 0)) atTop (𝓝 (χ 0)) := by
    have h₁ : Tendsto (fun t => ((Real.exp (-t) • u, 0) : Model k l)) atTop (𝓝 0) :=
      (tendsto_exp_neg_smul u).prodMk_nhds tendsto_const_nhds
    exact (h.smooth 0 (zero_mem_modelBall h.pos)).continuousAt.tendsto.comp h₁
  have hev : (fun t => flow η (τ t) (χ (u, 0))) =ᶠ[atTop]
      fun t => χ (Real.exp (-t) • u, 0) :=
    (eventually_ge_atTop 0).mono fun t ht => (hτ t ht).2
  have hχ0 : g (χ 0) = ℓ := by
    rw [h.value 0 (zero_mem_modelBall h.pos)]
    simp
  have hhigh := h.high
  have hpos := h.pos
  rcases tendsto_criticalPoint_or_tendsto_one η (h.value_mem h0) with ⟨p, -, ht⟩ | ht
  · have h₂ : Tendsto (fun t => flow η (τ t) (χ (u, 0))) atTop (𝓝 p) := ht.comp hτt
    rwa [tendsto_nhds_unique (h₂.congr' hev) hχ] at ht
  · have h₂ : Tendsto (fun t => g (χ (Real.exp (-t) • u, 0))) atTop (𝓝 1) :=
      (ht.comp hτt).congr' (hev.fun_comp g)
    have h₃ := tendsto_nhds_unique h₂ ((g.contMDiff.continuous.tendsto _).comp hχ)
    rw [hχ0] at h₃
    linarith

theorem IsModel.exists_lt (h : IsModel η χ ℓ ε) {z : Model k l} (hz : z ∈ modelBall k l ε)
    (hu : z.1 ≠ 0) (hw : ‖z.2‖ ^ 2 < ε / 2) : ∃ s, 0 ≤ s ∧ g (flow η (-s) (χ z)) < ℓ := by
  have hpos := h.pos
  by_cases hbig : ε / 2 < ‖z.1‖ ^ 2
  · refine ⟨0, le_rfl, ?_⟩
    rw [neg_zero, flow_zero, h.value z hz]
    linarith
  rw [not_lt] at hbig
  have hn : 0 < ‖z.1‖ := norm_pos_iff.mpr hu
  set t := Real.log (Real.sqrt ε / ‖z.1‖) with ht
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hpos
  have ht0 : 0 ≤ t := by
    refine Real.log_nonneg ((one_le_div hn).mpr ?_)
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have het : Real.exp (2 * t) * ‖z.1‖ ^ 2 = ε := by
    rw [two_mul, Real.exp_add, ht, Real.exp_log (div_pos hsq hn), ← sq, div_pow,
      Real.sq_sqrt hpos.le, div_mul_cancel₀ _ (pow_ne_zero 2 hn.ne')]
  have hmem : ∀ s ∈ Icc 0 t,
      ((Real.exp s • z.1, Real.exp (-s) • z.2) : Model k l) ∈ modelBall k l ε := by
    intro s hs
    rw [mem_modelBall_iff]
    change ‖Real.exp s • z.1‖ ^ 2 + 2 * ‖Real.exp (-s) • z.2‖ ^ 2 < 2 * ε
    rw [norm_exp_smul, norm_exp_smul]
    have h₁ : Real.exp (2 * s) * ‖z.1‖ ^ 2 ≤ Real.exp (2 * t) * ‖z.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hs.2])) (sq_nonneg _)
    have h₂ : Real.exp (2 * -s) * ‖z.2‖ ^ 2 ≤ ‖z.2‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hs.1]))
    linarith
  obtain ⟨τ, hτ, hf⟩ := h.flow_down z ht0 hmem
  refine ⟨τ, ht0.trans hτ, ?_⟩
  rw [hf, h.value _ (hmem t (right_mem_Icc.mpr ht0))]
  change ℓ - ‖Real.exp t • z.1‖ ^ 2 + ‖Real.exp (-t) • z.2‖ ^ 2 < ℓ
  rw [norm_exp_smul, norm_exp_smul, het]
  have h₂ : Real.exp (2 * -t) * ‖z.2‖ ^ 2 ≤ ‖z.2‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  linarith

theorem IsModel.exists_gt (h : IsModel η χ ℓ ε) {z : Model k l} (hz : z ∈ modelBall k l ε)
    (hw : z.2 ≠ 0) (hu : ‖z.1‖ ^ 2 < ε / 2) : ∃ s, 0 ≤ s ∧ ℓ < g (flow η s (χ z)) := by
  have hpos := h.pos
  by_cases hbig : ε / 2 < ‖z.2‖ ^ 2
  · refine ⟨0, le_rfl, ?_⟩
    rw [flow_zero, h.value z hz]
    linarith
  rw [not_lt] at hbig
  have hn : 0 < ‖z.2‖ := norm_pos_iff.mpr hw
  have hsq : 0 < Real.sqrt (3 * ε / 4) := Real.sqrt_pos.mpr (by linarith)
  set t := Real.log (Real.sqrt (3 * ε / 4) / ‖z.2‖) with ht
  have ht0 : 0 ≤ t := by
    refine Real.log_nonneg ((one_le_div hn).mpr ?_)
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have het : Real.exp (2 * t) * ‖z.2‖ ^ 2 = 3 * ε / 4 := by
    rw [two_mul, Real.exp_add, ht, Real.exp_log (div_pos hsq hn), ← sq, div_pow,
      Real.sq_sqrt (by linarith), div_mul_cancel₀ _ (pow_ne_zero 2 hn.ne')]
  have hmem : ∀ s ∈ Icc 0 t,
      ((Real.exp (-s) • z.1, Real.exp s • z.2) : Model k l) ∈ modelBall k l ε := by
    intro s hs
    rw [mem_modelBall_iff]
    change ‖Real.exp (-s) • z.1‖ ^ 2 + 2 * ‖Real.exp s • z.2‖ ^ 2 < 2 * ε
    rw [norm_exp_smul, norm_exp_smul]
    have h₁ : Real.exp (2 * s) * ‖z.2‖ ^ 2 ≤ Real.exp (2 * t) * ‖z.2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hs.2])) (sq_nonneg _)
    have h₂ : Real.exp (2 * -s) * ‖z.1‖ ^ 2 ≤ ‖z.1‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hs.1]))
    linarith
  obtain ⟨τ, hτ, hf⟩ := h.flow_up z ht0 hmem
  refine ⟨τ, ht0.trans hτ, ?_⟩
  rw [hf, h.value _ (hmem t (right_mem_Icc.mpr ht0))]
  change ℓ < ℓ - ‖Real.exp (-t) • z.1‖ ^ 2 + ‖Real.exp t • z.2‖ ^ 2
  rw [norm_exp_smul, norm_exp_smul, het]
  have h₂ : Real.exp (2 * -t) * ‖z.1‖ ^ 2 ≤ ‖z.1‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  linarith

def nearSet (k l : ℕ) (ε : ℝ) : Set (Model k l) := {z | ‖z.1‖ ^ 2 < ε ∧ ‖z.2‖ ^ 2 < ε / 2}

theorem isOpen_nearSet : IsOpen (nearSet k l ε) :=
  (isOpen_lt (continuous_fst.norm.pow 2) continuous_const).inter
    (isOpen_lt (continuous_snd.norm.pow 2) continuous_const)

theorem nearSet_subset : nearSet k l ε ⊆ modelBall k l ε := by
  intro z hz
  rw [mem_modelBall_iff]
  have h₁ : ‖z.1‖ ^ 2 < ε := hz.1
  have h₂ : ‖z.2‖ ^ 2 < ε / 2 := hz.2
  linarith

theorem zero_mem_nearSet (hε : 0 < ε) : (0 : Model k l) ∈ nearSet k l ε := by
  refine ⟨?_, ?_⟩ <;> simpa using by positivity

theorem IsModel.eq_zero_of_mem (h : IsModel η χ ℓ ε) {P : Set c.total} (hP : ∀ p ∈ P, g p = ℓ)
    {z : Model k l} (hz : z ∈ nearSet k l ε) (hA : χ z ∈ attracted η P) : z.1 = 0 := by
  by_contra hu
  obtain ⟨s, -, hs⟩ := h.exists_lt (nearSet_subset hz) hu hz.2
  exact notMem_attracted η hP hs hA

theorem IsModel.stays (h : IsModel η χ ℓ ε) (hχ : ∀ N ⊆ modelBall k l ε, IsOpen N → IsOpen (χ '' N))
    {P : Set c.total} (hP : ∀ p ∈ P, g p = ℓ) {y : c.total} (hA : y ∈ attracted η P)
    {w : EuclideanSpace ℝ (Fin (k + 2 - l))} (hw : ‖w‖ ^ 2 < ε / 2) (hy : χ (0, w) = y) {s : ℝ}
    (hs : 0 ≤ s) : flow η (-s) y ∈ χ '' nearSet k l ε := by
  have hpos := h.pos
  set K : Set (Model k l) := (fun w' => ((0, w') : Model k l)) '' Metric.closedBall 0 ‖w‖ with hK
  have hKn : K ⊆ nearSet k l ε := by
    rintro _ ⟨w', hw', rfl⟩
    have hle : ‖w'‖ ≤ ‖w‖ := by simpa using hw'
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) hle 2
    exact ⟨by simpa using hpos, h₁.trans_lt hw⟩
  have hKc : IsCompact (χ '' K) := by
    refine ((isCompact_closedBall 0 ‖w‖).image (by fun_prop)).image_of_continuousOn fun z hz => ?_
    exact (h.smooth z (nearSet_subset (hKn hz))).continuousAt.continuousWithinAt
  set T : Set ℝ := (fun s => flow η (-s) y) ⁻¹' (χ '' K) with hT
  have hcont : Continuous fun s => flow η (-s) y := (continuous_flow_time η y).comp continuous_neg
  have hTc : IsClosed T := hKc.isClosed.preimage hcont
  have h0 : (0 : ℝ) ∈ T := by
    refine ⟨(0, w), ⟨w, by simp, rfl⟩, ?_⟩
    change χ (0, w) = flow η (-0) y
    rw [neg_zero, flow_zero, hy]
  have hsub : Icc 0 s ⊆ T := by
    refine (hTc.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h0 fun t ht => ?_
    obtain ⟨z, hz, hzt⟩ := ht.1
    have hzn := hKn hz
    have hev : ∀ᶠ t' in 𝓝 t, flow η (-t') y ∈ χ '' nearSet k l ε :=
      hcont.continuousAt.preimage_mem_nhds
        ((hχ _ nearSet_subset isOpen_nearSet).mem_nhds ⟨z, hzn, hzt⟩)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t' ht' htt
    obtain ⟨z', hz', hzt'⟩ := ht'
    have hA' : χ z' ∈ attracted η P := by
      rw [hzt']
      exact (mem_attracted_flow η P _ y).mpr hA
    have hu' := h.eq_zero_of_mem hP hz' hA'
    have hmono : g (flow η (-t') y) ≤ g y := by
      have h₁ := monotone_value_flow η y (show -t' ≤ 0 by
        have h₂ : t < t' := htt
        have h₃ := ht.2.1
        linarith)
      simpa using h₁
    rw [← hzt', h.value z' (nearSet_subset hz'), hu', ← hy, h.value (0, w)
      (nearSet_subset ⟨by simpa using hpos, hw⟩)] at hmono
    have hle : ‖z'.2‖ ≤ ‖w‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      simpa using hmono
    refine ⟨(0, z'.2), ⟨z'.2, by simpa using hle, rfl⟩, ?_⟩
    rw [show ((0, z'.2) : Model k l) = z' from Prod.ext hu'.symm rfl, hzt']
  obtain ⟨z, hz, hzs⟩ := hsub (right_mem_Icc.mpr hs)
  exact ⟨z, hKn hz, hzs⟩

end Chart

theorem eventually_forall_of_monotone {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (O : ℝ → Set X) (ho : ∀ t, IsOpen (O t)) (hm : ∀ s t, 0 ≤ s → s ≤ t → O s ⊆ O t)
    (h : ∀ a, ∀ᶠ t in atTop, a ∈ O t) : ∀ᶠ t in atTop, ∀ a, a ∈ O t := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_directed_cover (fun t : ℝ => O (max t 0))
    (fun t => ho _) (fun a _ => by
      obtain ⟨t, ht, ht0⟩ := ((h a).and (eventually_ge_atTop (0 : ℝ))).exists
      exact mem_iUnion.mpr ⟨t, by rwa [max_eq_left ht0]⟩)
    (Monotone.directed_le fun s t hst => hm _ _ (le_max_right _ _) (max_le_max hst le_rfl))
  filter_upwards [eventually_ge_atTop (max t 0)] with s hs a
  exact hm _ _ (le_max_right _ _) hs (ht (mem_univ a))

end Novikov.SmoothCobordism.Slide.Inverse
