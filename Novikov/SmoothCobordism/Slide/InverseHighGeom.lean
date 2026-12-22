module

public import Novikov.SmoothCobordism.Slide.InverseModel
public import Novikov.SmoothCobordism.Slide.InversePairs
public import Novikov.SmoothCobordism.Slide.InverseSphere
public import Novikov.SmoothCobordism.Slide.InverseVanish

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem tendsto_lt_of_tendsto_zero {f g : c.MorseFunction} {Z : Type*} {l : Filter Z}
    {v : ℝ} (hv : 0 < v) {w : Z → c.total} (h : Tendsto (fun z => g (w z)) l (𝓝 0)) :
    ∀ᶠ z in l, f (w z) < v := by
  have hK : IsCompact {y : c.total | v ≤ f y} :=
    (isClosed_le continuous_const f.contMDiff.continuous).isCompact
  rcases ({y : c.total | v ≤ f y}).eq_empty_or_nonempty with he | hne
  · exact Eventually.of_forall fun z => not_le.mp fun hz =>
      (he.subset (show w z ∈ {y : c.total | v ≤ f y} from hz) : w z ∈ (∅ : Set c.total))
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne g.contMDiff.continuous.continuousOn
  have hpos : 0 < g y := by
    refine lt_of_le_of_ne (g.mem_Icc y).1 fun h0 => ?_
    have h₁ := (f.eq_zero_iff y).mpr ((g.eq_zero_iff y).mp h0.symm)
    exact absurd (show v ≤ f y from hy) (not_le.mpr (h₁ ▸ hv))
  exact (h.eventually_lt_const hpos).mono fun z hz => not_le.mp fun hz' =>
    (hmin hz').not_gt hz

theorem exists_level_point {q s α β : ℕ} {x : c.total} {f : c.MorseFunction}
    {ξ : f.GradientLikeField} (m : Marking ξ q s α β x) {g : c.MorseFunction}
    (η : g.GradientLikeField)
    (hcritv : ∀ y ∈ g.criticalPoints, (y ∈ range m.low ∧ g y = 1 / 4) ∨
      (y ∈ range m.high ∧ g y = 3 / 4) ∨
      ∃ l, q + 4 ≤ l ∧ l ≤ k + 2 ∧ y ∈ η.criticalOfIndex l ∧ g y = 1 - 1 / ((l : ℝ) + 8))
    (i : Fin α) {y : c.total} (hy : g y ∈ Ioo (0 : ℝ) 1) (hy34 : g y < 3 / 4)
    (hfwd : Tendsto (fun t => flow η t y) atTop (𝓝 (m.high i))) :
    ∃ τ : ℝ, f (flow η τ y) = m.value := by
  have h₂ : ∀ᶠ t in atTop, m.value < f (flow η t y) :=
    ((f.contMDiff.continuous.tendsto _).comp hfwd).eventually_const_lt (m.lt_apply_high i)
  have h₃ : ∀ᶠ t in atBot, f (flow η t y) < m.value := by
    rcases tendsto_criticalPoint_or_tendsto_zero η hy with ⟨w, hw, ht⟩ | ht
    · have h₄ : g w ≤ g y := by
        refine le_of_tendsto ((g.contMDiff.continuous.tendsto w).comp ht)
          ((eventually_le_atBot (0 : ℝ)).mono fun t ht' => ?_)
        simpa using monotone_value_flow η y ht'
      rcases hcritv w hw with ⟨⟨j, rfl⟩, -⟩ | ⟨-, h⟩ | ⟨l, hl, -, -, h⟩
      · exact ((f.contMDiff.continuous.tendsto _).comp ht).eventually_lt_const
          (m.apply_low_lt j)
      · linarith
      · have := eleven_div_twelve_le hl
        linarith
    · exact tendsto_lt_of_tendsto_zero m.value_pos ht
  obtain ⟨a, ha⟩ := h₃.exists
  obtain ⟨b, hb, hab⟩ := (h₂.and (eventually_ge_atTop a)).exists
  have hc : Continuous fun t => f (flow η t y) :=
    f.contMDiff.continuous.comp (continuous_flow_time η _)
  obtain ⟨τ, -, hτ⟩ := intermediate_value_Icc hab hc.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨τ, hτ⟩

theorem core_sphere_homeomorph {q s α β : ℕ} {x : c.total} {f : c.MorseFunction}
    {ξ : f.GradientLikeField} (m : Marking ξ q s α β x) {g : c.MorseFunction}
    (η : g.GradientLikeField) (hηξ : η.toFun = ξ.toFun) (hgc : g.criticalPoints = f.criticalPoints)
    (hcritv : ∀ y ∈ g.criticalPoints, (y ∈ range m.low ∧ g y = 1 / 4) ∨
      (y ∈ range m.high ∧ g y = 3 / 4) ∨
      ∃ l, q + 4 ≤ l ∧ l ≤ k + 2 ∧ y ∈ η.criticalOfIndex l ∧ g y = 1 - 1 / ((l : ℝ) + 8))
    (i : Fin α) {ε : ℝ} (hε : ε < 1 / 32) {χ : Model k (q + 3) → c.total}
    (hM : IsModel η χ (3 / 4) ε) (hχ0 : χ 0 = m.high i)
    (hχopen : ∀ N ⊆ modelBall k (q + 3) ε, IsOpen N → IsOpen (χ '' N))
    (hχinj : InjOn χ (modelBall k (q + 3) ε)) {r : ℝ} (hr0 : 0 < r) (hr2 : r ^ 2 = 3 * ε / 2)
    (hσc : Continuous fun θ : HandleSphere (q + 3) =>
      χ (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0)) :
    ∃ (τ : C(HandleSphere (q + 3), ℝ)) (h : HandleSphere (q + 3) ≃ₜ HandleSphere (q + 3)),
      ∀ θ, m.level.incl (m.sphere i (h θ)) =
        flow η (τ θ) (χ (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0)) := by
  have hpos := hM.pos
  have hnorm : ∀ θ : HandleSphere (q + 3), ‖(θ : EuclideanSpace ℝ (Fin (q + 3)))‖ = 1 :=
    fun θ => mem_sphere_zero_iff_norm.mp θ.2
  have hrθ : ∀ θ : HandleSphere (q + 3), ‖r • (θ : EuclideanSpace ℝ (Fin (q + 3)))‖ ^ 2 =
      3 * ε / 2 := by
    intro θ
    rw [norm_smul, hnorm, mul_one, Real.norm_of_nonneg hr0.le, hr2]
  have hsphball : ∀ θ : HandleSphere (q + 3),
      ((r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0) : Model k (q + 3)) ∈
        modelBall k (q + 3) ε := by
    intro θ
    rw [mem_modelBall_iff, hrθ, norm_zero]
    linarith
  let σ : HandleSphere (q + 3) → c.total := fun θ =>
    χ (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0)
  have hσv : ∀ θ, g (σ θ) = 3 / 4 - 3 * ε / 2 := by
    intro θ
    change g (χ (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0)) = _
    rw [hM.value _ (hsphball θ), hrθ, norm_zero]
    ring
  have hσI : ∀ θ, g (σ θ) ∈ Ioo (0 : ℝ) 1 := fun θ => hM.value_mem (hsphball θ)
  have h1112 : ∀ y ∈ g.criticalPoints, g y = 1 / 4 ∨ g y = 3 / 4 ∨ 11 / 12 ≤ g y := by
    intro y hy
    rcases hcritv y hy with ⟨-, h⟩ | ⟨-, h⟩ | ⟨l, hl, -, -, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (h ▸ eleven_div_twelve_le hl))
  have hncrit : ∀ θ, σ θ ∉ g.criticalPoints := by
    intro θ h
    have h' := h1112 _ h
    rw [hσv] at h'
    rcases h' with h' | h' | h' <;> linarith
  have hhighg : m.high i ∈ g.criticalPoints := by
    rw [hgc]
    exact (show m.high i ∈ ξ.criticalOfIndex (q + 3) from m.range_high ▸ mem_range_self i).1
  have hfwd : ∀ θ, Tendsto (fun t => flow η t (σ θ)) atTop (𝓝 (m.high i)) := by
    intro θ
    rw [← hχ0]
    exact hM.tendsto_up (by rw [hrθ]; linarith)
  have hstrict : ∀ θ, StrictMono fun t => f (flow η t (σ θ)) := fun θ =>
    strictMono_other η hηξ hgc (hσI θ) (hncrit θ)
  have hτex : ∀ θ, ∃ τ : ℝ, f (flow η τ (σ θ)) = m.value := fun θ =>
    exists_level_point m η hcritv i (hσI θ) (by rw [hσv]; linarith) (hfwd θ)
  choose τ hτ using hτex
  have hτc : Continuous τ := by
    have hc : ∀ t, Continuous fun θ => f (flow η t (σ θ)) := fun t =>
      f.contMDiff.continuous.comp ((continuous_flow_point η t).comp hσc)
    refine continuous_iff_continuousAt.mpr fun θ => tendsto_order.2
      ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have h : f (flow η a (σ θ)) < m.value := hτ θ ▸ hstrict θ ha
      exact ((hc a).continuousAt.eventually_lt_const h).mono fun θ' h' =>
        (hstrict θ').lt_iff_lt.mp (h'.trans_eq (hτ θ').symm)
    · have h : m.value < f (flow η a (σ θ)) := hτ θ ▸ hstrict θ ha
      exact ((hc a).continuousAt.eventually_const_lt h).mono fun θ' h' =>
        (hstrict θ').lt_iff_lt.mp ((hτ θ').trans_lt h')
  have hleft : ∀ y : c.total, g y ∈ Ioo (0 : ℝ) 1 →
      (y ∈ ξ.leftHandSet (m.high i) ↔ Tendsto (fun t => flow η t y) atTop (𝓝 (m.high i))) := by
    intro y hy
    have h : η.leftHandSet (m.high i) = ξ.leftHandSet (m.high i) := by
      unfold GradientLikeField.leftHandSet
      rw [hηξ]
    rw [← h]
    exact mem_leftHandSet_iff η hy hhighg
  have hτmem : ∀ θ, ∃ a, m.level.incl (m.sphere i a) = flow η (τ θ) (σ θ) := by
    intro θ
    have hy : flow η (τ θ) (σ θ) ∈ range m.level.incl := by
      rw [m.level.range_eq]
      exact hτ θ
    obtain ⟨w, hw⟩ := hy
    have hgI : g (flow η (τ θ) (σ θ)) ∈ Ioo (0 : ℝ) 1 := value_flow_mem_Ioo η (hσI θ) _
    have h : w ∈ range (m.sphere i) := by
      rw [m.range_sphere]
      change m.level.incl w ∈ ξ.leftHandSet (m.high i)
      rw [hw, hleft _ hgI]
      refine ((hfwd θ).comp (tendsto_atTop_add_const_right atTop (τ θ) tendsto_id)).congr
        fun t => ?_
      exact (flow_flow η t (τ θ) _).symm
    obtain ⟨a, ha⟩ := h
    exact ⟨a, by rw [ha, hw]⟩
  choose h hh using hτmem
  have hinclinj : Injective m.level.incl := m.level.isSmoothEmbedding.isEmbedding.injective
  have hemb : IsEmbedding (m.level.incl ∘ m.sphere i) :=
    m.level.isSmoothEmbedding.isEmbedding.comp (m.isSmoothEmbedding_sphere i).isEmbedding
  have hhc : Continuous h := by
    refine hemb.continuous_iff.mpr ?_
    have e : (m.level.incl ∘ m.sphere i) ∘ h = fun θ => flow η (τ θ) (σ θ) := funext hh
    rw [e]
    exact (continuous_flow η).comp (hτc.prodMk hσc)
  have hhinj : Injective h := by
    intro θ θ' he
    have h₁ : flow η (τ θ) (σ θ) = flow η (τ θ') (σ θ') := by
      rw [← hh, ← hh, he]
    have h₂ : σ θ' = flow η (τ θ - τ θ') (σ θ) := by
      have h₃ := congrArg (flow η (-(τ θ'))) h₁
      rw [flow_neg_flow, flow_flow, neg_add_eq_sub] at h₃
      exact h₃.symm
    have hmono : StrictMono fun t => g (flow η t (σ θ)) :=
      strictMono_value_flow η (hσI θ) (hncrit θ)
    have h₄ : g (flow η (τ θ - τ θ') (σ θ)) = g (flow η 0 (σ θ)) := by
      rw [← h₂, flow_zero, hσv, hσv]
    have h₅ := hmono.injective h₄
    rw [h₅, flow_zero] at h₂
    have h₆ := congrArg Prod.fst (hχinj (hsphball θ') (hsphball θ) h₂)
    exact (Subtype.ext (smul_right_injective _ hr0.ne' h₆)).symm
  have hhsurj : Surjective h := by
    intro a
    set w := m.level.incl (m.sphere i a) with hw
    have hwv : f w = m.value := by
      have : w ∈ range m.level.incl := mem_range_self _
      rwa [m.level.range_eq] at this
    have hwg : g w ∈ Ioo (0 : ℝ) 1 := by
      have h0 := m.value_pos
      have h1 := m.value_lt_one
      refine ⟨lt_of_le_of_ne (g.mem_Icc w).1 fun e => ?_,
        lt_of_le_of_ne (g.mem_Icc w).2 fun e => ?_⟩
      · have := (f.eq_zero_iff w).mpr ((g.eq_zero_iff w).mp e.symm)
        linarith
      · have := (f.eq_one_iff w).mpr ((g.eq_one_iff w).mp e)
        linarith
    have hmem : m.sphere i a ∈ range (m.sphere i) := mem_range_self a
    rw [m.range_sphere] at hmem
    have hL' : Tendsto (fun t => flow η t w) atTop (𝓝 (m.high i)) := (hleft w hwg).mp hmem
    have hwn : w ∉ g.criticalPoints := by
      intro hc
      have h₁ : Tendsto (fun _ : ℝ => w) atTop (𝓝 (m.high i)) :=
        hL'.congr fun t => flow_criticalPoint η hc t
      have h₂ := tendsto_nhds_unique tendsto_const_nhds h₁
      have := m.lt_apply_high i
      rw [← h₂, hwv] at this
      exact this.false
    have h0 : (0 : Model k (q + 3)) ∈ nearSet k (q + 3) (ε / 2) :=
      zero_mem_nearSet (by linarith)
    have hsub : nearSet k (q + 3) (ε / 2) ⊆ modelBall k (q + 3) ε := by
      intro v hv
      have h₁ : ‖v.1‖ ^ 2 < ε / 2 := hv.1
      have h₂ : ‖v.2‖ ^ 2 < ε / 2 / 2 := hv.2
      rw [mem_modelBall_iff]
      linarith
    have hN : χ '' nearSet k (q + 3) (ε / 2) ∈ 𝓝 (m.high i) := by
      rw [← hχ0]
      exact (hχopen _ hsub isOpen_nearSet).mem_nhds (mem_image_of_mem _ h0)
    obtain ⟨t, ⟨v, hv, hvt⟩, -⟩ :=
      ((hL'.eventually hN).and (eventually_ge_atTop (0 : ℝ))).exists
    have hgv : ∀ t', g (flow η t' w) ≤ 3 / 4 := by
      intro t'
      have h₁ : Tendsto (fun s => g (flow η s w)) atTop (𝓝 (g (m.high i))) :=
        (g.contMDiff.continuous.tendsto _).comp hL'
      have h₂ : g (flow η t' w) ≤ g (m.high i) :=
        ge_of_tendsto h₁ ((eventually_ge_atTop t').mono fun s hs => monotone_value_flow η w hs)
      have h₃ : g (m.high i) = 3 / 4 := by
        rw [← hχ0, hM.value 0 (zero_mem_modelBall hpos)]
        simp
      exact h₃ ▸ h₂
    have hv2 : v.2 = 0 := by
      by_contra hv2
      obtain ⟨s', hs', hgt⟩ := hM.exists_gt (hsub hv) hv2 hv.1
      rw [hvt, flow_flow] at hgt
      exact (hgv _).not_gt hgt
    have hv1 : v.1 ≠ 0 := by
      intro hv1
      have h₁ : v = 0 := Prod.ext hv1 hv2
      rw [h₁, hχ0] at hvt
      have h₂ := flow_notMem_criticalPoints η hwn t
      rw [← hvt] at h₂
      exact h₂ hhighg
    have hvn : 0 < ‖v.1‖ := norm_pos_iff.mpr hv1
    have hθ : ‖v.1‖⁻¹ • v.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
    obtain ⟨θ, hθdef⟩ : ∃ θ : HandleSphere (q + 3),
        (θ : EuclideanSpace ℝ (Fin (q + 3))) = ‖v.1‖⁻¹ • v.1 := ⟨⟨_, hθ⟩, rfl⟩
    have hvr : ‖v.1‖ < r := by
      refine lt_of_pow_lt_pow_left₀ 2 hr0.le ?_
      rw [hr2]
      have h₁ : ‖v.1‖ ^ 2 < ε / 2 := hv.1
      linarith
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = Real.log (r / ‖v.1‖) := ⟨_, rfl⟩
    have hs0 : 0 ≤ s₀ := hs₀ ▸ Real.log_nonneg ((one_le_div hvn).mpr hvr.le)
    have hexp : Real.exp (-s₀) • (r • (θ : EuclideanSpace ℝ (Fin (q + 3)))) = v.1 := by
      rw [Real.exp_neg, hs₀, Real.exp_log (div_pos hr0 hvn), inv_div, hθdef, smul_smul, smul_smul]
      have : ‖v.1‖ / r * r * ‖v.1‖⁻¹ = 1 := by
        rw [div_mul_cancel₀ _ hr0.ne', mul_inv_cancel₀ hvn.ne']
      rw [this, one_smul]
    obtain ⟨s₁, -, hs₁⟩ := hM.flow_up (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0) hs0
      (fun s' hs' => by
        change ((Real.exp (-s') • (r • (θ : EuclideanSpace ℝ (Fin (q + 3)))),
          Real.exp s' • 0) : Model k (q + 3)) ∈ _
        rw [mem_modelBall_iff]
        change ‖Real.exp (-s') • (r • (θ : EuclideanSpace ℝ (Fin (q + 3))))‖ ^ 2 +
          2 * ‖Real.exp s' • (0 : EuclideanSpace ℝ (Fin (k + 2 - (q + 3))))‖ ^ 2 < 2 * ε
        rw [smul_zero, norm_zero, norm_exp_smul, hrθ]
        have h₁ : Real.exp (2 * -s') ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs'.1])
        have h₂ := mul_le_of_le_one_left (show (0 : ℝ) ≤ 3 * ε / 2 by linarith) h₁
        linarith)
    change flow η s₁ (σ θ) = χ (Real.exp (-s₀) • (r • (θ : EuclideanSpace ℝ (Fin (q + 3)))),
      Real.exp s₀ • 0) at hs₁
    rw [hexp, smul_zero, show ((v.1, 0) : Model k (q + 3)) = v from Prod.ext rfl hv2.symm,
      hvt] at hs₁
    have h₁ : flow η (-t + s₁) (σ θ) = w := by
      rw [← flow_flow, hs₁, flow_neg_flow]
    have h₂ : τ θ = -t + s₁ := (hstrict θ).injective (by
      rw [hτ, h₁, hwv])
    refine ⟨θ, (m.isSmoothEmbedding_sphere i).isEmbedding.injective (hinclinj ?_)⟩
    rw [hh, h₂, h₁]
  refine ⟨⟨τ, hτc⟩, Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective h ⟨hhinj, hhsurj⟩) hhc, fun θ => hh θ⟩

end Novikov.SmoothCobordism.Slide.Inverse
