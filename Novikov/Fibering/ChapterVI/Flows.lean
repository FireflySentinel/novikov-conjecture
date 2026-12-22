module

public import Novikov.SmoothCobordism.Invariance
public import Novikov.SmoothCobordism.Uniqueness
public import Novikov.SmoothCobordism.Whitney.GlobalFlow
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Novikov.HomotopySphere.Collar
public import Novikov.SmoothStructure.Basic
import Novikov.SmoothCobordism.Extension

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Bundle
open scoped Manifold ContDiff NNReal

namespace Novikov.Fibering.ChapterVI

universe u

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {v : Π x : M, TangentSpace I x}
  (hv : ContMDiff I I.tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle I M))

include hv in
omit [FiniteDimensional ℝ E] [T2Space M] in
theorem contMDiff_neg_field :
    ContMDiff I I.tangent ∞ fun x => (⟨x, -v x⟩ : TangentBundle I M) :=
  hv.neg_section

include hv in
theorem eqOn_Ioo_of_integralCurve {γ₁ γ₂ : ℝ → M} {t₀ a : ℝ}
    (h₁ : IsMIntegralCurveOn γ₁ v (Ioo (t₀ - a) (t₀ + a)))
    (h₂ : IsMIntegralCurveOn γ₂ v (Ioo (t₀ - a) (t₀ + a))) (h₀ : γ₁ t₀ = γ₂ t₀) :
    EqOn γ₁ γ₂ (Ioo (t₀ - a) (t₀ + a)) := by
  have key (w : Π x : M, TangentSpace I x)
      (hw : ContMDiff I I.tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle I M)) (δ₁ δ₂ : ℝ → M)
      (d₁ : IsMIntegralCurveOn δ₁ w (Ioo (-a) a)) (d₂ : IsMIntegralCurveOn δ₂ w (Ioo (-a) a))
      (d₀ : δ₁ 0 = δ₂ 0) (t : ℝ) (ht0 : 0 ≤ t) (hta : t < a) : δ₁ t = δ₂ t := by
    have hsub : Icc 0 t ⊆ Ioo (-a) a := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact Novikov.SmoothCobordism.eqOn_Icc_of_isMIntegralCurveOn hw (d₁.mono hsub)
      (d₂.mono hsub) d₀ (right_mem_Icc.2 ht0)
  have hshift (δ : ℝ → M) (d : IsMIntegralCurveOn δ v (Ioo (t₀ - a) (t₀ + a))) :
      IsMIntegralCurveOn (δ ∘ (· + t₀)) v (Ioo (-a) a) := by
    refine (d.comp_add t₀).mono fun s hs => ?_
    change s + t₀ ∈ Ioo (t₀ - a) (t₀ + a)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have d₁ := hshift γ₁ h₁
  have d₂ := hshift γ₂ h₂
  have d₀ : (γ₁ ∘ (· + t₀)) 0 = (γ₂ ∘ (· + t₀)) 0 := by simpa using h₀
  intro s hs
  have e : s = (s - t₀) + t₀ := (sub_add_cancel s t₀).symm
  rcases le_total t₀ s with h | h
  · have := key v hv _ _ d₁ d₂ d₀ (s - t₀) (by linarith) (by linarith [hs.2])
    simpa [← e] using this
  · have m₁ : IsMIntegralCurveOn ((γ₁ ∘ (· + t₀)) ∘ (· * (-1))) ((-1 : ℝ) • v) (Ioo (-a) a) := by
      refine (d₁.comp_mul (-1)).mono fun r hr => ?_
      change r * -1 ∈ Ioo (-a) a
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have m₂ : IsMIntegralCurveOn ((γ₂ ∘ (· + t₀)) ∘ (· * (-1))) ((-1 : ℝ) • v) (Ioo (-a) a) := by
      refine (d₂.comp_mul (-1)).mono fun r hr => ?_
      change r * -1 ∈ Ioo (-a) a
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hneg : ((-1 : ℝ) • v) = fun x => -v x := funext fun x => neg_one_smul ℝ (v x)
    rw [hneg] at m₁ m₂
    have := key _ (contMDiff_neg_field hv) _ _ m₁ m₂ (by simpa using h₀) (t₀ - s)
      (by linarith) (by linarith [hs.1])
    have e' : (t₀ - s) * -1 + t₀ = s := by ring
    simpa only [comp_apply, e'] using this

variable [CompactSpace M]

include hv in
theorem exists_globalFlow_of_local
    (hloc : ∀ p : M, ∃ U ∈ 𝓝 p, ∃ ε > (0 : ℝ), ∃ Ψ : M → ℝ → M,
      ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ (fun z : M × ℝ => Ψ z.1 z.2) (U ×ˢ Ioo (-ε) ε) ∧
        ∀ x ∈ U, Ψ x 0 = x ∧ IsMIntegralCurveOn (Ψ x) v (Ioo (-ε) ε)) :
    ∃ Φ : M → ℝ → M, ContMDiff (I.prod 𝓘(ℝ)) I ∞ (fun z : M × ℝ => Φ z.1 z.2) ∧
      (∀ x, Φ x 0 = x) ∧ (∀ x, IsMIntegralCurve (Φ x) v) ∧
        ∀ x s t, Φ (Φ x s) t = Φ x (s + t) := by
  choose U hU ε hε Ψ hΨs hΨ using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun p => interior (U p))
    fun p _ => interior_mem_nhds.2 (hU p)
  obtain ⟨e, he, hle⟩ : ∃ e > (0 : ℝ), ∀ p ∈ t, e ≤ ε p := by
    have aux : ∀ s : Finset M, ∃ e > (0 : ℝ), ∀ p ∈ s, e ≤ ε p := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => exact ⟨1, one_pos, by simp⟩
      | insert a s _ ih =>
        obtain ⟨e, he, h⟩ := ih
        refine ⟨min e (ε a), lt_min he (hε a), fun p hp => ?_⟩
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h p hp)
    exact aux t
  have hcov (x : M) : ∃ p ∈ t, x ∈ interior (U p) := by
    have := ht (mem_univ x)
    simpa only [mem_iUnion, exists_prop] using this
  have hcurve (x : M) : ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-e) e) := by
    obtain ⟨p, hp, hxp⟩ := hcov x
    have hx := interior_subset hxp
    exact ⟨Ψ p x, (hΨ p x hx).1,
      (hΨ p x hx).2.mono (Ioo_subset_Ioo (neg_le_neg (hle p hp)) (hle p hp))⟩
  have hext (x : M) (n : ℕ) : ∃ γ : ℝ → M, γ 0 = x ∧
      IsMIntegralCurveOn γ v (Ioo (-((n + 2) * (e / 2))) ((n + 2) * (e / 2))) := by
    induction n with
    | zero =>
      obtain ⟨γ, h0, h⟩ := hcurve x
      refine ⟨γ, h0, ?_⟩
      have : ((0 : ℕ) + 2 : ℝ) * (e / 2) = e := by push_cast; ring
      rwa [this]
    | succ n ih =>
      obtain ⟨γ, h0, h⟩ := ih
      set a : ℝ := (n + 2) * (e / 2) with ha
      have hae : e ≤ a := by
        have : (0 : ℝ) ≤ n * (e / 2) := by positivity
        rw [ha]
        linarith
      have hsucc : (((n + 1 : ℕ) : ℝ) + 2) * (e / 2) = a + e / 2 := by
        rw [ha]
        push_cast
        ring
      have hglue (c : ℝ) (hc : |c| = a - e / 4) : ∃ δ : ℝ → M,
          IsMIntegralCurveOn δ v (Ioo (c - e) (c + e)) ∧ EqOn δ γ (Ioo (c - e / 4) (c + e / 4)) := by
        obtain ⟨δ, d0, d⟩ := hcurve (γ c)
        have d' : IsMIntegralCurveOn (δ ∘ (· + (-c))) v (Ioo (c - e) (c + e)) := by
          refine (d.comp_add (-c)).mono fun s hs => ?_
          change s + -c ∈ Ioo (-e) e
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        refine ⟨_, d', ?_⟩
        have hsub : Ioo (c - e / 4) (c + e / 4) ⊆ Ioo (-a) a := by
          intro s hs
          rcases abs_cases c with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        refine eqOn_Ioo_of_integralCurve hv
          (d'.mono (Ioo_subset_Ioo (by linarith) (by linarith))) (h.mono hsub) ?_
        change δ (c + -c) = γ c
        rw [add_neg_cancel, d0]
      obtain ⟨δr, dr, er⟩ := hglue (a - e / 4) (abs_of_nonneg (by linarith))
      obtain ⟨δl, dl, el⟩ := hglue (-(a - e / 4)) (by rw [abs_neg, abs_of_nonneg (by linarith)])
      refine ⟨fun s => if a - e / 4 < s then δr s else if s < -(a - e / 4) then δl s else γ s,
        ?_, ?_⟩
      · change (if a - e / 4 < 0 then δr 0 else if (0 : ℝ) < -(a - e / 4) then δl 0 else γ 0) = x
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), h0]
      · rw [hsucc]
        intro s hs
        set γ' : ℝ → M := fun r =>
          if a - e / 4 < r then δr r else if r < -(a - e / 4) then δl r else γ r with hγ'
        refine HasMFDerivAt.hasMFDerivWithinAt ?_
        have hfin (δ : ℝ → M) (J : Set ℝ) (hJ : J ∈ 𝓝 s) (hd : IsMIntegralCurveOn δ v J)
            (heq : γ' =ᶠ[𝓝 s] δ) :
            HasMFDerivAt 𝓘(ℝ) I γ' s ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ' s))) := by
          have h1 := (hd.isMIntegralCurveAt hJ).self_of_nhds
          rw [heq.self_of_nhds]
          exact h1.congr_of_eventuallyEq heq
        rcases lt_or_ge (a - 3 * e / 8) s with h1 | h1
        · refine hfin δr (Ioo (a - e / 4 - e) (a - e / 4 + e))
            (Ioo_mem_nhds (by linarith) (by linarith [hs.2])) dr ?_
          filter_upwards [Ioi_mem_nhds h1] with r hr
          have hr' : a - 3 * e / 8 < r := hr
          simp only [hγ']
          split_ifs with h2 h3
          · rfl
          · linarith
          · exact (er ⟨by linarith, by linarith [not_lt.1 h2]⟩).symm
        · rcases lt_or_ge s (-(a - 3 * e / 8)) with h2 | h2
          · refine hfin δl (Ioo (-(a - e / 4) - e) (-(a - e / 4) + e))
              (Ioo_mem_nhds (by linarith [hs.1]) (by linarith)) dl ?_
            filter_upwards [Iio_mem_nhds h2] with r hr
            have hr' : r < -(a - 3 * e / 8) := hr
            simp only [hγ']
            split_ifs with h3 h4
            · linarith
            · rfl
            · exact (el ⟨by linarith [not_lt.1 h4], by linarith⟩).symm
          · refine hfin γ (Ioo (-a) a) (Ioo_mem_nhds (by linarith) (by linarith)) h ?_
            have hn : Ioo (-(a - 5 * e / 16)) (a - 5 * e / 16) ∈ 𝓝 s :=
              Ioo_mem_nhds (by linarith) (by linarith)
            filter_upwards [hn] with r hr
            simp only [hγ']
            split_ifs with h3 h4
            · linarith [hr.2]
            · linarith [hr.1]
            · rfl
  have hall (x : M) : ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v := by
    choose γ h0 hγ using hext x
    have hsize (s : ℝ) (n : ℕ) (hn : |s| / (e / 2) ≤ n) :
        s ∈ Ioo (-((n + 2) * (e / 2))) ((n + 2) * (e / 2)) := by
      have h1 : |s| ≤ n * (e / 2) := (div_le_iff₀ (by positivity)).1 hn
      have h2 : |s| < (n + 2) * (e / 2) := by linarith
      exact abs_lt.1 h2
    have hmono (m n : ℕ) (hmn : m ≤ n) :
        EqOn (γ m) (γ n) (Ioo (-((m + 2) * (e / 2))) ((m + 2) * (e / 2))) := by
      have hle' : ((m : ℝ) + 2) * (e / 2) ≤ (n + 2) * (e / 2) := by
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h := eqOn_Ioo_of_integralCurve hv (t₀ := 0) (a := (m + 2) * (e / 2))
        (γ₁ := γ m) (γ₂ := γ n) (by rw [zero_sub, zero_add]; exact hγ m)
        (by
          rw [zero_sub, zero_add]
          exact (hγ n).mono (Ioo_subset_Ioo (neg_le_neg hle') hle'))
        (by rw [h0, h0])
      rwa [zero_sub, zero_add] at h
    set N : ℝ → ℕ := fun s => ⌈|s| / (e / 2)⌉₊ with hN
    refine ⟨fun s => γ (N s) s, h0 _, fun s => ?_⟩
    set n : ℕ := N s + 1 with hn
    have hsn : s ∈ Ioo (-((n + 2) * (e / 2))) ((n + 2) * (e / 2)) :=
      hsize s n ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
    have hev : (fun r => γ (N r) r) =ᶠ[𝓝 s] γ n := by
      have h1 : ∀ᶠ r in 𝓝 s, N r ≤ n := by
        have h2 : ∀ᶠ r in 𝓝 s, |r| / (e / 2) < |s| / (e / 2) + 1 :=
          ((continuous_abs.div_const _).tendsto s).eventually (gt_mem_nhds (lt_add_one _))
        filter_upwards [h2] with r hr
        refine Nat.ceil_le.2 (hr.le.trans ?_)
        rw [hn, Nat.cast_add, Nat.cast_one]
        exact add_le_add (Nat.le_ceil _) le_rfl
      filter_upwards [h1] with r hr
      exact hmono _ _ hr (hsize r _ (Nat.le_ceil _))
    have hd := (hγ n).isMIntegralCurveAt (Ioo_mem_nhds hsn.1 hsn.2)
    have h3 := hd.self_of_nhds
    have h4 : γ (N s) s = γ n s := hev.self_of_nhds
    change HasMFDerivAt 𝓘(ℝ) I (fun r => γ (N r) r) s ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ (N s) s)))
    rw [h4]
    exact h3.congr_of_eventuallyEq hev
  choose Φ h0 hΦ using hall
  have huniq (γ₁ γ₂ : ℝ → M) (h₁ : IsMIntegralCurve γ₁ v) (h₂ : IsMIntegralCurve γ₂ v)
      (h : γ₁ 0 = γ₂ 0) : γ₁ = γ₂ := by
    funext s
    refine eqOn_Ioo_of_integralCurve hv (t₀ := 0) (a := |s| + 1) (h₁.isMIntegralCurveOn _)
      (h₂.isMIntegralCurveOn _) h ?_
    rw [zero_sub, zero_add]
    exact abs_lt.1 (lt_add_one _)
  have hgroup (x : M) (s r : ℝ) : Φ (Φ x s) r = Φ x (s + r) := by
    have h := huniq (Φ (Φ x s)) (Φ x ∘ (· + s)) (hΦ _) ((hΦ x).comp_add s) (by
      rw [h0, comp_apply, zero_add])
    rw [h, comp_apply, add_comm]
  have hsmall (x₀ : M) (s₀ : ℝ) (hs₀ : |s₀| < e) :
      ContMDiffAt (I.prod 𝓘(ℝ)) I ∞ (fun z : M × ℝ => Φ z.1 z.2) (x₀, s₀) := by
    obtain ⟨p, hp, hxp⟩ := hcov x₀
    have hs₀' : s₀ ∈ Ioo (-ε p) (ε p) := abs_lt.1 (hs₀.trans_le (hle p hp))
    have hnhds : U p ×ˢ Ioo (-ε p) (ε p) ∈ 𝓝 (x₀, s₀) :=
      prod_mem_nhds (mem_interior_iff_mem_nhds.1 hxp) (Ioo_mem_nhds hs₀'.1 hs₀'.2)
    refine ((hΨs p).contMDiffAt hnhds).congr_of_eventuallyEq ?_
    have h1 : interior (U p) ×ˢ Ioo (-ε p) (ε p) ∈ 𝓝 (x₀, s₀) :=
      prod_mem_nhds (isOpen_interior.mem_nhds hxp) (Ioo_mem_nhds hs₀'.1 hs₀'.2)
    filter_upwards [h1] with z hz
    have hz1 := interior_subset hz.1
    have h := eqOn_Ioo_of_integralCurve hv (t₀ := 0) (a := ε p) (γ₁ := Φ z.1) (γ₂ := Ψ p z.1)
      ((hΦ z.1).isMIntegralCurveOn _)
      (by rw [zero_sub, zero_add]; exact (hΨ p z.1 hz1).2)
      (by rw [h0, (hΨ p z.1 hz1).1])
    rw [zero_sub, zero_add] at h
    exact h hz.2
  have hslice (s : ℝ) (hs : |s| < e) : ContMDiff I I ∞ fun x => Φ x s := fun x =>
    (hsmall x s hs).comp x (contMDiffAt_id.prodMk contMDiffAt_const)
  have htime (s : ℝ) : ContMDiff I I ∞ fun x => Φ x s := by
    obtain ⟨n, hn⟩ := exists_nat_gt (|s| / e)
    have hn0 : (0 : ℝ) < n := (div_nonneg (abs_nonneg _) he.le).trans_lt hn
    have hsn : |s / n| < e := by
      rw [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0, mul_comm]
      exact (div_lt_iff₀ he).1 hn
    have hit (m : ℕ) : (fun x => Φ x (m * (s / n))) = (fun x => Φ x (s / n))^[m] := by
      induction m with
      | zero =>
        funext x
        rw [Nat.cast_zero, zero_mul, h0]
        rfl
      | succ m ih =>
        funext x
        rw [iterate_succ_apply', ← ih, hgroup]
        congr 1
        push_cast
        ring
    have hsm : ∀ m, ContMDiff I I ∞ ((fun x => Φ x (s / n))^[m]) := by
      intro m
      induction m with
      | zero => exact contMDiff_id
      | succ m ih =>
        rw [iterate_succ']
        exact (hslice _ hsn).comp ih
    have := hsm n
    rwa [← hit n, show (n : ℝ) * (s / n) = s from mul_div_cancel₀ s hn0.ne'] at this
  refine ⟨Φ, fun ⟨x₀, s₀⟩ => ?_, h0, hΦ, hgroup⟩
  have h1 : ContMDiffAt (I.prod 𝓘(ℝ)) I ∞ (fun z : M × ℝ => Φ z.1 (z.2 - s₀)) (x₀, s₀) := by
    have h2 := hsmall x₀ (s₀ - s₀) (by rwa [sub_self, abs_zero])
    have h3 : ContMDiffAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (fun z : M × ℝ => (z.1, z.2 - s₀))
        (x₀, s₀) := by
      have hsub : ContDiff ℝ ∞ fun r : ℝ => r - s₀ := contDiff_id.sub contDiff_const
      exact contMDiffAt_fst.prodMk (hsub.contMDiff.contMDiffAt.comp _ contMDiffAt_snd)
    exact h2.comp (x₀, s₀) h3
  refine ((htime s₀).contMDiffAt.comp (x₀, s₀) h1).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  change Φ z.1 z.2 = Φ (Φ z.1 (z.2 - s₀)) s₀
  rw [hgroup, sub_add_cancel]

def chartField (v : Π x : M, TangentSpace I x) (p : M) (w : E) : E :=
  (trivializationAt E (TangentSpace I) p
    ⟨(extChartAt I p).symm w, v ((extChartAt I p).symm w)⟩).2

include hv in
omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
theorem contDiffOn_chartField (p : M) :
    ContDiffOn ℝ ∞ (chartField v p) (extChartAt I p).target := by
  have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞
      (fun y => (trivializationAt E (TangentSpace I) p ⟨y, v y⟩).2) (chartAt H p).source := by
    have h := (trivializationAt E (TangentSpace I) p).contMDiffOn_section_baseSet_iff
      (IB := I) (n := ∞) (s := v)
    rw [TangentBundle.trivializationAt_baseSet] at h
    exact h.1 hv.contMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartField v p) (extChartAt I p).target :=
    h1.comp (contMDiffOn_extChartAt_symm p) fun w hw => by
      have := (extChartAt I p).map_target hw
      rwa [extChartAt_source] at this
  exact contMDiffOn_iff_contDiffOn.1 h2

omit [T2Space M] [CompactSpace M] in
theorem exists_localFlow_of_extension (p : M) {r : ℝ} (hr : 0 < r)
    (hsub : ball (extChartAt I p p) r ∩ range I ⊆ (extChartAt I p).target) {G : E → E}
    (hG : ContDiff ℝ ∞ G) (hGs : HasCompactSupport G)
    (hGX : EqOn G (chartField v p) (ball (extChartAt I p p) r ∩ range I))
    (hinv : ∀ γ : ℝ → E, (∀ t, HasDerivAt γ (G (γ t)) t) → γ 0 ∈ range I → ∀ t, γ t ∈ range I) :
    ∃ U ∈ 𝓝 p, ∃ ε > (0 : ℝ), ∃ Ψ : M → ℝ → M,
      ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ (fun z : M × ℝ => Ψ z.1 z.2) (U ×ˢ Ioo (-ε) ε) ∧
        ∀ x ∈ U, Ψ x 0 = x ∧ IsMIntegralCurveOn (Ψ x) v (Ioo (-ε) ε) := by
  obtain ⟨Φ, hΦs, h0, hΦd⟩ := Novikov.SmoothCobordism.Whitney.exists_global_flow hG hGs
  set φ := extChartAt I p with hφ
  set z₀ := φ p with hz₀
  have hc : Continuous fun z : E × ℝ => Φ z.1 z.2 := hΦs.continuous
  have h1 : ∀ᶠ z in 𝓝 (z₀, (0 : ℝ)), Φ z.1 z.2 ∈ ball z₀ r := by
    refine hc.continuousAt.eventually_mem (isOpen_ball.mem_nhds ?_)
    change Φ z₀ 0 ∈ ball z₀ r
    rw [h0]
    exact mem_ball_self hr
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set U : Set M := φ.source ∩ φ ⁻¹' ball z₀ (min δ r) with hU
  have hUo : IsOpen U :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, mem_ball_self (lt_min hδ hr)⟩
  have hmem (x : M) (hx : x ∈ U) (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      Φ (φ x) t ∈ ball z₀ r ∩ range I := by
    have hxr : φ x ∈ range I := by
      have := φ.map_source hx.1
      rw [hφ] at this
      exact extChartAt_target_subset_range p this
    refine ⟨hδ' (φ x, t) ?_, hinv (Φ (φ x)) (hΦd (φ x)) (by rwa [h0]) t⟩
    rw [← ball_prod_same]
    refine ⟨ball_subset_ball (min_le_left _ _) hx.2, ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact abs_lt.2 ht
  refine ⟨U, hUo.mem_nhds hpU, δ, hδ, fun x t => φ.symm (Φ (φ x) t), ?_, fun x hx => ⟨?_, ?_⟩⟩
  · have h2 : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ (fun z : M × ℝ => Φ (φ z.1) z.2)
        (U ×ˢ Ioo (-δ) δ) := by
      have h3 : ContMDiffOn (I.prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)) ∞
          (fun z : M × ℝ => (φ z.1, z.2)) (U ×ˢ Ioo (-δ) δ) := by
        refine ContMDiffOn.prodMk ?_ contMDiffOn_snd
        refine (contMDiffOn_extChartAt (I := I) (x := p)).comp contMDiffOn_fst fun z hz => ?_
        have := hz.1.1
        rwa [hφ, extChartAt_source] at this
      have h4 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ (fun z : E × ℝ => Φ z.1 z.2) := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hΦs.contMDiff
      exact h4.comp_contMDiffOn h3
    exact (contMDiffOn_extChartAt_symm p).comp h2 fun z hz =>
      hsub (hmem z.1 hz.1 z.2 hz.2)
  · change φ.symm (Φ (φ x) 0) = x
    rw [h0, φ.left_inv hx.1]
  · intro t ht
    have hw := hmem x hx t ht
    have hwt := hsub hw
    set y := φ.symm (Φ (φ x) t) with hy
    have hys : y ∈ (chartAt H p).source := by
      have := φ.map_target hwt
      rwa [hφ, extChartAt_source] at this
    have hφy : φ y = Φ (φ x) t := φ.right_inv hwt
    refine HasMFDerivAt.hasMFDerivWithinAt ?_
    have hd1 : HasMFDerivWithinAt 𝓘(ℝ, E) I φ.symm (range I) (Φ (φ x) t)
        (mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) (Φ (φ x) t)) :=
      (mdifferentiableWithinAt_extChartAt_symm hwt).hasMFDerivWithinAt
    have hd2 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) (Φ (φ x)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (G (Φ (φ x) t))) :=
      (hΦd (φ x) t).hasFDerivAt.hasMFDerivAt
    have hev : ∀ᶠ s in 𝓝 t, Φ (φ x) s ∈ range I := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using (hmem x hx s hs).2
    have hd3 := hd1.comp t (hd2.hasMFDerivWithinAt (s := Φ (φ x) ⁻¹' range I)) Subset.rfl
    have hd4 := hd3.hasMFDerivAt hev
    have hval : mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) (Φ (φ x) t) (G (Φ (φ x) t)) = v y := by
      have hX : G (Φ (φ x) t) = mfderiv I 𝓘(ℝ, E) φ y (v y) := by
        rw [hGX hw]
        change (trivializationAt E (TangentSpace I) p ⟨y, v y⟩).2 = _
        have hmemb : y ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
          rw [TangentBundle.trivializationAt_baseSet]
          exact hys
        rw [← TangentBundle.continuousLinearMapAt_trivializationAt hys]
        exact (congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ)
          (trivializationAt E (TangentSpace I) p) hmemb) (v y)).symm
      have h5 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I)
        (show y ∈ (extChartAt I p).source by rw [extChartAt_source]; exact hys)
      rw [← hφ, hφy] at h5
      rw [hX]
      exact DFunLike.congr_fun h5 (v y)
    refine hd4.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    change mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) (Φ (φ x) t)
      ((1 : ℝ) • G (Φ (φ x) t)) = (1 : ℝ) • v y
    rw [one_smul, one_smul]
    exact hval

end General

section Boundary

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]
  [IsManifold (manifoldModel (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {v : Π x : M, TangentSpace (manifoldModel (n + 1)) x}
  (hv : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)).tangent ∞
    fun x => (⟨x, v x⟩ : TangentBundle (manifoldModel (n + 1)) M))

include hv in
theorem exists_globalFlow_of_tangent
    (htan : ∀ p : M, ∀ w ∈ (extChartAt (manifoldModel (n + 1)) p).target, w 0 = 0 →
      chartField v p w 0 = 0) :
    ∃ Φ : M → ℝ → M, ContMDiff ((manifoldModel (n + 1)).prod 𝓘(ℝ)) (manifoldModel (n + 1)) ∞
        (fun z : M × ℝ => Φ z.1 z.2) ∧
      (∀ x, Φ x 0 = x) ∧ (∀ x, IsMIntegralCurve (Φ x) v) ∧
        ∀ x s t, Φ (Φ x s) t = Φ x (s + t) := by
  refine exists_globalFlow_of_local hv fun p => ?_
  let I := manifoldModel (n + 1)
  set z₀ := extChartAt I p p with hz₀
  have hrange : range I = {w : Fin (n + 1) → ℝ | 0 ≤ w 0} := by
    rw [show I = manifoldModel (n + 1) from rfl, Novikov.HomotopySphere.range_manifoldModel]
    rfl
  obtain ⟨r, hr, hgood⟩ : ∃ r > 0, ∀ w ∈ ball z₀ r, w ∈ range I → w ∈ (extChartAt I p).target := by
    have h : ∀ᶠ w in 𝓝[range I] z₀, w ∈ (extChartAt I p).target :=
      extChartAt_target_mem_nhdsWithin p
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.1 h
    exact ⟨r, hr, fun w hw hwr => h ⟨hw, hwr⟩⟩
  set χ : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩ with hχ
  set h : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun w => χ w • chartField v p w with hh
  have hout : ∀ w ∉ closedBall z₀ (r / 2), h w = 0 := by
    intro w hw
    have : χ w = 0 := χ.zero_of_le_dist (le_of_lt (not_le.1 hw))
    simp [hh, this]
  have hhs : ContDiffOn ℝ ∞ h {w | 0 ≤ w 0} := by
    intro w hw
    by_cases hwb : w ∈ ball z₀ r
    · have ht : (extChartAt I p).target ∈ 𝓝[{w : Fin (n + 1) → ℝ | 0 ≤ w 0}] w := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hwb),
          self_mem_nhdsWithin] with y hy hyr using hgood y hy (hrange ▸ hyr)
      exact χ.contDiff.contDiffWithinAt.smul
        (((contDiffOn_chartField hv p) w (hgood w hwb (by rw [hrange]; exact hw))
          ).mono_of_mem_nhdsWithin ht)
    · have hw' : w ∉ closedBall z₀ (r / 2) := fun hc =>
        hwb (closedBall_subset_ball (by linarith) hc)
      have he : h =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw'] with y hy using hout y hy
      exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  obtain ⟨G, hG, heq, K, hK, hGK⟩ :=
    Novikov.SmoothCobordism.exists_contDiffOn_reflection_extension (C := univ) convex_univ
      isClosed_univ (by simp)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0) (Pi.single 0 1)
      (by simp) (fun _ _ _ => mem_univ _) h (hhs.mono fun x hx => hx.2)
      (isCompact_closedBall z₀ (r / 2)) hout
  have hGs : ContDiff ℝ ∞ G := contDiffOn_univ.1 hG
  have hGh (w : Fin (n + 1) → ℝ) (hw : 0 ≤ w 0) : G w = h w := heq ⟨mem_univ _, hw⟩
  have hface (w : Fin (n + 1) → ℝ) (hw : w 0 = 0) : G w 0 = 0 := by
    rw [hGh w hw.ge]
    change χ w * chartField v p w 0 = 0
    by_cases hwb : w ∈ ball z₀ r
    · rw [htan p w (hgood w hwb (by rw [hrange]; exact hw.ge)) hw, mul_zero]
    · have : χ w = 0 := χ.zero_of_le_dist (le_trans (show r / 2 ≤ r by linarith)
        (not_lt.1 hwb))
      rw [this, zero_mul]
  have hGc : HasCompactSupport G := HasCompactSupport.intro hK hGK
  obtain ⟨L, hL⟩ := (hGs.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).lipschitzWith_of_hasCompactSupport
    hGc one_ne_zero
  have hfwd (X : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) (L' : ℝ≥0) (hX : LipschitzWith L' X)
      (hX0 : ∀ w : Fin (n + 1) → ℝ, w 0 = 0 → X w 0 = 0) (γ : ℝ → (Fin (n + 1) → ℝ))
      (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (h0 : 0 ≤ γ 0 0) (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ γ t 0 := by
    refine Novikov.SmoothCobordism.mem_orthant_of_hasDerivWithinAt (ι := Fin 1)
      (ℓ := fun _ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0)
      (ν := fun _ => Pi.single 0 1) hX (γ := γ) (T := t)
      (fun s _ => (hγ s).hasDerivWithinAt) (fun _ => h0) (fun s _ _ hneg => ?_) t
      (right_mem_Icc.2 ht) 0
    change γ s 0 < 0 at hneg
    refine le_of_eq (hX0 _ ?_).symm
    rw [Fin.sum_univ_one]
    change γ s 0 - min 0 (γ s 0) * (Pi.single 0 1 : Fin (n + 1) → ℝ) 0 = 0
    rw [Pi.single_eq_same, mul_one, min_eq_right hneg.le, sub_self]
  refine exists_localFlow_of_extension p (r := r / 4) (by linarith)
    (fun w hw => hgood w (ball_subset_ball (by linarith) hw.1) hw.2) hGs hGc (fun w hw => ?_)
    (fun γ hγ h0 t => ?_)
  · have h2 : 0 ≤ w 0 := by
      have := hw.2
      rwa [hrange] at this
    rw [hGh w h2]
    change χ w • chartField v p w = chartField v p w
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hw.1), one_smul]
  · rw [hrange] at h0 ⊢
    change 0 ≤ γ t 0
    rcases le_total 0 t with ht | ht
    · exact hfwd G L hL hface γ hγ h0 t ht
    · have h1 := hfwd (fun w => -G w) L hL.neg
        (fun w hw => by rw [Pi.neg_apply, hface w hw, neg_zero]) (fun s => γ (-s))
        (fun s => by
          have h := (hγ (-s)).scomp s (hasDerivAt_neg s)
          rwa [neg_one_smul] at h)
        (by rwa [neg_zero]) (-t) (neg_nonneg.2 ht)
      rwa [neg_neg] at h1

end Boundary

end Novikov.Fibering.ChapterVI
