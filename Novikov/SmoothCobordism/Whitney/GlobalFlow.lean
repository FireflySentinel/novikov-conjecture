module

public import OAI.Analysis.ODE.SmoothFlow.Flow
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open scoped ContDiff NNReal

namespace Novikov.SmoothCobordism.Whitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → E}

theorem exists_uniform_local_flow (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ φ : E × ℝ → E, ContDiffOn ℝ ∞ φ (univ ×ˢ Ioo (-ε) ε) ∧
      (∀ x, φ (x, 0) = x) ∧ ∀ x, ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => φ (x, s)) (f (φ (x, t))) t := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨K, hK⟩ := (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).lipschitzWith_of_hasCompactSupport
    hc one_ne_zero
  have uniq : ∀ {δ : ℝ} {α β : ℝ → E} (_ : 0 < δ) (_ : α 0 = β 0)
      (_ : ∀ t ∈ Ioo (-δ) δ, HasDerivAt α (f (α t)) t)
      (_ : ∀ t ∈ Ioo (-δ) δ, HasDerivAt β (f (β t)) t), EqOn α β (Ioo (-δ) δ) := by
    intro δ α β hδ h0 ha hb
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ) (K := K)
      (fun _ _ => hK.lipschitzOnWith) (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨by linarith, hδ⟩)
      (fun t ht => ⟨ha t ht, mem_univ _⟩) (fun t ht => ⟨hb t ht, mem_univ _⟩) h0
  have local_ := fun x₀ : E =>
    OAI.Analysis.ODE.SmoothFlow.exists_smooth_local_flow_global f hf x₀ one_pos
  choose ε hε V Φ hVo hxV _ hΦ h0 _ hode using local_
  have htriv : ∀ x ∉ tsupport f, ∀ t : ℝ, HasDerivAt (fun _ : ℝ => x) (f x) t := by
    intro x hx t
    rw [image_eq_zero_of_notMem_tsupport hx]
    exact hasDerivAt_const t x
  obtain ⟨I, hI⟩ := (show IsCompact (tsupport f) from hc).elim_finite_subcover V hVo
    fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ ∀ i ∈ I, e ≤ ε i := by
    clear hI
    induction I using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert a s _ ih =>
      obtain ⟨e, he0, he⟩ := ih
      refine ⟨min e (ε a), lt_min he0 (hε a), fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | h
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (he i h)
  have hsub : ∀ i ∈ I, Ioo (-e) e ⊆ Ioo (-(ε i)) (ε i) := fun i hi =>
    Ioo_subset_Ioo (neg_le_neg (he i hi)) (he i hi)
  have hex : ∀ x : E, ∃ α : ℝ → E, α 0 = x ∧ ∀ t ∈ Ioo (-e) e, HasDerivAt α (f (α t)) t := by
    intro x
    by_cases hx : x ∈ tsupport f
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI hx)
      exact ⟨fun s => Φ i (x, s), h0 i x hxi, fun t ht => hode i x hxi t (hsub i hi ht)⟩
    · exact ⟨fun _ => x, rfl, fun t _ => htriv x hx t⟩
  choose α hα0 hα using hex
  refine ⟨e, he0, fun p => α p.1 p.2, ?_, hα0, hα⟩
  have h0e : (0 : ℝ) ∈ Ioo (-e) e := ⟨by linarith, he0⟩
  rintro ⟨x, t⟩ ⟨-, ht⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hIoo : ∀ᶠ p : E × ℝ in 𝓝 (x, t), p.2 ∈ Ioo (-e) e :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)
  by_cases hx : x ∈ tsupport f
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI hx)
    have h1 : ContDiffAt ℝ ∞ (Φ i) (x, t) :=
      (hΦ i).contDiffAt (((hVo i).prod isOpen_Ioo).mem_nhds ⟨hxi, hsub i hi ht⟩)
    refine h1.congr_of_eventuallyEq ?_
    have hV : ∀ᶠ p : E × ℝ in 𝓝 (x, t), p.1 ∈ V i :=
      continuous_fst.continuousAt.preimage_mem_nhds ((hVo i).mem_nhds hxi)
    filter_upwards [hV, hIoo] with p hp hpt
    exact uniq he0 ((hα0 p.1).trans (h0 i p.1 hp).symm) (hα p.1)
      (fun s hs => hode i p.1 hp s (hsub i hi hs)) hpt
  · refine contDiffAt_fst.congr_of_eventuallyEq ?_
    have hV : ∀ᶠ p : E × ℝ in 𝓝 (x, t), p.1 ∉ tsupport f :=
      continuous_fst.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport f).isOpen_compl.mem_nhds (show (x, t).1 ∈ (tsupport f)ᶜ from hx))
    filter_upwards [hV, hIoo] with p hp hpt
    exact uniq he0 (hα0 p.1) (hα p.1) (fun s _ => htriv p.1 hp s) hpt

theorem exists_global_flow (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ Φ : E → ℝ → E, ContDiff ℝ ∞ (uncurry Φ) ∧ (∀ x, Φ x 0 = x) ∧
      (∀ x t, HasDerivAt (Φ x) (f (Φ x t)) t) := by
  obtain ⟨K, hK⟩ := (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).lipschitzWith_of_hasCompactSupport
    hc one_ne_zero
  obtain ⟨ε, hε, φ, hφ, h0, hode⟩ := exists_uniform_local_flow hf hc
  have huniv : ∀ {α β : ℝ → E} (t₀ : ℝ), α t₀ = β t₀ → (∀ t, HasDerivAt α (f (α t)) t) →
      (∀ t, HasDerivAt β (f (β t)) t) → α = β := by
    intro α β t₀ h ha hb
    exact ODE_solution_unique_univ (v := fun _ => f) (s := fun _ => univ) (K := K)
      (fun _ => hK.lipschitzOnWith) (fun t => ⟨ha t, mem_univ _⟩) (fun t => ⟨hb t, mem_univ _⟩) h
  have hstep : ∀ (n : ℕ) (x : E), ∃ α : ℝ → E, α 0 = x ∧
      ∀ t ∈ Ioo (-((n + 1) * (ε / 2))) ((n + 1) * (ε / 2)), HasDerivAt α (f (α t)) t := by
    intro n x
    induction n with
    | zero =>
      refine ⟨fun s => φ (x, s), h0 x, fun t ht => hode x t ?_⟩
      rw [Nat.cast_zero, zero_add, one_mul] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    | succ n ih =>
      obtain ⟨α, hα0, hα⟩ := ih
      set a : ℝ := (n + 1) * (ε / 2) with ha
      have ha0 : 0 < a := by positivity
      have hεa : ε / 2 ≤ a := le_mul_of_one_le_left (by positivity) (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
      set b : ℝ := a - ε / 4 with hb
      have hb0 : 0 < b := by linarith
      have hbI : b ∈ Ioo (-a) a := ⟨by linarith, by linarith⟩
      have hbI' : -b ∈ Ioo (-a) a := ⟨by linarith, by linarith⟩
      set βr : ℝ → E := fun s => φ (α b, s - b) with hβr
      set βl : ℝ → E := fun s => φ (α (-b), s + b) with hβl
      have hr : ∀ s ∈ Ioo (b - ε) (b + ε), HasDerivAt βr (f (βr s)) s := by
        intro s hs
        have := hode (α b) (s - b) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact this.comp_sub_const s b
      have hl : ∀ s ∈ Ioo (-b - ε) (-b + ε), HasDerivAt βl (f (βl s)) s := by
        intro s hs
        have := hode (α (-b)) (s + b) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact this.comp_add_const s b
      have hagr : EqOn α βr (Ioo (b - ε / 4) a) := by
        refine ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ) (K := K)
          (t₀ := b) (fun _ _ => hK.lipschitzOnWith) ⟨by linarith, by linarith⟩
          (fun t ht => ⟨hα t ⟨by linarith [ht.1], ht.2⟩, mem_univ _⟩)
          (fun t ht => ⟨hr t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩) ?_
        simp only [hβr, sub_self, h0]
      have hagl : EqOn α βl (Ioo (-a) (-b + ε / 4)) := by
        refine ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ) (K := K)
          (t₀ := -b) (fun _ _ => hK.lipschitzOnWith) ⟨by linarith, by linarith⟩
          (fun t ht => ⟨hα t ⟨ht.1, by linarith [ht.2]⟩, mem_univ _⟩)
          (fun t ht => ⟨hl t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩) ?_
        simp only [hβl, neg_add_cancel, h0]
      set γ : ℝ → E := fun s => if b ≤ s then βr s else if s ≤ -b then βl s else α s with hγ
      refine ⟨γ, ?_, fun t ht => ?_⟩
      · simp only [hγ, ite_eq_right (not_le.mpr hb0),
          ite_eq_right (not_le.mpr (neg_neg_of_pos hb0)), hα0]
      have htop : ((n + 1 : ℕ) + 1 : ℝ) * (ε / 2) = a + ε / 2 := by
        rw [ha]
        push_cast
        ring
      rw [htop] at ht
      have hR : ∀ s, b - ε / 4 < s → γ s = βr s := by
        intro s hs
        simp only [hγ]
        split_ifs with h1 h2
        · rfl
        · linarith
        · exact hagr ⟨hs, by linarith [lt_of_not_ge h1]⟩
      have hL : ∀ s, s < -b + ε / 4 → γ s = βl s := by
        intro s hs
        simp only [hγ]
        split_ifs with h1 h2
        · linarith
        · rfl
        · exact hagl ⟨by linarith [lt_of_not_ge h2], hs⟩
      have hM : ∀ s ∈ Ioo (-a) a, γ s = α s := by
        intro s hs
        simp only [hγ]
        split_ifs with h1 h2
        · exact (hagr ⟨by linarith, hs.2⟩).symm
        · exact (hagl ⟨hs.1, by linarith⟩).symm
        · rfl
      rcases lt_or_ge (b - ε / 4) t with h1 | h1
      · have he : γ =ᶠ[𝓝 t] βr := by
          filter_upwards [Ioi_mem_nhds h1] with s hs
          exact hR s hs
        rw [he.self_of_nhds]
        exact (hr t ⟨by linarith, by linarith [ht.2]⟩).congr_of_eventuallyEq he
      rcases lt_or_ge t (-b + ε / 4) with h2 | h2
      · have he : γ =ᶠ[𝓝 t] βl := by
          filter_upwards [Iio_mem_nhds h2] with s hs
          exact hL s hs
        rw [he.self_of_nhds]
        exact (hl t ⟨by linarith [ht.1], by linarith⟩).congr_of_eventuallyEq he
      have htI : t ∈ Ioo (-a) a := ⟨by linarith, by linarith⟩
      have he : γ =ᶠ[𝓝 t] α := by
        filter_upwards [isOpen_Ioo.mem_nhds htI] with s hs
        exact hM s hs
      rw [he.self_of_nhds]
      exact (hα t htI).congr_of_eventuallyEq he
  have hlip : ∀ x : E, ∃ α : ℝ → E, α 0 = x ∧ ∀ t, HasDerivAt α (f (α t)) t := by
    intro x
    choose α hα0 hα using fun n => hstep n x
    have hagree : ∀ m n : ℕ, m ≤ n →
        EqOn (α m) (α n) (Ioo (-((m + 1) * (ε / 2))) ((m + 1) * (ε / 2))) := by
      intro m n hmn
      have h0m : (0 : ℝ) < (m + 1) * (ε / 2) := by positivity
      have hle : ((m : ℝ) + 1) * (ε / 2) ≤ (n + 1) * (ε / 2) := by
        have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ) (K := K)
        (t₀ := 0) (fun _ _ => hK.lipschitzOnWith) ⟨neg_neg_of_pos h0m, h0m⟩
        (fun t ht => ⟨hα m t ht, mem_univ _⟩)
        (fun t ht => ⟨hα n t ⟨lt_of_le_of_lt (neg_le_neg hle) ht.1, ht.2.trans_le hle⟩, mem_univ _⟩)
        ((hα0 m).trans (hα0 n).symm)
    set N : ℝ → ℕ := fun t => ⌈|t| / (ε / 2)⌉₊ with hN
    have hmem : ∀ (t : ℝ) (n : ℕ), N t ≤ n →
        t ∈ Ioo (-((n + 1) * (ε / 2))) ((n + 1) * (ε / 2)) := by
      intro t n hn
      have h1 : |t| / (ε / 2) ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      rw [div_le_iff₀ (by positivity)] at h1
      exact abs_lt.mp (lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)))
    set β : ℝ → E := fun t => α (N t) t with hβ
    have hβn : ∀ (n : ℕ) (t : ℝ), t ∈ Ioo (-((n + 1) * (ε / 2))) ((n + 1) * (ε / 2)) →
        β t = α n t := by
      intro n t ht
      rcases le_total (N t) n with h | h
      · exact hagree _ _ h (hmem t _ le_rfl)
      · exact (hagree _ _ h ht).symm
    have h00 : (0 : ℝ) ∈ Ioo (-(((0 : ℕ) + 1) * (ε / 2))) (((0 : ℕ) + 1) * (ε / 2)) := by
      have h : (0 : ℝ) < ((0 : ℕ) + 1) * (ε / 2) := by positivity
      exact ⟨neg_neg_of_pos h, h⟩
    refine ⟨β, (hβn 0 0 h00).trans (hα0 0), fun t => ?_⟩
    have ht := hmem t (N t) le_rfl
    have he : β =ᶠ[𝓝 t] α (N t) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hβn _ _ hs
    rw [he.self_of_nhds]
    exact (hα (N t) t ht).congr_of_eventuallyEq he
  choose Φ hΦ0 hΦ using hlip
  have hgroup : ∀ x s t, Φ x (s + t) = Φ (Φ x s) t := by
    intro x s t
    have h : (fun u => Φ x (s + u)) = Φ (Φ x s) :=
      huniv 0 (by rw [add_zero, hΦ0]) (fun u => (hΦ x (s + u)).comp_const_add s u) (hΦ _)
    exact congrFun h t
  have hsmall : ∀ x, ∀ t ∈ Ioo (-ε) ε, Φ x t = φ (x, t) := by
    intro x t ht
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ) (K := K)
      (t₀ := 0) (fun _ _ => hK.lipschitzOnWith) ⟨neg_neg_of_pos hε, hε⟩
      (fun t _ => ⟨hΦ x t, mem_univ _⟩) (fun t ht => ⟨hode x t ht, mem_univ _⟩)
      ((hΦ0 x).trans (h0 x).symm) ht
  have hiter : ∀ (n : ℕ) x s, Φ x (n * s) = (fun y => Φ y s)^[n] x := by
    intro n x s
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, hΦ0, iterate_zero_apply]
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hgroup, ih, iterate_succ_apply']
  refine ⟨Φ, contDiff_iff_contDiffAt.mpr ?_, hΦ0, hΦ⟩
  rintro ⟨x, t⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / (ε / 2))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg t) (by positivity)) hn
  have hstepc : ∀ p : E × ℝ, p.2 ∈ Ioo (-ε) ε →
      ContDiffAt ℝ ∞ (fun q : E × ℝ => (φ q, q.2)) p := by
    intro p hp
    exact (hφ.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hp⟩)).prodMk
      contDiffAt_snd
  have htn : t / n ∈ Ioo (-ε) ε := by
    refine abs_lt.mp ?_
    rw [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith [mul_pos hn0 hε]
  have hcomp : ∀ k : ℕ, ContDiffAt ℝ ∞ (fun q : E × ℝ => (fun p : E × ℝ => (φ p, p.2))^[k] q)
      (x, t / n) := by
    intro k
    have hsnd : ∀ (j : ℕ) (q : E × ℝ), ((fun p : E × ℝ => (φ p, p.2))^[j] q).2 = q.2 := by
      intro j q
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply']; exact ih
    induction k with
    | zero => exact contDiffAt_id
    | succ k ih =>
      have h := hstepc ((fun p : E × ℝ => (φ p, p.2))^[k] (x, t / n)) (by rw [hsnd]; exact htn)
      have := h.comp (x, t / n) ih
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      exact iterate_succ_apply' _ _ _
  have hform : ∀ q : E × ℝ, q.2 / n ∈ Ioo (-ε) ε →
      uncurry Φ q = ((fun p : E × ℝ => (φ p, p.2))^[n] (q.1, q.2 / n)).1 := by
    intro q hq
    have h1 : ∀ k : ℕ, (fun p : E × ℝ => (φ p, p.2))^[k] (q.1, q.2 / n) =
        ((fun y => Φ y (q.2 / n))^[k] q.1, q.2 / n) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [iterate_succ_apply', ih, iterate_succ_apply']
        exact Prod.ext (hsmall _ _ hq).symm rfl
    rw [h1 n, ← hiter n q.1 (q.2 / n), mul_div_cancel₀ q.2 hn0.ne']
    rfl
  have hdiv : ContDiffAt ℝ ∞ (fun q : E × ℝ => (q.1, q.2 / n)) (x, t) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.div_const _)
  have h := (hcomp n).comp (x, t) hdiv
  refine h.fst.congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ q : E × ℝ in 𝓝 (x, t), q.2 / n ∈ Ioo (-ε) ε :=
    (continuous_snd.div_const (n : ℝ)).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds htn)
  filter_upwards [hmem] with q hq
  exact hform q hq

end Novikov.SmoothCobordism.Whitney
