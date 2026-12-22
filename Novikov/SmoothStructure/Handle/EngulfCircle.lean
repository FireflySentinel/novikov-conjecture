module

public import Novikov.SmoothStructure.Handle.EngulfSheet
public import Novikov.SmoothStructure.Handle.TorusDomain

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing HandleDomain

theorem exists_engulf_ray {k q : ℕ} (hk : k + 0 = q + 1) (hq : 3 ≤ q) (s : ℝ) (hs : s = 1 ∨ s = -1)
    {τ σ : DiffStructure (manifoldModel (q + 1 + 1))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1))}
    (hτ : (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1))).SmoothOn τ id univ)
    (hτ' : τ.SmoothOn (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1))) id univ)
    (Γ : τ.Concordance σ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (U : Opens ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) × unitInterval))
    (hU : ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) × unitInterval,
      2 - δ < ‖w.1.1‖ ∨ (w.2 : ℝ) < δ → w ∈ U)
    (hΓ : Γ.total.restrict U = (τ.prod interval).restrict U)
    (K : Set ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) × unitInterval))
    (hK : IsCompact K) (hK0 : ∀ w ∈ K, ‖w.1.1‖ = 2 ∨ w.2 = 0 → ‖w.1.2‖ < 2) :
    ∃ θ : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) × unitInterval ≃ₜ
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) × unitInterval,
      Γ.total.Smooth Γ.total θ ∧ Γ.total.Smooth Γ.total θ.symm ∧
      (∃ C : Set ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) × unitInterval),
        IsCompact C ∧ (∀ w ∈ C, (‖w.1.1‖ < 2 ∧ 0 < s * w.1.2 0) ∧ ‖w.1.1‖ < 2 ∧
          0 < (w.2 : ℝ)) ∧ ∀ w ∉ C, θ w = w) ∧
      (∀ w, (θ w).2 = 1 ↔ w.2 = 1) ∧
      ∀ w ∈ K, ‖w.1.1‖ < 2 ∧ 0 < s * w.1.2 0 →
        (‖(θ.symm w).1.1‖ < 2 ∧ 0 < s * (θ.symm w).1.2 0) ∧ ‖(θ.symm w).1.2‖ < 2 := by
  have bd : ∀ m : TorusDomain (k := k) (n := 0) hk, ‖first (torusConstraint hk) m‖ = 1 ↔
      m ∈ (manifoldModel (q + 1)).boundary (TorusDomain (k := k) (n := 0) hk) := fun m =>
    (HandleDomain.mem_boundary_iff (torusConstraint hk) m).symm
  have m0 : TorusDomain (k := k) (n := 0) hk := cover hk (0, 0)
  have : PathConnectedSpace (TorusDomain (k := k) (n := 0) hk) :=
    (exists_fundamentalGroup_torusDomain hk m0).1
  have hπ : ∀ x : TorusDomain (k := k) (n := 0) hk, ∃ r : ℕ,
      Nonempty (FundamentalGroup (TorusDomain (k := k) (n := 0) hk) x
        ≃* Multiplicative (Fin r → ℤ)) :=
    fun x => ⟨0, (exists_fundamentalGroup_torusDomain hk x).2⟩
  have s2 : s * s = 1 := by
    rcases hs with h | h <;> rw [h] <;> norm_num
  have sa : |s| = 1 := by
    rcases hs with h | h <;> rw [h] <;> norm_num
  have e10 : (EuclideanSpace.single (0 : Fin 1) s) 0 = s := by simp
  have e1n : ‖EuclideanSpace.single (0 : Fin 1) s‖ = 1 := by
    rw [PiLp.norm_single, Real.norm_eq_abs, sa]
  have yc : Continuous fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) =>
      s * z.2 0 :=
    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
      continuous_snd)
  have Ωo : IsOpen {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) |
      ‖z.1‖ < 2 ∧ 0 < s * z.2 0} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_const yc)
  have χis : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1))
      (lineModel (q + 1)) ∞
      (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) =>
        (cover hk (z.1, 0), Real.log (s * z.2 0)))
      {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) |
        ‖z.1‖ < 2 ∧ 0 < s * z.2 0} := by
    have p : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) =>
        (z.1, (0 : EuclideanSpace ℝ (Fin 0))) := contDiff_fst.prodMk contDiff_const
    have a : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1))
        (manifoldModel (q + 1)) ∞ (fun z => cover hk (z.1, 0))
        {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) |
          ‖z.1‖ < 2 ∧ 0 < s * z.2 0} :=
      (contMDiff_cover_on hk).comp p.contMDiff.contMDiffOn fun z hz => hz.1
    have c : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) =>
        s * z.2 0) {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) |
          ‖z.1‖ < 2 ∧ 0 < s * z.2 0} := (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd)).contDiffOn
    have b : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) ∞
        (fun z => Real.log (s * z.2 0))
        {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) |
          ‖z.1‖ < 2 ∧ 0 < s * z.2 0} :=
      (c.log fun z hz => (show 0 < s * z.2 0 from hz.2).ne').contMDiffOn
    exact a.prodMk b
  have y0 : ∀ r : ℝ, s * (Real.exp r • EuclideanSpace.single (0 : Fin 1) s) 0 = Real.exp r := by
    intro r
    change s * (Real.exp r * (EuclideanSpace.single (0 : Fin 1) s) 0) = _
    rw [e10, mul_left_comm, s2, mul_one]
  have half : ∀ m : TorusDomain (k := k) (n := 0) hk,
      ‖(2 : ℝ) • first (torusConstraint hk) m‖ ≤ 2 := by
    intro m
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith [norm_first_le (torusConstraint hk) m]
  have inΩ : ∀ p : TorusDomain (k := k) (n := 0) hk × ℝ,
      ((2 : ℝ) • first (torusConstraint hk) p.1,
        Real.exp p.2 • EuclideanSpace.single (0 : Fin 1) s)
        ∈ {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) |
          ‖z.1‖ < 2 ∧ 0 < s * z.2 0} ↔ ‖first (torusConstraint hk) p.1‖ < 1 := by
    intro p
    change ‖(2 : ℝ) • first (torusConstraint hk) p.1‖ < 2 ∧
      0 < s * (Real.exp p.2 • EuclideanSpace.single (0 : Fin 1) s) 0 ↔ _
    rw [y0, norm_smul, Real.norm_of_nonneg zero_le_two]
    exact ⟨fun a => by linarith [a.1], fun a => ⟨by linarith, Real.exp_pos _⟩⟩
  have left : ∀ p : TorusDomain (k := k) (n := 0) hk × ℝ,
      ‖first (torusConstraint hk) p.1‖ < 1 →
      (cover hk ((2 : ℝ) • first (torusConstraint hk) p.1, 0),
        Real.log (s * (Real.exp p.2 • EuclideanSpace.single (0 : Fin 1) s) 0)) = p := by
    intro p _
    refine Prod.ext ?_ ?_
    · refine ext_first_second (torusConstraint hk) ?_ (funext fun i => i.elim0)
      change first (torusConstraint hk)
        (cover hk ((2 : ℝ) • first (torusConstraint hk) p.1, 0)) = _
      rw [first_cover hk (z := ((2 : ℝ) • first (torusConstraint hk) p.1, 0)) (half _)]
      exact inv_smul_smul₀ two_ne_zero _
    · change Real.log (s * (Real.exp p.2 • EuclideanSpace.single (0 : Fin 1) s) 0) = p.2
      rw [y0, Real.log_exp]
  have right : ∀ z ∈ {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) |
      ‖z.1‖ < 2 ∧ 0 < s * z.2 0},
      ((2 : ℝ) • first (torusConstraint hk) (cover hk (z.1, 0)),
        Real.exp (Real.log (s * z.2 0)) • EuclideanSpace.single (0 : Fin 1) s) = z := by
    intro z hz
    refine Prod.ext ?_ (PiLp.ext fun i => ?_)
    · change (2 : ℝ) • first (torusConstraint hk) (cover hk (z.1, 0)) = z.1
      rw [first_cover hk (z := (z.1, 0)) (le_of_lt hz.1)]
      exact smul_inv_smul₀ two_ne_zero _
    · rw [Subsingleton.elim i 0]
      change Real.exp (Real.log (s * z.2 0)) * (EuclideanSpace.single (0 : Fin 1) s) 0 = z.2 0
      rw [Real.exp_log hz.2, e10, mul_right_comm, s2, one_mul]
  obtain ⟨θ, θs, θi, ⟨C, Cc, Cp, out⟩, top, Kp⟩ :=
    exists_sheet_engulf (M := TorusDomain (k := k) (n := 0) hk) (k := k) (n := 1) hq hπ
      (first (torusConstraint hk)) (fun _ => EuclideanSpace.single (0 : Fin 1) s)
      (contMDiff_first (torusConstraint hk)) contMDiff_const
      (norm_first_le (torusConstraint hk)) bd (fun _ => e1n)
      {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) |
        ‖z.1‖ < 2 ∧ 0 < s * z.2 0} Ωo
      (fun z => (cover hk (z.1, 0), Real.log (s * z.2 0))) χis inΩ left right hτ hτ' Γ hδ hδ1 U hU
      hΓ K hK hK0
  exact ⟨θ, θs, θi, ⟨C, Cc, fun w hw => ⟨(Cp w hw).1, (Cp w hw).2⟩, out⟩, top, Kp⟩

theorem exists_engulf_circle {k q : ℕ} (h : k + 1 = q + 2) (hq : 3 ≤ q)
    {τ σ : DiffStructure (manifoldModel (q + 1 + 1))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1))}
    (hτ : (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1))).SmoothOn τ id univ)
    (hτ' : τ.SmoothOn (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1))) id univ)
    (Γ : τ.Concordance σ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (U : Opens ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) × unitInterval))
    (hU : ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) × unitInterval,
      2 - δ < ‖w.1.1‖ ∨ (w.2 : ℝ) < δ → w ∈ U)
    (hΓ : Γ.total.restrict U = (τ.prod interval).restrict U)
    (K : Set ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) × unitInterval))
    (hK : IsCompact K) (hK2 : ∀ w ∈ K, ‖w.1.1‖ ≤ 2)
    (hK0 : ∀ w ∈ K, ‖w.1.1‖ = 2 ∨ w.2 = 0 → ‖w.1.2‖ < 2) :
    ∃ θ : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) × unitInterval ≃ₜ
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) × unitInterval,
      Γ.total.Smooth Γ.total θ ∧ Γ.total.Smooth Γ.total θ.symm ∧
      (∃ C : Set ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) × unitInterval),
        IsCompact C ∧ (∀ w ∈ C, ‖w.1.1‖ < 2 ∧ 0 < (w.2 : ℝ)) ∧ ∀ w ∉ C, θ w = w) ∧
      (∀ w, (θ w).2 = 1 ↔ w.2 = 1) ∧
      ∀ w ∈ K, ‖(θ.symm w).1.2‖ < 2 := by
  have hk : k + 0 = q + 1 := by omega
  obtain ⟨θp, ps, pi, ⟨Cp, Cpc, Cpp, pout⟩, ptop, pK⟩ :=
    exists_engulf_ray hk hq 1 (Or.inl rfl) hτ hτ' Γ hδ hδ1 U hU hΓ K hK hK0
  obtain ⟨θm, ms, mi, ⟨Cm, Cmc, Cmp, mout⟩, mtop, mK⟩ :=
    exists_engulf_ray hk hq (-1) (Or.inr rfl) hτ hτ' Γ hδ hδ1 U hU hΓ K hK hK0
  refine ⟨θm.trans θp, ps.comp ms, mi.comp pi, ⟨Cp ∪ Cm, Cpc.union Cmc,
    fun w hw => hw.elim (fun h => (Cpp w h).2) fun h => (Cmp w h).2, fun w hw => ?_⟩,
    fun w => (ptop _).trans (mtop w), fun w hw => ?_⟩
  · change θp (θm w) = w
    rw [mout w fun c => hw (Or.inr c), pout w fun c => hw (Or.inl c)]
  change ‖(θm.symm (θp.symm w)).1.2‖ < 2
  have sym : ∀ (θ : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) × unitInterval ≃ₜ
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) × unitInterval) (x),
      θ x = x → θ.symm x = x := fun θ x e => by
    conv_lhs => rw [← e]
    exact θ.symm_apply_apply x
  by_cases x2 : ‖w.1.1‖ = 2
  · have a : θp.symm w = w := by
      refine sym _ _ (pout w fun k => ?_)
      have := (Cpp w k).1.1
      linarith
    have b : θm.symm w = w := by
      refine sym _ _ (mout w fun k => ?_)
      have := (Cmp w k).1.1
      linarith
    rw [a, b]
    exact hK0 w hw (Or.inl x2)
  have wx : ‖w.1.1‖ < 2 := lt_of_le_of_ne (hK2 w hw) x2
  rcases lt_trichotomy (w.1.2 0) 0 with c | c | c
  · have a : θp.symm w = w := by
      refine sym _ _ (pout w fun k => ?_)
      have := (Cpp w k).1.2
      linarith
    rw [a]
    exact (mK w hw ⟨wx, by linarith⟩).2
  · have a : θp.symm w = w := by
      refine sym _ _ (pout w fun k => ?_)
      have := (Cpp w k).1.2
      linarith
    have b : θm.symm w = w := by
      refine sym _ _ (mout w fun k => ?_)
      have := (Cmp w k).1.2
      linarith
    rw [a, b]
    have z : w.1.2 = 0 := PiLp.ext fun i => by
      rw [Subsingleton.elim i 0]
      exact c
    rw [z, norm_zero]
    exact two_pos
  · have a := pK w hw ⟨wx, by linarith⟩
    have b : θm.symm (θp.symm w) = θp.symm w := by
      refine sym _ _ (mout _ fun k => ?_)
      have u := (Cmp _ k).1.2
      have v := a.1.2
      linarith
    rw [b]
    exact a.2

end Novikov
