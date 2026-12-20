module

public import Novikov.Curvature.CompositionJets

@[expose] public section

open Finset Set Filter Matrix
open scoped BigOperators ContDiff Topology

namespace Novikov

noncomputable section

def reducedTerminalVector (m : ℕ) (x : Fin m→ℝ) : Fin m→ℝ :=
  fun i => finalCutoff (x i) / finalNormalizer (∑ g, finalCutoff (x g))

theorem reducedTerminalVector_smooth (m : ℕ) : ContDiff ℝ ∞ (reducedTerminalVector m) := by
  have h (i : Fin m) : ContDiff ℝ ∞ (fun x : Fin m→ℝ => finalCutoff (x i)) :=
    finalCutoff_smooth.comp (contDiff_pi.mp contDiff_id i)
  have hs : ContDiff ℝ ∞ (fun x : Fin m→ℝ => ∑ i,finalCutoff (x i)) := ContDiff.sum fun i _ => h i
  apply contDiff_pi.mpr
  intro i
  exact (h i).div (finalNormalizer_smooth.comp hs) (fun x => (finalNormalizer_pos _).ne')

theorem reducedTerminalVector_jet_bound (N k : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ m≤N,
    ∀ x : Fin m→ℝ, (∀ i,0≤x i) → (∀ i,x i≤1) → ‖iteratedFDeriv ℝ k (reducedTerminalVector m) x‖≤C := by
  have h (m : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ x : Fin m→ℝ, (∀ i,0≤x i) → (∀ i,x i≤1) → ‖iteratedFDeriv ℝ k (reducedTerminalVector m) x‖≤C := by
    let U := Set.Icc (0 : Fin m→ℝ) (1 : Fin m→ℝ)
    have hU : IsCompact U := isCompact_Icc
    have hc : Continuous (iteratedFDeriv ℝ k (reducedTerminalVector m)) := (reducedTerminalVector_smooth m).continuous_iteratedFDeriv (by simp)
    obtain ⟨B,hB⟩ := hU.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨max B 0,le_max_right _ _,fun x h₀ h₁ => (hB x ⟨h₀,h₁⟩).trans (le_max_left _ _)⟩
  choose C hC hb using h
  refine ⟨∑ m∈Finset.range (N+1), C m,Finset.sum_nonneg fun m _=>hC m,?_⟩
  intro m hm x h₀ h₁
  exact (hb m x h₀ h₁).trans (Finset.single_le_sum (fun m _=>hC m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

variable {G : Type*} [Fintype G] [PseudoMetricSpace G] [DecidableEq G]

def activeTerminalCentres (r : ℝ) (μ : G→ℝ) : Finset G := Finset.univ.filter fun g => 55/100 < (scoreMatrix r *ᵥ μ) g

omit [DecidableEq G] in
theorem activeTerminalCentres_card {r : ℝ} (hr : 0<r) (μ : G→ℝ) (hμ : ∀ g,0≤μ g) (hmass : ∑ g,μ g=1)
    (N : ℕ) (hball : ∀ g : G,(Finset.univ.filter fun h : G => dist g h < 4*r).card≤N) : (activeTerminalCentres r μ).card≤N := by
  classical
  let S := activeTerminalCentres r μ
  by_cases hS : S.Nonempty
  · obtain ⟨x,hx⟩ := hS
    refine (Finset.card_le_card (t:=Finset.univ.filter fun h : G => dist x h < 4*r) ?_).trans (hball x)
    intro y hy
    have hx' : 55/100<(scoreMatrix r *ᵥ μ) x := (Finset.mem_filter.mp hx).2
    have hy' : 55/100<(scoreMatrix r *ᵥ μ) y := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra! hxy
    have hpair (g : G) : scoreMatrix r x g + scoreMatrix r y g ≤ 1 := by
      have h : 2*r ≤ dist x g ∨ 2*r ≤ dist y g := by
        by_contra! h
        linarith [dist_triangle x g y, dist_comm g y, h.1,h.2]
      rcases h with h|h
      · have hz : scoreMatrix r x g=0 := scoreKernel_eq_zero hr h
        rw [hz,zero_add]
        exact scoreMatrix_le_one _ _ _
      · have hz : scoreMatrix r y g=0 := scoreKernel_eq_zero hr h
        rw [hz,add_zero]
        exact scoreMatrix_le_one _ _ _
    have hs : (scoreMatrix r *ᵥ μ) x + (scoreMatrix r *ᵥ μ) y ≤ 1 := by
      simp only [Matrix.mulVec,dotProduct,← Finset.sum_add_distrib, ← add_mul]
      calc _ ≤ ∑ g,1*μ g := Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hpair g) (hμ g)
        _ = _ := by simpa using hmass
    linarith
  · have h := Finset.not_nonempty_iff_eq_empty.mp hS
    change S.card≤N
    simp [h]


def terminalJetConstant (N k : ℕ) : ℝ := N*Classical.choose (reducedTerminalVector_jet_bound N k)

theorem terminalVector_jetMass_fixed (N k : ℕ) : let C := terminalJetConstant N k; 0≤C ∧
    ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G], ∀ {r H : ℝ}, 0<r → 0≤H →
    (∀ g : G,(Finset.univ.filter fun h : G => dist g h < 4*r).card≤N) →
    (∀ i : G,∑ h,scoreMatrix r i h≤H) → ∀ μ : G→ℝ, (∀ g,0≤μ g) → (∑ g,μ g=1) →
    ∀ w : Fin k→G→ℝ, (∀ a,‖w a‖≤1) → scoreMass (iteratedFDeriv ℝ k (terminalVector r) μ w)≤C*H^k := by
  let D := Classical.choose (reducedTerminalVector_jet_bound N k)
  have hD : 0≤D := (Classical.choose_spec (reducedTerminalVector_jet_bound N k)).1
  have hDjet := (Classical.choose_spec (reducedTerminalVector_jet_bound N k)).2
  refine ⟨by unfold terminalJetConstant; exact mul_nonneg (Nat.cast_nonneg _) hD,?_⟩
  intro G _ _ _ r H hr hH hball hrow μ hμ hmass w hw
  classical
  let S := activeTerminalCentres r μ
  let m := S.card
  let e := S.equivFin
  let M := (scoreMatrix (G:=G) r).mulVecLin.toContinuousLinearMap
  let P : (G→ℝ)→L[ℝ](Fin m→ℝ) := ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (e.symm i).val).comp M
  have hp (x : G→ℝ) (i : Fin m) : P x i = (scoreMatrix r *ᵥ x) (e.symm i).val := rfl
  have hS : m≤N := activeTerminalCentres_card hr μ hμ hmass N hball
  have hzero : ∀ᶠ x : G→ℝ in 𝓝 μ, ∀ g : G, g∉S → finalCutoff ((M x) g)=0 := by
    apply eventually_all.mpr
    intro g
    by_cases hg : g∈S
    · exact Eventually.of_forall fun _ hh => (hh hg).elim
    · have hge : (M μ) g≤55/100 := le_of_not_gt (fun h => hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      have hc : Continuous (fun x => (M x) g) := (continuous_apply g).comp M.continuous
      have hlt : (M μ) g<(58/100:ℝ) := by linarith
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hlt] with x hx _
      exact finalCutoff_zero hx.le
  have hsum : ∀ᶠ x : G→ℝ in 𝓝 μ, ∑ g,finalCutoff ((M x) g)=∑ i : Fin m, finalCutoff (P x i) := by
    filter_upwards [hzero] with x hx
    calc _ = ∑ g∈S,finalCutoff ((M x) g) := (Finset.sum_subset (Finset.subset_univ _) fun g _ hg => hx g hg).symm
      _ = ∑ g : S, finalCutoff ((M x) g) := (Finset.sum_attach S _).symm
      _ = _ := (Equiv.sum_comp e.symm (fun g : S => finalCutoff ((M x) g))).symm
  have hpx (i : Fin m) : 0≤P μ i := by
    rw [hp]
    exact Finset.sum_nonneg fun h _=>mul_nonneg (scoreMatrix_nonneg r _ _) (hμ h)
  have hpx' (i : Fin m) : P μ i≤1 := by
    rw [hp,← hmass]
    exact Finset.sum_le_sum fun h _ => (mul_le_mul_of_nonneg_right (scoreMatrix_le_one r _ _) (hμ h)).trans_eq (one_mul _)
  have hP (x : G→ℝ) : ‖P x‖≤H*‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [hp,Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ h,scoreMatrix r (e.symm i).val h*‖x‖ := Finset.sum_le_sum fun h _ => by
          rw [abs_mul,abs_of_nonneg (scoreMatrix_nonneg r _ _),← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x h) (scoreMatrix_nonneg r _ _)
      _ = (∑ h,scoreMatrix r (e.symm i).val h)*‖x‖ := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow _) (norm_nonneg _)
  let U := terminalVector (G:=G) r
  have hU := terminalVector_smooth (G:=G) r
  have hEq (g : G) : (iteratedFDeriv ℝ k U μ w) g = iteratedFDeriv ℝ k (fun x => U x g) μ w := by
    let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : G=>ℝ) g
    have h := L.iteratedFDeriv_comp_left ((hU.of_le (by simp)).contDiffAt) (x:=μ) (i:=k) le_rfl
    exact (congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin k => G→ℝ) ℝ => D w) h).symm
  have hUzero (g : G) (hg : g∉S) : (iteratedFDeriv ℝ k U μ w) g=0 := by
    have he : (fun x => U x g) =ᶠ[𝓝 μ] fun _=>0 := by
      filter_upwards [hzero] with x hx
      change finalCutoff ((M x) g)/_ = 0
      rw [hx g hg,zero_div]
    rw [hEq g]
    have h := he.iteratedFDeriv (𝕜:=ℝ) k
    have h' := h.eq_of_nhds
    rw [h',iteratedFDeriv_fun_zero]
    rfl
  have hUbnd (g : G) (hg : g∈S) : |(iteratedFDeriv ℝ k U μ w) g|≤D*H^k := by
    let i := e ⟨g,hg⟩
    let V := reducedTerminalVector m
    have he : (fun x => U x g) =ᶠ[𝓝 μ] fun x => V (P x) i := by
      filter_upwards [hsum] with x hx
      change finalCutoff ((M x) g)/finalNormalizer (∑ h,finalCutoff ((M x) h)) = finalCutoff (P x i)/finalNormalizer (∑ h,finalCutoff (P x h))
      rw [hx,hp]
      simp [i,M]
    rw [hEq g]
    have h := (he.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds
    rw [h]
    let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin m => ℝ) i
    have hp' : ContDiff ℝ ∞ (V ∘ P) := (reducedTerminalVector_smooth m).comp P.contDiff
    have hproj := L.iteratedFDeriv_comp_left ((hp'.of_le (by simp)).contDiffAt) (x:=μ) (i:=k) le_rfl
    have hproj' := congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin k => G→ℝ) ℝ => D w) hproj
    change iteratedFDeriv ℝ k (fun x => V (P x) i) μ w = (iteratedFDeriv ℝ k (V ∘ P) μ w) i at hproj'
    rw [hproj']
    have hright := P.iteratedFDeriv_comp_right (reducedTerminalVector_smooth m) μ (i:=k) (by simp)
    rw [hright,ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hbound := (iteratedFDeriv ℝ k V (P μ)).le_opNorm (fun a=>P (w a))
    calc _ ≤ ‖iteratedFDeriv ℝ k V (P μ) (fun a=>P (w a))‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ _
      _ ≤ ‖iteratedFDeriv ℝ k V (P μ)‖ * ∏ a,‖P (w a)‖ := hbound
      _ ≤ D*H^k := by
        refine mul_le_mul (hDjet m hS _ hpx hpx') ?_ (Finset.prod_nonneg fun _ _=>norm_nonneg _) hD
        calc _ ≤ ∏ _ : Fin k,H := Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) fun a _=>(hP _).trans ((mul_le_mul_of_nonneg_left (hw a) hH).trans_eq (mul_one _))
          _ = _ := by simp
  unfold scoreMass
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun g _ hg=>by rw [hUzero g hg,abs_zero])]
  calc _ ≤ ∑ _∈S,D*H^k := Finset.sum_le_sum fun g hg=>hUbnd g hg
    _ = (m:ℝ)*(D*H^k) := by simp [m,nsmul_eq_mul]
    _ ≤ _ := by change (m:ℝ)*(D*H^k)≤(N*D)*H^k; rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)

theorem terminalVector_jetMass_uniform (N k : ℕ) : ∃ C : ℝ, 0≤C ∧
    ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G], ∀ {r H : ℝ}, 0<r → 0≤H →
    (∀ g : G,(Finset.univ.filter fun h : G => dist g h < 4*r).card≤N) →
    (∀ i : G,∑ h,scoreMatrix r i h≤H) → ∀ μ : G→ℝ, (∀ g,0≤μ g) → (∑ g,μ g=1) →
    ∀ w : Fin k→G→ℝ, (∀ a,‖w a‖≤1) → scoreMass (iteratedFDeriv ℝ k (terminalVector r) μ w)≤C*H^k := by
  exact ⟨terminalJetConstant N k,terminalVector_jetMass_fixed N k⟩

end
end Novikov
