module

import OAI.Analysis.Calculus.SmoothExtension.HalfspaceCoefficients
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric
open scoped ContDiff
open OAI.Analysis.Calculus.SmoothExtension

namespace Novikov.SmoothCobordism

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def reflectAlong (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ) : E →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ E - ℓ.smulRight ν) + a • ℓ.smulRight ν

omit [FiniteDimensional ℝ E] in
theorem reflectAlong_apply (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ) (x : E) :
    reflectAlong ℓ ν a x = x + ((a - 1) * ℓ x) • ν := by
  simp only [reflectAlong, add_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply]
  module

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
private theorem tsum_reflect_moments {n : ℕ} (ℓ : E →L[ℝ] ℝ) (ν : E)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    ∑' i : Σ m : ℕ, Fin (m + 1), seeleyWeight i •
      A.compContinuousLinearMap (fun _ => reflectAlong ℓ ν (seeleyNode i)) = A := by
  classical
  set P := ContinuousLinearMap.id ℝ E - ℓ.smulRight ν
  set Q := ℓ.smulRight ν
  set T : Finset (Fin n) → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F :=
    fun S => A.compContinuousLinearMap fun j => if j ∈ S then Q else P
  have expand : ∀ a : ℝ, A.compContinuousLinearMap (fun _ => reflectAlong ℓ ν a) =
      ∑ S : Finset (Fin n), a ^ S.card • T S := by
    intro a
    ext v
    have h : (fun j : Fin n => reflectAlong ℓ ν a (v j)) =
        (fun j => a • Q (v j)) + fun j => P (v j) := by
      funext j
      simp only [reflectAlong, Pi.add_apply, add_apply,
        smul_apply]
      exact add_comm _ _
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, h,
      ← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_add_univ,
      sum_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h₂ : S.piecewise (fun j => a • Q (v j)) (fun j => P (v j)) =
        S.piecewise (fun j => a • (if j ∈ S then Q else P) (v j))
          (fun j => (if j ∈ S then Q else P) (v j)) := by
      funext j
      by_cases hj : j ∈ S <;> simp [hj]
    rw [h₂, MultilinearMap.map_piecewise_smul, Finset.prod_const]
    rfl
  have sum₁ : ∑ S : Finset (Fin n), T S = A := by
    have h := expand 1
    have h₁ : reflectAlong ℓ ν 1 = ContinuousLinearMap.id ℝ E := by
      ext x
      simp [reflectAlong_apply]
    simp only [h₁, one_pow, one_smul] at h
    rw [← h]
    ext v
    rfl
  have term : ∀ S : Finset (Fin n), HasSum
      (fun i : Σ m : ℕ, Fin (m + 1) => (seeleyWeight i * seeleyNode i ^ S.card) • T S) (T S) := by
    intro S
    have h := (seeley_moment_summable S.card).hasSum
    rw [seeley_moment S.card] at h
    simpa only [one_smul] using h.smul_const (T S)
  have total := hasSum_sum (s := Finset.univ) fun S (_ : S ∈ Finset.univ) => term S
  rw [sum₁] at total
  refine (HasSum.tsum_eq ?_)
  refine total.congr_fun fun i => ?_
  rw [expand, Finset.smul_sum]
  exact Finset.sum_congr rfl fun S _ => (mul_smul _ _ _).symm

theorem exists_contDiffOn_reflection_extension {C : Set E} (hC : Convex ℝ C) (hCc : IsClosed C)
    (hCint : (interior C).Nonempty) (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (hinv : ∀ x ∈ C, ∀ t : ℝ, x + t • ν ∈ C) (f : E → F)
    (hf : ContDiffOn ℝ ∞ f (C ∩ {x | 0 ≤ ℓ x})) {K : Set E} (hK : IsCompact K)
    (hsupp : ∀ x ∉ K, f x = 0) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g C ∧ EqOn g f (C ∩ {x | 0 ≤ ℓ x}) ∧
      ∃ K' : Set E, IsCompact K' ∧ ∀ x ∉ K', g x = 0 := by
  set D := C ∩ {x | 0 ≤ ℓ x} with hD
  set C' := C ∩ {x | ℓ x ≤ 0} with hC'
  set r : (Σ m : ℕ, Fin (m + 1)) → E →L[ℝ] E := fun i => reflectAlong ℓ ν (seeleyNode i)
  have hℓr : ∀ i x, ℓ (r i x) = seeleyNode i * ℓ x := by
    intro i x
    simp only [r, reflectAlong_apply, map_add, map_smul, hν, smul_eq_mul]
    ring
  have hnode : ∀ i, seeleyNode i ≤ -1 := seeleyNode_le_neg_one
  have hrC : ∀ i, ∀ x ∈ C, r i x ∈ C := by
    intro i x hx
    simp only [r, reflectAlong_apply]
    exact hinv x hx _
  have hinvint : ∀ x ∈ interior C, ∀ t : ℝ, x + t • ν ∈ interior C := by
    intro x hx t
    have h : (fun y => y + t • ν) '' interior C ⊆ interior C := by
      refine interior_maximal ?_ ((Homeomorph.addRight (t • ν)).isOpenMap _ isOpen_interior)
      rintro _ ⟨y, hy, rfl⟩
      exact hinv y (interior_subset hy) t
    exact h ⟨x, hx, rfl⟩
  have hℓc : Continuous ℓ := ℓ.continuous
  have hDc : Convex ℝ D := hC.inter (convex_halfSpace_ge ℓ.toLinearMap.isLinear 0)
  have hC'c : Convex ℝ C' := hC.inter (convex_halfSpace_le ℓ.toLinearMap.isLinear 0)
  have hsideint : ∀ s : ℝ, ∃ x ∈ interior C, ℓ x = s := by
    intro s
    obtain ⟨z, hz⟩ := hCint
    refine ⟨z + (s - ℓ z) • ν, hinvint z hz _, ?_⟩
    simp [hν]
  have hDint : (interior D).Nonempty := by
    obtain ⟨x, hx, hxs⟩ := hsideint 1
    refine ⟨x, ?_⟩
    rw [hD, interior_inter]
    refine ⟨hx, mem_interior.mpr ⟨{y | 0 < ℓ y}, fun y (hy : 0 < ℓ y) => hy.le,
      isOpen_lt continuous_const hℓc, ?_⟩⟩
    change 0 < ℓ x
    rw [hxs]
    exact one_pos
  set U := interior C ∩ {x | ℓ x < 0} with hU
  have hUo : IsOpen U := isOpen_interior.inter (isOpen_lt hℓc continuous_const)
  have hUc : Convex ℝ U := hC.interior.inter (convex_halfSpace_lt ℓ.toLinearMap.isLinear 0)
  have hUne : U.Nonempty := by
    obtain ⟨x, hx, hxs⟩ := hsideint (-1)
    exact ⟨x, hx, show ℓ x < 0 by rw [hxs]; norm_num⟩
  have hUC' : U ⊆ C' := fun x hx => ⟨interior_subset hx.1, le_of_lt (show ℓ x < 0 from hx.2)⟩
  have hclU : closure U = C' := by
    refine subset_antisymm (closure_minimal hUC' (hCc.inter (isClosed_le hℓc continuous_const)))
      ?_
    have hC'int : interior C' = U := by
      refine subset_antisymm (fun x hx => ?_)
        (interior_maximal hUC' hUo)
      refine ⟨interior_mono inter_subset_left hx, ?_⟩
      have h₁ : ℓ x ≤ 0 := (interior_subset hx).2
      refine lt_of_le_of_ne h₁ fun h0 => ?_
      have hcont : Continuous fun t : ℝ => x + t • ν := by fun_prop
      have hn : {t : ℝ | x + t • ν ∈ interior C'} ∈ 𝓝 (0 : ℝ) :=
        (isOpen_interior.preimage hcont).mem_nhds (by simpa using hx)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
      have hmem : δ / 2 ∈ ball (0 : ℝ) δ := by
        rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)]
        linarith
      have h₂ : ℓ (x + (δ / 2) • ν) ≤ 0 := (interior_subset (hball hmem)).2
      rw [map_add, map_smul, hν, h0, smul_eq_mul, mul_one, zero_add] at h₂
      linarith
    intro x hx
    have hne : (interior C').Nonempty := hC'int ▸ hUne
    have h := hC'c.closure_interior_eq_closure_of_nonempty_interior hne
    rw [hC'int] at h
    rw [h]
    exact subset_closure hx
  have hrU : ∀ i, ∀ x ∈ U, r i x ∈ interior D := by
    intro i x hx
    have h₁ : r i x ∈ interior C := by
      simp only [r, reflectAlong_apply]
      exact hinvint x hx.1 _
    have h₂ : 0 < ℓ (r i x) := by
      rw [hℓr]
      exact mul_pos_of_neg_of_neg (lt_of_le_of_lt (hnode i) (by norm_num)) hx.2
    rw [hD, interior_inter]
    exact ⟨h₁, mem_interior.mpr ⟨{y | 0 < ℓ y}, fun y (hy : 0 < ℓ y) => hy.le,
      isOpen_lt continuous_const hℓc, h₂⟩⟩
  have hrC' : ∀ i, ∀ x ∈ C', r i x ∈ D := by
    intro i x hx
    refine ⟨hrC i x hx.1, ?_⟩
    change 0 ≤ ℓ (r i x)
    rw [hℓr]
    exact mul_nonneg_of_nonpos_of_nonpos (le_trans (hnode i) (by norm_num)) hx.2
  set p := ftaylorSeriesWithin ℝ f D
  have hp : HasFTaylorSeriesUpToOn ∞ f p D :=
    hf.ftaylorSeriesWithin (uniqueDiffOn_convex hDc hDint)
  have hpc : ∀ n : ℕ, ContinuousOn (fun x => p x n) D :=
    fun n => hp.cont n (by exact_mod_cast le_top)
  have hpd : ∀ n : ℕ, ∀ x ∈ D, HasFDerivWithinAt (fun y => p y n) (p x (n + 1)).curryLeft D x :=
    fun n x hx => hp.fderivWithin n (by exact_mod_cast ENat.natCast_lt_top n) x hx
  have hbound : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ D, ‖p x n‖ ≤ M := by
    intro n
    have hDcl : IsClosed D := hCc.inter (isClosed_le continuous_const hℓc)
    obtain ⟨M, hM⟩ := (hK.inter_left hDcl).exists_bound_of_continuousOn
      ((hpc n).mono inter_subset_left)
    refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
    by_cases hxK : x ∈ K
    · exact (hM x ⟨hx, hxK⟩).trans (le_max_left _ _)
    have he : f =ᶠ[𝓝[D] x] fun _ => 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hxK)]
        with y hy using hsupp y hy
    have h := he.iteratedFDerivWithin_eq (𝕜 := ℝ) (hsupp x hxK) n
    have h0 : p x n = 0 := by
      refine h.trans ?_
      rw [iteratedFDerivWithin_fun_zero, Pi.zero_apply]
    rw [h0, norm_zero]
    exact le_max_right _ _
  choose M hM0 hM using hbound
  set t : (n : ℕ) → (Σ m : ℕ, Fin (m + 1)) → E →
      ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F :=
    fun n i x => seeleyWeight i • (p (r i x) n).compContinuousLinearMap fun _ => r i
  set a := ‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖
  set b := ‖ℓ.smulRight ν‖
  have hrn : ∀ i, ‖r i‖ ≤ (a + b) * |seeleyNode i| := by
    intro i
    have h1 : 1 ≤ |seeleyNode i| := by
      rw [abs_of_neg (lt_of_le_of_lt (hnode i) (by norm_num))]
      linarith [hnode i]
    calc ‖r i‖ ≤ a + ‖seeleyNode i • ℓ.smulRight ν‖ := norm_add_le _ _
      _ = a + |seeleyNode i| * b := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (a + b) * |seeleyNode i| := by
          nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ E - ℓ.smulRight ν)]
  set u : ℕ → (Σ m : ℕ, Fin (m + 1)) → ℝ :=
    fun n i => (M n * (a + b) ^ n) * (|seeleyWeight i| * |seeleyNode i| ^ n)
  have hu : ∀ n, Summable (u n) := fun n => (seeley_abs_moment_summable n).mul_left _
  have htb : ∀ n i, ∀ x ∈ C', ‖t n i x‖ ≤ u n i := by
    intro n i x hx
    have h := (p (r i x) n).norm_compContinuousLinearMap_le (fun _ : Fin n => r i)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    calc ‖t n i x‖ = |seeleyWeight i| *
          ‖(p (r i x) n).compContinuousLinearMap fun _ => r i‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |seeleyWeight i| * (M n * ((a + b) * |seeleyNode i|) ^ n) := by
          refine mul_le_mul_of_nonneg_left (h.trans ?_) (abs_nonneg _)
          exact mul_le_mul (hM n _ (hrC' i x hx)) (pow_le_pow_left₀ (norm_nonneg _) (hrn i) n)
            (by positivity) (hM0 n)
      _ = u n i := by rw [mul_pow]; ring
  set q : (n : ℕ) → E → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F :=
    fun n x => ∑' i, t n i x
  have hqc : ∀ n, ContinuousOn (q n) C' := by
    intro n
    refine continuousOn_tsum (fun i => ?_) (hu n) (htb n)
    exact ((ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
      (fun _ : Fin n => r i)).continuous.comp_continuousOn
        ((hpc n).comp (r i).continuous.continuousOn (hrC' i))).const_smul (seeleyWeight i)
  have htd : ∀ n i, ∀ x ∈ U, HasFDerivAt (t n i) (t (n + 1) i x).curryLeft x := by
    intro n i x hx
    have h₁ : HasFDerivAt (fun y => p y n) (p (r i x) (n + 1)).curryLeft (r i x) :=
      (hpd n _ (interior_subset (hrU i x hx))).hasFDerivAt
        (mem_interior_iff_mem_nhds.mp (hrU i x hx))
    have h₂ := ((ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
      (fun _ : Fin n => r i)).hasFDerivAt.comp x (h₁.comp x (r i).hasFDerivAt)).const_smul
        (seeleyWeight i)
    refine h₂.congr_fderiv ?_
    ext h m
    change seeleyWeight i • p (r i x) (n + 1) (Fin.cons (r i h) fun j => r i (m j)) =
      seeleyWeight i • p (r i x) (n + 1) fun j => r i (Fin.cons (α := fun _ => E) h m j)
    congr 2
    funext j
    refine Fin.cases rfl (fun _ => rfl) j
  have hts : ∀ n, ∀ x ∈ C', Summable fun i => t n i x :=
    fun n x hx => Summable.of_norm_bounded (hu n) fun i => htb n i x hx
  have hqU : ∀ n, ∀ x ∈ U, HasFDerivAt (q n) (q (n + 1) x).curryLeft x := by
    intro n x hx
    obtain ⟨x₀, hx₀⟩ := hUne
    have hdb : ∀ i, ∀ y ∈ U, ‖(t (n + 1) i y).curryLeft‖ ≤ u (n + 1) i := by
      intro i y hy
      rw [ContinuousMultilinearMap.curryLeft_norm]
      exact htb (n + 1) i y (hUC' hy)
    have h := hasFDerivAt_tsum_of_isPreconnected (hu (n + 1)) hUo hUc.isPreconnected
      (fun i y hy => htd n i y hy) hdb hx₀ (hts n x₀ (hUC' hx₀)) hx
    refine h.congr_fderiv ?_
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E)
      F).toContinuousLinearEquiv.toContinuousLinearMap.map_tsum
        (hts (n + 1) x (hUC' hx))).symm
  have hqC' : ∀ n, ∀ x ∈ C', HasFDerivWithinAt (q n) (q (n + 1) x).curryLeft C' x := by
    intro n x hx
    rw [← hclU]
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hqU n y hy).differentiableAt.differentiableWithinAt) hUc hUo
      (fun y hy => (hqc n y (hclU ▸ hy)).mono hUC') ?_
    have hcont : ContinuousWithinAt (fun y => (q (n + 1) y).curryLeft) U x :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E)
        F).continuous.continuousAt.comp_continuousWithinAt ((hqc (n + 1) x hx).mono hUC')
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hqU n y hy).fderiv.symm
  have hmatch : ∀ n, ∀ x ∈ C, ℓ x = 0 → q n x = p x n := by
    intro n x _ h0
    have hfix : ∀ i, r i x = x := by
      intro i
      simp [r, reflectAlong_apply, h0]
    simp only [q, t, hfix]
    exact tsum_reflect_moments ℓ ν (p x n)
  set G : E → FormalMultilinearSeries ℝ E F := fun x n => if 0 ≤ ℓ x then p x n else q n x
  have hGD : ∀ n, ∀ x ∈ D, G x n = p x n := fun n x hx => ite_eq_left hx.2
  have hGC' : ∀ n, ∀ x ∈ C', G x n = q n x := by
    intro n x hx
    by_cases h : 0 ≤ ℓ x
    · have h0 : ℓ x = 0 := le_antisymm hx.2 h
      exact (ite_eq_left h).trans (hmatch n x hx.1 h0).symm
    · exact ite_eq_right h
  have hCu : C = D ∪ C' := by
    ext x
    refine ⟨fun hx => ?_, fun hx => hx.elim And.left And.left⟩
    exact (le_total 0 (ℓ x)).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩
  have hGd : ∀ n : ℕ, ∀ x ∈ C,
      HasFDerivWithinAt (fun y => G y n) (G x (n + 1)).curryLeft C x := by
    intro n x hx
    have onD : HasFDerivWithinAt (fun y => G y n) (G x (n + 1)).curryLeft D x := by
      by_cases hxD : x ∈ D
      · rw [hGD (n + 1) x hxD]
        exact (hpd n x hxD).congr (hGD n) (hGD n x hxD)
      · have hDcl : IsClosed D := hCc.inter (isClosed_le continuous_const hℓc)
        exact .of_notMem_closure fun h => hxD (hDcl.closure_eq ▸ h)
    have onC' : HasFDerivWithinAt (fun y => G y n) (G x (n + 1)).curryLeft C' x := by
      by_cases hxC : x ∈ C'
      · rw [hGC' (n + 1) x hxC]
        exact (hqC' n x hxC).congr (hGC' n) (hGC' n x hxC)
      · have hCcl : IsClosed C' := hCc.inter (isClosed_le hℓc continuous_const)
        exact .of_notMem_closure fun h => hxC (hCcl.closure_eq ▸ h)
    have h := onD.union onC'
    rwa [← hCu] at h
  set g : E → F := fun x => (G x 0).curry0
  have htaylor : HasFTaylorSeriesUpToOn ∞ g G C := by
    refine ⟨fun x _ => rfl, fun m _ x hx => hGd m x hx, fun m _ x hx => ?_⟩
    exact (hGd m x hx).continuousWithinAt
  refine ⟨g, htaylor.contDiffOn, fun x hx => ?_, ?_⟩
  · change (G x 0).curry0 = f x
    rw [hGD 0 x hx]
    exact hp.zero_eq x hx
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set P := ContinuousLinearMap.id ℝ E - ℓ.smulRight ν
  set S : Set E := {x | |ℓ x| ≤ ‖ℓ‖ * R ∧ ‖P x‖ ≤ ‖P‖ * R}
  refine ⟨S, ?_, fun x hx => ?_⟩
  · refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le hℓc.abs continuous_const).inter
        (isClosed_le P.continuous.norm continuous_const)) ?_
    refine isBounded_iff_forall_norm_le.mpr ⟨‖P‖ * R + ‖ℓ‖ * R * ‖ν‖, fun x hx => ?_⟩
    have h : x = P x + ℓ x • ν := by simp [P]
    calc ‖x‖ = ‖P x + ℓ x • ν‖ := congrArg _ h
      _ ≤ ‖P x‖ + |ℓ x| * ‖ν‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖P‖ * R + ‖ℓ‖ * R * ‖ν‖ :=
          add_le_add hx.2 (mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _))
  have out : ∀ y : E, P y = P x → |ℓ x| ≤ |ℓ y| → y ∉ K := by
    intro y hPy hℓy hyK
    apply hx
    have hy := hR y hyK
    refine ⟨hℓy.trans ?_, ?_⟩
    · rw [← Real.norm_eq_abs]
      exact (ℓ.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    · rw [← hPy]
      exact (P.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have hpz : ∀ y ∈ D, y ∉ K → p y 0 = 0 := by
    intro y hy hyK
    have h := hp.zero_eq y hy
    rw [hsupp y hyK] at h
    ext v
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    exact h
  change (G x 0).curry0 = 0
  have hG0 : G x 0 = 0 := by
    by_cases h : 0 ≤ ℓ x
    · have hGx : G x 0 = p x 0 := ite_eq_left h
      rw [hGx]
      by_cases hxD : x ∈ D
      · exact hpz x hxD (out x rfl le_rfl)
      have hxC : x ∉ C := fun hc => hxD ⟨hc, h⟩
      refine norm_le_zero_iff.mp ?_
      change ‖iteratedFDerivWithin ℝ 0 f D x‖ ≤ 0
      rw [norm_iteratedFDerivWithin_zero, hsupp x (out x rfl le_rfl), norm_zero]
    · have hGx : G x 0 = q 0 x := ite_eq_right h
      rw [hGx]
      have hz : ∀ i, t 0 i x = 0 := by
        intro i
        have hP : P (r i x) = P x := by
          simp only [P, r, reflectAlong_apply, sub_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_add,
            map_smul, hν]
          module
        have hle : |ℓ x| ≤ |ℓ (r i x)| := by
          rw [hℓr, abs_mul]
          refine le_mul_of_one_le_left (abs_nonneg _) ?_
          rw [abs_of_neg (lt_of_le_of_lt (hnode i) (by norm_num))]
          linarith [hnode i]
        have hzero : p (r i x) 0 = 0 := by
          refine norm_le_zero_iff.mp ?_
          change ‖iteratedFDerivWithin ℝ 0 f D (r i x)‖ ≤ 0
          rw [norm_iteratedFDerivWithin_zero, hsupp _ (out _ hP hle), norm_zero]
        ext v
        simp [t, hzero]
      simp only [q, hz, tsum_zero]
  rw [hG0]
  rfl

theorem exists_contDiff_quadrant_extension (ℓ m : E →L[ℝ] ℝ) (ν μ : E) (hν : ℓ ν = 1)
    (hμ : m μ = 1) (hmν : m ν = 0) (f : E → F)
    (hf : ContDiffOn ℝ ∞ f {x | 0 ≤ ℓ x ∧ 0 ≤ m x}) {K : Set E} (hK : IsCompact K)
    (hsupp : ∀ x ∉ K, f x = 0) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f {x | 0 ≤ ℓ x ∧ 0 ≤ m x} := by
  have hCeq : ({x | 0 ≤ m x} : Set E) ∩ {x | 0 ≤ ℓ x} = {x | 0 ≤ ℓ x ∧ 0 ≤ m x} := by
    ext x
    exact and_comm
  have hint : (interior {x : E | 0 ≤ m x}).Nonempty := by
    refine ⟨μ, mem_interior.mpr ⟨{y | 0 < m y}, fun y (hy : 0 < m y) => hy.le,
      isOpen_lt continuous_const m.continuous, ?_⟩⟩
    change 0 < m μ
    rw [hμ]
    exact one_pos
  obtain ⟨g₁, hg₁, he₁, K₁, hK₁, hs₁⟩ := exists_contDiffOn_reflection_extension
    (C := {x | 0 ≤ m x}) (convex_halfSpace_ge m.toLinearMap.isLinear 0)
    (isClosed_le continuous_const m.continuous) hint ℓ ν hν
    (fun x hx t => show 0 ≤ m (x + t • ν) by
      rw [map_add, map_smul, hmν, smul_zero, add_zero]
      exact hx) f (hCeq.symm ▸ hf) hK hsupp
  obtain ⟨g₂, hg₂, he₂, -⟩ := exists_contDiffOn_reflection_extension (C := (univ : Set E))
    convex_univ isClosed_univ (by simp) m μ hμ (fun _ _ _ => mem_univ _) g₁
    (by rwa [univ_inter]) hK₁ hs₁
  refine ⟨g₂, contDiffOn_univ.mp hg₂, fun x hx => ?_⟩
  rw [he₂ ⟨mem_univ _, hx.2⟩]
  exact he₁ ⟨hx.2, hx.1⟩

end Novikov.SmoothCobordism
