module

public import OAI.Topology.HomotopyGroup.Hurewicz

@[expose] public section

noncomputable section

open Set Function
open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped unitInterval

namespace Novikov

variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}

instance (x : X) (n : ℕ) : AddCommGroup (BasedSimplex.HomotopyClasses x (n+2)) :=
  (BasedSimplex.fillingRelation x (n+2)).addCommGroup (by omega)

def squeezeCoord (i : Fin (n+1)) (τ : I) (t : Simplex n) (j : Fin (n+1)) : ℝ :=
  if j = i then max ((1+(τ:ℝ))*t i - τ) 0 else (1+(τ:ℝ))*t j / max 1 ((1+(τ:ℝ))*(1-t i))

theorem squeezeCoord_nonneg (i : Fin (n+1)) (τ : I) (t : Simplex n) (j : Fin (n+1)) :
    0 ≤ squeezeCoord i τ t j := by
  unfold squeezeCoord
  split_ifs
  · exact le_max_right _ _
  · exact div_nonneg (mul_nonneg (by linarith [τ.2.1]) (OAI.Analysis.FunctionSimplex.stdSimplex.zero_le t j))
      (le_trans zero_le_one (le_max_left _ _))

theorem squeezeCoord_sum (i : Fin (n+1)) (τ : I) (t : Simplex n) :
    ∑ j, squeezeCoord i τ t j = 1 := by
  have ht : ∑ j ∈ Finset.univ.erase i, t j = 1 - t i := by
    rw [← OAI.Analysis.FunctionSimplex.stdSimplex.sum_eq_one t,← Finset.sum_erase_add _ _ (Finset.mem_univ i),add_sub_cancel_right]
  have h : ∑ j, squeezeCoord i τ t j = max ((1+(τ:ℝ))*t i - τ) 0 +
      (1+(τ:ℝ))*(1-t i) / max 1 ((1+(τ:ℝ))*(1-t i)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),add_comm]
    congr 1
    · exact ite_eq_left rfl
    · have e : ∀ j ∈ Finset.univ.erase i, squeezeCoord i τ t j =
          (1+(τ:ℝ))*t j * (max 1 ((1+(τ:ℝ))*(1-t i)))⁻¹ :=
        fun j hj => (ite_eq_right (Finset.ne_of_mem_erase hj)).trans (div_eq_mul_inv _ _)
      rw [Finset.sum_congr rfl e,← Finset.sum_mul,← Finset.mul_sum,ht,div_eq_mul_inv]
  have h1 : (1+(τ:ℝ))*t i - τ = 1 - (1+(τ:ℝ))*(1-t i) := by ring
  rw [h,h1]
  rcases le_total ((1+(τ:ℝ))*(1-t i)) 1 with hle | hle
  · rw [max_eq_left (by linarith),max_eq_left hle]
    ring
  · rw [max_eq_right (by linarith),max_eq_right hle,zero_add,div_self (by linarith)]

def squeeze (i : Fin (n+1)) : C(I × Simplex n, Simplex n) where
  toFun p := ⟨squeezeCoord i p.1 p.2,squeezeCoord_nonneg i p.1 p.2,squeezeCoord_sum i p.1 p.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    have hc (k : Fin (n+1)) : Continuous fun p : I × Simplex n => p.2 k :=
      (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
    have hτ : Continuous fun p : I × Simplex n => (p.1:ℝ) :=
      continuous_subtype_val.comp continuous_fst
    unfold squeezeCoord
    split_ifs
    · exact (((continuous_const.add hτ).mul (hc i)).sub hτ).max continuous_const
    · refine ((continuous_const.add hτ).mul (hc j)).div
        (continuous_const.max ((continuous_const.add hτ).mul (continuous_const.sub (hc i))))
        fun p => ?_
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem squeeze_zero (i : Fin (n+1)) (t : Simplex n) : squeeze i (0,t) = t := by
  refine DFunLike.ext _ _ fun j => ?_
  change squeezeCoord i 0 t j = t j
  unfold squeezeCoord
  simp only [Icc.coe_zero,add_zero,one_mul,sub_zero]
  split_ifs with h
  · rw [h]
    exact max_eq_left (OAI.Analysis.FunctionSimplex.stdSimplex.zero_le t i)
  · rw [max_eq_left (by linarith [OAI.Analysis.FunctionSimplex.stdSimplex.zero_le t i]),div_one]

theorem squeeze_boundary (i : Fin (n+1)) (τ : I) {t : Simplex n}
    (h : t ∈ SimplexBoundary.boundary n) : squeeze i (τ,t) ∈ SimplexBoundary.boundary n := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  change squeezeCoord i τ t k = 0
  unfold squeezeCoord
  split_ifs with h'
  · rw [← h',hk,mul_zero,zero_sub]
    exact max_eq_right (neg_nonpos.mpr τ.2.1)
  · rw [hk,mul_zero,zero_div]

def compress (i : Fin (n+1)) (f : BasedSimplex x n) : BasedSimplex x n :=
  ⟨f.simplex.comp ((squeeze i).comp (ContinuousMap.prodMk (.const _ 1) (.id _))),
    fun _ h => f.boundary_eq _ (squeeze_boundary i 1 h)⟩

theorem compress_class (i : Fin (n+1)) (f : BasedSimplex x n) :
    (compress i f).homotopyClass = f.homotopyClass := by
  refine (BasedSimplex.homotopyClass_eq_iff.mpr ⟨?_⟩).symm
  exact
    { toContinuousMap := f.simplex.comp (squeeze i)
      map_zero_left := fun t => congrArg f.simplex (squeeze_zero i t)
      map_one_left := fun _ => rfl
      prop' := fun τ t h => (f.boundary_eq _ (squeeze_boundary i τ h)).trans (f.boundary_eq _ h).symm }

theorem compress_of_le (i : Fin (n+1)) (f : BasedSimplex x n) (t : Simplex n) (h : t i ≤ 1/2) :
    (compress i f).simplex t = x := by
  refine f.boundary_eq _ ⟨i,?_⟩
  change squeezeCoord i 1 t i = 0
  rw [squeezeCoord,ite_eq_left rfl]
  refine max_eq_right ?_
  change (1+(1:ℝ))*t i - 1 ≤ 0
  linarith

theorem add_le_one (t : Simplex (n+1)) : t 0 + t 1 ≤ 1 := by
  rw [← OAI.Analysis.FunctionSimplex.stdSimplex.sum_eq_one t,Fin.sum_univ_succ,Fin.sum_univ_succ,← add_assoc]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => OAI.Analysis.FunctionSimplex.stdSimplex.zero_le t _)

theorem continuous_coord {m : ℕ} (k : Fin (m+1)) : Continuous fun t : Simplex m => t k :=
  (continuous_apply k).comp continuous_subtype_val

def juxtapose (f g : BasedSimplex x (n+2))
    (hf : ∀ t : Simplex (n+2), t 0 ≤ 1/2 → f.simplex t = x)
    (hg : ∀ t : Simplex (n+2), t 1 ≤ 1/2 → g.simplex t = x) : BasedSimplex x (n+2) where
  simplex :=
    ⟨fun t => if 1/2 ≤ t 0 then f.simplex t else g.simplex t,
      continuous_if_le continuous_const (continuous_coord 0) f.simplex.continuous.continuousOn
        g.simplex.continuous.continuousOn fun t h => by
          rw [hf t h.symm.le,hg t (by
            have h' : t 0 + t 1 ≤ 1 := add_le_one (n := n+1) t
            linarith)]⟩
  boundary_eq t h := by
    change (if 1/2 ≤ t 0 then f.simplex t else g.simplex t) = x
    split_ifs
    exacts [f.boundary_eq t h,g.boundary_eq t h]

theorem juxtapose_class (f g : BasedSimplex x (n+2))
    (hf : ∀ t : Simplex (n+2), t 0 ≤ 1/2 → f.simplex t = x)
    (hg : ∀ t : Simplex (n+2), t 1 ≤ 1/2 → g.simplex t = x) :
    (juxtapose f g hf hg).homotopyClass = f.homotopyClass + g.homotopyClass := by
  let s₀ : C(Simplex (n+3), Simplex (n+2)) := BasedSimplex.Degeneracy.collapse (n := n+2) 0
  let s₁ : C(Simplex (n+3), Simplex (n+2)) := BasedSimplex.Degeneracy.collapse (n := n+2) 1
  have c0 (s : Simplex (n+3)) : s₀ s 1 = s 2 := by
    change OAI.Analysis.FunctionSimplex.stdSimplex.map (Fin.predAbove (0 : Fin (n+3))) s 1 = s 2
    rw [OAI.Analysis.FunctionSimplex.stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_single_of_mem (2 : Fin (n+4)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
      fun k hk hne => absurd ?_ hne
    have h := (Finset.mem_filter.mp hk).2
    induction k using Fin.cases with
    | zero => exact absurd h (by simp)
    | succ k =>
      rw [Fin.predAbove_zero_succ] at h
      rw [h]
      rfl
  have c1 (s : Simplex (n+3)) : s₁ s 0 = s 0 := by
    change OAI.Analysis.FunctionSimplex.stdSimplex.map (Fin.predAbove (1 : Fin (n+3))) s 0 = s 0
    rw [OAI.Analysis.FunctionSimplex.stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_single_of_mem (0 : Fin (n+4)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
      fun k hk hne => absurd ?_ hne
    have h := (Finset.mem_filter.mp hk).2
    by_contra hk0
    have h1 : (1 : Fin (n+4)) ≤ k := by
      rw [Fin.le_def,Fin.val_one]
      exact Nat.one_le_iff_ne_zero.mpr fun h => hk0 (Fin.ext h)
    have e : (1 : Fin (n+3)).predAbove (1 : Fin (n+4)) = 1 := rfl
    have hm := Fin.predAbove_right_monotone (1 : Fin (n+3)) h1
    rw [h,e,Fin.le_def,Fin.val_one,Fin.val_zero] at hm
    omega
  have hagree (s : Simplex (n+3)) (h : s 0 = 1/2) : f.simplex (s₁ s) = g.simplex (s₀ s) := by
    rw [hf _ (by rw [c1,h]),hg _ ?_]
    rw [c0]
    have h2 : s 0 + s 2 ≤ 1 := by
      rw [← OAI.Analysis.FunctionSimplex.stdSimplex.sum_eq_one s,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
      have := OAI.Analysis.FunctionSimplex.stdSimplex.zero_le s 1
      have := Finset.sum_nonneg fun (i : Fin (n+1)) (_ : i ∈ Finset.univ) =>
        OAI.Analysis.FunctionSimplex.stdSimplex.zero_le s i.succ.succ.succ
      change s 0 + s 2 ≤ s 0 + (s 1 + (s 2 + ∑ i : Fin (n+1), s i.succ.succ.succ))
      linarith
    linarith
  let a : C(Simplex (n+3), X) :=
    ⟨fun s => if 1/2 ≤ s 0 then f.simplex (s₁ s) else g.simplex (s₀ s),
      continuous_if_le continuous_const (continuous_coord 0)
        (f.simplex.comp s₁).continuous.continuousOn (g.simplex.comp s₀).continuous.continuousOn
        fun s h => hagree s h.symm⟩
  have ha (s : Simplex (n+3)) : a s = if 1/2 ≤ s 0 then f.simplex (s₁ s) else g.simplex (s₀ s) := rfl
  let v : Fin (n+4) → BasedSimplex x (n+2) := fun j =>
    if j = 0 then g else if j = 1 then juxtapose f g hf hg else if j = 2 then f
    else BasedSimplex.const x (n+2)
  have face : ∀ j, a.comp (facet j) = (v j).simplex := by
    intro j
    refine ContinuousMap.ext fun t => ?_
    rw [ContinuousMap.comp_apply,ha]
    by_cases h0 : j = 0
    · subst h0
      have e : s₀ (facet 0 t) = t := DFunLike.congr_fun
        (BasedSimplex.Degeneracy.collapse_facet_left (n := n+2) 0) t
      rw [ite_eq_right (by rw [SimplexCone.facet_apply_self]; norm_num),e]
      rfl
    have hz : facet j t 0 = t 0 := by
      have := SimplexCone.facet_apply_succAbove j t 0
      rwa [Fin.succAbove_ne_zero_zero h0] at this
    by_cases h1 : j = 1
    · subst h1
      have e0 : s₀ (facet 1 t) = t := DFunLike.congr_fun
        (BasedSimplex.Degeneracy.collapse_facet_right (n := n+2) 0) t
      have e1 : s₁ (facet 1 t) = t := DFunLike.congr_fun
        (BasedSimplex.Degeneracy.collapse_facet_left (n := n+2) 1) t
      rw [hz,e0,e1]
      rfl
    by_cases h2 : j = 2
    · subst h2
      have e1 : s₁ (facet 2 t) = t := DFunLike.congr_fun
        (BasedSimplex.Degeneracy.collapse_facet_right (n := n+2) 1) t
      have hv : (v 2).simplex t = f.simplex t := rfl
      rw [hz,e1,hv]
      split_ifs with h
      · rfl
      have hs : s₀ (facet 2 t) 1 = 0 := by
        rw [c0,SimplexCone.facet_apply_self]
      rw [hg _ (by rw [hs]; norm_num),hf _ (by linarith)]
    have hv : (v j).simplex t = x := by
      simp only [v,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
      rfl
    rw [hv]
    split_ifs
    · exact f.boundary_eq _ (BasedSimplex.Degeneracy.collapse_mem_boundary (n := n+2) 1 j h1 h2 t)
    · exact g.boundary_eq _ (BasedSimplex.Degeneracy.collapse_mem_boundary (n := n+2) 0 j h0 h1 t)
  have h := BasedSimplex.alternating_sum_eq_zero x (n+2) (by omega) v ⟨a,face⟩
  have hc : (BasedSimplex.const x (n+2)).homotopyClass = 0 := rfl
  have hrest : ∑ i : Fin (n+1), (-1:ℤ)^(i.succ.succ.succ).val •
      (v i.succ.succ.succ).homotopyClass = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : (i.succ.succ.succ : Fin (n+4)) ≠ 0 := Fin.succ_ne_zero _
    have h1 : (i.succ.succ.succ : Fin (n+4)) ≠ 1 := fun e => by
      have h := congrArg Fin.val e
      rw [Fin.val_succ,Fin.val_succ,Fin.val_succ,Fin.val_one] at h
      omega
    have h2 : (i.succ.succ.succ : Fin (n+4)) ≠ 2 := fun e => by
      have h := congrArg Fin.val e
      rw [Fin.val_succ,Fin.val_succ,Fin.val_succ,Fin.val_two] at h
      omega
    have hv : v i.succ.succ.succ = BasedSimplex.const x (n+2) := by
      simp only [v,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    rw [hv,hc,smul_zero]
  change ∑ i : Fin (n+4), (-1:ℤ)^i.val • (v i).homotopyClass = 0 at h
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at h
  have v0 : v 0 = g := rfl
  have v1 : v (Fin.succ 0) = juxtapose f g hf hg := rfl
  have v2 : v (Fin.succ (Fin.succ 0)) = f := rfl
  rw [hrest,v0,v1,v2] at h
  simp only [Fin.val_zero,Fin.val_succ,pow_zero,one_smul,zero_add,pow_one,neg_one_smul,add_zero] at h
  rw [show (1+1 : ℕ) = 2 from rfl,neg_one_sq,one_smul] at h
  rw [← sub_eq_zero,← neg_eq_zero,← h]
  abel

def sphereMultiple (f : BasedSimplex x (n+2)) : ℕ → BasedSimplex x (n+2)
  | 0 => BasedSimplex.const x (n+2)
  | k+1 => juxtapose (compress 0 (sphereMultiple f k)) (compress 1 f)
      (compress_of_le 0 _) (compress_of_le 1 f)

theorem sphereMultiple_class (f : BasedSimplex x (n+2)) (k : ℕ) :
    (sphereMultiple f k).homotopyClass = k • f.homotopyClass := by
  induction k with
  | zero =>
    rw [zero_nsmul]
    rfl
  | succ k ih =>
    rw [sphereMultiple,juxtapose_class,compress_class,compress_class,ih,succ_nsmul]

theorem sphereMultiple_nullhomotopic (f : BasedSimplex x (n+2)) {k : ℤ} (hk : k ≠ 0)
    (h : k • f.homotopyClass = 0) :
    ∃ m : ℕ, 0 < m ∧ (sphereMultiple f m).simplex.HomotopicRel
      (ContinuousMap.const _ x) (SimplexBoundary.boundary (n+2)) := by
  refine ⟨k.natAbs,Int.natAbs_pos.mpr hk,?_⟩
  refine BasedSimplex.homotopyClass_eq_iff.mp
    (show (sphereMultiple f k.natAbs).homotopyClass =
      (BasedSimplex.const x (n+2)).homotopyClass from ?_)
  rw [sphereMultiple_class]
  change k.natAbs • f.homotopyClass = 0
  rcases Int.natAbs_eq k with e | e
  · rw [e,natCast_zsmul] at h
    exact h
  · rw [e,neg_zsmul,neg_eq_zero,natCast_zsmul] at h
    exact h

end Novikov
