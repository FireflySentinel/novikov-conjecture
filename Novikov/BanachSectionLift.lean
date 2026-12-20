module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

noncomputable section

open Set Filter Function
open scoped Classical Topology BigOperators ZeroAtInfty

namespace Novikov.Banach

section ApproximateLift

variable {X E F : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [CompactSpace X] [T2Space X] in
theorem partitionLift_norm {J : Type*} [Fintype J] (ρ : PartitionOfUnity J X) (a : J → E) {C : ℝ}
    (ha : ∀ j, ‖a j‖ ≤ C) (x : X) : ‖∑ j, ρ j x • a j‖ ≤ C := by
  have hs : ∑ j, ρ j x=1 := ρ.sum_finsupport' (mem_univ x) (Finset.subset_univ _)
  calc
    _ ≤ ∑ j, ‖ρ j x • a j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ρ j x*C := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ρ.nonneg j x)]
      exact mul_le_mul_of_nonneg_left (ha j) (ρ.nonneg j x)
    _ = C := by rw [← Finset.sum_mul,hs,one_mul]

omit [CompactSpace X] [T2Space X] in
theorem partitionLift_error {J : Type*} [Fintype J] (ρ : PartitionOfUnity J X) (b : J → F)
    (v : C(X,F)) {δ : ℝ} (hρ : ρ.IsSubordinate (fun j => {x | dist (v x) (b j)<δ})) (x : X) :
    ‖(∑ j, ρ j x • b j)-v x‖ ≤ δ := by
  have hs : ∑ j, ρ j x=1 := ρ.sum_finsupport' (mem_univ x) (Finset.subset_univ _)
  have he : (∑ j, ρ j x • b j)-v x=∑ j, ρ j x • (b j-v x) := by
    rw [Finset.sum_congr rfl (fun j _ => smul_sub _ _ _), Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
  rw [he]
  calc
    _ ≤ ∑ j, ‖ρ j x • (b j-v x)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ρ j x*δ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ρ.nonneg j x)]
      by_cases hz : ρ j x=0
      · simp [hz]
      · have hd : dist (v x) (b j)<δ := hρ j (subset_closure hz)
        exact mul_le_mul_of_nonneg_left (by simpa only [← dist_eq_norm,dist_comm] using hd.le) (ρ.nonneg j x)
    _=δ := by rw [← Finset.sum_mul,hs,one_mul]

theorem compactSection_approximateLift (f : E →L[ℝ] F) {C : ℝ} (hC : 0<C)
    (hf : ∀ y, ∃ x, f x=y ∧ ‖x‖ ≤ C*‖y‖) (v : C(X,F)) :
    ∃ w : C(X,E), ‖w‖ ≤ C*‖v‖ ∧ ‖v-ContinuousLinearMap.compLeftContinuous ℝ X f w‖ ≤ (1/2)*‖v‖ := by
  by_cases hv : v=0
  · exact ⟨0,by simp [hv],by simp [hv]⟩
  let δ := (1/2)*‖v‖
  have hδ : 0<δ := mul_pos (by norm_num) (norm_pos_iff.mpr hv)
  choose a ha hanorm using fun x : X => hf (v x)
  let U (j : X) := {x | dist (v x) (v j)<δ}
  have hOpen (j : X) : IsOpen (U j) := isOpen_lt (v.continuous.dist continuous_const) continuous_const
  have hCover : univ ⊆ ⋃ j,U j := fun x _ => mem_iUnion.mpr ⟨x,by change dist (v x) (v x)<δ; rwa [dist_self]⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U hOpen hCover
  have hTc : univ ⊆ ⋃ j:T,U j := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hT hx)
    obtain ⟨hj,hj'⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hj'⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun j:T => U j) (fun j => hOpen j) hTc
  let w : C(X,E) := ⟨fun x => ∑ j:T, ρ j x • a j,continuous_finsetSum _ (fun j _ => (ρ j).continuous.smul continuous_const)⟩
  refine ⟨w,(ContinuousMap.norm_le _ (mul_nonneg hC.le (norm_nonneg v))).mpr (fun x => ?_),?_⟩
  · exact partitionLift_norm ρ (fun j:T => a j) (fun j => (hanorm j).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm v j) hC.le)) x
  · apply (ContinuousMap.norm_le _ hδ.le).mpr
    intro x
    change ‖v x-f (∑ j:T, ρ j x • a j)‖ ≤ δ
    rw [map_sum,Finset.sum_congr rfl (fun j _ => by rw [map_smul,ha]),norm_sub_rev]
    exact partitionLift_error ρ (fun j:T => v j) v hρ x

end ApproximateLift

section ExactLift

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem surjective_of_controlledApproximation (f : E →L[ℝ] F) {C : ℝ} (hC : 0<C)
    (h : ∀ y, ∃ x, ‖x‖ ≤ C*‖y‖ ∧ ‖y-f x‖ ≤ (1/2)*‖y‖) : Function.Surjective f := by
  choose g hg hnorm using h
  let r (y : F) := y-f (g y)
  intro y
  have hr : ∀ n : ℕ, ‖r^[n] y‖ ≤ (1/2)^n*‖y‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      exact (hnorm _).trans (by rw [pow_succ',mul_assoc]; gcongr)
  let u (n : ℕ) := g (r^[n] y)
  have hu : ∀ n, ‖u n‖ ≤ (1/2)^n*(C*‖y‖) := fun n => (hg _).trans (by
    rw [← mul_assoc, mul_comm ((1/2)^n),mul_assoc]
    gcongr
    exact hr n)
  have su : Summable u := (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu
    (Summable.mul_right _ summable_geometric_two)).of_norm
  let z := ∑' n, u n
  refine ⟨z,?_⟩
  have hsum (n : ℕ) : f (∑ i ∈ Finset.range n, u i)=y-r^[n] y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,map_add,ih,iterate_succ_apply']
      change y-r^[n] y+f (u n)=y-(r^[n] y-f (u n))
      abel
  have h₁ : Tendsto (fun n => f (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (f z)) :=
    (f.continuous.tendsto z).comp su.hasSum.tendsto_sum_nat
  simp only [hsum] at h₁
  have h₂ : Tendsto (fun n => y-r^[n] y) atTop (𝓝 (y-0)) := by
    refine tendsto_const_nhds.sub ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hr ?_
    rw [← zero_mul ‖y‖]
    exact (_root_.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul tendsto_const_nhds
  exact (tendsto_nhds_unique h₁ h₂).trans (sub_zero y)

theorem compactSection_surjective {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [CompleteSpace F] (f : E →L[ℝ] F) (hf : Function.Surjective f) : Function.Surjective (ContinuousLinearMap.compLeftContinuous ℝ X f) := by
  obtain ⟨C,hC,h⟩ := f.exists_preimage_norm_le hf
  exact surjective_of_controlledApproximation (ContinuousLinearMap.compLeftContinuous ℝ X f) hC (compactSection_approximateLift f hC h)

theorem compactSection_surjective_relative {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [CompleteSpace F] (f : E →L[ℝ] F) (hf : Function.Surjective f) (t : X) (v : C(X,F)) (a : E) (ha : f a=v t) :
    ∃ w : C(X,E), ContinuousLinearMap.compLeftContinuous ℝ X f w=v ∧ w t=a := by
  obtain ⟨w,hw⟩ := compactSection_surjective f hf v
  let w' : C(X,E) := w+ContinuousMap.const _ (a-w t)
  refine ⟨w',?_,?_⟩
  · ext x
    change f (w x+(a-w t))=v x
    have hx := DFunLike.congr_fun hw x
    have ht := DFunLike.congr_fun hw t
    change f (w x)=v x at hx
    change f (w t)=v t at ht
    rw [map_add,map_sub,hx,ha,ht,sub_self,add_zero]
  · change w t+(a-w t)=a
    abel

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

def zeroAtInfinityPostcompose (f : E →L[ℝ] F) : C₀(Y,E) → C₀(Y,F) := fun v =>
  { toFun := fun y => f (v y)
    continuous_toFun := f.continuous.comp v.continuous
    zero_at_infty' := by
      change Tendsto (f ∘ v.toFun) (cocompact Y) (𝓝 0)
      simpa only [map_zero] using (f.continuous.tendsto 0).comp v.zero_at_infty' }

theorem zeroAtInfinityPostcompose_surjective [CompleteSpace F] (f : E →L[ℝ] F) (hf : Function.Surjective f) :
    Function.Surjective (zeroAtInfinityPostcompose (Y:=Y) f) := by
  intro v
  let V : C(OnePoint Y,F) := OnePoint.continuousMapMk v.toContinuousMap 0 (by
    rw [coclosedCompact_eq_cocompact]
    exact v.zero_at_infty')
  obtain ⟨w,hw,hw₀⟩ := compactSection_surjective_relative f hf OnePoint.infty V 0 (map_zero f)
  let w' : C₀(Y,E) :=
    { toFun := fun y => w (y : OnePoint Y)
      continuous_toFun := w.continuous.comp OnePoint.continuous_coe
      zero_at_infty' := by
        have H := ((OnePoint.continuous_iff w).mp w.continuous).1
        rwa [coclosedCompact_eq_cocompact,hw₀] at H }
  refine ⟨w',?_⟩
  apply ZeroAtInftyContinuousMap.ext
  intro y
  change f (w (y : OnePoint Y))=v y
  exact DFunLike.congr_fun hw (y : OnePoint Y)

end ExactLift

end Novikov.Banach
