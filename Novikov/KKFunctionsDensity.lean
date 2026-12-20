module

public import Novikov.KKFunctions

@[expose] public section

noncomputable section

open Bost Filter Topology Set
open scoped ZeroAtInfty Classical

namespace Novikov.KK

variable {G A X : Type*} [Group G] [NonUnitalCStarAlgebra A] [TopologicalSpace X]
  (α : IsometricAction ℂ G A)

def finiteTruncation (s : Finset G) : CrossedProduct α →L[ℂ] CrossedProduct α :=
  ∑ g∈s,(CrossedProduct.singleₗ (α:=α) g).toContinuousLinearMap.comp (CrossedProduct.eval g)

@[simp] theorem finiteTruncation_apply (s : Finset G) (a : CrossedProduct α) :
    finiteTruncation α s a = ∑ g∈s,CrossedProduct.single g (a g) := by
  simp [finiteTruncation]

theorem finiteTruncation_norm_le (s : Finset G) (a : CrossedProduct α) :
    ‖finiteTruncation α s a‖ ≤ ‖a‖ := by
  rw [finiteTruncation_apply]
  calc
    ‖∑ g∈s,CrossedProduct.single (α:=α) g (a g)‖ ≤ ∑ g∈s,‖CrossedProduct.single (α:=α) g (a g)‖ := norm_sum_le _ _
    _ = ∑ g∈s,‖a g‖ := by simp only [CrossedProduct.norm_single]
    _ ≤ ‖a‖ := by
      rw [CrossedProduct.norm_eq_tsum]
      exact a.summable_norm.sum_le_tsum s (fun _ _=>norm_nonneg _)

theorem finiteTruncation_tendsto (a : CrossedProduct α) :
    Tendsto (fun s=>finiteTruncation α s a) atTop (𝓝 a) := by
  have h := CrossedProduct.hasSum_single a
  rw [HasSum,SummationFilter.unconditional_filter] at h
  simpa only [finiteTruncation_apply] using h

theorem finiteTruncation_uniform (K : Set (CrossedProduct α)) (hK : IsCompact K)
    {ε : ℝ} (hε : 0<ε) : ∃ s : Finset G, ∀ a∈K, ‖finiteTruncation α s a-a‖ < ε := by
  let U : K → Set (CrossedProduct α) := fun a=>Metric.ball a.val (ε/3)
  have hU (a : K) : IsOpen (U a) := Metric.isOpen_ball
  have hcover : K ⊆ ⋃ a : K,U a := fun a ha=>mem_iUnion.mpr ⟨⟨a,ha⟩,Metric.mem_ball_self (by positivity)⟩
  obtain ⟨d,hd⟩ := hK.elim_finite_subcover U hU hcover
  have ht (a : K) : ∃ s : Finset G, ∀ t≥s, ‖finiteTruncation α t a.val-a.val‖ < ε/3 := by
    have he := Metric.tendsto_nhds.mp (finiteTruncation_tendsto α a.val) (ε/3) (by positivity)
    exact eventually_atTop.mp (he.mono fun t ht=>by simpa only [dist_eq_norm] using ht)
  choose s hs using ht
  let t := d.biUnion s
  refine ⟨t,fun a ha=>?_⟩
  obtain ⟨y,hy,hay⟩ := mem_iUnion₂.mp (hd ha)
  have h₀ : ‖a-y.val‖ < ε/3 := by
    simpa only [U,Metric.mem_ball,dist_eq_norm] using hay
  have h₁ := hs y t (Finset.subset_biUnion_of_mem s hy)
  have h₂ : ‖finiteTruncation α t (a-y.val)‖ < ε/3 :=
    (finiteTruncation_norm_le α t _).trans_lt h₀
  calc
    ‖finiteTruncation α t a-a‖ =
        ‖finiteTruncation α t (a-y.val)+(finiteTruncation α t y.val-y.val)-(a-y.val)‖ := by
      congr 1
      rw [map_sub]
      abel
    _ ≤ ‖finiteTruncation α t (a-y.val)‖+‖finiteTruncation α t y.val-y.val‖+‖a-y.val‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith

variable [α.PreservesStar]

def projectedCoefficient (f : C₀(X,CrossedProduct α)) (g : G) : C₀(X,A) where
  toFun x := f x g
  continuous_toFun := (CrossedProduct.continuous_eval g).comp f.continuous
  zero_at_infty' := by
    have h := ((CrossedProduct.eval (α:=α) g).continuous.tendsto 0).comp (zero_at_infty f)
    simpa only [map_zero,Function.comp_def,CrossedProduct.eval_apply] using h

def liftTruncation (f : C₀(X,CrossedProduct α)) (s : Finset G) :
    CrossedProduct (c0Action (X:=X) α) :=
  ∑ g∈s,CrossedProduct.single g (projectedCoefficient α f g)

theorem comparison_liftTruncation (f : C₀(X,CrossedProduct α)) (s : Finset G) (x : X) :
    crossedC0Comparison α (liftTruncation α f s) x=finiteTruncation α s (f x) := by
  change crossedC0Eval α x (liftTruncation α f s)=_
  rw [liftTruncation,finiteTruncation_apply,map_sum]
  apply Finset.sum_congr rfl
  intro g _
  apply CrossedProduct.ext
  intro k
  by_cases h : k=g
  · subst k; simp [projectedCoefficient]
  · simp only [crossedC0Eval_apply,CrossedProduct.single_apply_of_ne h,ZeroAtInftyContinuousMap.zero_apply]

theorem crossedC0Comparison_injective : Function.Injective (crossedC0Comparison (X:=X) α) := by
  intro a b h
  apply CrossedProduct.ext
  intro g
  apply ZeroAtInftyContinuousMap.ext
  intro x
  exact congrArg (fun f : C₀(X,CrossedProduct α)=>f x g) h

theorem crossedC0Comparison_dense : Dense (Set.range (crossedC0Comparison (X:=X) α)) := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let K := insert 0 (Set.range f)
  have hK : IsCompact K := (zero_at_infty f).isCompact_insert_range_of_cocompact f.continuous
  obtain ⟨s,hs⟩ := finiteTruncation_uniform α K hK (show 0<ε/2 by positivity)
  refine ⟨crossedC0Comparison α (liftTruncation α f s),Set.mem_range_self _,?_⟩
  rw [dist_eq_norm,norm_sub_rev]
  have hn : ‖crossedC0Comparison α (liftTruncation α f s)-f‖ ≤ ε/2 := by
    apply (BoundedContinuousFunction.norm_le (f:=(crossedC0Comparison α (liftTruncation α f s)-f).toBCF)
      (by positivity)).mpr
    intro x
    change ‖crossedC0Comparison α (liftTruncation α f s) x-f x‖≤ε/2
    rw [comparison_liftTruncation]
    exact (hs (f x) (Set.mem_insert_of_mem _ (Set.mem_range_self x))).le
  exact hn.trans_lt (by linarith)

end Novikov.KK
