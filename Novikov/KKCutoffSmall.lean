module

public import Novikov.KKCompactLocalization

@[expose] public section

noncomputable section

open Bost Filter Topology Set WithLp
open scoped ZeroAtInfty Classical

namespace Novikov.KK

variable {G A X : Type*} [Group G] [NonUnitalCStarAlgebra A]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [LocallyCompactSpace X]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

local notation "P" => CrossedProduct (c0Action (X:=X) α)
local notation "F" => CrossedProduct α

theorem exists_small_compactCutoff (a : P) (t : X) (ha : crossedC0Eval α t a=0)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (U : Set X) (φ : C(X,ℂ)), IsOpen U ∧ t∈U ∧ (∀ x∈U,φ x=1) ∧ ‖compactCutoffCrossed α φ a‖<ε := by
  obtain ⟨s,hs⟩ := (Metric.tendsto_nhds.mp (finiteTruncation_tendsto (c0Action (X:=X) α) a) (ε/2) (half_pos hε)).exists
  have hs' : ‖finiteTruncation (c0Action (X:=X) α) s a-a‖<ε/2 := by simpa [dist_eq_norm] using hs
  let η := ε/(2*((s.card:ℝ)+1))
  have hη : 0<η := by positivity
  let V := ⋂ (g : G) (_ : g∈s), {x : X | ‖a g x‖ < η}
  have hV : IsOpen V := isOpen_biInter_finset fun g _ => isOpen_lt (a g).continuous.norm continuous_const
  have ht : t∈V := by
    simp only [V,Set.mem_iInter,Set.mem_ofPred_eq]
    intro g _
    have he := congrArg (fun b : F=>b g) ha
    change a g t=0 at he
    rw [he,norm_zero]; exact hη
  obtain ⟨K,hK,htK,hKV⟩ := exists_compact_subset hV ht
  obtain ⟨f,hf,_,hsupp,hbound⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  let φ : C(X,ℂ) := ⟨fun x=>(f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have hφ1 (x : X) (hx : x∈interior K) : φ x=1 := by
    change (f x:ℂ)=1
    rw [show f x=1 from hf (interior_subset hx),Complex.ofReal_one]
  have hφnorm (x : X) : ‖φ x‖≤1 := by
    change ‖(f x:ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hbound x).1]
    exact (hbound x).2
  have hφ0 (x : X) (hx : x∉V) : φ x=0 := by
    have hz : f x=0 := by
      by_contra! hne
      exact hx (hsupp (subset_tsupport _ hne))
    simp [φ,hz]
  have hφ : ‖φ‖≤1 := (ContinuousMap.norm_le _ zero_le_one).mpr hφnorm
  have hcoeff (g : G) (hg : g∈s) : ‖compactCutoffCoefficient φ (a g)‖≤η := by
    apply (BoundedContinuousFunction.norm_le (f:=(compactCutoffCoefficient φ (a g)).toBCF) hη.le).mpr
    intro x
    change ‖φ x • a g x‖≤η
    rw [norm_smul]
    by_cases hx : x∈V
    · have he : ‖a g x‖<η := (Set.mem_iInter.mp (Set.mem_iInter.mp hx g) hg)
      exact (mul_le_mul_of_nonneg_right (hφnorm x) (norm_nonneg _)).trans (by simpa using he.le)
    · rw [hφ0 x hx,norm_zero,zero_mul]
      exact hη.le
  let b := finiteTruncation (c0Action (X:=X) α) s a
  have hb : ‖compactCutoffCrossed α φ b‖ ≤ (s.card:ℝ)*η := by
    rw [show b = ∑ g∈s,CrossedProduct.single g (a g) from finiteTruncation_apply _ _ _,map_sum]
    refine (norm_sum_le _ _).trans ?_
    simp only [compactCutoffCrossed_single,CrossedProduct.norm_single]
    exact (Finset.sum_le_sum hcoeff).trans_eq (by simp)
  have hdiff : ‖compactCutoffCrossed α φ (a-b)‖<ε/2 := by
    have h : ‖a-b‖<ε/2 := by rw [norm_sub_rev]; exact hs'
    exact ((compactCutoffCrossed_norm_le α φ (a-b)).trans
      ((mul_le_mul_of_nonneg_right hφ (norm_nonneg _)).trans_eq (one_mul _))).trans_lt h
  refine ⟨interior K,φ,isOpen_interior,htK,hφ1,?_⟩
  calc
    ‖compactCutoffCrossed α φ a‖ = ‖compactCutoffCrossed α φ (a-b)+compactCutoffCrossed α φ b‖ := by rw [← map_add,sub_add_cancel]
    _ ≤ ‖compactCutoffCrossed α φ (a-b)‖+‖compactCutoffCrossed α φ b‖ := norm_add_le _ _
    _ < ε := by
      have he : (s.card:ℝ)*η≤ε/2 := by
        dsimp [η]
        have hd : 0 < 2*((s.card:ℝ)+1) := by positivity
        rw [← mul_div_assoc,div_le_iff₀ hd]
        nlinarith
      linarith

end Novikov.KK
