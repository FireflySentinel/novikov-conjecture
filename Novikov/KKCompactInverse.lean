module

public import Novikov.KKCutoffSmall
public import Bost.Analytic.UnitizedAlgebraMap

@[expose] public section

noncomputable section

open Bost Filter Topology Set WithLp Bost.Analytic
open scoped ZeroAtInfty Classical

namespace Novikov.KK

variable {G A X : Type*} [Group G] [NonUnitalCStarAlgebra A]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [LocallyCompactSpace X] [Nonempty X]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

local notation "P" => CrossedProduct (c0Action (X:=X) α)
local notation "F" => CrossedProduct α
local notation "U" => BanachUnitization ℂ P
local notation "W" => BanachUnitization ℂ F

def compactEvalUnitized (x : X) : U →ₐ[ℂ] W :=
  unitizedComparison (crossedC0Eval α x).toNonUnitalAlgHom

def compactConstUnitized : W →ₐ[ℂ] U :=
  unitizedComparison (compactConstCrossed (X:=X) α).toNonUnitalAlgHom

omit [T2Space X] [LocallyCompactSpace X] [Nonempty X] in
@[simp] theorem compactEvalUnitized_const (x : X) (a : W) :
    compactEvalUnitized α x (compactConstUnitized α a)=a := by
  apply ofLp_injective 1
  rw [compactEvalUnitized,compactConstUnitized,unitizedComparison_apply,unitizedComparison_apply]
  exact Unitization.ext rfl (crossedC0Eval_compactConst α _ x)

omit [CompactSpace X] [T2Space X] [LocallyCompactSpace X] in
theorem compactEvalUnitized_jointlyInjective {a b : U}
    (h : ∀ x : X, compactEvalUnitized α x a=compactEvalUnitized α x b) : a=b := by
  apply ofLp_injective 1
  apply Unitization.ext
  · let t : X := Classical.choice inferInstance
    have he := congrArg (fun z : W=>(ofLp z).fst) (h t)
    simpa only [compactEvalUnitized,unitizedComparison_apply] using he
  · apply CrossedProduct.ext
    intro g
    apply ZeroAtInftyContinuousMap.ext
    intro x
    have he := congrArg (fun z : W=>(ofLp z).snd g) (h x)
    simp only [compactEvalUnitized,unitizedComparison_apply] at he
    exact he

def compactLocalDifference (a : U) (t : X) : P :=
  (ofLp a).snd-compactConstCrossed α (crossedC0Eval α t (ofLp a).snd)

def compactLocalize (a : U) (t : X) (φ : C(X,ℂ)) : U :=
  compactConstUnitized α (compactEvalUnitized α t a)+includeIdeal ℂ (compactCutoffCrossed α φ (compactLocalDifference α a t))

omit [T2Space X] [LocallyCompactSpace X] [Nonempty X] in
theorem compactLocalize_eval (a : U) (t s : X) (φ : C(X,ℂ)) (hφ : φ s=1) :
    compactEvalUnitized α s (compactLocalize α a t φ)=compactEvalUnitized α s a := by
  rw [compactLocalize,map_add,compactEvalUnitized_const]
  apply ofLp_injective 1
  simp only [ofLp_add,compactEvalUnitized,unitizedComparison_apply,includeIdeal_second]
  apply Unitization.ext
  · exact add_zero _
  · change crossedC0Eval α t (ofLp a).snd+
      crossedC0Eval α s (compactCutoffCrossed α φ (compactLocalDifference α a t))=
      crossedC0Eval α s (ofLp a).snd
    rw [crossedC0Eval_compactCutoff,hφ,one_smul,compactLocalDifference,map_sub,crossedC0Eval_compactConst]
    abel

omit [Nonempty X] in
theorem exists_small_compactLocalize (a : U) (t : X) {ε : ℝ} (hε : 0<ε) :
    ∃ (U₀ : Set X) (φ : C(X,ℂ)), IsOpen U₀ ∧ t∈U₀ ∧ (∀ s∈U₀,φ s=1) ∧
      ‖compactLocalize α a t φ-compactConstUnitized α (compactEvalUnitized α t a)‖<ε := by
  have he : crossedC0Eval α t (compactLocalDifference α a t)=0 := by
    simp [compactLocalDifference]
  obtain ⟨U₀,φ,hU,ht,hφ,hsmall⟩ := exists_small_compactCutoff α (compactLocalDifference α a t) t he hε
  refine ⟨U₀,φ,hU,ht,hφ,?_⟩
  rw [compactLocalize,add_sub_cancel_left,includeIdeal_norm]
  exact hsmall

omit [Nonempty X] in
theorem exists_localUnit_compactLocalize (a : U) (t : X) (ha : IsUnit (compactEvalUnitized α t a)) :
    ∃ (U₀ : Set X) (φ : C(X,ℂ)), IsOpen U₀ ∧ t∈U₀ ∧ (∀ s∈U₀,φ s=1) ∧
      IsUnit (compactLocalize α a t φ) := by
  let b : U := compactConstUnitized α (compactEvalUnitized α t a)
  have hb : IsUnit b := ha.map (compactConstUnitized α)
  obtain ⟨ε,hε,hbε⟩ := Metric.isOpen_iff.mp (Units.isOpen (R:=U)) b hb
  obtain ⟨U₀,φ,hU,ht,hφ,hsmall⟩ := exists_small_compactLocalize α a t hε
  refine ⟨U₀,φ,hU,ht,hφ,hbε ?_⟩
  rwa [Metric.mem_ball,dist_eq_norm]

omit [T2Space X] [LocallyCompactSpace X] [Nonempty X] in
theorem compactLocalize_scalar (a : U) (t : X) (φ : C(X,ℂ)) :
    (ofLp (compactLocalize α a t φ)).fst=(ofLp a).fst := by
  change scalarQuotient ℂ (compactLocalize α a t φ)=scalarQuotient ℂ a
  rw [compactLocalize,map_add,scalarQuotient_includeIdeal,add_zero,compactConstUnitized,unitizedComparison_square,compactEvalUnitized,unitizedComparison_square]

end Novikov.KK
