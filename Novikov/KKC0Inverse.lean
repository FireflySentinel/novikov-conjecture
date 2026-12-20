module

public import Novikov.KKCompactInverseGlue
public import Novikov.VanishingC0

@[expose] public section

noncomputable section

open Bost Filter Topology Set WithLp Bost.Analytic
open scoped ZeroAtInfty Classical

namespace Novikov.KK

variable {G A Y : Type*} [Group G] [NonUnitalCStarAlgebra A]
  [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

local notation "P" => CrossedProduct (c0Action (X:=Y) α)
local notation "Q" => CrossedProduct (c0Action (X:=OnePoint Y) α)
local notation "F" => CrossedProduct α
local notation "U" => BanachUnitization ℂ P
local notation "V" => BanachUnitization ℂ Q

def c0Compactify (a : C₀(Y,A)) : C₀(OnePoint Y,A) :=
  ⟨(Cut.c0ToOnePointVanishing a).val,by rw [cocompact_eq_bot]; exact tendsto_bot⟩

omit [LocallyCompactSpace Y] in
@[simp] theorem c0Compactify_coe (a : C₀(Y,A)) (t : Y) : c0Compactify a (t:OnePoint Y)=a t := rfl

omit [LocallyCompactSpace Y] in
@[simp] theorem c0Compactify_infty (a : C₀(Y,A)) : c0Compactify a (OnePoint.infty : OnePoint Y)=0 := rfl

def c0CompactifyHom : C₀(Y,A) →⋆ₙₐ[ℂ] C₀(OnePoint Y,A) where
  toFun := c0Compactify
  map_zero' := by ext t; cases t using OnePoint.rec <;> rfl
  map_add' _ _ := by ext t; cases t using OnePoint.rec <;> simp
  map_mul' _ _ := by ext t; cases t using OnePoint.rec <;> simp
  map_smul' _ _ := by ext t; cases t using OnePoint.rec <;> simp
  map_star' _ := by ext t; cases t using OnePoint.rec <;> simp

omit [LocallyCompactSpace Y] in
theorem c0Compactify_norm_le (a : C₀(Y,A)) : ‖c0Compactify a‖ ≤ ‖a‖ := by
  apply (BoundedContinuousFunction.norm_le (f:=(c0Compactify a).toBCF) (norm_nonneg a)).2
  intro t
  cases t using OnePoint.rec
  · change ‖(0:A)‖≤‖a‖
    simp
  · exact a.toBCF.norm_coe_le_norm _

def crossedC0Compactify : P →⋆ₙₐ[ℂ] Q :=
  CrossedProduct.mapStarCoefficients c0CompactifyHom c0Compactify_norm_le (fun g f=>by
    apply ZeroAtInftyContinuousMap.ext
    intro t
    cases t using OnePoint.rec
    · change c0Compactify (coefficientC0 α g f) OnePoint.infty=α g (c0Compactify f OnePoint.infty)
      simp
    · rfl)

omit [LocallyCompactSpace Y] in
@[simp] theorem crossedC0Compactify_coe (a : P) (g : G) (t : Y) :
    crossedC0Compactify α a g (t:OnePoint Y)=a g t := rfl

omit [LocallyCompactSpace Y] in
@[simp] theorem crossedC0Compactify_infty (a : P) (g : G) :
    crossedC0Compactify α a g (OnePoint.infty : OnePoint Y)=0 := rfl

omit [LocallyCompactSpace Y] in
theorem crossedC0Compactify_injective : Function.Injective (crossedC0Compactify (Y:=Y) α) := by
  intro a b h
  apply CrossedProduct.ext
  intro g
  apply ZeroAtInftyContinuousMap.ext
  intro t
  exact congrArg (fun q : Q=>q g (t:OnePoint Y)) h

def compactifiedUnitized : U →ₐ[ℂ] V :=
  unitizedComparison (crossedC0Compactify (Y:=Y) α).toNonUnitalAlgHom

omit [LocallyCompactSpace Y] in
theorem compactifiedUnitized_injective : Function.Injective (compactifiedUnitized (Y:=Y) α) := by
  intro a b he
  have he' := congrArg ofLp he
  rw [compactifiedUnitized,unitizedComparison_apply,unitizedComparison_apply] at he'
  apply ofLp_injective 1
  apply Unitization.ext
  · exact congrArg (fun x : Unitization ℂ Q=>x.fst) he'
  · exact crossedC0Compactify_injective α (congrArg (fun x : Unitization ℂ Q=>x.snd) he')

def c0Descend (a : C₀(OnePoint Y,A)) (ha : a (OnePoint.infty : OnePoint Y)=0) : C₀(Y,A) :=
  Cut.onePointVanishingToC0 ⟨a.toContinuousMap,fun t ht=>by
    have h : t=OnePoint.infty := ht
    subst t; exact ha⟩

omit [LocallyCompactSpace Y] in
theorem c0Descend_norm_le (a : C₀(OnePoint Y,A)) (ha : a (OnePoint.infty : OnePoint Y)=0) :
    ‖c0Descend a ha‖≤‖a‖ := by
  apply (BoundedContinuousFunction.norm_le (f:=(c0Descend a ha).toBCF) (norm_nonneg a)).2
  intro t
  exact a.toBCF.norm_coe_le_norm _

def crossedC0Descend (a : Q) (ha : ∀ g,a g (OnePoint.infty : OnePoint Y)=0) : P :=
  CrossedProduct.mk (fun g=>c0Descend (a g) (ha g))
    (a.summable_norm.of_nonneg_of_le (fun _=>norm_nonneg _) (fun g=>c0Descend_norm_le (a g) (ha g)))

omit [LocallyCompactSpace Y] in
theorem crossedC0Compactify_descend (a : Q) (ha : ∀ g,a g (OnePoint.infty : OnePoint Y)=0) :
    crossedC0Compactify α (crossedC0Descend α a ha)=a := by
  apply CrossedProduct.ext
  intro g
  apply ZeroAtInftyContinuousMap.ext
  intro t
  cases t using OnePoint.rec
  · rw [crossedC0Compactify_infty,ha]
  · rfl

end Novikov.KK

namespace Novikov.KK

variable {G A Y : Type*} [Group G] [NonUnitalCStarAlgebra A]
  [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

local notation "P" => CrossedProduct (c0Action (X:=Y) α)
local notation "Q" => CrossedProduct (c0Action (X:=OnePoint Y) α)
local notation "F" => CrossedProduct α
local notation "U" => BanachUnitization ℂ P
local notation "V" => BanachUnitization ℂ Q
local notation "W" => BanachUnitization ℂ F

omit [LocallyCompactSpace Y] in
theorem compactifiedUnitized_eval_coe (a : U) (t : Y) :
    compactEvalUnitized α (t:OnePoint Y) (compactifiedUnitized α a)=
      unitizedComparison (crossedC0Eval α t).toNonUnitalAlgHom a := by
  apply ofLp_injective 1
  rw [compactEvalUnitized,compactifiedUnitized,unitizedComparison_apply,unitizedComparison_apply,unitizedComparison_apply]
  apply Unitization.ext
  · rfl
  · apply CrossedProduct.ext
    intro g
    rfl

omit [LocallyCompactSpace Y] in
theorem compactifiedUnitized_eval_infty (a : U) :
    compactEvalUnitized α (OnePoint.infty : OnePoint Y) (compactifiedUnitized α a)=Bost.Analytic.scalarSection ℂ (ofLp a).fst := by
  apply ofLp_injective 1
  rw [compactEvalUnitized,compactifiedUnitized,unitizedComparison_apply,unitizedComparison_apply]
  apply Unitization.ext
  · rfl
  · apply CrossedProduct.ext
    intro g
    rfl

theorem crossedC0Comparison_inverseClosed (a : U)
    (ha : IsUnit (unitizedComparison (crossedC0Comparison α).toNonUnitalAlgHom a)) : IsUnit a := by
  have hfiber (t : OnePoint Y) : IsUnit (compactEvalUnitized α t (compactifiedUnitized α a)) := by
    cases t using OnePoint.rec
    · rw [compactifiedUnitized_eval_infty]
      have he := ha.map (scalarQuotient ℂ (I:=C₀(Y,F)))
      change IsUnit ((ofLp (unitizedComparison (crossedC0Comparison α).toNonUnitalAlgHom a)).fst) at he
      rw [unitizedComparison_apply] at he
      exact he.map (Bost.Analytic.scalarSection ℂ (I:=F))
    · rename_i t
      rw [compactifiedUnitized_eval_coe]
      let ev : C₀(Y,F) →ₙₐ[ℂ] F :=
        { toFun f := f t
          map_zero' := rfl
          map_add' _ _ := rfl
          map_mul' _ _ := rfl
          map_smul' _ _ := rfl }
      have ht := ha.map (unitizedComparison ev)
      have he : unitizedComparison ev (unitizedComparison (crossedC0Comparison α).toNonUnitalAlgHom a)=
          unitizedComparison (crossedC0Eval α t).toNonUnitalAlgHom a := by
        apply ofLp_injective 1
        simp only [unitizedComparison_apply]
        rfl
      exact he ▸ ht
  obtain ⟨b,hbR,hbL⟩ := isUnit_iff_exists.mp (compactUnitized_isUnit_of_fibers α _ hfiber)
  let c := (ofLp b).fst
  let d := (ofLp a).fst
  have hcd : d*c=1 := by
    have he := congrArg (scalarQuotient ℂ (I:=Q)) hbR
    rw [map_mul,map_one,scalarQuotient_apply,scalarQuotient_apply,compactifiedUnitized,unitizedComparison_apply] at he
    exact he
  let E : V →ₐ[ℂ] W := compactEvalUnitized α (OnePoint.infty : OnePoint Y)
  have hbInf : E b=Bost.Analytic.scalarSection ℂ c := by
    have he := congrArg E hbR
    rw [map_mul,map_one,show E (compactifiedUnitized α a)=Bost.Analytic.scalarSection ℂ d from compactifiedUnitized_eval_infty α a] at he
    have hInv : (Bost.Analytic.scalarSection ℂ (I:=F)) c*Bost.Analytic.scalarSection ℂ d=1 := by
      rw [← map_mul,mul_comm c d,hcd,map_one]
    calc
      E b = (Bost.Analytic.scalarSection ℂ c*Bost.Analytic.scalarSection ℂ d)*E b := by rw [hInv,one_mul]
      _ = Bost.Analytic.scalarSection ℂ c*(Bost.Analytic.scalarSection ℂ d*E b) := by rw [mul_assoc]
      _ = Bost.Analytic.scalarSection ℂ c := by rw [he,mul_one]
  have hz (g : G) : (ofLp b).snd g (OnePoint.infty : OnePoint Y)=0 := by
    have he := congrArg (fun z : W=>(ofLp z).snd g) hbInf
    simp only [E,compactEvalUnitized,unitizedComparison_apply] at he
    change (ofLp b).snd g (OnePoint.infty : OnePoint Y)=0 at he
    exact he
  let b₀ : U := toLp 1 ⟨c,crossedC0Descend α (ofLp b).snd hz⟩
  have hcomp : compactifiedUnitized α b₀=b := by
    apply ofLp_injective 1
    rw [compactifiedUnitized,unitizedComparison_apply]
    exact Unitization.ext rfl (crossedC0Compactify_descend α (ofLp b).snd hz)
  refine isUnit_iff_exists.mpr ⟨b₀,?_,?_⟩
  · apply compactifiedUnitized_injective α
    rw [map_mul,map_one,hcomp]
    exact hbR
  · apply compactifiedUnitized_injective α
    rw [map_mul,map_one,hcomp]
    exact hbL

end Novikov.KK
