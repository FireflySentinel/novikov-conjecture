module

public import Novikov.KKCompactInverse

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

theorem compactUnitized_isUnit_of_fibers (a : U) (ha : ∀ t : X, IsUnit (compactEvalUnitized α t a)) :
    IsUnit a := by
  choose O φ hO ht hφ hUnit using fun t => exists_localUnit_compactLocalize α a t (ha t)
  choose b hbR hbL using fun t => isUnit_iff_exists.mp (hUnit t)
  have hbScalar (t : X) : (ofLp a).fst*(ofLp (b t)).fst=1 := by
    have he := congrArg (scalarQuotient ℂ (I:=P)) (hbR t)
    rw [map_mul,map_one,scalarQuotient_apply,scalarQuotient_apply,compactLocalize_scalar] at he
    exact he
  let t₀ : X := Classical.choice inferInstance
  let lam := (ofLp a).fst
  let c := (ofLp (b t₀)).fst
  have hc : lam*c=1 := hbScalar t₀
  have hlam : lam≠0 := by intro h; rw [h,zero_mul] at hc; exact zero_ne_one hc
  have hc' (t : X) : (ofLp (b t)).fst=c :=
    mul_left_cancel₀ hlam ((hbScalar t).trans hc.symm)
  have hcover : (Set.univ : Set X) ⊆ ⋃ t,O t := fun t _=>mem_iUnion.mpr ⟨t,ht t⟩
  obtain ⟨D,hD⟩ := isCompact_univ.elim_finite_subcover O hO hcover
  let J := {t : X // t∈D}
  have hcover' : (Set.univ : Set X) ⊆ ⋃ j : J,O j := by
    intro t h
    obtain ⟨s,hs,hts⟩ := mem_iUnion₂.mp (hD h)
    exact mem_iUnion.mpr ⟨⟨s,hs⟩,hts⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun j : J=>O j) (fun j=>hO j) hcover'
  let ψ (j : J) : C(X,ℂ) := ⟨fun t=>(ρ j t:ℂ),Complex.continuous_ofReal.comp (ρ j).continuous⟩
  have hsum (t : X) : ∑ j : J,ψ j t=1 := by
    have he : ∑ j : J,ρ j t=1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ t)
    change (∑ j : J,(ρ j t:ℂ))=1
    exact (map_sum (algebraMap ℝ ℂ) (fun j=>ρ j t) Finset.univ).symm.trans
      ((congrArg (algebraMap ℝ ℂ) he).trans (map_one _))
  let v : U := scalarSection ℂ c+includeIdeal ℂ (∑ j : J,compactCutoffCrossed α (ψ j) (ofLp (b j)).snd)
  have hsplit (t : X) (j : J) : compactEvalUnitized α t (b j)=
      scalarSection ℂ c+includeIdeal ℂ (crossedC0Eval α t (ofLp (b j)).snd) := by
    apply ofLp_injective 1
    rw [compactEvalUnitized,unitizedComparison_apply,ofLp_add]
    apply Unitization.ext
    · change (ofLp (b j)).fst=c+0
      rw [hc',add_zero]
    · change crossedC0Eval α t (ofLp (b j)).snd=0+crossedC0Eval α t (ofLp (b j)).snd
      rw [zero_add]
  have hEval (t : X) : compactEvalUnitized α t v=∑ j : J,ψ j t • compactEvalUnitized α t (b j) := by
    have he : compactEvalUnitized α t v=scalarSection ℂ c+
        includeIdeal ℂ (∑ j : J,ψ j t • crossedC0Eval α t (ofLp (b j)).snd) := by
      dsimp only [v]
      rw [map_add]
      have he₁ : compactEvalUnitized α t (scalarSection ℂ c)=scalarSection ℂ c :=
        (compactEvalUnitized α t).commutes c
      rw [he₁,compactEvalUnitized,unitizedComparison_include]
      congr 1
      rw [_root_.map_sum]
      congr 1
    rw [he]
    simp only [hsplit,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,hsum,one_smul]
    congr 1
    simp only [map_smul,map_sum]
  have hlocal (t : X) (j : J) (hj : ψ j t≠0) :
      compactEvalUnitized α t a*compactEvalUnitized α t (b j)=1 ∧
      compactEvalUnitized α t (b j)*compactEvalUnitized α t a=1 := by
    have hj' : ρ j t≠0 := by intro hz; apply hj; change (ρ j t:ℂ)=0; rw [hz,Complex.ofReal_zero]
    have hm : t∈O j := hρ j (subset_tsupport _ (Function.mem_support.mpr hj'))
    have hR := congrArg (compactEvalUnitized α t) (hbR j)
    have hL := congrArg (compactEvalUnitized α t) (hbL j)
    rw [map_mul,map_one,compactLocalize_eval α a j t (φ j) (hφ j t hm)] at hR hL
    exact ⟨hR,hL⟩
  refine isUnit_iff_exists.mpr ⟨v,?_,?_⟩
  · apply compactEvalUnitized_jointlyInjective α
    intro t
    rw [map_mul,map_one,hEval,Finset.mul_sum]
    have hterm (j : J) : compactEvalUnitized α t a*(ψ j t • compactEvalUnitized α t (b j))=ψ j t • (1:W) := by
      rw [mul_smul_comm]
      by_cases hj : ψ j t=0
      · simp [hj]
      · rw [(hlocal t j hj).1]
    simp only [hterm,← Finset.sum_smul,hsum,one_smul]
  · apply compactEvalUnitized_jointlyInjective α
    intro t
    rw [map_mul,map_one,hEval,Finset.sum_mul]
    have hterm (j : J) : (ψ j t • compactEvalUnitized α t (b j))*compactEvalUnitized α t a=ψ j t • (1:W) := by
      rw [smul_mul_assoc]
      by_cases hj : ψ j t=0
      · simp [hj]
      · rw [(hlocal t j hj).2]
    simp only [hterm,← Finset.sum_smul,hsum,one_smul]

theorem compactCrossedComparison_inverseClosed (a : U)
    (ha : IsUnit (unitizedComparison (crossedC0Comparison α).toNonUnitalAlgHom a)) : IsUnit a := by
  apply compactUnitized_isUnit_of_fibers α a
  intro t
  let ev : C₀(X,F) →ₙₐ[ℂ] F :=
    { toFun f := f t
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl
      map_smul' _ _ := rfl }
  have ht := ha.map (unitizedComparison ev)
  have he : unitizedComparison ev (unitizedComparison (crossedC0Comparison α).toNonUnitalAlgHom a)=compactEvalUnitized α t a := by
    apply ofLp_injective 1
    simp only [unitizedComparison_apply,compactEvalUnitized]
    rfl
  exact he ▸ ht

end Novikov.KK
