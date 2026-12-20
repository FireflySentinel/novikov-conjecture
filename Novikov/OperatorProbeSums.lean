module

public import Novikov.OperatorTestMul

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Set MeasureTheory Filter Function IntegratedWords
open scoped Classical Topology

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {α : IsometricAction ℂ G A}

local instance instRealOperatorProbeSums : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

omit [Countable G] in
theorem TestForm.eq_of_charts {f g : TestForm G} (h : f.charts=g.charts) : f=g := by
  cases f
  cases g
  cases h
  rfl

structure ProbeSummand (α : IsometricAction ℂ G A) where
  coefficient : CrossedProduct α
  series : AdmissibleSeries
  form : TestForm G
  weight : ℝ

variable {ι : Type*} [Fintype ι] (b : ι → ProbeSummand α)
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (y : ChartTestValue G) (h : G)

def ProbeSummand.integrand (b : ProbeSummand α) (φ : TestForm G → ℝ) :=
  probeValue R τ b.coefficient b.form y h (a := b.series.1) φ

def ProbeSummand.integrated (b : ProbeSummand α) (φ : TestForm G → ℝ) : A :=
  ∫ z, b.integrand R τ y h φ z ∂wordMeasure G b.series.1

def annihilatingProbes : Submodule ℝ (TestForm G → ℝ) where
  carrier := {φ | (∀ i, Integrable ((b i).integrand R τ y h φ) (wordMeasure G (b i).series.1)) ∧
    ∑ i, (b i).weight • (b i).integrated R τ y h φ = 0}
  zero_mem' := by
    have hz (i : ι) : (b i).integrand R τ y h 0 = 0 := by
      funext z
      simp [ProbeSummand.integrand,probeValue]
    simp [ProbeSummand.integrated,hz]
  add_mem' := by
    rintro φ ψ ⟨hφ,hφ'⟩ ⟨hψ,hψ'⟩
    have he (i : ι) : (b i).integrand R τ y h (φ+ψ) =
        (b i).integrand R τ y h φ + (b i).integrand R τ y h ψ := by
      funext z
      exact add_smul _ _ _
    refine ⟨fun i => (he i).symm ▸ (hφ i).add (hψ i),?_⟩
    simp only [ProbeSummand.integrated,he,Pi.add_apply,integral_add (hφ _) (hψ _),smul_add,
      Finset.sum_add_distrib] at hφ' hψ' ⊢
    rw [hφ',hψ',add_zero]
  smul_mem' := by
    rintro r φ ⟨hi,he⟩
    have hs (i : ι) : (b i).integrand R τ y h (r • φ) = r • (b i).integrand R τ y h φ := by
      funext z
      exact mul_smul _ _ _
    refine ⟨fun i => (hs i).symm ▸ (hi i).smul r,?_⟩
    simp only [ProbeSummand.integrated,hs,Pi.smul_apply,integral_smul] at he ⊢
    simp_rw [smul_comm (b _).weight r,← Finset.smul_sum,he,smul_zero]

private def combinedJet (n : ℕ) (l : Fin (n+1)→G) (I : Finset ℤ) (q : List ℤ) (v : Fin n→ℝ)
    (hv : validCutCoordinates v) : A :=
  ∑ i, (b i).weight • jetIntegral R τ (b i).coefficient
    ⟨(b i).form,n,l,v,hv,I⟩ y h (b i).series.1 q v

omit [Countable G] [CompleteSpace A] in
private theorem combinedJet_eq (n : ℕ) (l : Fin (n+1)→G) (I : Finset ℤ) (q : List ℤ) (v w : Fin n→ℝ)
    (hv : validCutCoordinates v) (hw : validCutCoordinates w) :
    combinedJet b R τ y h n l I q v hv =
      ∑ i, (b i).weight • jetIntegral R τ (b i).coefficient
        ⟨(b i).form,n,l,w,hw,I⟩ y h (b i).series.1 q v := rfl

private theorem combinedJet_zero
    (he : ∀ n l v hv I, ∑ i, (b i).weight • evaluateSeries (R.connection τ) α (b i).coefficient
      (b i).series.1 ⟨(b i).form,n,l,v,hv,I⟩ y h = 0)
    (n : ℕ) (l : Fin (n+1)→G) (I : Finset ℤ) (q : List ℤ) (hq : ∀ i∈q,i∈chartAxes n)
    (v : Fin n→ℝ) (hv : validCutCoordinates v) : combinedJet b R τ y h n l I q v hv = 0 := by
  induction q generalizing v with
  | nil =>
    unfold combinedJet
    simp_rw [jetIntegral_empty _ _ _ _ _ _ (ProbeSummand.series _).2]
    exact he n l v hv I
  | cons k q ih =>
    have hk := hq k List.mem_cons_self
    have hq' : ∀ j∈q,j∈chartAxes n := fun _ hj => hq _ (List.mem_cons_of_mem _ hj)
    rw [chartAxes,Finset.mem_Ico] at hk
    obtain ⟨j,rfl⟩ : ∃ j : Fin n, (j.val:ℤ)=k := ⟨⟨k.toNat,by omega⟩,by simp;omega⟩
    obtain ⟨L,hL,hs⟩ := strictCuts_approx v hv
    let x (i : ι) : ChartTestValue G := ⟨(b i).form,n,l,v,hv,I⟩
    have ht : Tendsto (fun t => ∑ i, (b i).weight • jetIntegral R τ (b i).coefficient
          (x i) y h (b i).series.1 ((j.val:ℤ)::q) (L t)) (𝓝[>] 0)
        (𝓝 (combinedJet b R τ y h n l I ((j.val:ℤ)::q) v hv)) := by
      apply tendsto_finsetSum
      intro i _
      exact tendsto_const_nhds.smul (jetIntegral_tendsto R τ (b i).coefficient (x i) y h
        (b i).series.2 _ hq hL hs)
    apply tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
    filter_upwards [hs] with t ht
    have hd : HasDerivAt (fun u => ∑ i, (b i).weight • jetIntegral R τ (b i).coefficient
          (x i) y h (b i).series.1 q (update (L t) j u))
        (∑ i, (b i).weight • jetIntegral R τ (b i).coefficient (x i) y h (b i).series.1
          ((j.val:ℤ)::q) (L t)) (L t j) := by
      apply HasDerivAt.fun_sum
      intro i _
      exact (jetIntegral_hasDerivAt R τ (b i).coefficient (x i) y h (b i).series.2 _ hq' ht j).const_smul _
    have hc : HasDerivAt (fun _ : ℝ => (0 : A)) 0 (L t j) := hasDerivAt_const _ _
    exact hd.unique (hc.congr_of_eventuallyEq ((ht.update_eventually j).mono fun u hu =>
      (combinedJet_eq b R τ y h n l I q _ v hu.valid hv).symm.trans (ih hq' _ hu.valid)))

theorem annihilatingProbes_probedChart
    (he : ∀ n l v hv I, ∑ i, (b i).weight • evaluateSeries (R.connection τ) α (b i).coefficient
      (b i).series.1 ⟨(b i).form,n,l,v,hv,I⟩ y h = 0) :
    ProbedChart (annihilatingProbes b R τ y h) id := by
  apply ProbedChart.of_axes
  intro n l v hv I
  refine ⟨fun x => x.smooth _ _ _,fun q hq => ?_⟩
  change coefficientProbe n l v I q ∈ annihilatingProbes b R τ y h
  have hj (i : ι) := probeValue_coefficient R τ (b i).coefficient (b i).form y h n l v hv I q
    (a := (b i).series.1)
  refine ⟨fun i => ?_,?_⟩
  · rw [ProbeSummand.integrand,hj]
    exact outputJet_integrable R τ (b i).coefficient ⟨(b i).form,n,l,v,hv,I⟩ y h
      (b i).series.2 q hq v hv
  · simp only [ProbeSummand.integrated,ProbeSummand.integrand,hj]
    exact combinedJet_zero b R τ y h he n l I q hq v hv

theorem firstProbe_mem_annihilatingProbes
    (he : ∀ n l v hv I, ∑ i, (b i).weight • evaluateSeries (R.connection τ) α (b i).coefficient
      (b i).series.1 ⟨(b i).form,n,l,v,hv,I⟩ y h = 0)
    (x : ChartTestValue G) (w : List (ExpandedOperator G)) :
    firstProbe R τ x w ∈ annihilatingProbes b R τ y h := by
  have ht := (annihilatingProbes_probedChart b R τ y h he).firstWord R τ w
    x.n x.labels x.v x.valid x.monomial
  have hm := ht.mem [] (by simp)
  simp only [id_eq,TestForm.evaluateFirstWord_charts] at hm
  exact hm

end Novikov.PathCalculus
