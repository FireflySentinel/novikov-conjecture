module

public import NovikovDefinitions.Curvature

public import Novikov.Curvature.ScorePolynomialRegularity
public import Novikov.Curvature.ScoreBetaEstimate

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]

omit [Group G] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem absoluteChartJumpLength_nonneg {d : ℕ} (b : Fin (d+1)→G) (i : ℤ) : 0≤absoluteChartJumpLength b i := by unfold absoluteChartJumpLength; split_ifs <;> positivity

def CurvatureParameters.absoluteCurvatureBound (p : CurvatureParameters G) (C ε : ℝ) : Prop :=
  ∀ {d k : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v → ∀ τ : Set.Icc (0:ℝ) 1,
    ∀ I : Finset ℤ, I.card=2*k → ∀ s : Fin k→ℝ,
    |(List.ofFn fun a=>Gr.d ((p.connection τ).form d b) (fun i=>cutCoordinates v i-s a)).prod I| ≤
    (C*ε*p.n^(3/4:ℝ)*(I.card:ℝ)^(1/4:ℝ))^I.card * ∏ i∈I,absoluteChartJumpLength b i

def CurvatureParameters.absoluteBetaBound (p : CurvatureParameters G) (C : ℝ) : Prop :=
  ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v → ∀ τ : Set.Icc (0:ℝ) 1, ∀ i : ℤ,
  (∀ s : ℝ, |-(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (fun q=>cutCoordinates v q-s))) {i}|≤C) ∧
  ∀ a b' : ℝ, a≤b' → |∫ s in a..b', -(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (fun q=>cutCoordinates v q-s))) {i}|≤C*(b'-a)

theorem supportedOn_list_prod {S : Finset ℤ} (l : List (Gr ℝ)) (h : ∀ f∈l,supportedOn S f) : supportedOn S l.prod := by
  induction l with
  | nil => exact supportedOn.scalar S 1
  | cons a l ih => exact supportedOn.mul (h a (List.mem_cons_self)) (ih fun f hf=>h f (List.mem_cons_of_mem _ hf))

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem CurvatureParameters.absoluteCurvatureBound_of_indices (p : CurvatureParameters G) (C ε : ℝ) (hC : 0≤C) (hε : 0≤ε)
    (h : ∀ {d k : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v → ∀ τ : Set.Icc (0:ℝ) 1,
      ∀ (idx : ℤ→Fin d) (I : Finset ℤ), I.card=2*k → (∀ i∈I,((idx i).val:ℤ)=i) → ∀ s : Fin k→ℝ,
      |(List.ofFn fun a=>Gr.d ((p.connection τ).form d b) (fun i=>cutCoordinates v i-s a)).prod I| ≤
      (C*ε*p.n^(3/4:ℝ)*(I.card:ℝ)^(1/4:ℝ))^I.card * ∏ i∈I,(1+dist (b (idx i).castSucc) (b (idx i).succ))) :
    p.absoluteCurvatureBound C ε := by
  intro d k b v hv τ I hI s
  by_cases hsub : I⊆chartAxes d
  · by_cases hd : 0<d
    · let idx (i : ℤ) : Fin d := if h : 0 ≤ i ∧ i < (d:ℤ) then ⟨i.toNat,by omega⟩ else ⟨0,hd⟩
      have hidx (i : ℤ) (hi : i∈I) : ((idx i).val:ℤ)=i := by
        have hi' := Finset.mem_Ico.mp (hsub hi)
        simp [idx,hi']
      have he (i : ℤ) (hi : i∈I) : absoluteChartJumpLength b i=1+dist (b (idx i).castSucc) (b (idx i).succ) := by
        have hi' := Finset.mem_Ico.mp (hsub hi)
        simp [absoluteChartJumpLength,idx,hi']
      rw [Finset.prod_congr rfl he]
      exact h b v hv τ idx I hI hidx s
    · have hd' : d=0 := by omega
      subst d
      have hI' : I=∅ := by simpa [chartAxes] using hsub
      subst I
      have hk : k=0 := by simp at hI; omega
      subst k
      simp [Gr.one_apply]
  · have hs : supportedOn (chartAxes d) ((List.ofFn fun a=>Gr.d ((p.connection τ).form d b) (fun i=>cutCoordinates v i-s a)).prod) := by
      apply supportedOn_list_prod
      intro f hf
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
      exact chartFiniteAxes_d (p.connection_finiteAxes τ) (p.connection_finiteDependence τ) d b _
    rw [hs I hsub,abs_zero]
    have hn := p.n_pos
    exact mul_nonneg (pow_nonneg (by positivity) _) (Finset.prod_nonneg fun i _=>absoluteChartJumpLength_nonneg b i)

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem CurvatureParameters.absoluteBetaBound_of_indices (p : CurvatureParameters G) (C : ℝ) (hC : 0≤C)
    (h : ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v → ∀ (τ : Set.Icc (0:ℝ) 1) (i : Fin d),
    ∀ s : ℝ, |-(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (fun q=>cutCoordinates v q-s))) {(i.val:ℤ)}|≤C) :
    p.absoluteBetaBound C := by
  intro d b v hv τ i
  let β (s : ℝ) := -(Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (fun q=>cutCoordinates v q-s))) {i}
  change (∀ s,|β s|≤C) ∧ ∀ a b',a≤b' → |∫ s in a..b',β s|≤C*(b'-a)
  have hβ (s : ℝ) : |β s|≤C := by
    by_cases hi : i∈chartAxes d
    · have hi' := Finset.mem_Ico.mp hi
      let j : Fin d := ⟨i.toNat,by omega⟩
      have hj : (j.val:ℤ)=i := by dsimp [j]; omega
      simpa only [β,hj] using h b v hv τ j s
    · have hs : supportedOn (chartAxes d) (Gr.interior (chartAxes d) (Gr.d ((p.connection τ).form d b) (fun q=>cutCoordinates v q-s))) :=
        supportedOn_interior (chartFiniteAxes_d (p.connection_finiteAxes τ) (p.connection_finiteDependence τ) d b _) _
      unfold β
      rw [hs {i} (by simpa using hi),neg_zero,abs_zero]
      exact hC
  exact ⟨hβ,fun a b' hab=>betaIntegratedBound β C hβ a b' hab⟩

end

end Novikov
