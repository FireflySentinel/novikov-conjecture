module

public import Novikov.Curvature.RegularityJets

@[expose] public section

open Finset Set Filter Matrix
open scoped BigOperators ContDiff Matrix

namespace Novikov

noncomputable section

variable {G E : Type*} [Fintype G] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scoreMass_smul (a : ℝ) (x : G→ℝ) : scoreMass (a • x) = |a| * scoreMass x := by
  unfold scoreMass
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,Finset.mul_sum]

theorem scoreMass_sum_le {ι : Type*} (s : Finset ι) (x : ι → G→ℝ) :
    scoreMass (∑ i∈s,x i) ≤ ∑ i∈s,scoreMass (x i) := by
  unfold scoreMass
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm (s:=s)]
  exact Finset.sum_le_sum fun g _ => Finset.abs_sum_le_sum_abs _ _

theorem iteratedComp_scoreMass {A : Type*} (S : (G→ℝ) → G→ℝ) (μ : E → G→ℝ)
    (hS : ContDiff ℝ ∞ S) (hμ : ContDiff ℝ ∞ μ) (z : E) (u : A→E) (k : ℕ) (w : Fin k→A)
    (P Q : ℕ → ℝ) (hQ : ∀ l,0<Q l)
    (hSbound : ∀ l (v : Fin l→G→ℝ), (∀ i,‖v i‖≤1) → scoreMass (iteratedFDeriv ℝ l S (μ z) v) ≤ P l)
    (hμbound : ∀ l,0<l → ∀ v : Fin l→A, ‖iteratedFDeriv ℝ l μ z (fun a => u (v a))‖≤Q l) :
    scoreMass (iteratedFDeriv ℝ k (S ∘ μ) z (fun a => u (w a))) ≤
      ∑ c : OrderedFinpartition k, P c.length * ∏ i, Q (c.partSize i) := by
  rw [iteratedFDeriv_comp hS.contDiffAt hμ.contDiffAt (by simp)]
  simp only [FormalMultilinearSeries.taylorComp, _root_.sum_apply]
  refine (scoreMass_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun c _ => ?_
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,OrderedFinpartition.applyOrderedFinpartition_apply,ftaylorSeries]
  let v (i : Fin c.length) := iteratedFDeriv ℝ (c.partSize i) μ z (fun a => u (w (c.emb i a)))
  let v' (i : Fin c.length) := (Q (c.partSize i))⁻¹ • v i
  have hv (i : Fin c.length) : ‖v' i‖≤1 := by
    rw [show v' i=(Q (c.partSize i))⁻¹ • v i from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hQ _))]
    exact (mul_le_mul_of_nonneg_left (hμbound _ (c.partSize_pos i) (fun a => w (c.emb i a))) (inv_nonneg.mpr (hQ _).le)).trans_eq (inv_mul_cancel₀ (hQ _).ne')
  have he : v = fun i => Q (c.partSize i) • v' i := by
    funext i
    dsimp only [v']
    rw [smul_smul,mul_inv_cancel₀ (hQ _).ne',one_smul]
  change scoreMass (iteratedFDeriv ℝ c.length S (μ z) v) ≤ _
  rw [he,(iteratedFDeriv ℝ c.length S (μ z)).map_smul_univ, scoreMass_smul]
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (hQ _).le),mul_comm]
  exact mul_le_mul_of_nonneg_right (hSbound _ v' hv) (Finset.prod_nonneg fun i _ => (hQ _).le)


variable [DecidableEq G] [PseudoMetricSpace G]

theorem chartScoreField_mixedJetMass {d : ℕ} (δ : ℕ → ℝ) (hδ : ∀ j,0<δ j) (j k : ℕ)
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v) (t : ℝ) (r η lam H : ℝ)
    (hη : 0<η) (hlam : 0≤lam) (hl : 4≤lam*η) (hH : 0≤H)
    (hrow : ∀ i : G,∑ h,scoreMatrix r i h≤H)
    (htrace : let μ := smoothedProbability (Cdf.cdf δ j) b v t
      let S := scorePair (G:=G) r η lam hη hlam
      (∑ i,deriv (scoreFunction η lam) ((scoreMatrix r *ᵥ (S μ).2) i))+
      ∑ i,deriv (scoreFOdd (scoreFunction η lam)) ((scoreMatrix r *ᵥ (μ-(S μ).1)) i)≤5*lam)
    (timeAxis : (Fin d→ℝ)×ℝ) (htime : ∀ i,cutTimeLinear i timeAxis=1)
    (w : Fin k→Sum (Fin d) Unit) :
    scoreMass (iteratedFDeriv ℝ k (fun z : (Fin d→ℝ)×ℝ => chartScoreField (Cdf.cdf δ j) b z.1 r η lam hη hlam z.2) (v,t)
        (fun a => elementaryChartDirection timeAxis (w a))) ≤
    ∑ c : OrderedFinpartition k, scoreJetUpper (1+H+lam+1/η) c.length *
      ∏ i, (1+2*((δ j)⁻¹)^(c.partSize i)*Cdf.Cmu (c.partSize i)) := by
  let S := scorePair (G:=G) r η lam hη hlam
  let μ := fun z : (Fin d→ℝ)×ℝ => smoothedProbability (Cdf.cdf δ j) b z.1 z.2
  let P (l : ℕ) := scoreJetUpper (1+H+lam+1/η) l
  let Q (l : ℕ) := 1+2*((δ j)⁻¹)^l*Cdf.Cmu l
  have hS : ContDiff ℝ ∞ S := scoreSolutionMap_smooth (scoreMatrix_symm _) (scoreMatrix_nonneg _) (scoreMatrix_le_one _) hη hlam
  have hμ : ContDiff ℝ ∞ μ := smoothedProbability_smooth_joint _ (Cdf.cdf_smooth hδ j) b
  have hF := Cdf.cdf_dist' hδ j
  have hprob : ∀ i, 0≤μ (v,t) i := smoothedProbability_nonneg _ hF.mono hF.nonneg hF.le_one b v hv t
  have hmass : ∑ i,μ (v,t) i=1 := smoothedProbability_mass _ b v t
  have hsBound (l : ℕ) (w : Fin l→ G→ℝ) (hw : ∀ i,‖w i‖≤1) : scoreMass (iteratedFDeriv ℝ l (fun x => (S x).1) (μ (v,t)) w)≤P l := by
    have hb := (scorePairMap_all_jet_bounds (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r)
      hη hlam hl hH hrow (μ (v,t)) hprob hmass htrace l).2 w hw
    let F := ContinuousLinearMap.fst ℝ (G→ℝ) (G→ℝ)
    have he := F.iteratedFDeriv_comp_left ((hS.of_le (by simp)).contDiffAt) (x:=μ (v,t)) (i:=l) le_rfl
    have h' := congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin l => G→ℝ) (G→ℝ) => D w) he
    change iteratedFDeriv ℝ l (fun x => (S x).1) (μ (v,t)) w = (iteratedFDeriv ℝ l S (μ (v,t)) w).1 at h'
    rw [h']
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans hb
  have hQ (l : ℕ) : 0<Q l := by dsimp [Q]; exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr (hδ j).le) l)) (Cdf.Cmu_nonneg l))
  have hμBound (l : ℕ) (hl : 0<l) (u : Fin l→Sum (Fin d) Unit) :
      ‖iteratedFDeriv ℝ l μ (v,t) (fun a => elementaryChartDirection timeAxis (u a))‖≤Q l := by
    exact (chartProbability_mixedJet δ hδ b v hv j l hl t timeAxis htime u).trans (by dsimp [Q]; linarith)
  exact iteratedComp_scoreMass (fun x => (S x).1) μ hS.fst hμ (v,t) (elementaryChartDirection timeAxis) k w P Q
    hQ hsBound hμBound

end
end Novikov
