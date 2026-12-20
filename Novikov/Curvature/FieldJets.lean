module

public import Novikov.Curvature.TerminalJets

@[expose] public section

open Matrix Finset Set Filter
open scoped BigOperators ContDiff Matrix

namespace Novikov

noncomputable section

def chartFieldJetBound (c r L n ηstar : ℝ) (J N k : ℕ) : ℝ :=
  let δ := dyadicRadius L n
  let η (j : ℕ) := ηstar/(2+(j:ℝ))^2
  let lam (j : ℕ) := scoreLambda (scoreCG c) r (η j)
  let H := Real.exp (c*r)
  let Q (j l : ℕ) := 1+2*((δ j)⁻¹)^l*Cdf.Cmu l
  let P (j l : ℕ) := scoreJetUpper (1+H+lam j+1/η j) l
  let B (j : ℕ) := ∑ p : OrderedFinpartition k,P j p.length * ∏ i,Q j (p.partSize i)
  let D := terminalJetConstant N
  let BT := ∑ p : OrderedFinpartition k, D p.length*H^p.length * ∏ i,Q J (p.partSize i)
  BT+∑ j∈Finset.range J,B j

theorem chartCurvatureFields_mixedJetMass_fixed
    (c r L n ηstar : ℝ) (hr : 1≤r) (hL : 0<L) (hn : 0<n) (hηs : 0<ηstar) (hηmax : ηstar≤1/1000)
    (J : ℕ) (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ,0<scoreLambda (scoreCG c) r (ηstar/(2+(j:ℝ))^2)) (N k : ℕ) :
    let C := chartFieldJetBound c r L n ηstar J N k; 0≤ C ∧ ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G],
    (∀ i : G,∑ h,scoreMatrix r i h≤Real.exp (c*r)) →
    (∀ g : G,(Finset.univ.filter fun h : G => dist g h < 4*r).card≤N) →
    ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v → ∀ (j : Fin (J+1)) (t : ℝ) (timeAxis : (Fin d→ℝ)×ℝ), (∀ i,cutTimeLinear i timeAxis=1) → ∀ (w : Fin k→Sum (Fin d) Unit),
      scoreMass (iteratedFDeriv ℝ k (fun z : (Fin d→ℝ)×ℝ => fun g : G => chartCurvatureFields b r L n (scoreCG c) ηstar J hη hlam j g z) (v,t)
        (fun a=>elementaryChartDirection timeAxis (w a)))≤ C := by
  let δ := dyadicRadius L n
  let η (j : ℕ) := ηstar/(2+(j:ℝ))^2
  let lam (j : ℕ) := scoreLambda (scoreCG c) r (η j)
  let H := Real.exp (c*r)
  have hδ (j : ℕ) : 0<δ j := by unfold δ dyadicRadius; positivity
  have hη' (j : ℕ) : η j≤1/1000 := by
    exact (div_le_self hηs.le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j] : 1≤2+(j:ℝ)))).trans hηmax
  let Q (j l : ℕ) := 1+2*((δ j)⁻¹)^l*Cdf.Cmu l
  have hQ (j l : ℕ) : 0<Q j l := by dsimp [Q]; exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr (hδ j).le) l)) (Cdf.Cmu_nonneg l))
  let P (j l : ℕ) := scoreJetUpper (1+H+lam j+1/η j) l
  have hP (j l : ℕ) : 0≤P j l := by
    dsimp [P]; exact scoreJetUpper_nonneg (by have h₁ : 0≤lam j := (hlam j).le; have h₂ : 0≤η j := (hη j).le; dsimp [H]; positivity) l
  let B (j : ℕ) := ∑ p : OrderedFinpartition k,P j p.length * ∏ i,Q j (p.partSize i)
  have hB (j : ℕ) : 0≤B j := Finset.sum_nonneg fun p _ => mul_nonneg (hP _ _) (Finset.prod_nonneg fun i _ => (hQ _ _).le)
  let D := terminalJetConstant N
  have hD (q : ℕ) : 0≤D q := (terminalVector_jetMass_fixed.{0} N q).1
  let BT := ∑ p : OrderedFinpartition k, D p.length*H^p.length * ∏ i,Q J (p.partSize i)
  have hBT : 0≤BT := Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (hD _) (pow_nonneg (Real.exp_nonneg _) _)) (Finset.prod_nonneg fun i _ => (hQ _ _).le)
  refine ⟨add_nonneg hBT (Finset.sum_nonneg fun j _=>hB j),?_⟩
  intro G _ _ _ hrow hball d b v hv j t timeAxis htime w
  refine Fin.lastCases ?_ (fun j=>?_) j
  · simp only [chartCurvatureFields,Fin.lastCases_last]
    let μ := fun z : (Fin d→ℝ)×ℝ => smoothedProbability (Cdf.cdf δ J) b z.1 z.2
    have hμ : ContDiff ℝ ∞ μ := smoothedProbability_smooth_joint _ (Cdf.cdf_smooth hδ J) b
    have hF := Cdf.cdf_dist' hδ J
    have hprob : ∀ i,0≤μ (v,t) i := smoothedProbability_nonneg _ hF.mono hF.nonneg hF.le_one b v hv t
    have hmass : ∑ i,μ (v,t) i=1 := smoothedProbability_mass _ b v t
    have hSbound (l : ℕ) (w : Fin l→G→ℝ) (hw : ∀ a,‖w a‖≤1) :
        scoreMass (iteratedFDeriv ℝ l (terminalVector r) (μ (v,t)) w)≤D l*H^l :=
      (terminalVector_jetMass_fixed N l).2 G (zero_lt_one.trans_le hr) (Real.exp_nonneg _) hball hrow _ hprob hmass w hw
    have hμBound (l : ℕ) (hl : 0<l) (w : Fin l→Sum (Fin d) Unit) :
        ‖iteratedFDeriv ℝ l μ (v,t) (fun a=>elementaryChartDirection timeAxis (w a))‖≤Q J l :=
      (chartProbability_mixedJet δ hδ b v hv J l hl t timeAxis htime w).trans (by dsimp [Q]; linarith)
    have h := iteratedComp_scoreMass (terminalVector r) μ (terminalVector_smooth r) hμ (v,t) (elementaryChartDirection timeAxis) k w
      (fun l=>D l*H^l) (Q J) (hQ J) hSbound hμBound
    exact h.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _=>hB j))
  · simp only [chartCurvatureFields,Fin.lastCases_castSucc]
    let μ := smoothedProbability (Cdf.cdf δ j.val) b v t
    let S := scorePair (G:=G) r (η j.val) (lam j.val) (hη _) (hlam _).le
    have hF := Cdf.cdf_dist' hδ j.val
    have hprob : ∀ i,0≤μ i := smoothedProbability_nonneg _ hF.mono hF.nonneg hF.le_one b v hv t
    have hmass : ∑ i,μ i=1 := smoothedProbability_mass _ b v t
    have hmcol (i : G) : ∑ h,scoreMatrix r h i≤H := by
      calc _ = ∑ h,scoreMatrix r i h := Finset.sum_congr rfl fun h _=>(scoreMatrix_symm r).apply i h
        _ ≤ _ := hrow i
    have htrace := (scoreLambda_trace_fixed (c:=c)) G hr (hη j.val) (hη' j.val)
      (scoreMatrix_symm r) (scoreMatrix_nonneg r) hmcol hprob hmass
      (scoreSolutionMap (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r) (hη j.val) (hlam j.val).le μ)
    have h := chartScoreField_mixedJetMass δ hδ j.val k b v hv t r (η j.val) (lam j.val) H (hη _) (hlam _).le htrace.1 (Real.exp_nonneg _) hrow htrace.2 timeAxis htime w
    exact h.trans ((Finset.single_le_sum (fun j _=>hB j) (Finset.mem_range.mpr j.isLt)).trans (le_add_of_nonneg_left hBT))

theorem chartCurvatureFields_mixedJetMass_uniform
    (c r L n ηstar : ℝ) (hr : 1≤r) (hL : 0<L) (hn : 0<n) (hηs : 0<ηstar) (hηmax : ηstar≤1/1000)
    (J : ℕ) (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ,0<scoreLambda (scoreCG c) r (ηstar/(2+(j:ℝ))^2)) (N k : ℕ) :
    ∃ C : ℝ, 0≤ C ∧ ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G],
    (∀ i : G,∑ h,scoreMatrix r i h≤Real.exp (c*r)) →
    (∀ g : G,(Finset.univ.filter fun h : G => dist g h < 4*r).card≤N) →
    ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v → ∀ (j : Fin (J+1)) (t : ℝ) (timeAxis : (Fin d→ℝ)×ℝ), (∀ i,cutTimeLinear i timeAxis=1) → ∀ (w : Fin k→Sum (Fin d) Unit),
      scoreMass (iteratedFDeriv ℝ k (fun z : (Fin d→ℝ)×ℝ => fun g : G => chartCurvatureFields b r L n (scoreCG c) ηstar J hη hlam j g z) (v,t)
        (fun a=>elementaryChartDirection timeAxis (w a)))≤ C := by
  exact ⟨chartFieldJetBound c r L n ηstar J N k,chartCurvatureFields_mixedJetMass_fixed c r L n ηstar hr hL hn hηs hηmax J hη hlam N k⟩

end
end Novikov
