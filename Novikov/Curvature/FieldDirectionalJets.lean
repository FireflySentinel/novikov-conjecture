module

public import Novikov.Curvature.PairingJets

@[expose] public section

open Finset Set Filter
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fixedTime_iteratedFDeriv (f : E×ℝ→F) (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : E) (t : ℝ) (w : Fin k→E) :
    iteratedFDeriv ℝ k (fun x=>f (x,t)) x w = iteratedFDeriv ℝ k f (x,t) (fun i=>(w i,0)) := by
  let L := ContinuousLinearMap.inl ℝ E ℝ
  let g : E×ℝ→F := fun z=>f (z+(0,t))
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have h : (fun x=>f (x,t)) = g ∘ L := by funext y; simp [g,L]
  rw [h,L.iteratedFDeriv_comp_right hg x (by simp),ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold g
  rw [iteratedFDeriv_comp_add_right]
  simp [L]

def chartMotionDirection {d : ℕ} : Sum (Fin d) Unit→(Fin d→ℝ)
  | .inl i => cutBasis i
  | .inr _ => fun _=>-1

theorem chartMotionDirection_joint {d : ℕ} (i : Sum (Fin d) Unit) :
    elementaryChartDirection ((fun _=>-1 : Fin d→ℝ),(0:ℝ)) i = (chartMotionDirection i,0) := by cases i <;> rfl

def chartDirectionalFieldJetBound (c r L n ηstar : ℝ) (J N k : ℕ) : ℝ :=
  ∑ q∈Finset.range (k+1),chartFieldJetBound c r L n ηstar J N q

theorem chartCurvatureField_directionalJets_fixed
    (c r L n ηstar : ℝ) (hr : 1≤r) (hL : 0<L) (hn : 0<n) (hηs : 0<ηstar) (hηmax : ηstar≤1/1000)
    (J : ℕ) (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ,0<scoreLambda (scoreCG c) r (ηstar/(2+(j:ℝ))^2)) (N k : ℕ) :
    let C := chartDirectionalFieldJetBound c r L n ηstar J N k; 0≤C ∧ ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G],
    (∀ i : G,∑ h,scoreMatrix r i h≤Real.exp (c*r)) →
    (∀ g : G,(Finset.univ.filter fun h : G => dist g h < 4*r).card≤N) →
    ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v → ∀ (j : Fin (J+1)) (t : ℝ)
    (l : List (Fin d→ℝ)), l.length≤k → (∀ a∈l,a∈Set.range (@chartMotionDirection d)) →
      scoreMass (directionalJets l (fun v=>fun g : G=>chartCurvatureFields b r L n (scoreCG c) ηstar J hη hlam j g (v,t)) v)≤C := by
  let C := chartFieldJetBound c r L n ηstar J N
  have hC (q : ℕ) : 0≤C q := (chartCurvatureFields_mixedJetMass_fixed.{0} c r L n ηstar hr hL hn hηs hηmax J hη hlam N q).1
  refine ⟨Finset.sum_nonneg fun q _=>hC q,?_⟩
  intro G _ _ _ hrow hball d b v hv j t l hl hdir
  let f := fun z : (Fin d→ℝ)×ℝ => fun g : G=>chartCurvatureFields b r L n (scoreCG c) ηstar J hη hlam j g z
  have hf : ContDiff ℝ ∞ f := contDiff_pi.mpr fun g => chartCurvatureFields_smooth b r L n (scoreCG c) ηstar hL hn J hη hlam j g
  have hft : ContDiff ℝ ∞ (fun v=>f (v,t)) := hf.comp (contDiff_id.prodMk contDiff_const)
  change scoreMass (directionalJets l (fun v=>f (v,t)) v)≤_
  rw [directionalJets_eq_iterated l _ hft,fixedTime_iteratedFDeriv f hf]
  have he (i : Fin l.length) := hdir (jetDirections l i) (jetDirections_mem i)
  choose w hw using he
  have hwd : (fun i=>(jetDirections l i,(0:ℝ))) = fun i=>elementaryChartDirection ((fun _=>-1 : Fin d→ℝ),(0:ℝ)) (w i) := by
    funext i
    rw [chartMotionDirection_joint,hw i]
  rw [hwd]
  have ht (i : Fin d) : cutTimeLinear i ((fun _=>-1 : Fin d→ℝ),(0:ℝ))=1 := by simp
  exact ((chartCurvatureFields_mixedJetMass_fixed c r L n ηstar hr hL hn hηs hηmax J hη hlam N l.length).2 G hrow hball b v hv j t _ ht w).trans
    (Finset.single_le_sum (fun q _=>hC q) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))

theorem chartCurvatureField_directionalJets_uniform
    (c r L n ηstar : ℝ) (hr : 1≤r) (hL : 0<L) (hn : 0<n) (hηs : 0<ηstar) (hηmax : ηstar≤1/1000)
    (J : ℕ) (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ,0<scoreLambda (scoreCG c) r (ηstar/(2+(j:ℝ))^2)) (N k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G],
    (∀ i : G,∑ h,scoreMatrix r i h≤Real.exp (c*r)) →
    (∀ g : G,(Finset.univ.filter fun h : G => dist g h < 4*r).card≤N) →
    ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v → ∀ (j : Fin (J+1)) (t : ℝ)
    (l : List (Fin d→ℝ)), l.length≤k → (∀ a∈l,a∈Set.range (@chartMotionDirection d)) →
      scoreMass (directionalJets l (fun v=>fun g : G=>chartCurvatureFields b r L n (scoreCG c) ηstar J hη hlam j g (v,t)) v)≤C := by
  exact ⟨chartDirectionalFieldJetBound c r L n ηstar J N k,chartCurvatureField_directionalJets_fixed c r L n ηstar hr hL hn hηs hηmax J hη hlam N k⟩

end
end Novikov
