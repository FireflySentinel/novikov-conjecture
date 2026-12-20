module

public import Novikov.Curvature.ScoreRegularConnection
public import Novikov.Curvature.PolynomialRegularity

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {G A : Type*} [Group G] [Fintype A] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]

theorem scoreConnection_polynomialRegularity_fixed (P : Group.Generators G A) (c L : ℝ) (hL : 1≤L)
    (η : ℝ) (hη0 : 0<η) (hη1 : η≤1/1000)
    (hrow : letI := P.normedGroup; ∀ (S : Finset G) (j : S),∑ i : S,scoreKernel (L^2) i j≤Real.exp (c*(L^2))) (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∃ q : ℕ, ∀ n : ℝ, ∀ hn : 1≤n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J≤1/32,
    letI := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
    p.connectionDerivativeBound k (C*n^q) ∧ p.connectionMotionDerivativeBound k (C*n^q) := by
  let N := (scoreWordBall P ⌈4*L^2⌉₊).card
  have hr : 1≤L^2 := one_le_pow₀ hL
  obtain ⟨D,hD,e,hpoly⟩ := chartDirectionalPairJetBound_growth c (L^2) L scorePositionRadius η hr (zero_lt_one.trans_le hL) scorePositionRadius_pos hη0 hη1 N k
  refine ⟨2*D,by positivity,e,?_⟩
  intro n hn J hJ
  let := P.normedGroup
  let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) η hη0 hη1 J hJ
  have hJ' : (J:ℝ)≤n := dyadicIndex_le_scale hL (zero_lt_one.trans_le hn) J hJ
  have hnum : chartDirectionalPairJetBound c (L^2) L n scorePositionRadius η J N k≤D*n^e :=
    (le_abs_self _).trans (hpoly n hn J hJ')
  have hC : 0≤D*n^e := by positivity
  have hB : ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v →
      ∀ τ : Set.Icc (0:ℝ) 1, ∀ l : List (Fin d→ℝ), l.length=k → (∀ x∈l,x∈Set.range (@chartMotionDirection d)) →
      ∀ a u : Option (Fin d→ℝ), (∀ x∈a,x∈Set.range (@chartMotionDirection d)) → (∀ x∈u,x∈Set.range (@chartMotionDirection d)) →
        |directionalJets l (fun v=>p.directionalPair b v τ a u) v|≤D*n^e := by
    intro d b v hv τ l hl hdir a u ha hu
    let S := p.siteSet b
    have hcol (j : S) : ∑ i : S,scoreMatrix (L^2) i j≤Real.exp (c*L^2) := hrow S j
    have hrow' (i : S) : ∑ j : S,scoreMatrix (L^2) i j≤Real.exp (c*L^2) := by
      calc _ = ∑ j : S,scoreMatrix (L^2) j i := Finset.sum_congr rfl fun j _=>(scoreMatrix_symm _).apply j i
        _ ≤ _ := hcol i
    have hball (g : S) : (Finset.univ.filter fun h : S=>dist g h<4*L^2).card≤N := scoreWordMetric_ballCard P _ S g
    have hτ : |(τ:ℝ)|≤1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
    have hh := (chartDirectionalPairIntegral_jet_fixed c (L^2) L n scorePositionRadius η hr p.L_pos p.n_pos p.rho_pos p.rho_bound hη0 hη1 J hJ p.eta_pos p.lambda_pos N k).2
      S hrow' hball (p.siteLabels b) v hv τ hτ a u ha hu l hl.le hdir
    exact hh.trans hnum
  change p.connectionDerivativeBound k ((2*D)*n^e) ∧ p.connectionMotionDerivativeBound k ((2*D)*n^e)
  rw [mul_assoc]
  exact ⟨p.connectionDerivativeBound_ofPair k _ hC hB,p.connectionMotionDerivativeBound_ofPair k _ hC hB⟩

end
end Novikov
