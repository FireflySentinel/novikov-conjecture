module

public import Novikov.Curvature.ConnectionRegularityAssembly

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {G A : Type*} [Group G] [Fintype A] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]

theorem scoreConnection_regular_fixed (P : Group.Generators G A) (c L n : ℝ) (hL : 1≤L) (hn : 0<n)
    (η : ℝ) (hη0 : 0<η) (hη1 : η≤1/1000) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (hrow : letI := P.normedGroup; ∀ (S : Finset G) (j : S),∑ i : S,scoreKernel (L^2) i j≤Real.exp (c*(L^2))) :
    let := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL hn η hη0 hη1 J hJ
    ∃ R : RegularPathConnection G, R.connection=p.connection := by
  let := P.normedGroup
  let p := CurvatureParameters.ofScore P c L n hL hn η hη0 hη1 J hJ
  let N := (scoreWordBall P ⌈4*L^2⌉₊).card
  have hpair (k : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v →
      ∀ τ : Set.Icc (0:ℝ) 1, ∀ l : List (Fin d→ℝ), l.length=k → (∀ x∈l,x∈Set.range (@chartMotionDirection d)) →
      ∀ a u : Option (Fin d→ℝ), (∀ x∈a,x∈Set.range (@chartMotionDirection d)) → (∀ x∈u,x∈Set.range (@chartMotionDirection d)) →
        |directionalJets l (fun v=>p.directionalPair b v τ a u) v|≤C := by
    have hr : 1≤L^2 := one_le_pow₀ hL
    obtain ⟨C,hC,h⟩ := chartDirectionalPairIntegral_jet_uniform c (L^2) L n scorePositionRadius η hr p.L_pos hn p.rho_pos p.rho_bound hη0 hη1 J hJ p.eta_pos p.lambda_pos N k
    refine ⟨C,hC,?_⟩
    intro d b v hv τ l hl hdir a u ha hu
    let S := p.siteSet b
    have hcol (j : S) : ∑ i : S, scoreMatrix (L^2) i j≤Real.exp (c*L^2) := hrow S j
    have hrow' (i : S) : ∑ j : S, scoreMatrix (L^2) i j≤Real.exp (c*L^2) := by
      calc _ = ∑ j : S, scoreMatrix (L^2) j i := Finset.sum_congr rfl fun j _=>(scoreMatrix_symm _).apply j i
        _ ≤ _ := hcol i
    have hball (g : S) : (Finset.univ.filter fun h : S=>dist g h<4*L^2).card≤N := scoreWordMetric_ballCard P _ S g
    have hτ : |(τ:ℝ)|≤1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
    exact h S hrow' hball (p.siteLabels b) v hv τ hτ a u ha hu l hl.le hdir
  exact ⟨p.regularConnection (fun g x y=>dist_mul_left g x y) hpair,rfl⟩

theorem scoreConnection_regular (P : Group.Generators G A) :
    ∃ c : ℝ, 0<c ∧ ∀ L n : ℝ, ∀ hL : 1≤L, ∀ hn : 0<n,
      ∀ η : ℝ, ∀ hη0 : 0<η, ∀ hη1 : η≤1/1000, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J≤1/32,
      let := P.normedGroup
      let p := CurvatureParameters.ofScore P c L n hL hn η hη0 hη1 J hJ
      ∃ R : RegularPathConnection G, R.connection=p.connection := by
  obtain ⟨c,hc,h⟩ := scoreWordMetric_row_bound P
  refine ⟨c,hc,?_⟩
  intro L n hL hn η hη0 hη1 J hJ
  exact scoreConnection_regular_fixed P c L n hL hn η hη0 hη1 J hJ (h _ (one_le_pow₀ hL))

end
end Novikov
