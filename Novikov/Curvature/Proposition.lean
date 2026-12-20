module

public import Novikov.Curvature.AbsoluteBounds

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff Classical

namespace Novikov

noncomputable section

variable {G A : Type*} [Group G] [Fintype A]


theorem curvature (P : Group.Generators G A) :
    ∃ c Cext : ℝ, 0<c ∧ 0≤Cext ∧ ∀ ηstar : ℝ, ∀ hη0 : 0<ηstar, ∀ hη1 : ηstar≤1/1000,
    (∀ L n : ℝ, ∀ hL : 1≤L, ∀ hn : 0<n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J≤1/32,
      letI := P.normedGroup
      let p := CurvatureParameters.ofScore P c L n hL hn ηstar hη0 hη1 J hJ
      ∃ R : RegularPathConnection G, ∀ τ, (R.connection τ).coeff = p.coeff τ) ∧
    (∀ L : ℝ, ∀ hL : 1≤L, ∃ C : ℝ, 0≤C ∧ ∀ n : ℝ, ∀ hn : 0<n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J≤1/32,
      (1/64:ℝ)≤dyadicRadius L n J → letI := P.normedGroup
      let p := CurvatureParameters.ofScore P c L n hL hn ηstar hη0 hη1 J hJ
      ∀ {d : ℕ} (labels : Fin (d+1) → G) (cuts : Fin d → ℝ), Monotone cuts →
      ∀ (τ : Set.Icc (0:ℝ) 1) (i : ℤ),
      let β (s : ℝ) := -(Gr.interior (chartAxes d)
        (Gr.d (p.rawForm τ d labels) (fun j => cutCoordinates cuts j - s))) {i}
      (∀ s : ℝ, |β s| ≤ C*n^(9/8:ℝ)) ∧
      (∀ a b : ℝ, a ≤ b → |∫ s in a..b, β s| ≤ C*n^(9/8:ℝ)*(b-a))) ∧
    (∀ L : ℝ, ∀ hL : 1≤L, ∀ k : ℕ, ∃ C : ℝ, 0≤C ∧ ∃ q : ℕ, ∀ n : ℝ, ∀ hn : 1≤n, ∀ J : ℕ, ∀ hJ : dyadicRadius L n J≤1/32,
      letI := P.normedGroup
      let p := CurvatureParameters.ofScore P c L n hL (zero_lt_one.trans_le hn) ηstar hη0 hη1 J hJ
      (∀ τ d labels (cuts : Fin d → ℝ), validCutCoordinates cuts →
        ∀ I (l : List ℤ), l.length = k →
        let θ := p.rawForm τ d labels
        |formCoordinateDerivs l (fun w => θ w I) (cutCoordinates cuts)| ≤ C*n^q ∧
        |formCoordinateDerivs l (fun w => Gr.d θ w I) (cutCoordinates cuts)| ≤ C*n^q) ∧
      (∀ τ d labels (cuts : Fin d → ℝ), validCutCoordinates cuts →
        ∀ u : ℝ, 0 ≤ u → ∀ I (l : List ℤ), l.length = k →
        let w := Function.update (cutCoordinates cuts) (d:ℤ) u
        let θ := p.rawForm τ (d+1) (Fin.snoc labels 1)
        |formCoordinateDerivs l (fun z => motionHorizontal (chartAxes d) (d:ℤ) θ z I) w| ≤ C*n^q ∧
        |formCoordinateDerivs l (fun z => motionVertical (chartAxes d) (d:ℤ) θ z I) w| ≤ C*n^q ∧
        |formCoordinateDerivs l (fun z => motionHorizontal (chartAxes d) (d:ℤ) (Gr.d θ) z I) w| ≤ C*n^q ∧
        |formCoordinateDerivs l (fun z => motionVertical (chartAxes d) (d:ℤ) (Gr.d θ) z I) w| ≤ C*n^q)) ∧
    ∀ ε : ℝ, 0<ε → ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∃ hL : (1:ℝ)≤L, ∃ hn : (0:ℝ)<n, ∃ J : ℕ, ∃ hJ : dyadicRadius L n J≤1/32,
      (1/64:ℝ)<dyadicRadius L n J ∧ letI := P.normedGroup
      let p := CurvatureParameters.ofScore P c L n hL hn ηstar hη0 hη1 J hJ
      (∃ R : RegularPathConnection G, ∀ τ, (R.connection τ).coeff = p.coeff τ) ∧
      ∀ {d k : ℕ} (labels : Fin (d+1) → G) (cuts : Fin d → ℝ), Monotone cuts →
      ∀ τ : Set.Icc (0:ℝ) 1, ∀ I : Finset ℤ, I.card = 2*k → ∀ times : Fin k → ℝ,
      let Ω (s : ℝ) := Gr.d (p.rawForm τ d labels) (fun i => cutCoordinates cuts i - s)
      |(List.ofFn (fun a => Ω (times a))).prod I| ≤
        (Cext*ε*p.n^(3/4:ℝ)*(I.card:ℝ)^(1/4:ℝ))^I.card *
          ∏ i∈I, absoluteChartJumpLength labels i := by
  let : MeasurableSpace G := ⊤
  let : MeasurableSingletonClass G := ⟨fun _ => trivial⟩
  obtain ⟨c,hc,hrow⟩ := scoreWordMetric_row_bound P
  obtain ⟨Cext,hCext,hE⟩ := scoreConnection_curvatureExteriorLimit_fixed P c hrow
  refine ⟨c,Cext,hc,hCext,?_⟩
  intro ηstar hη0 hη1
  refine ⟨?_,?_,?_,?_⟩
  · intro L n hL hn J hJ
    obtain ⟨R,hR⟩ := scoreConnection_regular_fixed P c L n hL hn ηstar hη0 hη1 J hJ (hrow _ (one_le_pow₀ hL))
    exact ⟨R,fun τ => congrArg (fun C => (C τ).coeff) hR⟩
  · intro L hL
    obtain ⟨C,hC,hβ⟩ := scoreConnection_curvatureBetaBound_fixed P c L hL ηstar hη0 hη1 (hrow _ (one_le_pow₀ hL))
    refine ⟨C,hC,?_⟩
    intro n hn J hJ hJ0
    let := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL hn ηstar hη0 hη1 J hJ
    change p.absoluteBetaBound (C*n^(9/8:ℝ))
    apply p.absoluteBetaBound_of_indices _ (by positivity)
    intro d b v hv τ i s
    exact (hβ n hn J hJ hJ0 b v hv τ i).1 s
  · intro L hL k
    exact scoreConnection_polynomialRegularity_fixed P c L hL ηstar hη0 hη1 (hrow _ (one_le_pow₀ hL)) k
  · intro ε hε
    filter_upwards [hE ηstar hη0 hη1 ε hε] with L hL
    filter_upwards [hL] with n hn
    obtain ⟨hL',hn',J,hJ,hJ0,h₂⟩ := hn
    refine ⟨hL',hn',J,hJ,hJ0,?_⟩
    let := P.normedGroup
    let p := CurvatureParameters.ofScore P c L n hL' hn' ηstar hη0 hη1 J hJ
    change (∃ R : RegularPathConnection G, ∀ τ, (R.connection τ).coeff = p.coeff τ) ∧ p.rawAbsoluteCurvatureBound Cext ε
    obtain ⟨R,hR⟩ := scoreConnection_regular_fixed P c L n hL' hn' ηstar hη0 hη1 J hJ (hrow _ (one_le_pow₀ hL'))
    exact ⟨⟨R,fun τ => congrArg (fun C => (C τ).coeff) hR⟩,
      p.absoluteCurvatureBound_of_indices Cext ε hCext hε.le h₂⟩

end

end Novikov
