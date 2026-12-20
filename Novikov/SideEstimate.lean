module

public import Novikov.SideGrowth
public import Novikov.WeightedCoefficientEstimate

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Filter Bost Cut IntegratedWords ScalarStep

variable {G : Type*} [SeminormedGroup G] {n m s : ℕ} {B C T γ κ ζ : ℝ}

theorem kernelSide_degree_bounds (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G)
    (hu : u ∈ orthant m) (ht : ∀ t, 2 ≤ IntegratedWords.sideTime q t u)
    (hsyntax : SyntaxBound s q.word) (t : Side) :
    let w := kernelSide q u g hu ht t
    w.outer ≤ s ∧ w.coefficientDegree ≤ m+s := by
  have hs := expandedWord_syntax q u g hsyntax
  dsimp only at hs
  change _ ∧ traceFactorWeight (kernelSide q u g hu ht .x).letters+
    traceFactorWeight (kernelSide q u g hu ht .y).letters+
    (kernelSide q u g hu ht .x).outer+(kernelSide q u g hu ht .y).outer ≤ m+s ∧
    (kernelSide q u g hu ht .x).outer+(kernelSide q u g hu ht .y).outer ≤ s at hs
  cases t <;> dsimp only [SmoothedWord.coefficientDegree] <;> omega

end Novikov.PathCalculus

namespace Novikov.CurvatureParameters

open PathCalculus IntegratedWords ScalarStep

variable {G : Type*} [SeminormedGroup G] [DecidableEq G] {n s : ℕ} {B C T γ κ ζ : ℝ}

theorem sideCoefficientBounds (p : CurvatureParameters G) (hn : p.n = (n:ℝ))
    (hC : 1 ≤ C) (hζ : 1 ≤ ζ*n) (hκ : 0 < κ)
    (R : RegularPathConnection G) (hR : R.connection = p.connection)
    (hsharp : p.TraceSharp T C ζ (γ/32) s)
    (hB : 0 ≤ B) (hb : ∀ k ≤ s, p.directionalJetBound k B)
    (hBn : (1+2*B)^s ≤ Real.exp (γ/32*n)) (τ : Set.Icc (0:ℝ) 1) :
    SideCoefficientBounds (p.connection τ) κ γ (sideGrowth C κ s) T ζ n s := by
  intro m q u g hsyntax _ hreg hu ht htime t i w J
  have hn' : 0 < (n:ℝ) := hn ▸ p.n_pos
  have hz := pos_of_mul_pos_left (zero_lt_one.trans_le hζ) hn'.le
  have hw : w.valid := kernelSide_valid g hu ht hreg t
  have hwT : elapsed w.letters ≤ T :=
    (elapsed_expand q u hu g t).trans_le (sideTime_le_limit q u ⟨hu,htime⟩ ht t)
  have hcost : (w.letters.map SingleLetter.cost).sum = totalLength g := expandedSide_cost q u g t
  have hlen : w.letters.length ≤ 3*m+s+1 := kernelSide_length_bound q u g hu ht hsyntax t
  have hinterval : intervalNumber w.letters ≤ m := intervalNumber_expand q u g t
  obtain ⟨ho,hk⟩ := kernelSide_degree_bounds q u g hu ht hsyntax t
  change traceFactorWeight w.letters+w.outer ≤ m+s at hk
  change w.outer ≤ s at ho
  by_cases he : w.rowCoefficient (p.connection τ) i J = 0
  · rw [RowCoefficientEstimate,he,abs_zero]
    have hh := sideGrowth_ge_one hC hκ s
    exact mul_nonneg (by positivity) (degreeScale_nonneg _ _)
  have hi : i.monomial.card ≤ 2*m+s := by
    have he' := w.rowCoefficient_degreecount (p.connection τ) i J hw he
    have hJ : J.card ≤ intervalNumber w.letters :=
      (Finset.card_le_univ J).trans ((Fintype.card_fin w.path.jumps.card).le.trans w.path_jumps)
    have hex := timeExceptions_le_intervals w.letters
    omega
  have hA := p.traceJetMajorant_bound hn hC hz.le hκ R hR hsharp τ w i hwT
  have hθ := p.inputConnectionJetBound s B hB hb τ i
  rw [hcost] at hA
  rw [←hR] at hA hθ
  have h := w.rowCoefficient_of_jets i J hw R τ s ho _ _
    (traceJetMajorant_nonneg hC hz.le hκ _ _ _ _ _ _ _) (by positivity) hA hθ
  rw [hR] at h
  exact h.trans (side_total_growth hC hκ hn' hζ (by positivity) hBn ho hi hinterval hlen
    ((Nat.le_add_right _ _).trans hk) _ _ _)

end Novikov.CurvatureParameters
