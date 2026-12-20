module

public import Novikov.TraceTransport

@[expose] public section

noncomputable section

namespace Novikov

open PathCalculus

namespace CurvatureParameters

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

def TraceSharp (p : CurvatureParameters G) (Tstar C₀ ζ ε : ℝ) (s : ℕ) : Prop :=
      ∀ (q : TraceChart G) (l : List (SingleLetter G)) (w : ℤ→ℝ),
      let m := intervalNumber l
      let Q := terminalTrace q l
      absoluteChronological q.n m w → AbsoluteTimeLimit q.n m w Tstar →
      ∀ (τ : Set.Icc (0:ℝ) 1) (r : List ℤ),r.length ≤ s → (∀ i∈r,i∈chartAxes q.n) →
      ∀ (I : Finset ℤ), I⊆chartAxes (q.n+m) →
      |localDerivs r (absoluteTraceForm (p.connection τ) q l) w I|  ≤ 
        Real.exp (∫ t in 0..prefixTime q.n m w,p.motionRate Q.labels (fun i=>physicalCuts q.n w i.val-t) τ) *
          (C₀^(l.length+I.card+1)*Real.exp (ε*p.n)*coefficientPower ζ p.n I.card*
            ∏ i ∈ I.image (absoluteInsertReidx q.n),extendedJump Q i)

end CurvatureParameters

namespace PathCalculus

variable {C ζ κ : ℝ}

def traceJetMajorant (C ζ ε κ Λ H : ℝ) (n len k : ℕ) (V : ℝ) :=
  Real.exp H * (C^(len+k+1) * Real.exp (ε*n) * coefficientPower ζ n k *
    (jumpConstant κ ^ k * Real.exp (κ/2*(V+Λ))))

theorem traceJetMajorant_nonneg (hC : 1 ≤ C) (hζ : 0 ≤ ζ) (hκ : 0 < κ)
    (ε Λ H : ℝ) (n len k : ℕ) (V : ℝ) :
    0 ≤ traceJetMajorant C ζ ε κ Λ H n len k V := by
  have hj := jumpConstant_ge_one hκ
  unfold traceJetMajorant coefficientPower
  positivity

end PathCalculus

namespace CurvatureParameters

variable {H : Type*} [SeminormedGroup H] [DecidableEq H] {n s : ℕ} {C ζ ε κ T : ℝ}

theorem traceJetMajorant_bound (p : CurvatureParameters H) (hn : p.n = (n:ℝ))
    (hC : 1 ≤ C) (hζ : 0 ≤ ζ) (hκ : 0 < κ)
    (R : RegularPathConnection H) (hR : R.connection = p.connection)
    (hsharp : p.TraceSharp T C ζ ε s)
    (τ : Set.Icc (0:ℝ) 1) (w : SmoothedWord H) (i : RowIndex H) (ht : elapsed w.letters ≤ T) :
    TraceJetBound (p.connection τ) w i s
      (traceJetMajorant C ζ ε κ (w.letters.map SingleLetter.cost).sum
        (rowTransportLog (p.connection τ) w i) n w.letters.length (traceFactorWeight w.letters)
        (pathVariation dist i.path)) := by
  have hdist : ∀ g x y : H,dist (g*x) (g*y)=dist x y := fun g x y => dist_mul_left _ _ _
  let q : TraceChart H := ⟨i.full.1,i.full.2.labels⟩
  let v := traceAtInput q w.letters i.full.2.cuts
  have hv : validCutCoordinates i.full.2.cuts := ⟨i.strict.1.monotone,fun j => (i.strict.2 j).le⟩
  have hchron : absoluteChronological q.n (intervalNumber w.letters) v :=
    extractedCoordinates_absoluteChronological q.n w.letters _ hv
  have htime : AbsoluteTimeLimit q.n (intervalNumber w.letters) v T :=
    extractedCoordinates_absoluteTimeLimit q.n w.letters _ T ht
  rw [← hR]
  apply traceJetBound_of_axes R τ w i s _ (traceJetMajorant_nonneg hC hζ hκ _ _ _ _ _ _ _)
  rw [hR]
  intro q₀ r hr hrq I hI hd
  have h := hsharp q w.letters v hchron htime τ r hr hrq I hI
  have hx := p.traceAtInput_integral hdist τ i w
  have hb := absoluteJump_product_le i.full w.letters I hI hκ
  dsimp only at hx hb
  unfold v q at h
  rw [hx,hn] at h
  refine h.trans ?_
  rw [traceJetMajorant,←hd,pathVariation_rowIndex]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb ?_) (Real.exp_pos _).le
  unfold coefficientPower
  positivity

end CurvatureParameters

end Novikov
