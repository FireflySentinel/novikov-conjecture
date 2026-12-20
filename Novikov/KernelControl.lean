module

public import NovikovDefinitions.KernelControl
public import NovikovDefinitions.KernelEstimates

public import Novikov.ScoreRows
public import Novikov.SeriesSampleContinuity

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Set Filter Function
open scoped Matrix.Norms.Operator ENNReal

theorem countable_of_generators {G K : Type*} [Group G] [Fintype K] (P : Group.Generators G K) :
    Countable G := by
  apply Function.Surjective.countable (f := fun w : List (K × Bool) => P.wordProd w)
  intro g
  obtain ⟨w,_,hw⟩ := (P.wordLength_le_iff g).mp (le_refl (P.wordLength g))
  exact ⟨w,hw⟩

variable {G A : Type*} [SeminormedGroup G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] (p : Matrix d d (CutAlgebra α))
    {D H T ζ γ c κ₀ : ℝ} {s N n : ℕ}



variable [DecidableEq G] [Countable G]

namespace KernelControl

variable {p} (h : KernelControl p κ₀ D H T ζ γ c s N n) {l : RawSeries}
    (hl : KernelSyntax D T s l) (hq : ∀ m, ∀ q ∈ l m, NormalWord q.word)

include hl hq in
theorem atParameter (τ : Icc (0:ℝ) 1) :
    PairEntryEstimate (h.rows.regular.connection τ) (RowIndex.weight (κ₀/12) ζ n (pathVariation dist))
      h.rows.position (radius n) none (κ₀/2) H T ζ n (γ/4*n) l := by
  simpa only [kernelLoss,ite_true,sub_zero] using h.rows.estimate τ none (by simp) hl hq

include hl hq in
theorem absolute (τ : Icc (0:ℝ) 1) :
    AbsoluteBounds p (h.rows.regular.connection τ) (RowIndex.weight (κ₀/12) ζ n (pathVariation dist))
      h.rows.position (radius n) γ c n l :=
  envelope_absolute p (half_pos h.moment).le (zero_le_one.trans h.coefficient) (zero_le_one.trans h.growth)
    h.scaling.le hl h.envelope (h.atParameter hl hq τ)

include hl hq in
theorem bad (t : Side) :
    absoluteSum (h.rows.regular.connection ⟨1,by norm_num⟩)
      (RowIndex.weight (κ₀/12) ζ n (pathVariation dist)) p h.rows.position (radius n) (some t) l ≤
        ENNReal.ofReal (Real.exp (-100*(γ*n))) := by
  apply envelope_bad p (half_pos h.moment).le (zero_le_one.trans h.coefficient)
    (zero_le_one.trans h.growth) h.scaling.le hl h.envelope
  exact h.rows.estimate ⟨1,by norm_num⟩ (some t) (fun _ => rfl) hl hq

include hl hq in
theorem dominating :
    ∃ M : WordPoint G l → ℝ, Integrable M (wordMeasure G l) ∧
      ∀ᵐ x ∂wordMeasure G l, 0 ≤ M x ∧ ∀ τ : Icc (0:ℝ) 1,
        absoluteTerm x (h.rows.regular.connection τ) (RowIndex.weight (κ₀/12) ζ n (pathVariation dist))
          p h.rows.position (radius n) none ≤ ENNReal.ofReal (M x) := by
  have hD := zero_le_one.trans h.coefficient
  have hH := zero_le_one.trans h.growth
  have hζ := h.scaling.le
  refine ⟨_,envelope_integrable p (half_pos h.moment).le hD hH hζ hl h.envelope,?_⟩
  have hr : ∀ᵐ x : WordPoint G l ∂wordMeasure G l, RegularTimes x.2 :=
    ae_wordMeasure_iff.mpr fun k => regularTimes_ae k.1
  filter_upwards [hr] with x hx
  refine ⟨wordMajorant_nonneg p (by positivity) hζ x,fun τ => ?_⟩
  exact absoluteTerm_le_majorant p _ _ _ _ _ hD hH hζ hl x (h.atParameter hl hq τ x hx)

attribute [local instance] transferMatrixNorm transferMatrixENorm transferMatrixComplete

include hl hq in
theorem sampleContinuous {X : Type*} [Fintype X] (cells : X → Set (RowIndex G))
    (points : X → RowIndex G) (hcell : ∀ j, MeasurableSet (cells j))
    (hd : Pairwise (Disjoint on cells)) (ha : IsAdmissible l) :
    Continuous (fun τ => seriesSample (h.rows.regular.connection τ)
      (RowIndex.weight (κ₀/12) ζ n (pathVariation dist)) h.rows.position cells points p l) := by
  obtain ⟨M,hM,he⟩ := h.dominating hl hq
  rw [h.rows.connection] at he ⊢
  exact curvature_seriesSample_continuous h.rows.parameters (κ₀/12) ζ n p h.rows.position (radius n)
    cells points hcell hd ha hq (fun g x y => dist_mul_left g x y) M hM he

end KernelControl

end Novikov.PathCalculus
