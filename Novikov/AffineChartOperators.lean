module

public import Novikov.AffineChartPullback
public import Novikov.PathFiniteChartOperators

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function Set
open scoped Classical ContDiff NNReal

variable {G : Type*} [Group G]

theorem AffineCompatible.translation {f : ChartFamily G} (hf : AffineCompatible f) (g : G) :
    AffineCompatible (translationOperator g f) := by
  intro n k b b' e U hU hV he v hv
  exact hf n k (fun i => g⁻¹*b i) (fun i => g⁻¹*b' i) e U hU hV
    (fun w hw h h' => by
      change ((cutsToChart b w h).translate g⁻¹).path = ((cutsToChart b' (w∘e) h').translate g⁻¹).path
      rw [Chart.translate_path,Chart.translate_path,he w hw h h']) v hv

omit [Group G] in
theorem AffineCompatible.parity {f : ChartFamily G} (hf : AffineCompatible f) : AffineCompatible (parityOperator f) := by
  intro n k b b' e U hU hV he v hv
  simp only [parityOperator_def,Gr.pull,hf n k b b' e U hU hV he v hv,← Gr.bar_push]

theorem AffineCompatible.curvature {f : ChartFamily G} (hf : AffineCompatible f) (R : RegularPathConnection G)
    (τ : Icc (0:ℝ) 1) : AffineCompatible ((R.connection τ).O f) := by
  intro n k b b' e U hU hV he v hv
  have hs : chartSmooth (R.connection τ).form := fun n b => Gr.GCD.oneForm ((R.connection τ).smooth n b)
  have hcurv := (R.affineCompatible_form τ).d hs (R.finiteDependence τ)
  simp only [ChartConnection.O,Gr.pull,map_mul]
  exact congrArg₂ (·*·) (hcurv n k b b' e U hU hV he v hv) (hf n k b b' e U hU hV he v hv)

theorem AffineCompatible.differential {f : ChartFamily G} (hf : AffineCompatible f) (R : RegularPathConnection G)
    (τ : Icc (0:ℝ) 1) (hs : chartSmooth f) (hdep : chartFiniteDependence f) :
    AffineCompatible ((R.connection τ).D f) := by
  intro n k b b' e U hU hV he v hv
  have hd := hf.d hs hdep n k b b' e U hU hV he v hv
  have hform := R.affineCompatible_form τ n k b b' e U hU hV he v hv
  have h := hf n k b b' e U hU hV he v hv
  simp only [ChartConnection.D,covariant,Gr.pull,map_add,map_mul]
  exact congrArg₂ (·+·) hd (congrArg₂ (·*·) hform h)

theorem AffineCompatible.K {f : ChartFamily G} (hf : AffineCompatible f) (hs : chartSmooth f) (ha : ValidAxisSupport f)
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (u : ℝ≥0) : AffineCompatible ((R.connection τ).K u f) := by
  intro n k b b' e U hU hV he v hv
  simp only [ChartConnection.K,Gr.pull,← cutCoordinates_comp,evalAtTime,weightedK,horizontal]
  change Gr.omitAxis n (weightedPullback _ _ _ _ (relativeCoordinates v u)) =
    Gr.push (cutReindex e) (Gr.omitAxis k (weightedPullback _ _ _ _ (relativeCoordinates (v ∘ e) u)))
  rw [hf.weightedValue e b b' U hU hV he v hv hs ha R τ u,
    push_omitAxis_unique _ _ _ (cutReindex_new_iff e)]

theorem AffineCompatible.H {f : ChartFamily G} (hf : AffineCompatible f) (hs : chartSmooth f) (ha : ValidAxisSupport f)
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (u : ℝ≥0) : AffineCompatible ((R.connection τ).H u f) := by
  intro n k b b' e U hU hV he v hv
  simp only [ChartConnection.H,Gr.pull,← cutCoordinates_comp,evalAtTime,weightedH,vertical]
  change Gr.ins n (weightedPullback _ _ _ _ (relativeCoordinates v u)) =
    Gr.push (cutReindex e) (Gr.ins k (weightedPullback _ _ _ _ (relativeCoordinates (v ∘ e) u)))
  rw [hf.weightedValue e b b' U hU hV he v hv hs ha R τ u]
  exact (push_ins_supported _ _ _ (cutReindex_new_iff e) _ _
    (weightedPullback_axes (R.connection τ) ha _ _ ⟨(hV v hv).1.comp e.monotone,fun _ => (hV v hv).2 _⟩ u)).symm

theorem AffineCompatible.L {f : ChartFamily G} (hf : AffineCompatible f) (hs : chartSmooth f) (ha : ValidAxisSupport f)
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (u : ℝ≥0) : AffineCompatible ((R.connection τ).L u f) := by
  intro n k b b' e U hU hV he v hv
  have hK := hf.K hs ha R τ u n k b b' e U hU hV he v hv
  rw [Gr.pull,← cutCoordinates_comp] at hK
  simp only [ChartConnection.L,evalAtTime,weightedL,Gr.pull,← cutCoordinates_comp,map_mul]
  change curvatureIntegral _ _ (relativeCoordinates v u) * (R.connection τ).K u f n b (cutCoordinates v) =
    Gr.push (cutReindex e) (curvatureIntegral _ _ (relativeCoordinates (v ∘ e) u)) *
      Gr.push (cutReindex e) ((R.connection τ).K u f k b' (cutCoordinates (v ∘ e)))
  rw [affineCurvatureIntegralValue e b b' U hU hV he v hv R τ u,hK]

theorem AffineCompatible.Y {f : ChartFamily G} (hf : AffineCompatible f) (hs : chartSmooth f) (ha : ValidAxisSupport f)
    (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (u : ℝ≥0) : AffineCompatible ((R.connection τ).Y u f) := by
  intro n k b b' e U hU hV he v hv
  have hH := hf.H hs ha R τ u n k b b' e U hU hV he v hv
  rw [Gr.pull,← cutCoordinates_comp] at hH
  simp only [ChartConnection.Y,evalAtTime,weightedY,Gr.pull,← cutCoordinates_comp,map_mul,map_neg]
  change -(curvatureIntegral _ _ (relativeCoordinates v u) * (R.connection τ).H u f n b (cutCoordinates v)) =
    -(Gr.push (cutReindex e) (curvatureIntegral _ _ (relativeCoordinates (v ∘ e) u)) *
      Gr.push (cutReindex e) ((R.connection τ).H u f k b' (cutCoordinates (v ∘ e))))
  rw [affineCurvatureIntegralValue e b b' U hU hV he v hv R τ u,hH]

structure AffineRegular (f : ChartFamily G) : Prop where
  smooth : chartSmooth f
  finite : FiniteChartFamily f
  affine : AffineCompatible f

namespace AffineRegular

theorem testForm (f : TestForm G) : AffineRegular f.charts :=
  ⟨f.smooth,⟨f.finiteAxes,f.finiteDependence⟩,f.affineCompatible⟩

theorem translation {f : ChartFamily G} (hf : AffineRegular f) (g : G) : AffineRegular (translationOperator g f) :=
  ⟨fun n _ => hf.smooth n _,hf.finite.translation f g,hf.affine.translation g⟩

omit [Group G] in
theorem parity {f : ChartFamily G} (hf : AffineRegular f) : AffineRegular (parityOperator f) :=
  ⟨fun n b => (hf.smooth n b).bar,hf.finite.parity f,hf.affine.parity⟩

theorem differential {f : ChartFamily G} (hf : AffineRegular f) (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) :
    AffineRegular ((R.connection τ).D f) :=
  ⟨fun n b => covariant_smooth (Gr.GCD.oneForm ((R.connection τ).smooth n b)) (hf.smooth n b),
    hf.finite.differential R τ f,hf.affine.differential R τ hf.smooth hf.finite.2⟩

theorem differential_iterate {f : ChartFamily G} (hf : AffineRegular f) (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (m : ℕ) :
    AffineRegular ((R.connection τ).D^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [iterate_succ_apply']; exact ih.differential R τ

theorem singleWord {f : ChartFamily G} (hf : AffineRegular f) (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1)
    (l : List (SingleLetter G)) : AffineRegular (applySingleWord (R.connection τ) l f) := by
  induction l with
  | nil => exact hf
  | cons a l ih =>
    refine ⟨smooth_single_word _ _ hf.smooth,hf.finite.singleWord R τ _ f,?_⟩
    cases a with
    | translate g => exact ih.affine.translation g
    | curvature => exact ih.affine.curvature R τ
    | interval k u =>
      have ha := ValidAxisSupport.of_finiteAxes ih.finite.1
      cases k
      · exact ih.affine.H ih.smooth ha R τ u
      · exact ih.affine.Y ih.smooth ha R τ u
      · exact ih.affine.K ih.smooth ha R τ u
      · exact ih.affine.L ih.smooth ha R τ u

theorem smoothedWord {f : ChartFamily G} (hf : AffineRegular f) (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1)
    (w : SmoothedWord G) : AffineRegular (w.operator (R.connection τ) f) := by
  have h := (hf.singleWord R τ w.letters).differential_iterate R τ w.outer
  cases hw : w.parity
  · simpa [SmoothedWord.operator,hw] using h
  · simpa [SmoothedWord.operator,hw] using h.parity

end AffineRegular

end Novikov.PathCalculus
