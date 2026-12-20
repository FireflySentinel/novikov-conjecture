module

public import Novikov.PathGeneralDerivativeBound
public import Novikov.OperatorDomination
public import Novikov.RowDifferential

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function Filter IntegratedWords MeasureTheory Set
open scoped NNReal ContDiff Topology BigOperators

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instRealPathSeriesDerivatives : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def derivativeWordIntegrand (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    {s : RawSeries} (z : WordPoint G s) : A :=
  ((z.1.term.multiplier z.2 : ℝ):ℂ) • evaluateDerivativeTerm C α p z.1.term z.2 z.1.2.2 x y qx qy h

omit [CompleteSpace A] in
theorem derivativeWordIntegrand_measurable (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (s : AdmissibleSeries) :
    AEStronglyMeasurable (derivativeWordIntegrand C α p x y qx qy h) (wordMeasure G s.1) := by
  obtain ⟨T,c,K,hT,hK,hcount,hword⟩ := s.2
  apply aestronglyMeasurable_wordMeasure_iff.mpr
  intro i
  have hc := (hword i.1 i.term i.term_mem).2.1.continuousOn
  have he := evaluatedDerivativeScalar_continuousOn C i.term i.2.2 x y qx qy
  exact ((Complex.continuous_ofReal.comp_continuousOn hc).smul
    ((Complex.continuous_ofReal.comp_continuousOn he).smul
      (continuousOn_const (c:=coefficientAt α p (List.ofFn i.2.2) h)))).aestronglyMeasurable (orthant_measurable _)

omit [CompleteSpace A] in
theorem derivativeWordIntegrand_uniform_domination (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : AdmissibleSeries)
    (f₁ f₂ : TestForm G) (n₁ n₂ j : ℕ) :
    ∃ D : WordPoint G s.1→ℝ, Integrable D (wordMeasure G s.1) ∧
      ∀ᵐ z ∂wordMeasure G s.1, ∀ (x y : ChartTestValue G) (qx qy : List ℤ) (h : G),
        x.form=f₁ → y.form=f₂ → x.n=n₁ → y.n=n₂ → qx.length+qy.length≤j →
        (∀ i∈qx,i∈chartAxes x.n) → (∀ i∈qy,i∈chartAxes y.n) →
        ‖derivativeWordIntegrand (R.connection τ) α p x y qx qy h z‖≤D z := by
  obtain ⟨T,c,K,hT,hK,hcount,hword⟩ := s.2
  obtain ⟨L,hL,hb⟩ := regular_general_fixedDerivative_uniform R f₁ f₂ T hT c j
  let D := fixedWordBound (a:=s.1) p T (K 0) L (n₁+n₂) (13*(c+j)+4)
  refine ⟨D,fixedWordBound_integrable p hT (hK 0) hL _ _ (fun m=>hcount m 0),?_⟩
  apply ae_wordMeasure_iff.mpr
  intro i
  filter_upwards [ae_restrict_mem (orthant_measurable i.1)] with u hu
  intro x y qx qy h hx hy hn₁ hn₂ hj hqx hqy
  obtain ⟨hs,_,hSup,hK'⟩ := hword i.1 i.term i.term_mem
  by_cases ht : totalTime u≤T
  · have hu' : u∈timeSimplex i.1 T := ⟨hu,ht⟩
    have hv := hb x y qx qy hx hy hj hqx hqy τ i.1 i.term hs u hu' i.2.2
    rw [hn₁,hn₂] at hv
    have hmul : |i.term.multiplier u|≤(K 0)^(i.1+1) := hK' [] u hu
    change _ ≤ (timeSimplex i.1 T).indicator _ u
    rw [indicator_of_mem hu']
    simp only [derivativeWordIntegrand,evaluateDerivativeTerm,norm_smul,Complex.norm_real,Real.norm_eq_abs,fixedWordMass,mul_assoc]
    apply mul_le_mul hmul _ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (pow_nonneg (hK 0) _)
    exact mul_le_mul hv (coefficientAt_bound α p i.2.2 h) (norm_nonneg _) ((abs_nonneg _).trans hv)
  · have hu' : u∉timeSimplex i.1 T := fun hh=>ht hh.2
    change _ ≤ (timeSimplex i.1 T).indicator _ u
    rw [indicator_of_notMem hu']
    simp [derivativeWordIntegrand,hSup u hu (lt_of_not_ge ht)]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function Filter IntegratedWords MeasureTheory Set
open scoped NNReal ContDiff Topology BigOperators

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instRealPathSeriesCut : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def ChartTestValue.withCuts (x : ChartTestValue G) (v : Fin x.n→ℝ) (hv : validCutCoordinates v) : ChartTestValue G :=
  {x with v:=v,valid:=hv}

def derivativeWordChartIntegrand (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (v w : ℤ→ℝ) {s : RawSeries} (z : WordPoint G s) : A :=
  let W := expandWord (timeAssignment z.1.term.word z.2) z.1.2.2
  let F := localDerivs qx ((evaluateFirst C W x.form.charts) x.n x.labels)
  let H := localDerivs qy ((evaluateSecond C W y.form.charts) y.n y.labels)
  (z.1.term.multiplier z.2 * F v x.monomial * H w y.monomial) •
    coefficientAt α p (List.ofFn z.1.2.2) h

def derivativeWordCutIntegrand (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (j : ℤ) (t : ℝ) {s : RawSeries} (z : WordPoint G s) : A :=
  derivativeWordChartIntegrand C α p x y qx qy h (update (cutCoordinates x.v) j t) (cutCoordinates y.v) z

omit [Countable G] [CompleteSpace A] in
theorem derivativeWordCutIntegrand_eq (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (i : Fin x.n) (t : ℝ) (ht : validCutCoordinates (update x.v i t)) {s : RawSeries} (z : WordPoint G s) :
    derivativeWordCutIntegrand C α p x y qx qy h (i.val:ℤ) t z =
      derivativeWordIntegrand C α p (x.withCuts _ ht) y qx qy h z := by
  simp only [derivativeWordCutIntegrand,derivativeWordChartIntegrand,derivativeWordIntegrand,evaluateDerivativeTerm,evaluatedDerivativeScalar,
    ChartTestValue.withCuts,cutCoordinates_update,Complex.ofReal_mul,mul_smul]
  rfl

omit [Countable G] [CompleteSpace A] in
theorem derivativeWordCutIntegrand_hasDerivAt (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (j : ℤ) (t : ℝ) {s : RawSeries} (z : WordPoint G s) :
    HasDerivAt (fun t=>derivativeWordCutIntegrand C α p x y qx qy h j t z)
      (derivativeWordCutIntegrand C α p x y (j::qx) qy h j t z) t := by
  let W := expandWord (timeAssignment z.1.term.word z.2) z.1.2.2
  let f := evaluateFirst C W x.form.charts
  have hf : chartSmooth f := by
    unfold f
    rw [← smoothFirstWord_eval C W (⟨x.form.charts,x.form.smooth⟩ : SmoothChart G)]
    exact (smoothFirstWord C W (⟨x.form.charts,x.form.smooth⟩ : SmoothChart G)).property
  let F := localDerivs qx (f x.n x.labels)
  have hF : Gr.CD 1 (fun v=>F v x.monomial) :=
    ((localDerivs_smooth qx (f x.n x.labels) (hf x.n x.labels)) x.monomial).of_le (by simp)
  let H := localDerivs qy ((evaluateSecond C W y.form.charts) y.n y.labels) (cutCoordinates y.v) y.monomial
  have hD := hF.hasDerivAt_update le_rfl j (cutCoordinates x.v) t
  have hE := ((hD.const_mul (z.1.term.multiplier z.2)).mul_const H).smul_const
    (coefficientAt α p (List.ofFn z.1.2.2) h)
  exact hE

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function Filter IntegratedWords MeasureTheory Set
open scoped NNReal ContDiff Topology BigOperators

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instRealPathSeriesCutIntegral : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

omit [CompleteSpace A] in
theorem derivativeWordIntegrand_integrable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : AdmissibleSeries)
    (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (hqx : ∀ i∈qx,i∈chartAxes x.n) (hqy : ∀ i∈qy,i∈chartAxes y.n) :
    Integrable (derivativeWordIntegrand (R.connection τ) α p x y qx qy h) (wordMeasure G s.1) := by
  obtain ⟨D,hD,hB⟩ := derivativeWordIntegrand_uniform_domination R τ α p s
    x.form y.form x.n y.n (qx.length+qy.length)
  refine hD.mono' (derivativeWordIntegrand_measurable (R.connection τ) α p x y qx qy h s) ?_
  filter_upwards [hB] with z hz
  exact hz x y qx qy h rfl rfl rfl rfl le_rfl hqx hqy

theorem integral_derivativeWordIntegrand_eq (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : AdmissibleSeries)
    (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (hqx : ∀ i∈qx,i∈chartAxes x.n) (hqy : ∀ i∈qy,i∈chartAxes y.n) :
    (∫ z, derivativeWordIntegrand (R.connection τ) α p x y qx qy h z ∂wordMeasure G s.1) =
      ∑' m, ((s.1 m).map fun q=>evaluateIntegratedDerivative (R.connection τ) α p q x y qx qy h).sum := by
  rw [integral_wordMeasure_eq (derivativeWordIntegrand_integrable R τ α p s x y qx qy h hqx hqy)]
  apply tsum_congr
  intro m
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  let q := (s.1 m).get j
  change (∫ u in orthant m, ∑' g : Fin (m+1)→G,
    ((q.multiplier u:ℝ):ℂ) • evaluateDerivativeTerm (R.connection τ) α p q u g x y qx qy h) = _
  simp_rw [tsum_const_smul'']
  rfl

omit [CompleteSpace A] in
theorem integral_derivativeWordCut_hasDerivAt (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : AdmissibleSeries)
    (x y : ChartTestValue G) (qx qy : List ℤ) (h : G) (i : Fin x.n)
    (t : ℝ) (U : Set ℝ) (hU : U∈𝓝 t) (hv : ∀ r∈U,validCutCoordinates (update x.v i r))
    (hqx : ∀ j∈qx,j∈chartAxes x.n) (hqy : ∀ j∈qy,j∈chartAxes y.n) :
    HasDerivAt (fun r=>∫ z, derivativeWordCutIntegrand (R.connection τ) α p x y qx qy h (i.val:ℤ) r z
      ∂wordMeasure G s.1)
      (∫ z, derivativeWordCutIntegrand (R.connection τ) α p x y ((i.val:ℤ)::qx) qy h (i.val:ℤ) t z
        ∂wordMeasure G s.1) t := by
  let C := R.connection τ
  let F := fun r (z : WordPoint G s.1)=>derivativeWordCutIntegrand C α p x y qx qy h (i.val:ℤ) r z
  let F' := fun r (z : WordPoint G s.1)=>derivativeWordCutIntegrand C α p x y ((i.val:ℤ)::qx) qy h (i.val:ℤ) r z
  have hi : (i.val:ℤ)∈chartAxes x.n := by
    simp only [chartAxes,Finset.mem_Ico,Int.natCast_nonneg,true_and]
    exact_mod_cast i.isLt
  have hq : ∀ j∈(i.val:ℤ)::qx,j∈chartAxes x.n := by
    intro j hj
    exact (List.mem_cons.mp hj).elim (fun he=>he.symm ▸ hi) (hqx j)
  have hEq (r : ℝ) (hr : r∈U) :
      F r = derivativeWordIntegrand C α p (x.withCuts _ (hv r hr)) y qx qy h :=
    funext (derivativeWordCutIntegrand_eq C α p x y qx qy h i r (hv r hr))
  have hEq' (r : ℝ) (hr : r∈U) :
      F' r = derivativeWordIntegrand C α p (x.withCuts _ (hv r hr)) y ((i.val:ℤ)::qx) qy h :=
    funext (derivativeWordCutIntegrand_eq C α p x y ((i.val:ℤ)::qx) qy h i r (hv r hr))
  obtain ⟨D,hD,hB⟩ := derivativeWordIntegrand_uniform_domination R τ α p s
    x.form y.form x.n y.n (qx.length+qy.length+1)
  have ht := mem_of_mem_nhds hU
  have hm : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) (wordMeasure G s.1) :=
    Filter.eventually_of_mem hU fun r hr=>hEq r hr ▸ derivativeWordIntegrand_measurable C α p _ y qx qy h s
  have hI : Integrable (F t) (wordMeasure G s.1) := by
    rw [hEq t ht]
    exact derivativeWordIntegrand_integrable R τ α p s _ y qx qy h hqx hqy
  have hm' : AEStronglyMeasurable (F' t) (wordMeasure G s.1) := by
    rw [hEq' t ht]
    exact derivativeWordIntegrand_measurable C α p _ y _ qy h s
  have hBd : ∀ᵐ z ∂wordMeasure G s.1, ∀ r∈U,‖F' r z‖≤D z := by
    filter_upwards [hB] with z hz
    intro r hr
    rw [hEq' r hr]
    exact hz (x.withCuts _ (hv r hr)) y ((i.val:ℤ)::qx) qy h rfl rfl rfl rfl
      (by simp; omega) hq hqy
  have hdf : ∀ᵐ z ∂wordMeasure G s.1, ∀ r∈U,HasDerivAt (fun u=>F u z) (F' r z) r :=
    Filter.Eventually.of_forall fun z r _=>derivativeWordCutIntegrand_hasDerivAt C α p x y qx qy h _ r z
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hm hI hm' hBd hD hdf).2

end Novikov.PathCalculus


namespace Novikov.PathCalculus

open Gr Function Filter IntegratedWords MeasureTheory Set
open scoped NNReal ContDiff Topology BigOperators

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instRealPathSeriesSecondCut : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def derivativeWordSecondCutIntegrand (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (j : ℤ) (t : ℝ) {s : RawSeries} (z : WordPoint G s) : A :=
  derivativeWordChartIntegrand C α p x y qx qy h (cutCoordinates x.v) (update (cutCoordinates y.v) j t) z

omit [Countable G] [CompleteSpace A] in
theorem derivativeWordSecondCutIntegrand_eq (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (i : Fin y.n) (t : ℝ) (ht : validCutCoordinates (update y.v i t)) {s : RawSeries} (z : WordPoint G s) :
    derivativeWordSecondCutIntegrand C α p x y qx qy h (i.val:ℤ) t z =
      derivativeWordIntegrand C α p x (y.withCuts _ ht) qx qy h z := by
  simp only [derivativeWordSecondCutIntegrand,derivativeWordChartIntegrand,derivativeWordIntegrand,evaluateDerivativeTerm,evaluatedDerivativeScalar,
    ChartTestValue.withCuts,cutCoordinates_update,Complex.ofReal_mul,mul_smul]
  rfl

omit [Countable G] [CompleteSpace A] in
theorem derivativeWordSecondCutIntegrand_hasDerivAt (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (j : ℤ) (t : ℝ) {s : RawSeries} (z : WordPoint G s) :
    HasDerivAt (fun t=>derivativeWordSecondCutIntegrand C α p x y qx qy h j t z)
      (derivativeWordSecondCutIntegrand C α p x y qx (j::qy) h j t z) t := by
  let W := expandWord (timeAssignment z.1.term.word z.2) z.1.2.2
  let f := evaluateSecond C W y.form.charts
  have hf : chartSmooth f := by
    unfold f
    rw [← smoothSecondWord_eval C W (⟨y.form.charts,y.form.smooth⟩ : SmoothChart G)]
    exact (smoothSecondWord C W (⟨y.form.charts,y.form.smooth⟩ : SmoothChart G)).property
  let F := localDerivs qy (f y.n y.labels)
  have hF : Gr.CD 1 (fun v=>F v y.monomial) :=
    ((localDerivs_smooth qy (f y.n y.labels) (hf y.n y.labels)) y.monomial).of_le (by simp)
  let H := localDerivs qx ((evaluateFirst C W x.form.charts) x.n x.labels) (cutCoordinates x.v) x.monomial
  have hD := hF.hasDerivAt_update le_rfl j (cutCoordinates y.v) t
  exact (hD.const_mul (z.1.term.multiplier z.2*H)).smul_const (coefficientAt α p (List.ofFn z.1.2.2) h)

omit [CompleteSpace A] in
theorem integral_derivativeWordSecondCut_hasDerivAt (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : AdmissibleSeries)
    (x y : ChartTestValue G) (qx qy : List ℤ) (h : G) (i : Fin y.n)
    (t : ℝ) (U : Set ℝ) (hU : U∈𝓝 t) (hv : ∀ r∈U,validCutCoordinates (update y.v i r))
    (hqx : ∀ j∈qx,j∈chartAxes x.n) (hqy : ∀ j∈qy,j∈chartAxes y.n) :
    HasDerivAt (fun r=>∫ z, derivativeWordSecondCutIntegrand (R.connection τ) α p x y qx qy h (i.val:ℤ) r z
      ∂wordMeasure G s.1)
      (∫ z, derivativeWordSecondCutIntegrand (R.connection τ) α p x y qx ((i.val:ℤ)::qy) h (i.val:ℤ) t z
        ∂wordMeasure G s.1) t := by
  let C := R.connection τ
  let F := fun r (z : WordPoint G s.1)=>derivativeWordSecondCutIntegrand C α p x y qx qy h (i.val:ℤ) r z
  let F' := fun r (z : WordPoint G s.1)=>derivativeWordSecondCutIntegrand C α p x y qx ((i.val:ℤ)::qy) h (i.val:ℤ) r z
  have hi : (i.val:ℤ)∈chartAxes y.n := by
    simp only [chartAxes,Finset.mem_Ico,Int.natCast_nonneg,true_and]
    exact_mod_cast i.isLt
  have hq : ∀ j∈(i.val:ℤ)::qy,j∈chartAxes y.n := by
    intro j hj
    exact (List.mem_cons.mp hj).elim (fun he=>he.symm ▸ hi) (hqy j)
  have hEq (r : ℝ) (hr : r∈U) :
      F r = derivativeWordIntegrand C α p x (y.withCuts _ (hv r hr)) qx qy h :=
    funext (derivativeWordSecondCutIntegrand_eq C α p x y qx qy h i r (hv r hr))
  have hEq' (r : ℝ) (hr : r∈U) :
      F' r = derivativeWordIntegrand C α p x (y.withCuts _ (hv r hr)) qx ((i.val:ℤ)::qy) h :=
    funext (derivativeWordSecondCutIntegrand_eq C α p x y qx ((i.val:ℤ)::qy) h i r (hv r hr))
  obtain ⟨D,hD,hB⟩ := derivativeWordIntegrand_uniform_domination R τ α p s
    x.form y.form x.n y.n (qx.length+qy.length+1)
  have ht := mem_of_mem_nhds hU
  have hm : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) (wordMeasure G s.1) :=
    Filter.eventually_of_mem hU fun r hr=>hEq r hr ▸ derivativeWordIntegrand_measurable C α p x _ qx qy h s
  have hI : Integrable (F t) (wordMeasure G s.1) := by
    rw [hEq t ht]
    exact derivativeWordIntegrand_integrable R τ α p s x _ qx qy h hqx hqy
  have hm' : AEStronglyMeasurable (F' t) (wordMeasure G s.1) := by
    rw [hEq' t ht]
    exact derivativeWordIntegrand_measurable C α p x _ qx _ h s
  have hBd : ∀ᵐ z ∂wordMeasure G s.1, ∀ r∈U,‖F' r z‖≤D z := by
    filter_upwards [hB] with z hz
    intro r hr
    rw [hEq' r hr]
    exact hz x (y.withCuts _ (hv r hr)) qx ((i.val:ℤ)::qy) h rfl rfl rfl rfl
      (by simp; omega) hqx hq
  have hdf : ∀ᵐ z ∂wordMeasure G s.1, ∀ r∈U,HasDerivAt (fun u=>F u z) (F' r z) r :=
    Filter.Eventually.of_forall fun z r _=>derivativeWordSecondCutIntegrand_hasDerivAt C α p x y qx qy h _ r z
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hm hI hm' hBd hD hdf).2


end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function Filter IntegratedWords MeasureTheory Set
open scoped NNReal ContDiff Topology BigOperators

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instRealPathSeriesChart : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def evaluateSeriesChartDerivative (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (s : RawSeries) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (v : Fin x.n→ℝ) (w : Fin y.n→ℝ) : A :=
  ∫ z, derivativeWordChartIntegrand C α p x y qx qy h (cutCoordinates v) (cutCoordinates w) z ∂wordMeasure G s

theorem evaluateSeriesChartDerivative_eq (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : AdmissibleSeries)
    (x y : ChartTestValue G) (qx qy : List ℤ) (h : G) (v : Fin x.n→ℝ) (w : Fin y.n→ℝ)
    (hv : validCutCoordinates v) (hw : validCutCoordinates w)
    (hqx : ∀ i∈qx,i∈chartAxes x.n) (hqy : ∀ i∈qy,i∈chartAxes y.n) :
    evaluateSeriesChartDerivative (R.connection τ) α p s.1 x y qx qy h v w =
      ∑' m, ((s.1 m).map fun q=>evaluateIntegratedDerivative (R.connection τ) α p q
        (x.withCuts v hv) (y.withCuts w hw) qx qy h).sum := by
  rw [← integral_derivativeWordIntegrand_eq R τ α p s (x.withCuts v hv) (y.withCuts w hw) qx qy h hqx hqy]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z=>by
    simp only [derivativeWordChartIntegrand,derivativeWordIntegrand,evaluateDerivativeTerm,evaluatedDerivativeScalar,
      ChartTestValue.withCuts,Complex.ofReal_mul,mul_smul]
    rfl

theorem evaluateSeriesChartDerivative_zero (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : AdmissibleSeries)
    (x y : ChartTestValue G) (h : G) (v : Fin x.n→ℝ) (w : Fin y.n→ℝ)
    (hv : validCutCoordinates v) (hw : validCutCoordinates w) :
    evaluateSeriesChartDerivative (R.connection τ) α p s.1 x y [] [] h v w =
      evaluateSeries (R.connection τ) α p s.1 (x.withCuts v hv) (y.withCuts w hw) h := by
  rw [evaluateSeriesChartDerivative_eq R τ α p s x y [] [] h v w hv hw (by simp) (by simp)]
  rfl

omit [CompleteSpace A] in
theorem evaluateSeriesChartDerivative_first (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : AdmissibleSeries)
    (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (i : Fin x.n) (hxi : Chart.Interior x.v)
    (hqx : ∀ j∈qx,j∈chartAxes x.n) (hqy : ∀ j∈qy,j∈chartAxes y.n) :
    HasDerivAt (fun t=>evaluateSeriesChartDerivative (R.connection τ) α p s.1 x y qx qy h (update x.v i t) y.v)
      (evaluateSeriesChartDerivative (R.connection τ) α p s.1 x y ((i.val:ℤ)::qx) qy h x.v y.v) (x.v i) := by
  let U := {t : ℝ | Chart.Interior (update x.v i t)}
  have hc : Continuous (fun t : ℝ => update x.v i t) := continuous_const.update i continuous_id
  have hpoint : update x.v i (x.v i) ∈ {v | Chart.Interior v} := by
    rw [update_eq_self]
    exact hxi
  have hU : U∈𝓝 (x.v i) := hc.continuousAt.eventually
    ((openCuts_open x.n).mem_nhds hpoint)
  have hv (r : ℝ) (hr : r∈U) : validCutCoordinates (update x.v i r) :=
    ⟨hr.1.monotone,fun j=>(hr.2 j).2.le⟩
  have he : update (cutCoordinates x.v) (i.val:ℤ) (x.v i)=cutCoordinates x.v := by
    rw [← cutCoordinates_update,update_eq_self]
  simpa only [evaluateSeriesChartDerivative,derivativeWordCutIntegrand,cutCoordinates_update,he] using
    integral_derivativeWordCut_hasDerivAt R τ α p s x y qx qy h i (x.v i) U hU hv hqx hqy

omit [CompleteSpace A] in
theorem evaluateSeriesChartDerivative_second (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : AdmissibleSeries)
    (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (i : Fin y.n) (hyi : Chart.Interior y.v)
    (hqx : ∀ j∈qx,j∈chartAxes x.n) (hqy : ∀ j∈qy,j∈chartAxes y.n) :
    HasDerivAt (fun t=>evaluateSeriesChartDerivative (R.connection τ) α p s.1 x y qx qy h x.v (update y.v i t))
      (evaluateSeriesChartDerivative (R.connection τ) α p s.1 x y qx ((i.val:ℤ)::qy) h x.v y.v) (y.v i) := by
  let U := {t : ℝ | Chart.Interior (update y.v i t)}
  have hc : Continuous (fun t : ℝ => update y.v i t) := continuous_const.update i continuous_id
  have hpoint : update y.v i (y.v i) ∈ {v | Chart.Interior v} := by
    rw [update_eq_self]
    exact hyi
  have hU : U∈𝓝 (y.v i) := hc.continuousAt.eventually
    ((openCuts_open y.n).mem_nhds hpoint)
  have hv (r : ℝ) (hr : r∈U) : validCutCoordinates (update y.v i r) :=
    ⟨hr.1.monotone,fun j=>(hr.2 j).2.le⟩
  have he : update (cutCoordinates y.v) (i.val:ℤ) (y.v i)=cutCoordinates y.v := by
    rw [← cutCoordinates_update,update_eq_self]
  simpa only [evaluateSeriesChartDerivative,derivativeWordSecondCutIntegrand,cutCoordinates_update,he] using
    integral_derivativeWordSecondCut_hasDerivAt R τ α p s x y qx qy h i (y.v i) U hU hv hqx hqy

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function Filter IntegratedWords MeasureTheory Set
open scoped NNReal ContDiff Topology BigOperators

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instRealPathSeriesClosed : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

omit [Countable G] [CompleteSpace A] in
theorem derivativeWordChartIntegrand_continuous (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    {s : RawSeries} (z : WordPoint G s) :
    Continuous (fun v : (Fin x.n→ℝ)×(Fin y.n→ℝ)=>
      derivativeWordChartIntegrand C α p x y qx qy h (cutCoordinates v.1) (cutCoordinates v.2) z) := by
  let W := expandWord (timeAssignment z.1.term.word z.2) z.1.2.2
  let f := smoothFirstWord C W (⟨x.form.charts,x.form.smooth⟩ : SmoothChart G)
  let g := smoothSecondWord C W (⟨y.form.charts,y.form.smooth⟩ : SmoothChart G)
  have hx := (CD_cutCoordinates (n:=x.n) ((localDerivs_smooth qx _ (f.property x.n x.labels)) x.monomial)).continuous
  have hy := (CD_cutCoordinates (n:=y.n) ((localDerivs_smooth qy _ (g.property y.n y.labels)) y.monomial)).continuous
  have hX := hx.comp (continuous_fst : Continuous (fun v : (Fin x.n→ℝ)×(Fin y.n→ℝ)=>v.1))
  have hY := hy.comp (continuous_snd : Continuous (fun v : (Fin x.n→ℝ)×(Fin y.n→ℝ)=>v.2))
  have he := (((continuous_const (y:=z.1.term.multiplier z.2)).mul hX).mul hY).smul
    (continuous_const (y:=coefficientAt α p (List.ofFn z.1.2.2) h))
  convert he using 1
  funext v
  simp only [derivativeWordChartIntegrand,W,Function.comp_def,smoothFirstWord_eval,smoothSecondWord_eval,f,g]
  rfl

omit [CompleteSpace A] in
theorem evaluateSeriesChartDerivative_continuousOn (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : AdmissibleSeries)
    (x y : ChartTestValue G) (qx qy : List ℤ) (h : G)
    (hqx : ∀ j∈qx,j∈chartAxes x.n) (hqy : ∀ j∈qy,j∈chartAxes y.n) :
    ContinuousOn (fun v : (Fin x.n→ℝ)×(Fin y.n→ℝ)=>
      evaluateSeriesChartDerivative (R.connection τ) α p s.1 x y qx qy h v.1 v.2)
      {v | validCutCoordinates v.1 ∧ validCutCoordinates v.2} := by
  let U : Set ((Fin x.n→ℝ)×(Fin y.n→ℝ)) := {v | validCutCoordinates v.1 ∧ validCutCoordinates v.2}
  let C := R.connection τ
  let F (v : (Fin x.n→ℝ)×(Fin y.n→ℝ)) := fun z : WordPoint G s.1=>
    derivativeWordChartIntegrand C α p x y qx qy h (cutCoordinates v.1) (cutCoordinates v.2) z
  have hF (v : (Fin x.n→ℝ)×(Fin y.n→ℝ)) (hv : v∈U) :
      F v = derivativeWordIntegrand C α p (x.withCuts v.1 hv.1) (y.withCuts v.2 hv.2) qx qy h := by
    funext z
    simp only [F,derivativeWordChartIntegrand,derivativeWordIntegrand,evaluateDerivativeTerm,evaluatedDerivativeScalar,
      ChartTestValue.withCuts,Complex.ofReal_mul,mul_smul]
    rfl
  obtain ⟨D,hD,hB⟩ := derivativeWordIntegrand_uniform_domination R τ α p s
    x.form y.form x.n y.n (qx.length+qy.length)
  intro v hv
  change Tendsto (fun w=>∫ z,F w z ∂wordMeasure G s.1) (𝓝[U] v)
    (𝓝 (∫ z,F v z ∂wordMeasure G s.1))
  refine tendsto_integral_filter_of_dominated_convergence (μ:=wordMeasure G s.1) (l:=𝓝[U] v)
    (F:=F) (f:=F v) D ?_ ?_ hD ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [hF w hw]
    exact derivativeWordIntegrand_measurable C α p _ _ qx qy h s
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [hF w hw]
    exact hB.mono fun z hz=>hz (x.withCuts w.1 hw.1) (y.withCuts w.2 hw.2) qx qy h rfl rfl rfl rfl le_rfl hqx hqy
  · exact Filter.Eventually.of_forall fun z=>
      (derivativeWordChartIntegrand_continuous C α p x y qx qy h z).continuousWithinAt.tendsto

end Novikov.PathCalculus
