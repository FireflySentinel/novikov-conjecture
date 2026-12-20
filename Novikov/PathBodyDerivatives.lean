module

public import Novikov.PathTransportDerivatives
public import Novikov.PathPrefixDerivatives
public import Novikov.PathTraceFactorBounds

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators NNReal

variable {G : Type*} [Group G]

theorem weightedBody_smooth (C : ChartConnection G) (n : ℕ) (labels : Fin (n+1)→G) (k : IntervalKind) :
    Gr.GCD ∞ (weightedBody (chartAxes n) (n:ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) k).coefficient := by
  let c := pulledConnectionCoeff (chartAxes n) (n:ℤ) (C.coeff (n+1) (Fin.snoc labels 1))
  have hc (i : ℤ) := pulledConnectionCoeff_smooth (chartAxes n) (n:ℤ) _ (C.smooth (n+1) (Fin.snoc labels 1)) i
  have hρ : Gr.CD ∞ (transportWeight (n:ℤ) c) := by
    change Gr.CD ∞ (fun v=>Real.exp (timeIntegral (n:ℤ) (fun w=>c w (n:ℤ)) v))
    exact Gr.CD.comp Real.contDiff_exp (cd_timeIntegral _ (hc _))
  have hy : Gr.GCD ∞ (curvatureIntegral (n:ℤ) c) := curvatureIntegral_smooth _ _ hc
  cases k
  · exact Gr.GCD.scalar hρ
  · exact hy.mul (Gr.GCD.scalar hρ)
  · exact Gr.GCD.scalar hρ
  · exact hy.mul (Gr.GCD.scalar hρ)

theorem regular_weightedBody_deriv_bound (R : RegularPathConnection G) (T : ℝ) (hT : 0 ≤ T) (s : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ τ n labels (v : Fin n→ℝ), validCutCoordinates v →
      ∀ u : ℝ≥0, (u:ℝ) ≤ T → ∀ k I (l : List ℤ), l.length ≤ s →
      let f := (weightedBody (chartAxes n) (n:ℤ) ((R.connection τ).coeff (n+1) (Fin.snoc labels 1)) k).coefficient
      let w := update (cutCoordinates v) (n:ℤ) (u:ℝ)
      |formCoordinateDerivs l (fun z=>f z I) w|  ≤  D := by
  obtain ⟨A,B,hA,hB,h⟩ := regular_interval_derivative_bounds R T hT s
  let D := max B ((2:ℝ)^s*A*B)
  refine ⟨D,hB.trans (le_max_left _ _),?_⟩
  intro τ n labels v hv u hu k I l hl
  let c := pulledConnectionCoeff (chartAxes n) (n:ℤ) ((R.connection τ).coeff (n+1) (Fin.snoc labels 1))
  let w := update (cutCoordinates v) (n:ℤ) (u:ℝ)
  let ρ := transportWeight (n:ℤ) c
  let y := curvatureIntegral (n:ℤ) c
  have hc (i : ℤ) := pulledConnectionCoeff_smooth (chartAxes n) (n:ℤ) _ ((R.connection τ).smooth (n+1) (Fin.snoc labels 1)) i
  have hρ : Gr.CD ∞ ρ := by
    change Gr.CD ∞ (fun v=>Real.exp (timeIntegral (n:ℤ) (fun w=>c w (n:ℤ)) v))
    exact Gr.CD.comp Real.contDiff_exp (cd_timeIntegral _ (hc _))
  have hy : Gr.GCD ∞ y := curvatureIntegral_smooth _ _ hc
  have hs : |formCoordinateDerivs l (fun z=>Gr.scalar (ρ z) I) w| ≤ D := by
    simp only [Gr.scalar_apply]
    by_cases hI : I=∅
    · simp only [hI,ite_true]
      exact (h τ n labels v hv u hu I l hl).2.1.trans (le_max_left _ _)
    · simp only [hI,ite_false,formCoordinateDerivs_zero,abs_zero]
      exact hB.trans (le_max_left _ _)
  have hm : |formCoordinateDerivs l (fun z=>(y z*Gr.scalar (ρ z)) I) w| ≤ D := by
    simp only [Gr.mul_scalar_apply]
    have hb := coordinateDerivatives_product_bound l (fun z=>y z I) ρ (hy I) hρ w A B hA hB (by
      intro r hr
      exact ⟨(h τ n labels v hv u hu I r (hr.trans hl)).2.2,(h τ n labels v hv u hu I r (hr.trans hl)).2.1⟩)
    exact hb.trans ((show (2:ℝ)^l.length*A*B  ≤  (2:ℝ)^s*A*B by gcongr; norm_num).trans (le_max_right _ _))
  cases k
  · exact hs
  · exact hm
  · exact hs
  · exact hm

theorem linearCoordinates_localForm_smooth (S T : Finset ℤ) (a : ℤ→ℤ→ℝ) (f : LocalForm)
    (hf : Gr.GCD ∞ f) (hdep : DependsOnAxes S f) : Gr.GCD ∞ (f ∘ linearCoordinates T a) := by
  intro I
  exact linearCoordinates_smooth S T a (fun v=>f v I) (hf I)
    (fun v w he=>congrArg (fun x : Gr ℝ=>x I) (hdep v w he))

theorem prefixAbsolute_derivative_bound (n r m N : ℕ) (hr : r ≤ m) (f : LocalForm) (hf : Gr.GCD ∞ f)
    (haxes : ∀ v, supportedOn (chartAxes (n+r)) (f v)) (hdep : DependsOnAxes (chartAxes N) f)
    (hN : N ≤ n+m) (hq : ∀ v, f (linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r) v) =
      f (concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v)))
    (v : ℤ→ℝ) (l : List ℤ) (D : ℝ) (hD : 0 ≤ D)
    (hb : ∀ I (q : List ℤ), q.length=l.length →
      |formCoordinateDerivs q (fun w=>f w I) (linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r) v)| ≤ D) :
    ∀ I, |formCoordinateDerivs l (fun w=>absoluteTimeForm n m (concatMotionPullback n r f) w I) v|  ≤ 
      (1+(n+m:ℕ):ℝ)^ (l.length+1)*D := by
  let g := f ∘ linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r)
  have hg : Gr.GCD ∞ g := linearCoordinates_localForm_smooth _ _ _ _ hf hdep
  have haxes' (w : ℤ→ℝ) : supportedOn (chartAxes (n+r)) (g w) := haxes _
  have hcoef (I : Finset ℤ) : |localDerivs l g v I| ≤ (N:ℝ)^l.length*D := by
    rw [localDerivs_coeff]
    exact linearCoordinates_derivs_bound (chartAxes N) (chartAxes (n+m)) (prefixTimeMatrix n r)
       (fun i _ j _=>prefixTimeMatrix_bound _ _ _ _) (fun w=>f w I) (hf I)
       (fun x y h=>congrArg (fun z : Gr ℝ=>z I) (hdep x y h)) v l D hD (hb I) |>.trans_eq (by rw [chartAxes_card])
  have he (I : Finset ℤ) : (fun w=>absoluteTimeForm n m (concatMotionPullback n r f) w I) =
      fun w=>absoluteMotionHom n r (g w) I := by
    funext w
    rw [absoluteTimeForm_prefix n r m hr _ haxes]
    change _ = absoluteMotionHom n r (f (linearCoordinates _ _ w)) I
    rw [hq]
  intro I
  rw [he,← localDerivs_coeff,absoluteMotionHom_derivs n r g hg haxes']
  have hsup : supportedOn (chartAxes (n+r)) (localDerivs l g v) := by
    intro J hJ
    rw [localDerivs_coeff,show (fun w=>g w J)=fun _=>0 from funext fun w=>haxes' w J hJ,formCoordinateDerivs_zero]
  let B := (N:ℝ)^l.length*D
  have hB : 0 ≤ B := by unfold B; positivity
  have hi (J : Finset ℤ) : |Gr.interior (chartAxes (n+r)) (localDerivs l g v) J| ≤ ((n+r:ℕ):ℝ)*B := by
    simpa [chartAxes_card] using interior_coeff_bound (chartAxes (n+r)) _ B hB hcoef J
  calc
    _  ≤  B+((n+r:ℕ):ℝ)*B := absoluteMotionHom_coeff_bound_all n r _ hsup B _ hB (by positivity) hcoef hi I
    _ = (1+((n+r:ℕ):ℝ))*((N:ℝ)^l.length*D) := by unfold B; ring
    _  ≤  (1+((n+m:ℕ):ℝ))^ (l.length+1)*D := by
      rw [pow_succ']
      calc
        _  ≤  (1+((n+m:ℕ):ℝ))*((1+((n+m:ℕ):ℝ))^l.length*D) := by
          have hnr : ((n+r:ℕ):ℝ) ≤ ((n+m:ℕ):ℝ) := by exact_mod_cast Nat.add_le_add_left hr n
          have hN' : (N:ℝ) ≤ ((n+m:ℕ):ℝ) := by exact_mod_cast hN
          have hN'' : (N:ℝ) ≤ 1+((n+m:ℕ):ℝ) := by linarith
          gcongr
        _ = _ := by ring

end Novikov.PathCalculus
