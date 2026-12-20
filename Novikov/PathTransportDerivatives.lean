module

public import Novikov.PathAffineDerivatives
public import Novikov.PathFullMotionDerivativeBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators NNReal

theorem coordinateDerivatives_add (l : List ℤ) (f g : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f) (hg : Gr.CD ∞ g) :
    formCoordinateDerivs l (fun v=>f v+g v) = fun v=>formCoordinateDerivs l f v+formCoordinateDerivs l g v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [formCoordinateDerivs,ih]
    funext v
    exact Gr.pd_add ((form_coordinate_derivs_smooth l _ hf).of_le (by simp)) ((form_coordinate_derivs_smooth l _ hg).of_le (by simp)) i v

theorem coordinateDerivatives_product_bound (l : List ℤ) (f g : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f) (hg : Gr.CD ∞ g)
    (v : ℤ→ℝ) (A B : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (h : ∀ r : List ℤ, r.length ≤ l.length → |formCoordinateDerivs r f v| ≤ A ∧ |formCoordinateDerivs r g v| ≤ B) :
    |formCoordinateDerivs l (fun w=>f w*g w) v|  ≤  (2:ℝ)^l.length*A*B := by
  induction l using List.reverseRecOn generalizing f g with
  | nil =>
    rw [formCoordinateDerivs,abs_mul,List.length_nil,pow_zero,one_mul]
    exact mul_le_mul (h [] le_rfl).1 (h [] le_rfl).2 (abs_nonneg _) hA
  | append_singleton l i ih =>
    rw [coordinateDerivatives_append]
    have he : formCoordinateDerivs [i] (fun w=>f w*g w) = fun w=>Gr.pd i f w*g w+f w*Gr.pd i g w := by
      funext w
      simpa [formCoordinateDerivs,add_comm] using Gr.pd_mul (hf.of_le (by simp)) (hg.of_le (by simp)) i w
    rw [he,coordinateDerivatives_add]
    · have hf' := hf.pd (m:=∞) (by simp) i
      have hg' := hg.pd (m:=∞) (by simp) i
      have H₁ := ih (Gr.pd i f) g hf' hg (by
        intro r hr
        refine ⟨?_,(h r (by simp; omega)).2⟩
        have H := (h (r++[i]) (by simp; omega)).1
        simpa [coordinateDerivatives_append,formCoordinateDerivs] using H)
      have H₂ := ih f (Gr.pd i g) hf hg' (by
        intro r hr
        refine ⟨(h r (by simp; omega)).1,?_⟩
        have H := (h (r++[i]) (by simp; omega)).2
        simpa [coordinateDerivatives_append,formCoordinateDerivs] using H)
      calc
        _  ≤  _ := abs_add_le _ _
        _  ≤  (2:ℝ)^l.length*A*B+(2:ℝ)^l.length*A*B := add_le_add H₁ H₂
        _ = _ := by simp [List.length_append,pow_succ]; ring
    · exact (hf.pd (by simp) i).mul hg
    · exact hf.mul (hg.pd (by simp) i)

theorem coordinateDerivatives_exp_bound (s : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : (ℤ→ℝ)→ℝ) (_hf : Gr.CD ∞ f) (v : ℤ→ℝ),
      (∀ l : List ℤ, l.length ≤ s → |formCoordinateDerivs l f v| ≤ M) →
      ∀ l : List ℤ, l.length ≤ s → |formCoordinateDerivs l (fun w=>Real.exp (f w)) v| ≤ A := by
  induction s with
  | zero =>
    refine ⟨Real.exp M,Real.exp_nonneg _,?_⟩
    intro f hf v h l hl
    have he : l=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst l
    change |Real.exp (f v)| ≤ Real.exp M
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_monotone ((le_abs_self _).trans (h [] le_rfl))
  | succ s ih =>
    obtain ⟨A,hA,h⟩ := ih
    refine ⟨max A ((2:ℝ)^s*M*A),hA.trans (le_max_left _ _),?_⟩
    intro f hf v hM' l hl
    have he (r : List ℤ) (hr : r.length ≤ s) := h f hf v (fun q hq=>hM' q (by omega)) r hr
    by_cases hl' : l.length ≤ s
    · exact (he l hl').trans (le_max_left _ _)
    · induction l using List.reverseRecOn with
      | nil => simp at hl'
      | append_singleton l i _ =>
        rw [coordinateDerivatives_append]
        have he' : formCoordinateDerivs [i] (fun w=>Real.exp (f w)) = fun w=>Gr.pd i f w * Real.exp (f w) := by
          funext w
          simpa [formCoordinateDerivs,Gr.pd,mul_comm] using ((hf.hasDerivAt (by simp) i w).exp).deriv
        rw [he']
        have hl₂ : l.length=s := by simp at hl hl'; omega
        have hb := coordinateDerivatives_product_bound l (Gr.pd i f) (fun w=>Real.exp (f w)) (hf.pd (by simp) i)
          (Gr.CD.comp Real.contDiff_exp hf) v M A hM hA (by
            intro r hr
            refine ⟨?_,he r (by omega)⟩
            have H := hM' (r++[i]) (by simp; omega)
            simpa [coordinateDerivatives_append,formCoordinateDerivs] using H)
        rw [hl₂] at hb
        exact hb.trans (le_max_right _ _)

variable {G : Type*} [Group G]

theorem regular_motionDerivs_le (R : RegularPathConnection G) (s : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ n labels (v : Fin n→ℝ), validCutCoordinates v →
      ∀ u : ℝ, 0  ≤  u → ∀ I (l : List ℤ), l.length ≤ s →
      let w := update (cutCoordinates v) (n:ℤ) u
      let θ := (R.connection τ).form (n+1) (Fin.snoc labels 1)
      |formCoordinateDerivs l (fun z=>motionVertical (chartAxes n) (n:ℤ) θ z I) w| ≤ B ∧
      |formCoordinateDerivs l (fun z=>motionVertical (chartAxes n) (n:ℤ) (Gr.d θ) z I) w| ≤ B := by
  induction s with
  | zero =>
    obtain ⟨B,hB,h⟩ := R.uniformMotionDerivs 0
    exact ⟨B,hB,fun τ n labels v hv u hu I l hl=>⟨(h τ n labels v hv u hu I l (by omega)).2.1,(h τ n labels v hv u hu I l (by omega)).2.2.2⟩⟩
  | succ s ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨C,hC,h'⟩ := R.uniformMotionDerivs (s+1)
    refine ⟨max B C,hB.trans (le_max_left _ _),?_⟩
    intro τ n labels v hv u hu I l hl
    by_cases hsmall : l.length ≤ s
    · exact ⟨(h τ n labels v hv u hu I l hsmall).1.trans (le_max_left _ _),(h τ n labels v hv u hu I l hsmall).2.trans (le_max_left _ _)⟩
    · exact ⟨(h' τ n labels v hv u hu I l (by omega)).2.1.trans (le_max_right _ _),(h' τ n labels v hv u hu I l (by omega)).2.2.2.trans (le_max_right _ _)⟩

theorem regular_interval_derivative_bounds (R : RegularPathConnection G) (T : ℝ) (_hT : 0 ≤ T) (s : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ τ n labels (v : Fin n→ℝ), validCutCoordinates v →
      ∀ u : ℝ≥0, (u:ℝ) ≤ T → ∀ I (l : List ℤ), l.length ≤ s →
      let c := pulledConnectionCoeff (chartAxes n) (n:ℤ) ((R.connection τ).coeff (n+1) (Fin.snoc labels 1))
      let w := update (cutCoordinates v) (n:ℤ) (u:ℝ)
      |formCoordinateDerivs l (logarithmicTransport (n:ℤ) c) w| ≤ A ∧
      |formCoordinateDerivs l (transportWeight (n:ℤ) c) w| ≤ B ∧
      |formCoordinateDerivs l (fun z=>curvatureIntegral (n:ℤ) c z I) w| ≤ A := by
  obtain ⟨M,hM,h⟩ := regular_motionDerivs_le R s
  let A := M*max 1 T
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨B,hB,hExp⟩ := coordinateDerivatives_exp_bound s A hA
  refine ⟨A,B,hA,hB,?_⟩
  intro τ n labels v hv u hu I l hl
  let j : ℤ := n
  let a := (R.connection τ).coeff (n+1) (Fin.snoc labels 1)
  let c := pulledConnectionCoeff (chartAxes n) j a
  let θ := (R.connection τ).form (n+1) (Fin.snoc labels 1)
  let w := update (cutCoordinates v) j (u:ℝ)
  have hθ : Gr.GCD ∞ θ := Gr.GCD.oneForm ((R.connection τ).smooth (n+1) (Fin.snoc labels 1))
  have hΩ : Gr.GCD ∞ (Gr.d θ) := hθ.d (by simp)
  have hw : w j=(u:ℝ) := update_self _ _ _
  have hlog (l : List ℤ) (hl : l.length ≤ s) : |formCoordinateDerivs l (logarithmicTransport j c) w| ≤ A := by
    unfold logarithmicTransport
    have he : (fun z=>c z j) = fun z=>motionVertical (chartAxes n) j θ z ∅ := funext fun z=>pulledConnectionCoeff_vertical _ _ _ _
    rw [he]
    apply formCoordinateDerivs_timeIntegral_bound j l _ (motion_vertical_smooth _ _ hθ ∅) w (by rw [hw]; exact NNReal.coe_nonneg u) T M (by rw [hw]; exact hu) hM
    intro r hr t ht
    have ht' : 0 ≤ t := ht.1
    change |formCoordinateDerivs r (fun z=>motionVertical (chartAxes n) j θ z ∅) (update w j t)| ≤ M
    rw [show update w j t=update (cutCoordinates v) j t by simp [w]]
    exact (h τ n labels v hv t ht' ∅ r (hr.trans hl)).1
  refine ⟨hlog l hl,?_,?_⟩
  · exact hExp _ (cd_timeIntegral j (pulledConnectionCoeff_smooth _ _ _ ((R.connection τ).smooth _ _) j)) w hlog l hl
  · have he : curvatureIntegral j c = integrateForm j (motionVertical (chartAxes n) j (Gr.d θ)) :=
      curvatureIntegral_motionVertical _ _ a ((R.connection τ).smooth _ _)
    change |formCoordinateDerivs l (fun z=>curvatureIntegral j c z I) w| ≤ A
    rw [he]
    change |formCoordinateDerivs l (timeIntegral j (fun z=>motionVertical (chartAxes n) j (Gr.d θ) z I)) w| ≤ A
    apply formCoordinateDerivs_timeIntegral_bound j l _ (motion_vertical_smooth _ _ hΩ I) w (by rw [hw]; exact NNReal.coe_nonneg u) T M (by rw [hw]; exact hu) hM
    intro r hr t ht
    rw [show update w j t=update (cutCoordinates v) j t by simp [w]]
    exact (h τ n labels v hv t ht.1 I r (hr.trans hl)).2

end Novikov.PathCalculus
