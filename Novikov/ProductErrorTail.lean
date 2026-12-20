module

public import Novikov.ProductErrorIntegral
public import Novikov.KernelControl

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut Sampling MeasureTheory Set Function IntegratedWords Filter
open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator

variable {G : Type*} [SeminormedGroup G] [Countable G] {l r : RawSeries}
    {d : Type} [Fintype d] (n : ℕ) (bL : WordPoint G l → ℝ) (bR : WordPoint G r → ℝ)

local notation "μ" => Measure.prod (wordMeasure G l) (wordMeasure G r)

theorem longProductError_integral_le (hiL : Integrable bL (wordMeasure G l)) (hiR : Integrable bR (wordMeasure G r))
    (hnL : ∀ᵐ x ∂wordMeasure G l, 0≤bL x) (hnR : ∀ᵐ x ∂wordMeasure G r, 0≤bR x) :
    (∫ z, longProductError (d:=d) n bL bR z ∂μ) ≤ 2*(Fintype.card d : ℝ)^2 *
      ((∫ x in (shortWords n)ᶜ, bL x ∂wordMeasure G l) * (∫ y, bR y ∂wordMeasure G r) +
        (∫ x, bL x ∂wordMeasure G l) * (∫ y in (shortWords n)ᶜ, bR y ∂wordMeasure G r)) := by
  let s := (shortWords (G:=G) (l:=l) n)ᶜ
  let t := (shortWords (G:=G) (l:=r) n)ᶜ
  let f := s.indicator bL
  let g := t.indicator bR
  have hs : MeasurableSet s := (shortWords_measurable n).compl
  have ht : MeasurableSet t := (shortWords_measurable n).compl
  have hf : Integrable f (wordMeasure G l) := hiL.indicator hs
  have hg : Integrable g (wordMeasure G r) := hiR.indicator ht
  let k : ℝ := 2*(Fintype.card d:ℝ)^2
  have hk : 0≤k := by unfold k; positivity
  let X := fun z : WordPoint G l×WordPoint G r => f z.1*bR z.2
  let Y := fun z : WordPoint G l×WordPoint G r => bL z.1*g z.2
  have hX : Integrable X μ := hf.mul_prod hiR
  have hY : Integrable Y μ := hiL.mul_prod hg
  have hle : ∀ᵐ z ∂μ, longProductError (d:=d) n bL bR z ≤ k*(X z+Y z) := by
    have hfst : QuasiMeasurePreserving Prod.fst μ (wordMeasure G l) := Measure.quasiMeasurePreserving_fst
    have hsnd : QuasiMeasurePreserving Prod.snd μ (wordMeasure G r) := Measure.quasiMeasurePreserving_snd
    filter_upwards [hfst.ae hnL,hsnd.ae hnR] with z hL hR
    unfold longProductError productErrorBound X Y f g s t k
    by_cases hl : z.1∈shortWords n <;> by_cases hr : z.2∈shortWords n <;> simp [hl,hr,mem_prod]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hL hR)) hk
  calc
    _ ≤ ∫ z, k*(X z+Y z) ∂μ := integral_mono_ae (longProductError_integrable n bL bR hiL hiR) ((hX.add hY).const_mul k) hle
    _ = _ := by
      rw [integral_const_mul,integral_add hX hY]
      unfold X Y f g
      rw [integral_prod_mul,integral_prod_mul,integral_indicator hs,integral_indicator ht]

omit [SeminormedGroup G] [Countable G] in
theorem integral_le_of_lintegral_le (f : WordPoint G l→ℝ) (hf : Integrable f (wordMeasure G l))
    (hn : ∀ᵐ x ∂wordMeasure G l, 0 ≤ f x) {B : ℝ} (hB : 0≤B)
    (hb : (∫⁻ x, ENNReal.ofReal (f x) ∂wordMeasure G l) ≤ ENNReal.ofReal B) :
    (∫ x, f x ∂wordMeasure G l) ≤ B :=
  (ENNReal.ofReal_le_ofReal_iff hB).mp ((ofReal_integral_eq_lintegral_ofReal hf hn).trans_le hb)

omit [Countable G] in
theorem integral_shortTail_le_of_tailMass (f : WordPoint G l→ℝ) (hf : Integrable f (wordMeasure G l))
    (hn : ∀ x, 0 ≤ f x) {B : ℝ} (hB : 0≤B)
    (hb : tailMass l (fun x=>ENNReal.ofReal (f x)) (n^2) ≤ ENNReal.ofReal B) :
    (∫ x in (shortWords n)ᶜ, f x ∂wordMeasure G l) ≤ B := by
  let s := (shortWords (G:=G) (l:=l) n)ᶜ
  have hs : MeasurableSet s := (shortWords_measurable n).compl
  rw [← integral_indicator hs]
  apply integral_le_of_lintegral_le (s.indicator f) (hf.indicator hs) (ae_of_all _ fun x => Set.indicator_nonneg (fun z _ => hn z) x) hB
  have he (x : WordPoint G l) : ENNReal.ofReal (s.indicator f x) = s.indicator (fun y => ENNReal.ofReal (f y)) x := by
    by_cases h : x∈s <;> simp [h]
  simpa only [he,tailMass,largeWords_eq_indicator] using hb

end Novikov.PathCalculus

namespace Novikov.PathCalculus.KernelControl

open Bost Cut IntegratedWords MeasureTheory Set Filter
open scoped Classical ENNReal

variable {G A : Type*} [SeminormedGroup G] [DecidableEq G] [Countable G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d] {p : Matrix d d (CutAlgebra α)}
    {κ₀ D H T ζ γ c : ℝ} {s N n : ℕ} (h : KernelControl p κ₀ D H T ζ γ c s N n) {l : RawSeries}
    (hl : KernelSyntax D T s l) (hq : ∀ m,∀ q∈l m, NormalWord q.word)

include hl hq in
theorem dominating_with_tails : ∃ M : WordPoint G l → ℝ,
    Integrable M (wordMeasure G l) ∧ (∀ x, 0≤M x) ∧
    (∀ᵐ x ∂wordMeasure G l, ∀ τ : Icc (0:ℝ) 1,
      absoluteTerm x (h.rows.regular.connection τ) (RowIndex.weight (κ₀/12) ζ n (pathVariation dist))
        p h.rows.position (radius n) none ≤ ENNReal.ofReal (M x)) ∧
    (∫ x, M x ∂wordMeasure G l) ≤ Real.exp (γ*n) ∧
    (∫ x in (shortWords n)ᶜ, M x ∂wordMeasure G l) ≤ Real.exp (-c*(n:ℝ)^2) := by
  have hD := zero_le_one.trans h.coefficient
  have hH := zero_le_one.trans h.growth
  have hζ := h.scaling.le
  let M := wordMajorant (l:=l) p (κ₀/2) (4*D*H) T ζ n (γ/4*n)
  have hm := envelope_integrable p (half_pos h.moment).le hD hH hζ hl h.envelope
  have hn := wordMajorant_nonneg p (a:=κ₀/2) (K:=4*D*H) (T:=T) (t:=γ/4*n) (n:=n) (l:=l) (by positivity) hζ
  have hr : ∀ᵐ x : WordPoint G l ∂wordMeasure G l, RegularTimes x.2 := ae_wordMeasure_iff.mpr fun k => regularTimes_ae k.1
  have hb : ∀ᵐ x ∂wordMeasure G l, ∀ τ : Icc (0:ℝ) 1,
      absoluteTerm x (h.rows.regular.connection τ) (RowIndex.weight (κ₀/12) ζ n (pathVariation dist))
        p h.rows.position (radius n) none ≤ ENNReal.ofReal (M x) := by
    filter_upwards [hr] with x hx
    intro τ
    exact absoluteTerm_le_majorant p _ _ _ _ _ hD hH hζ hl x (h.atParameter hl hq τ x hx)
  obtain ⟨K,hK,hall⟩ := h.envelope
  have hM := hall l hl.count 0
  simp only [sub_zero] at hM
  refine ⟨M,hm,hn,hb,?_ ,?_⟩
  · exact integral_le_of_lintegral_le M hm (ae_of_all _ hn) (Real.exp_pos _).le
      ((mass_total_le (half_pos h.moment).le hM).trans hK.1)
  · rw [show -c*(n:ℝ)^2 = -(c*(n:ℝ)^2) by ring]
    exact integral_shortTail_le_of_tailMass n M hm hn (Real.exp_pos _).le
      ((tailMass_le (half_pos h.moment).le hM (n^2)).trans hK.2.1)

end Novikov.PathCalculus.KernelControl
