module

public import Novikov.BottLaurent

@[expose] public section

noncomputable section

open scoped Classical unitInterval
open Matrix

namespace Novikov.BottIndex

variable {A X : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [TopologicalSpace X] [CompactSpace X]

theorem exists_approxEndpoint_laurentApprox {f : I × X → C(LoopCircle,A)} (hf : Continuous f)
    {a₀ a₁ : X → Laurent A} (ha₀ : Continuous a₀) (ha₁ : Continuous a₁) (r₀ : ℕ)
    (hr₀ : ∀ x, radius (a₀ x) r₀) (hr₁ : ∀ x, radius (a₁ x) r₀)
    {ε : ℝ} (hε : 0 < ε)
    (h₀ : ∀ x, ‖evalLaurent (a₀ x)-f (0,x)‖ ≤ ε/4)
    (h₁ : ∀ x, ‖evalLaurent (a₁ x)-f (1,x)‖ ≤ ε/4) :
    ∃ (r : ℕ) (q : I × X → Laurent A), Continuous q ∧
      (∀ w,radius (q w) r) ∧ (∀ w,‖evalLaurent (q w)-f w‖<ε) ∧
      (∀ x,q (0,x)=a₀ x) ∧ (∀ x,q (1,x)=a₁ x) := by
  let c (s : I) : ℂ := (s:ℝ)
  let d₀ (x : X) : C(LoopCircle,A) := evalLaurent (a₀ x)-f (0,x)
  let d₁ (x : X) : C(LoopCircle,A) := evalLaurent (a₁ x)-f (1,x)
  let F (w : I × X) := f w+(1-c w.1) • d₀ w.2+c w.1 • d₁ w.2
  have hc : Continuous (fun w : I × X => c w.1) :=
    Complex.continuous_ofReal.comp continuous_fst.subtype_val
  have hd₀ : Continuous d₀ := (continuous_evalLaurent.comp ha₀).sub (hf.comp (continuous_const.prodMk continuous_id))
  have hd₁ : Continuous d₁ := (continuous_evalLaurent.comp ha₁).sub (hf.comp (continuous_const.prodMk continuous_id))
  have hF : Continuous F := (hf.add ((continuous_const.sub hc).smul (hd₀.comp continuous_snd))).add
    (hc.smul (hd₁.comp continuous_snd))
  have hF₀ (x : X) : F (0,x)=evalLaurent (a₀ x) := by
    ext t
    simp [F,d₀,d₁,c]
  have hF₁ (x : X) : F (1,x)=evalLaurent (a₁ x) := by
    ext t
    simp [F,d₀,d₁,c]
  obtain ⟨r,q,hq,hr,ha,hq₀,hq₁,_⟩ :=
    exists_relative_laurentApprox hF ha₀ ha₁ r₀ hr₀ hr₁ hF₀ hF₁ (show 0<ε/2 by positivity)
  refine ⟨r,q,hq,hr,?_,hq₀,hq₁⟩
  intro w
  have hc₀ : ‖1-c w.1‖ ≤ 1 := by
    change ‖1-((w.1:ℝ):ℂ)‖ ≤ 1
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr w.1.property.2)]
    linarith [w.1.property.1]
  have hc₁ : ‖c w.1‖ ≤ 1 := by
    change ‖((w.1:ℝ):ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_of_nonneg w.1.property.1]
    exact w.1.property.2
  have hFf : ‖F w-f w‖ ≤ ε/2 := by
    have he : F w-f w=(1-c w.1) • d₀ w.2+c w.1 • d₁ w.2 := by
      unfold F
      abel
    rw [he]
    have he₀ : ‖(1-c w.1) • d₀ w.2‖ ≤ ε/4 := by
      rw [norm_smul]
      exact (mul_le_mul hc₀ (h₀ w.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have he₁ : ‖c w.1 • d₁ w.2‖ ≤ ε/4 := by
      rw [norm_smul]
      exact (mul_le_mul hc₁ (h₁ w.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (norm_add_le _ _).trans (by linarith)
  rw [show evalLaurent (q w)-f w=(evalLaurent (q w)-F w)+(F w-f w) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith [ha w,hFf])

end Novikov.BottIndex
