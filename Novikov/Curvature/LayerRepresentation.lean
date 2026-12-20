module

public import Novikov.Curvature.ExteriorBound

@[expose] public section

open scoped BigOperators RealInnerProductSpace
open MeasureTheory

noncomputable section

namespace Novikov

section Layers
variable {Λ : Type*} [Fintype Λ] {α : Λ → Type*} [∀ a, MeasurableSpace (α a)]
  {μ : ∀ a, Measure (α a)}

def layerVec (X : ∀ a, α a → ℝ) (hX : ∀ a, MemLp (X a) 2 (μ a)) :
    PiLp 2 fun a => Lp ℝ 2 (μ a) := WithLp.toLp 2 fun a => (hX a).toLp (X a)

theorem norm_layerVec_sq (X : ∀ a, α a → ℝ) (hX : ∀ a, MemLp (X a) 2 (μ a)) :
    ‖layerVec X hX‖ ^ 2 = ∑ a, ∫ z, X a z ^ 2 ∂μ a := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun a _ => norm_toLp_sq (hX a)

variable [∀ a, SFinite (μ a)]

def layerForm (K : ∀ a, α a × α a → ℝ) (hK : ∀ a, MemLp (K a) 2 ((μ a).prod (μ a))) :
    (PiLp 2 fun a => Lp ℝ 2 (μ a)) →ₗ[ℝ] (PiLp 2 fun a => Lp ℝ 2 (μ a)) →ₗ[ℝ] ℝ :=
  ∑ a, (kerForm (K a) (hK a)).compl₁₂ (PiLp.projₗ 2 (𝕜 := ℝ) (fun a => Lp ℝ 2 (μ a)) a)
    (PiLp.projₗ 2 (𝕜 := ℝ) (fun a => Lp ℝ 2 (μ a)) a)

omit [∀ (a : Λ), SFinite (μ a)] in
theorem layerForm_apply' (K : ∀ a, α a × α a → ℝ) (hK : ∀ a, MemLp (K a) 2 ((μ a).prod (μ a)))
    (x y : PiLp 2 fun a => Lp ℝ 2 (μ a)) :
    layerForm K hK x y = ∑ a, kerForm (K a) (hK a) (x a) (y a) := by
  simp only [layerForm, LinearMap.sum_apply]
  rfl

omit [∀ (a : Λ), SFinite (μ a)] in
theorem layerForm_layerVec (K : ∀ a, α a × α a → ℝ)
    (hK : ∀ a, MemLp (K a) 2 ((μ a).prod (μ a))) (X Y : ∀ a, α a → ℝ)
    (hX : ∀ a, MemLp (X a) 2 (μ a)) (hY : ∀ a, MemLp (Y a) 2 (μ a)) :
    layerForm K hK (layerVec X hX) (layerVec Y hY) =
      ∑ a, ∫ z, K a z * (X a z.1 * Y a z.2) ∂(μ a).prod (μ a) := by
  rw [layerForm_apply']
  exact Finset.sum_congr rfl fun a _ => kerForm_toLp (K a) (hK a) (hX a) (hY a)

theorem hsq_layerForm (K : ∀ a, α a × α a → ℝ)
    (hK : ∀ a, MemLp (K a) 2 ((μ a).prod (μ a))) :
    HSq (layerForm K hK) (∑ a, ∫ z, K a z ^ 2 ∂(μ a).prod (μ a)) :=
  HSq.of_orthogonal (fun a => PiLp.projₗ 2 (𝕜 := ℝ) (fun a => Lp ℝ 2 (μ a)) a)
    (fun x y => PiLp.inner_apply x y) (fun x y => layerForm_apply' K hK x y)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) fun a => hsq_kerForm (K a) (hK a)

end Layers

end Novikov

namespace Novikov

variable {Λ : Type*} [Fintype Λ] {α : Λ → Type*} [∀ a, MeasurableSpace (α a)]
  {μ : ∀ a, Measure (α a)} [∀ a, SFinite (μ a)]

def curvatureKernelEntry (K : ∀ a, α a × α a → ℝ) (X : ∀ a, ℤ → α a → ℝ) (i j : ℤ) : ℝ :=
  ∑ a, ((∫ z, K a z * (X a i z.1 * X a j z.2) ∂(μ a).prod (μ a)) -
    (∫ z, K a z * (X a j z.1 * X a i z.2) ∂(μ a).prod (μ a)))

theorem curvatureKernelExterior {d : ℕ} (I : Finset ℤ) (hI : I.card = 2 * d)
    (X : ∀ a, ℤ → α a → ℝ) (K : Fin d → ∀ a, α a × α a → ℝ)
    (hX : ∀ a i, MemLp (X a i) 2 (μ a))
    (hK : ∀ s a, MemLp (K s a) 2 ((μ a).prod (μ a)))
    (D : ℤ → ℝ) (hD0 : ∀ i ∈ I, 0 ≤ D i)
    (hD : ∀ i ∈ I, ∑ a, ∫ z, (X a i z) ^ 2 ∂μ a ≤ D i ^ 2)
    {C : ℝ} (hC : 0 ≤ C) (hC' : ∀ s, ∑ a, ∫ z, (K s a z) ^ 2 ∂(μ a).prod (μ a) ≤ C ^ 2) :
    |((List.ofFn fun s => Gr.twoForm (curvatureKernelEntry (μ := μ) (K s) X)).prod) I| ≤
      (C * (I.card : ℝ) ^ (1 / 2 : ℝ)) ^ d * ∏ i ∈ I, D i := by
  classical
  let x := fun i => layerVec (fun a => X a i) (fun a => hX a i)
  let B := fun s => layerForm (K s) (hK s)
  have hx : ∀ i ∈ I, ‖x i‖ ≤ D i := by
    intro i hi
    have hh := hD i hi
    have he : ‖x i‖ ^ 2 = ∑ a, ∫ z, X a i z ^ 2 ∂μ a := norm_layerVec_sq _ _
    rw [← he, sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (hD0 i hi)] at hh
    exact hh
  have hB (s : Fin d) : HSq (B s) (C^2) := (hsq_layerForm _ _).mono (hC' s)
  have hM (s : Fin d) (i j : ℤ) : curvatureKernelEntry (μ := μ) (K s) X i j =
      B s (x i) (x j) - B s (x j) (x i) := by
    unfold curvatureKernelEntry B x
    rw [layerForm_layerVec, layerForm_layerVec, Finset.sum_sub_distrib]
  have h := abs_prod_twoForm_le (List.ofFn (id : Fin d → Fin d)) I (by simpa using hI) x B
    (fun _ => C^2) (fun _ _ => sq_nonneg _) (fun s _ => hB s) (fun s => curvatureKernelEntry (μ := μ) (K s) X)
    (by intro s _ i _ j _ _; exact hM s i j)
  simp only [List.map_ofFn, Function.comp_def, id_eq, Real.sqrt_sq hC,
    List.prod_ofFn, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.sqrt_eq_rpow, mul_comm ((I.card : ℝ) ^ (1/2:ℝ)) C, mul_comm]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hx) (by positivity)

end Novikov
