module

public import Novikov.SmoothCobordism.Cancel.StraightenTools

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric MeasureTheory Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Cancel

universe u

def modelValue {l m : ℕ} (fp : ℝ) (v : ℝ → ℝ) (u : Model l m) : ℝ :=
  fp + 2 * (∫ s in (0 : ℝ)..u.1, v s) - ‖u.2.1‖ ^ 2 + ‖u.2.2‖ ^ 2

def cancelBump (l m : ℕ) : ContDiffBump (0 : Model l m) :=
  ⟨10, 20, by norm_num, by norm_num⟩

structure ModelData where
  fp : ℝ
  fq : ℝ
  d : ℝ
  v : ℝ → ℝ
  fp_lt_fq : fp < fq
  d_pos : 0 < d
  d_lt : d < 1 / 4
  four_d_sq : 4 * d ^ 2 < (fq - fp) / 2
  v_smooth : ContDiff ℝ ∞ v
  v_low : ∀ s ≤ d, v s = s
  v_high : ∀ s, 1 - d ≤ s → v s = 1 - s
  v_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < v s
  v_integral : ∫ s in (0 : ℝ)..1, v s = (fq - fp) / 2

namespace ModelData

variable (D : ModelData) {l m : ℕ}

def A : ℝ := (D.fq - D.fp) / 2

def ρ : ℝ := D.d / 2

def Iv (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, D.v t

def F (u : Model l m) : ℝ := modelValue D.fp D.v u

def Dm (u : Model l m) : ℝ := 2 * D.v u.1 ^ 2 + 2 * ‖u.2.1‖ ^ 2 + 2 * ‖u.2.2‖ ^ 2

def c₁ : ℝ := D.fp + D.ρ ^ 2

def c₂ : ℝ := D.fq - D.ρ ^ 2

def τ : ℝ := D.c₂ - D.c₁

def e0 : ℝ := D.ρ ^ 2 / 2

def κ (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - D.fp) * (4 / D.ρ ^ 2) - 1) *
    Real.smoothTransition ((D.fq - t) * (4 / D.ρ ^ 2) - 1)

def hm (u : Model l m) : ℝ := D.κ (D.F u) / D.Dm u

def cf (u : Model l m) : ℝ := cancelBump l m u * D.hm u

def Yh (u : Model l m) : Model l m := D.cf u • modelField D.v u

def P (w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) : Model l m :=
  (Real.sqrt (D.ρ ^ 2 + ‖w.1‖ ^ 2 - ‖w.2‖ ^ 2), w)

def Q (w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) : Model l m :=
  (1 - Real.sqrt (D.ρ ^ 2 - ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2), w)

theorem ρ_pos : 0 < D.ρ := half_pos D.d_pos

theorem ρ_lt : D.ρ < D.d := half_lt_self D.d_pos

theorem ρ_sq_le : D.ρ ^ 2 ≤ D.d ^ 2 := pow_le_pow_left₀ D.ρ_pos.le D.ρ_lt.le 2

end ModelData

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

structure FlowChart (ξ : f.GradientLikeField) {l m : ℕ} (F : Model l m → ℝ) (v : ℝ → ℝ)
    (g : Model l m → c.total) (O : Set (Model l m)) : Prop where
  isOpen : IsOpen O
  smooth : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ g O
  injOn : InjOn g O
  invertible : ∀ u ∈ O,
    (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) g u).IsInvertible
  value : ∀ u ∈ O, f (g u) = F u
  field : ∀ u ∈ O,
    mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) g u (modelField v u) = ξ.toFun (g u)

structure Ends (ξ : f.GradientLikeField) (p q : c.total) (l m : ℕ) {a : ℝ} (L : f.Level a) where
  hp : p ∈ ξ.criticalOfIndex l
  hq : q ∈ ξ.criticalOfIndex (l + 1)
  dim : l + m = k + 1
  b₀ : ℝ
  b₁ : ℝ
  hb₀ : 0 < b₀
  hpa : b₀ < f p ∧ f p < a
  hqa : a < f q ∧ f q < b₁
  hb₁ : b₁ < 1
  honly : ∀ r ∈ f.criticalPoints, f r ∈ Icc b₀ b₁ → r = p ∨ r = q
  x : L.manifold
  hx : L.incl ⁻¹' ξ.rightHandSet p ∩ L.incl ⁻¹' ξ.leftHandSet q = {x}
  htransverse : L.incl x ∈ ξ.rightHandSet p → L.incl x ∈ ξ.leftHandSet q →
    ∀ (i : HandleSphere (k + 2 - l) → L.manifold) (j : HandleSphere (l + 1) → L.manifold),
      Manifold.IsSmoothEmbedding (𝓡 (k + 2 - l - 1)) (manifoldModel (k + 1)) ∞ i →
      Manifold.IsSmoothEmbedding (𝓡 (l + 1 - 1)) (manifoldModel (k + 1)) ∞ j →
      range i = L.incl ⁻¹' ξ.rightHandSet p → range j = L.incl ⁻¹' ξ.leftHandSet q →
      ∀ y z, i y = x → j z = x →
        LinearMap.range (show EuclideanSpace ℝ (Fin (k + 2 - l - 1)) →L[ℝ] (Fin (k + 1) → ℝ)
            from mfderiv (𝓡 (k + 2 - l - 1)) (manifoldModel (k + 1)) i y).toLinearMap ⊔
          LinearMap.range (show EuclideanSpace ℝ (Fin (l + 1 - 1)) →L[ℝ] (Fin (k + 1) → ℝ)
            from mfderiv (𝓡 (l + 1 - 1)) (manifoldModel (k + 1)) j z).toLinearMap = ⊤
  d : ℝ
  v : ℝ → ℝ
  d_pos : 0 < d
  d_lt : d < 1 / 4
  four_d_sq : 4 * d ^ 2 < (f q - f p) / 2
  d_sq_lt_p : d ^ 2 < a - f p
  d_sq_lt_q : d ^ 2 < f q - a
  v_smooth : ContDiff ℝ ∞ v
  v_low : ∀ s ≤ d, v s = s
  v_high : ∀ s, 1 - d ≤ s → v s = 1 - s
  v_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < v s
  v_integral : ∫ s in (0 : ℝ)..1, v s = (f q - f p) / 2
  gp : Model l m → c.total
  gq : Model l m → c.total
  Op : Set (Model l m)
  Oq : Set (Model l m)
  chart_p : FlowChart ξ (modelValue (f p) v) v gp Op
  chart_q : FlowChart ξ (modelValue (f p) v) v gq Oq
  lt_of_mem_Op : ∀ u ∈ Op, u.1 < d
  lt_of_mem_Oq : ∀ u ∈ Oq, 1 - d < u.1
  mem_Op : ∀ u : Model l m, u.1 < d → ‖u.2.1‖ ≤ d → u.1 ^ 2 + ‖u.2.2‖ ^ 2 ≤ d ^ 2 → u ∈ Op
  mem_Oq : ∀ u : Model l m, 1 - d < u.1 → (u.1 - 1) ^ 2 + ‖u.2.1‖ ^ 2 ≤ d ^ 2 → ‖u.2.2‖ ≤ d →
    u ∈ Oq
  gp_zero : gp 0 = p
  gq_one : gq (1, 0) = q
  reach_p : ∃ γ : ℝ → c.total, γ 0 = L.incl x ∧ IsMIntegralCurveOn γ ξ.toFun (Iic 0) ∧
    ∃ t ≤ (0 : ℝ), γ t = gp (d / 2, 0)
  reach_q : ∃ γ : ℝ → c.total, γ 0 = L.incl x ∧ IsMIntegralCurveOn γ ξ.toFun (Ici 0) ∧
    ∃ t, (0 : ℝ) ≤ t ∧ γ t = gq (1 - d / 2, 0)

namespace Ends

variable {ξ : f.GradientLikeField} {p q : c.total} {l m : ℕ} {a : ℝ} {L : f.Level a}
  (s : Ends ξ p q l m L)

def md : ModelData where
  fp := f p
  fq := f q
  d := s.d
  v := s.v
  fp_lt_fq := s.hpa.2.trans s.hqa.1
  d_pos := s.d_pos
  d_lt := s.d_lt
  four_d_sq := s.four_d_sq
  v_smooth := s.v_smooth
  v_low := s.v_low
  v_high := s.v_high
  v_pos := s.v_pos
  v_integral := s.v_integral

include s in
theorem hpc : p ∈ f.criticalPoints := s.hp.1

include s in
theorem hqc : q ∈ f.criticalPoints := s.hq.1

include s in
theorem hfp0 : 0 < f p := s.hb₀.trans s.hpa.1

include s in
theorem hfq1 : f q < 1 := s.hqa.2.trans s.hb₁

include s in
theorem hpq : f p < f q := s.hpa.2.trans s.hqa.1

include s in
theorem nocrit (y : c.total) (h1 : f p < f y) (h2 : f y < f q) : y ∉ f.criticalPoints := by
  intro hy
  rcases s.honly y hy ⟨(s.hpa.1.trans h1).le, (h2.trans s.hqa.2).le⟩ with rfl | rfl
  · exact lt_irrefl _ h1
  · exact lt_irrefl _ h2

end Ends

end Novikov.SmoothCobordism.Cancel
