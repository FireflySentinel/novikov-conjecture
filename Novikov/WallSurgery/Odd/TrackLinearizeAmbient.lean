module

public import Novikov.WallSurgery.Odd.TrackIsotopy

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open OAI OAI.DifferentialTopology OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism.Slide Novikov.SmoothCobordism.Whitney
open Novikov.SmoothCobordism.SphereSum

universe u

variable {n : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (Fin n → ℝ) N]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N]

omit [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N] in
theorem contMDiff_ofCopy_comp (Am : Ambient (Fin n → ℝ) N) [Nonempty N]
    (f : ℝ × Am.Copy → Am.Copy) (hf : letI := Am.copyRetract; ∀ z, SmoothAt f z) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞
      fun z : ℝ × N => Am.ofCopy (f (z.1, Am.toCopy z.2)) := by
  let _ := Am.copyRetract
  have : Nonempty Am.Copy := ⟨Am.toCopy (Classical.arbitrary N)⟩
  intro z
  let g : ℝ × EuclideanSpace ℝ (Fin Am.N) → EuclideanSpace ℝ (Fin Am.N) :=
    fun w => ambientMap f w
  have h₁ : ContDiffAt ℝ ∞ g (z.1, Am.e z.2) :=
    (show SmoothNear g (z.1, Am.e z.2) from hf (z.1, Am.toCopy z.2)).self_of_nhds
  have hge : ∀ y : ℝ × N, g (y.1, Am.e y.2) = Am.e (Am.ofCopy (f (y.1, Am.toCopy y.2))) := by
    intro y
    have h : g (y.1, Am.e y.2) = (f (y.1, Am.toCopy y.2)).val :=
      ambientMap_embed f (y.1, Am.toCopy y.2)
    rw [h, Am.e_ofCopy]
  have h₂ : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin Am.N)) ∞ (fun y : ℝ × N => (y.1, Am.e y.2)) z :=
    contMDiffAt_fst.prodMk_space (Am.contMDiff.contMDiffAt.comp z contMDiffAt_snd)
  have h₃ : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin Am.N)) ∞
      (fun y : ℝ × N => g (y.1, Am.e y.2)) z :=
    h₁.contMDiffAt.comp z h₂
  have h₄ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin Am.N)) 𝓘(ℝ, Fin n → ℝ) ∞ Am.retract
      (g (z.1, Am.e z.2)) := by
    rw [hge]
    exact (Am.contMDiffAt_retract _).self_of_nhds
  refine (h₄.comp z h₃).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  change _ = Am.retract (g (y.1, Am.e y.2))
  rw [hge, Am.retract_e]

theorem exists_ambient_family [T2Space N] [SecondCountableTopology N] [Nonempty N]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {K₀ : Set V}
    (hK₀ : IsCompact K₀) {F : ℝ → V → N} {t₀ : ℝ}
    (hF : ∀ v ∈ K₀, ∀ᶠ z in 𝓝 (t₀, v), ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun z : ℝ × V => F z.1 z.2) z)
    (hinj : InjOn (F t₀) K₀)
    (himm : ∀ v ∈ K₀, (∀ᶠ y in 𝓝 v, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) ∞ (F t₀) y) ∧
      Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) (F t₀) v)) :
    ∃ (Q Qi : ℝ → N → N) (δ : ℝ), 0 < δ ∧
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞ (fun z : ℝ × N => Q z.1 z.2) ∧
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞ (fun z : ℝ × N => Qi z.1 z.2) ∧
      (∀ l y, Qi l (Q l y) = y) ∧ (∀ l y, Q l (Qi l y) = y) ∧ (∀ y, Q t₀ y = y) ∧
      ∀ᶠ v in 𝓝ˢ K₀, ∀ l, |l - t₀| ≤ δ → Q l (F t₀ v) = F l v := by
  obtain ⟨Am⟩ := nonempty_ambient (Fin n → ℝ) N
  let _ := Am.copyRetract
  have : Nonempty Am.Copy := ⟨Am.toCopy (Classical.arbitrary N)⟩
  set G : ℝ → V → Am.Copy := fun τ v => Am.toCopy (F τ v) with hG
  have hGs : ∀ v ∈ K₀, SmoothAt (fun z : ℝ × V => G z.1 z.2) (t₀, v) := by
    intro v hv
    exact smoothAt_toCopy_comp Am (hF v hv)
  have he : EmbeddingOn (G t₀) K₀ := by
    refine ⟨fun v hv => immersionAt_toCopy_comp Am (himm v hv).1 (himm v hv).2,
      fun a ha b hb hab => hinj ha hb ((copyHomeomorph Am).injective hab)⟩
  obtain ⟨q, B, ε, hε, -, hq0, -, hdiff, htr⟩ := exists_deformation_near hK₀ hGs he
  set δ : ℝ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set c : ℝ → ℝ := fun l => t₀ + δ * ((l - t₀) / δ * β ((l - t₀) / δ)) with hc
  have hcs : ContDiff ℝ ∞ c := by
    have h : ContDiff ℝ ∞ fun l : ℝ => (l - t₀) / δ :=
      (contDiff_id.sub contDiff_const).div_const δ
    exact contDiff_const.add (contDiff_const.mul (h.mul (β.contDiff.comp h)))
  have hcb : ∀ l, dist (c l) t₀ < ε := by
    intro l
    have h : |(l - t₀) / δ * β ((l - t₀) / δ)| ≤ 2 := by
      set x := (l - t₀) / δ
      by_cases hx : |x| < 2
      · rw [abs_mul, abs_of_nonneg β.nonneg]
        exact (mul_le_of_le_one_right (abs_nonneg x) β.le_one).trans hx.le
      · rw [β.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact not_lt.1 hx), mul_zero,
          abs_zero]
        exact zero_le_two
    rw [Real.dist_eq]
    change |t₀ + δ * ((l - t₀) / δ * β ((l - t₀) / δ)) - t₀| < ε
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ0]
    calc δ * |(l - t₀) / δ * β ((l - t₀) / δ)| ≤ δ * 2 := mul_le_mul_of_nonneg_left h hδ0.le
      _ < ε := by rw [hδ]; linarith
  have hcid : ∀ l, |l - t₀| ≤ δ → c l = l := by
    intro l hl
    have h : β ((l - t₀) / δ) = 1 := by
      refine β.one_of_mem_closedBall ?_
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hδ0]
      exact (div_le_one hδ0).2 hl
    change t₀ + δ * ((l - t₀) / δ * β ((l - t₀) / δ)) = l
    rw [h, mul_one, mul_div_cancel₀ _ hδ0.ne', add_sub_cancel]
  have hc0 : c t₀ = t₀ := hcid t₀ (by rw [sub_self, abs_zero]; exact hδ0.le)
  set r : ℝ × Am.Copy → Am.Copy := fun z => q (c z.1, z.2) with hr
  have hrs : ∀ z, SmoothAt r z := fun z => by
    have h : SmoothAt (fun z : ℝ × Am.Copy => (c z.1, z.2)) z :=
      ((SmoothAt.fst z).thenComp (SmoothAt.of_contDiff hcs)).mk (SmoothAt.snd z)
    exact h.thenComp ((hdiff _ (hcb _)).2 _)
  have hd : IsDiffeomorphism (track r) :=
    IsDiffeomorphism.track (h := r) (fun l => (hdiff _ (hcb l)).1) hrs
  set T := hd.toHomeomorph with hT
  set ri : ℝ × Am.Copy → Am.Copy := fun z => (T.symm z).2 with hri
  have hTr : ∀ z, track r (T.symm z) = z := fun z => T.apply_symm_apply z
  have hfst : ∀ z, (T.symm z).1 = z.1 := fun z => by
    have h := congrArg Prod.fst (hTr z)
    exact h
  have hris : ∀ z, SmoothAt ri z := fun z => by
    have h : IsDiffeomorphism T.symm := IsDiffeomorphism.symm (g := T) hd
    exact (h.smoothAt z).thenComp (SmoothAt.snd _)
  have h₁ : ∀ l y, r (l, ri (l, y)) = y := fun l y => by
    have h := congrArg Prod.snd (hTr (l, y))
    have e : T.symm (l, y) = (l, ri (l, y)) := Prod.ext (hfst _) rfl
    rw [e] at h
    exact h
  have h₂ : ∀ l y, ri (l, r (l, y)) = y := fun l y => by
    have e : T.symm (l, r (l, y)) = (l, y) := T.symm_apply_apply (l, y)
    exact congrArg Prod.snd e
  refine ⟨fun l y => Am.ofCopy (r (l, Am.toCopy y)),
    fun l y => Am.ofCopy (ri (l, Am.toCopy y)), δ, hδ0, contMDiff_ofCopy_comp Am r hrs,
    contMDiff_ofCopy_comp Am ri hris, fun l y => ?_, fun l y => ?_, fun y => ?_, ?_⟩
  · change Am.ofCopy (ri (l, (copyHomeomorph Am)
      ((copyHomeomorph Am).symm (r (l, Am.toCopy y))))) = y
    rw [Homeomorph.apply_symm_apply, h₂]
    exact Am.ofCopy_toCopy y
  · change Am.ofCopy (r (l, (copyHomeomorph Am)
      ((copyHomeomorph Am).symm (ri (l, Am.toCopy y))))) = y
    rw [Homeomorph.apply_symm_apply, h₁]
    exact Am.ofCopy_toCopy y
  · change Am.ofCopy (q (c t₀, Am.toCopy y)) = y
    rw [hc0, hq0]
    exact Am.ofCopy_toCopy y
  · filter_upwards [htr] with v hv l hl
    change Am.ofCopy (q (c l, G t₀ v)) = F l v
    rw [hcid l hl, hv]
    exact Am.ofCopy_toCopy _

end Novikov.WallSurgery.Odd
