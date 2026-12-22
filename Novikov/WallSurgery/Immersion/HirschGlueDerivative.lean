module

public import Novikov.WallSurgery.Immersion.CellStepFamily

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.WallSurgery

universe u

variable {q p n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

theorem IsImmersionFamilyOn.continuousOn_derivativeField [IsManifold (closedModel n) ∞ M]
    {Z : Type*} [TopologicalSpace Z] {G : Z → 𝔽 → M} {W : Set 𝔽} (h : IsImmersionFamilyOn n G W) :
    ContinuousOn (fun w : Z × (𝔽 × 𝔽) => derivativeField (n := n) (G w.1) w.2)
      (univ ×ˢ (W ×ˢ univ)) := by
  rintro ⟨t₀, x₀, v₀⟩ ⟨-, hx₀, -⟩
  obtain ⟨y, J, O, hJ, ht, hO, hx, hs, hf⟩ := h.smooth t₀ x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  set φ := extChartAt (closedModel n) y with hφ
  have hφs : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ φ.symm φ.target :=
    contMDiffOn_extChartAt_symm y
  have hφo : IsOpen φ.target := isOpen_extChartAt_target y
  have htm : ContinuousOn (tangentMap 𝓘(ℝ, Fin n → ℝ) (closedModel n) φ.symm)
      {v | v.proj ∈ φ.target} := by
    have h1 := hφs.continuousOn_tangentMapWithin (by simp) hφo.uniqueMDiffOn
    refine h1.congr fun v hv => ?_
    exact (tangentMapWithin_eq_tangentMap (hφo.uniqueMDiffWithinAt hv)
      ((hφs.contMDiffAt (hφo.mem_nhds hv)).mdifferentiableAt (by simp))).symm
  set ι : J × (𝔽 × 𝔽) → Z × (𝔽 × 𝔽) := Prod.map Subtype.val id with hι
  have hιo : IsOpenEmbedding ι := hJ.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  refine (hιo.continuousAt_iff (x := (⟨t₀, ht⟩, (x₀, v₀)))).1 ?_
  have hmem : ∀ᶠ q : J × (𝔽 × 𝔽) in 𝓝 (⟨t₀, ht⟩, (x₀, v₀)), q.2.1 ∈ O :=
    (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds (hO.mem_nhds hx)
  set val : J × (𝔽 × 𝔽) → Fin n → ℝ := fun q =>
    iteratedFDeriv ℝ 0 (fun x => φ (G q.1 x)) q.2.1 0 with hval
  set der : J × (𝔽 × 𝔽) → Fin n → ℝ := fun q =>
    iteratedFDeriv ℝ 1 (fun x => φ (G q.1 x)) q.2.1 (fun _ => q.2.2) with hder
  have hit : ∀ m, ContinuousAt (fun q : J × (𝔽 × 𝔽) =>
      iteratedFDeriv ℝ m (fun x => φ (G q.1 x)) q.2.1) (⟨t₀, ht⟩, (x₀, v₀)) := fun m => by
    have h1 : ContinuousAt (fun w : J × 𝔽 => iteratedFDeriv ℝ m (fun x => φ (G w.1 x)) w.2)
        (⟨t₀, ht⟩, x₀) :=
      (hf.continuousOn m).continuousAt ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ _, hx⟩)
    exact ContinuousAt.comp_of_eq h1 (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd)).continuousAt rfl
  have hvc : ContinuousAt val (⟨t₀, ht⟩, (x₀, v₀)) :=
    (continuous_eval_const (0 : Fin 0 → 𝔽)).continuousAt.comp (hit 0)
  have hdc : ContinuousAt der (⟨t₀, ht⟩, (x₀, v₀)) :=
    (continuous_eval.continuousAt).comp ((hit 1).prodMk
      (continuous_pi fun _ => continuous_snd.comp continuous_snd).continuousAt)
  set T : J × (𝔽 × 𝔽) → TangentBundle 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) := fun q =>
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin n → ℝ)).symm (val q, der q) with hT
  have hTc : ContinuousAt T (⟨t₀, ht⟩, (x₀, v₀)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin n → ℝ)).symm.continuous.continuousAt.comp
      (hvc.prodMk hdc)
  have hsrc : G t₀ x₀ ∈ φ.source := hs t₀ ht x₀ hx
  have hcomp : ContinuousAt (fun q => tangentMap 𝓘(ℝ, Fin n → ℝ) (closedModel n) φ.symm (T q))
      (⟨t₀, ht⟩, (x₀, v₀)) :=
    ContinuousAt.comp (htm.continuousAt ((hφo.preimage
      (FiberBundle.continuous_proj (Fin n → ℝ)
        (TangentSpace 𝓘(ℝ, Fin n → ℝ)))).mem_nhds (φ.map_source hsrc))) hTc
  refine hcomp.congr ?_
  filter_upwards [hmem] with w hw
  obtain ⟨⟨t, htJ⟩, x, v⟩ := w
  change tangentMap 𝓘(ℝ, Fin n → ℝ) (closedModel n) φ.symm (T (⟨t, htJ⟩, (x, v))) =
    tangentMap 𝓘(ℝ, 𝔽) (closedModel n) (G t) ⟨x, v⟩
  have hsm : ContDiffAt ℝ ∞ (fun x => φ (G t x)) x := hf.contDiffAt ⟨t, htJ⟩ x hw
  have hfd : MDifferentiableAt 𝓘(ℝ, 𝔽) 𝓘(ℝ, Fin n → ℝ) (fun x => φ (G t x)) x :=
    (hsm.differentiableAt (by simp)).mdifferentiableAt
  have hgd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (closedModel n) φ.symm (φ (G t x)) :=
    (hφs.contMDiffAt (hφo.mem_nhds (φ.map_source (hs t htJ x hw)))).mdifferentiableAt (by simp)
  have he : (G t) =ᶠ[𝓝 x] φ.symm ∘ fun x => φ (G t x) := by
    filter_upwards [hO.mem_nhds hw] with z hz
    exact (φ.left_inv (hs t htJ z hz)).symm
  have h1 : tangentMap 𝓘(ℝ, 𝔽) (closedModel n) (G t) ⟨x, v⟩ =
      tangentMap 𝓘(ℝ, 𝔽) (closedModel n) (φ.symm ∘ fun x => φ (G t x)) ⟨x, v⟩ := by
    refine Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
    change mfderiv 𝓘(ℝ, 𝔽) (closedModel n) (G t) x v =
      mfderiv 𝓘(ℝ, 𝔽) (closedModel n) (φ.symm ∘ fun x => φ (G t x)) x v
    rw [he.mfderiv_eq]
    rfl
  have h2 : tangentMap 𝓘(ℝ, 𝔽) 𝓘(ℝ, Fin n → ℝ) (fun x => φ (G t x)) ⟨x, v⟩ =
      T (⟨t, htJ⟩, (x, v)) := by
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · change φ (G t x) = val (⟨t, htJ⟩, (x, v))
      exact (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := fun x => φ (G t x)) (x := x) 0).symm
    · change mfderiv 𝓘(ℝ, 𝔽) 𝓘(ℝ, Fin n → ℝ) (fun x => φ (G t x)) x v =
        der (⟨t, htJ⟩, (x, v))
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun x => φ (G t x)) x v =
        iteratedFDeriv ℝ 1 (fun x => φ (G t x)) x (fun _ => v)
      exact (iteratedFDeriv_one_apply (𝕜 := ℝ) (f := fun x => φ (G t x)) (x := x)
        fun _ => v).symm
  rw [h1, tangentMap_comp_at (⟨x, v⟩ : TangentBundle 𝓘(ℝ, 𝔽) 𝔽) hgd hfd, h2]

end Novikov.WallSurgery
