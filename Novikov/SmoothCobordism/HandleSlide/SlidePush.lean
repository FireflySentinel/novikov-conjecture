module

public import Novikov.SmoothCobordism.HandleSlide.SlideSegments
public import Novikov.SmoothCobordism.HandleSlide.PointPush

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Whitney LevelGroup SphereSum

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem exists_disc_push {w : ℝ} {L : f.Level w}
    (Θ₀ : PartialDiffeomorph 𝓘(ℝ, SphereSum.Model (q + 2) (s + 2)) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (SphereSum.Model (q + 2) (s + 2))
      (ManifoldInterior (manifoldModel (k + 1)) L.manifold) ∞)
    (hdiscs : disc (q + 2) (s + 2) ⊆ Θ₀.source)
    {Y : Set (ManifoldInterior (manifoldModel (k + 1)) L.manifold)} (hYo : IsOpen Y)
    (z₁ : ManifoldInterior (manifoldModel (k + 1)) L.manifold) (hSY : z₁ ∈ Y)
    (hz₀Y : Θ₀ (0, 0, 0) ∈ Y) (hz₀Δ : Θ₀ (0, 0, 0) ∉ Θ₀ '' disc (q + 2) (s + 2))
    (hz₁Δ : z₁ ∉ Θ₀ '' disc (q + 2) (s + 2)) (γ₁ : Path (Θ₀ (0, 0, 0)) z₁)
    (hγ₁Y : ∀ t, γ₁ t ∈ Y) :
    ∃ (U : Set (ManifoldInterior (manifoldModel (k + 1)) L.manifold))
      (D₁ : ManifoldInterior (manifoldModel (k + 1)) L.manifold ≃ₘ⟮𝓘(ℝ, Fin (k + 1) → ℝ),
        𝓘(ℝ, Fin (k + 1) → ℝ)⟯ ManifoldInterior (manifoldModel (k + 1)) L.manifold)
      (F : Isotopy (ManifoldInterior (manifoldModel (k + 1)) L.manifold)
        (ManifoldInterior (manifoldModel (k + 1)) L.manifold))
      (τp : Path (Θ₀ (0, 0, 0)) z₁),
      IsOpen U ∧ IsPreconnected U ∧ z₁ ∈ U ∧ U ⊆ Y ∧ Disjoint U (Θ₀ '' disc (q + 2) (s + 2)) ∧
      (∀ τ' : Path z₁ z₁, range τ' ⊆ U → τ'.Homotopic (Path.refl z₁)) ∧
      F.slice 0 = Homeomorph.refl (ManifoldInterior (manifoldModel (k + 1)) L.manifold) ∧
      (∀ z, D₁ z = F.slice 1 z) ∧
      (∀ t, ∀ z ∈ Yᶜ ∪ Θ₀ '' disc (q + 2) (s + 2), F.slice t z = z) ∧
      (∀ z ∈ Yᶜ ∪ Θ₀ '' disc (q + 2) (s + 2), D₁ z = z) ∧ (∀ z ∈ Y, D₁ z ∈ Y) ∧
      D₁ (Θ₀ (0, 0, 0)) = z₁ ∧ (∀ t, τp t = F.slice t (Θ₀ (0, 0, 0))) ∧ τp.Homotopic γ₁ := by
  let Δ : Set (ManifoldInterior (manifoldModel (k + 1)) L.manifold) :=
    Θ₀ '' disc (q + 2) (s + 2)
  have hΔc : IsCompact Δ :=
    (isCompact_disc _ _).image_of_continuousOn
      (Θ₀.contMDiffOn_toFun.continuousOn.mono hdiscs)
  let z₀ := Θ₀ (0, 0, 0)
  let e₁c := chartAt (Fin (k + 1) → ℝ) z₁
  have he₁c : e₁c = chartAt (Fin (k + 1) → ℝ) z₁ := rfl
  have hUex : ∃ δ > 0, ball (e₁c z₁) δ ⊆ e₁c.target ∩ e₁c.symm ⁻¹' (Y \ Δ) := by
    refine Metric.isOpen_iff.1 (e₁c.isOpen_inter_preimage_symm (hYo.sdiff hΔc.isClosed)) _ ?_
    refine ⟨mem_chart_target _ z₁, ?_⟩
    change e₁c.symm (e₁c z₁) ∈ Y \ Δ
    rw [e₁c.left_inv (mem_chart_source _ z₁)]
    exact ⟨hSY, hz₁Δ⟩
  obtain ⟨δU, hδU, hUsub⟩ := hUex
  let U := e₁c.symm '' ball (e₁c z₁) δU
  have hUdef : U = e₁c.symm '' ball (e₁c z₁) δU := rfl
  have htar : ball (e₁c z₁) δU ⊆ e₁c.target := fun w hw => (hUsub hw).1
  have hUo : IsOpen U := e₁c.symm.isOpen_image_of_subset_source isOpen_ball htar
  have hUc : IsPreconnected U :=
    (convex_ball _ _).isPreconnected.image _ (e₁c.symm.continuousOn.mono htar)
  have hz₁U : z₁ ∈ U :=
    ⟨e₁c z₁, mem_ball_self hδU, e₁c.left_inv (mem_chart_source _ z₁)⟩
  have hUY : U ⊆ Y := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hUsub hw).2.1
  have hUΔ : Disjoint U Δ := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (hUsub hw).2.2
  let γY : Path (⟨z₀, hz₀Y⟩ : Y) ⟨z₁, hSY⟩ :=
    { toFun := fun t => ⟨γ₁ t, hγ₁Y t⟩
      continuous_toFun := γ₁.continuous.subtype_mk hγ₁Y
      source' := Subtype.ext γ₁.source
      target' := Subtype.ext γ₁.target }
  let Sd : Set Y := {z | z.1 ∈ Δ}
  have hSd : Sd = {z | z.1 ∈ Δ} := rfl
  have hSdc : IsClosed Sd := hΔc.isClosed.preimage continuous_subtype_val
  have hslice : ∀ z ∈ Sd, IsSliceAt Sd z := isSliceAt_disc_image Θ₀ hdiscs hYo Sd rfl
  obtain ⟨γ₂, hγ₂, hγ₂h⟩ := exists_path_disjoint hSdc hslice γY hz₀Δ hz₁Δ
  let γ : Path z₀ z₁ := γ₂.map continuous_subtype_val
  have hγ : γ = γ₂.map continuous_subtype_val := rfl
  have hγh : γ.Homotopic γ₁ := hγ₂h.map ⟨Subtype.val, continuous_subtype_val⟩
  let C : Set (ManifoldInterior (manifoldModel (k + 1)) L.manifold) := Yᶜ ∪ Δ
  have hC : C = Yᶜ ∪ Δ := rfl
  have hCc : IsClosed C := hYo.isClosed_compl.union hΔc.isClosed
  have hγC : ∀ t, γ t ∉ C := by
    rintro t (h | h)
    · exact h (γ₂ t).2
    · exact hγ₂ t h
  obtain ⟨F, hF, hF0, hFc, hFfix, hF1, τp, hτp, hτph⟩ :=
    exists_pointPush (EM := Fin (k + 1) → ℝ) γ hCc hγC
  obtain ⟨D₁, hD₁⟩ := exists_diffeomorph_slice F hF 1
  have hD₁v : ∀ z, D₁ z = F.slice 1 z := fun z => congrFun (congrArg DFunLike.coe hD₁) z
  have hD₁fix : ∀ z ∈ C, D₁ z = z := fun z hz => by
    rw [hD₁v]
    exact hFfix 1 z hz
  have hD₁Y : ∀ z ∈ Y, D₁ z ∈ Y := by
    intro z hz
    by_contra h
    have h₁ := hD₁fix (D₁ z) (Or.inl h)
    have h₂ : D₁ z = z := D₁.injective h₁
    exact h (h₂.symm ▸ hz)
  have hD₁z₀ : D₁ z₀ = z₁ := by rw [hD₁v, hF1]
  refine ⟨U, D₁, F, τp, hUo, hUc, hz₁U, hUY, hUΔ, fun τ' hτ' => ?_, hF0, hD₁v, hFfix, hD₁fix,
    hD₁Y, hD₁z₀, hτp, hτph.trans hγh⟩
  exact homotopic_of_mem_chartBall (EM := Fin (k + 1) → ℝ) (y := z₁) htar τ' _
    (fun t => hτ' (mem_range_self t)) fun _ => hz₁U

theorem exists_fingerChart (m : Marking ξ q s α β x) {j : Fin α}
    (D : ModelDisc ξ (m.high j) (q + 3)) {w : ℝ} (hwdef : w = f (m.high j) + D.radius ^ 2)
    (hwI : w ∈ Ioo (0 : ℝ) 1) (hwreg : ∀ p ∈ f.criticalPoints, f p ≠ w)
    {e : EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))} (he : ‖e‖ = 1) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρr : ρ < D.radius / 4)
    (R : EuclideanSpace ℝ (Fin (q + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 3)))
    (τ : EuclideanSpace ℝ (Fin (q + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 2)))
    (L : f.Level w) [Nonempty L.manifold] :
    ∃ (Θ₀ : PartialDiffeomorph 𝓘(ℝ, SphereSum.Model (q + 2) (s + 2)) 𝓘(ℝ, Fin (k + 1) → ℝ)
        (SphereSum.Model (q + 2) (s + 2))
        (ManifoldInterior (manifoldModel (k + 1)) L.manifold) ∞)
      (fb : EuclideanSpace ℝ (Fin (s + 2)) → EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))),
      (∀ b, ‖fb b‖ = 1) ∧ fb 0 = e ∧
      (∀ z : SphereSum.Model (q + 2) (s + 2), ‖cons (z.2.1 - 3) (τ z.1)‖ < 4 → z ∈ Θ₀.source) ∧
      (∀ z : SphereSum.Model (q + 2) (s + 2), ρ * ‖cons (z.2.1 - 3) (τ z.1)‖ < D.radius →
        z ∈ Θ₀.source) ∧
      (∀ z ∈ Θ₀.source, L.incl (Θ₀ z).val =
        coreDiskPoint D (fb z.2.2) (ρ • R (cons (z.2.1 - 3) (τ z.1)))) ∧
      ∀ z ∈ Θ₀.source, z.2.2 = 0 → L.incl (Θ₀ z).val =
        coreDiskPoint D e (ρ • R (cons (z.2.1 - 3) (τ z.1))) := by
  let IM : ManifoldInterior (manifoldModel (k + 1)) L.manifold → c.total := fun z => L.incl z.val
  have hfin3 : finrank ℝ (ℝ ∙ e)ᗮ = s + 2 := by
    have h₁ := (ℝ ∙ e).finrank_add_finrank_orthogonal
    have hne : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
    rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at h₁
    have := m.dim_eq
    omega
  let Lb : EuclideanSpace ℝ (Fin (s + 2)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 2 - (q + 3))) :=
    (ℝ ∙ e)ᗮ.subtypeₗᵢ.comp ((stdOrthonormalBasis ℝ (ℝ ∙ e)ᗮ).reindex
      (finCongr hfin3)).repr.symm.toLinearIsometry
  have horth : ∀ b, ⟪e, Lb b⟫ = 0 := fun b =>
    (ℝ ∙ e).inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self e)
      (((stdOrthonormalBasis ℝ (ℝ ∙ e)ᗮ).reindex (finCongr hfin3)).repr.symm b).2
  have hchart : ∃ Ψ : PartialDiffeomorph
        𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 3)) × EuclideanSpace ℝ (Fin (s + 2)))
        𝓘(ℝ, Fin (k + 1) → ℝ)
        (EuclideanSpace ℝ (Fin (q + 3)) × EuclideanSpace ℝ (Fin (s + 2)))
        (ManifoldInterior (manifoldModel (k + 1)) L.manifold) ∞,
      Ψ.source = {z | ‖z.1‖ < D.radius} ∧
      ∀ z ∈ Ψ.source, IM (Ψ z) = coreDiskPoint D (fibreDir e Lb z.2) z.1 := by
    subst hwdef
    exact exists_discChart D he Lb horth (by
      have := m.dim_eq
      omega) L hwI hwreg
  obtain ⟨Ψ, hΨs, hΨv⟩ := hchart
  have hfib0 : fibreDir e Lb 0 = e := by
    rw [fibreDir, map_zero, add_zero, he, inv_one, one_smul]
  let Ad := fingerDiffeo (s := s) R τ hρ0.ne'
  let Θ₀ := compPD (ofDiffeo Ad) Ψ
  have hΘ₀s : ∀ z : SphereSum.Model (q + 2) (s + 2), ‖cons (z.2.1 - 3) (τ z.1)‖ < 4 →
      z ∈ Θ₀.source := by
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    change (Ad z) ∈ Ψ.source
    rw [hΨs]
    change ‖ρ • R (cons (z.2.1 - 3) (τ z.1))‖ < D.radius
    rw [norm_smul, Real.norm_of_nonneg hρ0.le, R.norm_map]
    calc ρ * ‖cons (z.2.1 - 3) (τ z.1)‖ ≤ ρ * 4 := by
          exact mul_le_mul_of_nonneg_left hz.le hρ0.le
      _ < D.radius := by linarith
  have hΘ₀v : ∀ z ∈ Θ₀.source, IM (Θ₀ z) =
      coreDiskPoint D (fibreDir e Lb z.2.2) (ρ • R (cons (z.2.1 - 3) (τ z.1))) := fun z hz =>
    hΨv (Ad z) hz.2
  have hΘ₀v0 : ∀ z ∈ Θ₀.source, z.2.2 = 0 → IM (Θ₀ z) =
      coreDiskPoint D e (ρ • R (cons (z.2.1 - 3) (τ z.1))) := by
    intro z hz h
    rw [hΘ₀v z hz, h, hfib0]
  have hnormsq : ∀ z : SphereSum.Model (q + 2) (s + 2),
      ‖cons (z.2.1 - 3) (τ z.1)‖ ^ 2 = ‖z.1‖ ^ 2 + (z.2.1 - 3) ^ 2 := norm_sq_fingerArg τ
  have hnorm1 : ∀ z ∈ disc (q + 2) (s + 2), ‖cons (z.2.1 - 3) (τ z.1)‖ ≤ 1 := fun _ hz =>
    norm_fingerArg_le τ hz
  have hdiscs : disc (q + 2) (s + 2) ⊆ Θ₀.source := fun z hz =>
    hΘ₀s z ((hnorm1 z hz).trans_lt (by norm_num))
  have hfib1 : ∀ b, ‖fibreDir e Lb b‖ = 1 := fun b => by
    have h₁ : ⟪e, e + Lb b⟫ = 1 := by
      rw [inner_add_right, horth, add_zero, real_inner_self_eq_norm_sq, he, one_pow]
    have hpos : ‖e + Lb b‖ ≠ 0 := fun h => by
      rw [norm_eq_zero] at h
      rw [h, inner_zero_right] at h₁
      exact zero_ne_one h₁
    rw [fibreDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos]
  refine ⟨Θ₀, fibreDir e Lb, hfib1, hfib0, hΘ₀s, fun z hz => ?_, hΘ₀v, hΘ₀v0⟩
  refine ⟨mem_univ _, ?_⟩
  change (Ad z) ∈ Ψ.source
  rw [hΨs]
  change ‖ρ • R (cons (z.2.1 - 3) (τ z.1))‖ < D.radius
  rw [norm_smul, Real.norm_of_nonneg hρ0.le, R.norm_map]
  exact hz

end Novikov.SmoothCobordism.HandleSlide
