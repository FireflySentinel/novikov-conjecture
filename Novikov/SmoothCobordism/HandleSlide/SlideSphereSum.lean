module

public import Novikov.SmoothCobordism.HandleSlide.Avoid
public import Novikov.SmoothCobordism.HandleSlide.SlideTools
public import Novikov.SmoothCobordism.HandleSlide.Finger
public import Novikov.SmoothCobordism.HandleSlide.Crossings
public import Novikov.SmoothCobordism.HandleSlide.Entries
public import Novikov.SmoothCobordism.HandleSlide.SlideData
public import Novikov.SmoothCobordism.HandleSlide.SlideParts
public import Novikov.SmoothCobordism.HandleSlide.SlideLoop
public import Novikov.SmoothCobordism.HandleSlide.SlideSegments
public import Novikov.SmoothCobordism.HandleSlide.SlidePush
public import Novikov.SmoothCobordism.HandleSlide.SlideSetup
public import Novikov.SmoothCobordism.HandleSlide.SlideMarking
public import Novikov.SmoothCobordism.HandleSlide.SlideTrace
public import Novikov.SmoothCobordism.Fundamental.SlideAlgebra
public import Novikov.SmoothCobordism.Rearrange.Values
public import Novikov.SmoothCobordism.HandleSlide.PushOff
public import Novikov.SmoothCobordism.HandleSlide.PointPush
public import Novikov.SmoothCobordism.HandleSlide.Reposition
public import Novikov.SmoothCobordism.SphereSum.Main
public import Novikov.SmoothCobordism.Rearrange.Isotopy
public import Novikov.SmoothCobordism.Slide.IsotopyDiffeomorph
public import Novikov.SmoothCobordism.Slide.Interior

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Whitney LevelGroup SphereSum

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem exists_sphereSum_slid [PathConnectedSpace V]
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v))
    (m : Marking ξ q s α β x) (i : Fin α) (hv : m.value = 1 / 4)
    (hval : ∀ p ∈ f.criticalPoints, p ∈ ξ.criticalOfIndex (q + 2) ∧ f p = 1 / 8 ∨
      p ∈ ξ.criticalOfIndex (q + 3) ∧ p ≠ m.high i ∧ f p = 1 / 2 ∨
      p = m.high i ∧ f p = 3 / 4 ∨
      (∃ l, q + 4 ≤ l ∧ p ∈ ξ.criticalOfIndex l) ∧ 3 / 4 < f p)
    {w : ℝ} (hw1 : 1 / 2 < w) (hw2 : w < 5 / 8) (hwreg : ∀ p ∈ f.criticalPoints, f p ≠ w)
    (hvreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value) (L : f.Level w)
    (Θ₀ : PartialDiffeomorph 𝓘(ℝ, SphereSum.Model (q + 2) (s + 2)) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (SphereSum.Model (q + 2) (s + 2))
      (ManifoldInterior (manifoldModel (k + 1)) L.manifold) ∞)
    (hdiscs : disc (q + 2) (s + 2) ⊆ Θ₀.source)
    (hbreg : ∀ p ∈ f.criticalPoints, f p ≠ 1 / 16)
    (S : HandleSphere (q + 3) → ManifoldInterior (manifoldModel (k + 1)) L.manifold)
    (hSemb : Manifold.IsSmoothEmbedding (𝓡 (q + 2)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ S)
    (hSdisc : Disjoint (range S) (Θ₀ '' disc (q + 2) (s + 2)))
    (θ₀ θN : HandleSphere (q + 3))
    (hSY : L.incl (S θ₀).val ∈ levelDomain ξ m.value ∧ L.incl (S θ₀).val ∈ levelDomain ξ (1 / 16))
    (hsegmem : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 2 →
      ((0, t, 0) : SphereSum.Model (q + 2) (s + 2)) ∈ Θ₀.source)
    (hcoreY : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 2 → L.incl (Θ₀ (0, t, 0)).val ∈ levelDomain ξ m.value ∧
      L.incl (Θ₀ (0, t, 0)).val ∈ levelDomain ξ (1 / 16))
    (hz₀Δ : Θ₀ (0, 0, 0) ∉ Θ₀ '' disc (q + 2) (s + 2))
    (hz₁Δ : S θ₀ ∉ Θ₀ '' disc (q + 2) (s + 2))
    (Pt : Path (L.incl (Θ₀ (0, 0, 0)).val) (L.incl (S θ₀).val))
    (hθ₀F : θ₀ ∉ {θ | ∃ b, m.sphere i θ ∈ range (m.belt b)}) (hθ₀sp : θ₀ ≠ m.spherePoint)
    (φ : HandleSphere (q + 3) ≃ₘ⟮𝓡 (q + 2), 𝓡 (q + 2)⟯ HandleSphere (q + 3))
    (R : EuclideanSpace ℝ (Fin (q + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 3)))
    (τ : EuclideanSpace ℝ (Fin (q + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 2)))
    (hR : R (cons (-1) 0) = (φ θN : EuclideanSpace ℝ (Fin (q + 3))))
    {W : Set (HandleSphere (q + 3))} (hWo : IsOpen W) (hWN : θN ∈ W) :
    ∃ (U : Set (ManifoldInterior (manifoldModel (k + 1)) L.manifold))
      (D₁ : ManifoldInterior (manifoldModel (k + 1)) L.manifold ≃ₘ⟮𝓘(ℝ, Fin (k + 1) → ℝ),
        𝓘(ℝ, Fin (k + 1) → ℝ)⟯ ManifoldInterior (manifoldModel (k + 1)) L.manifold)
      (F : Isotopy (ManifoldInterior (manifoldModel (k + 1)) L.manifold)
        (ManifoldInterior (manifoldModel (k + 1)) L.manifold))
      (τp : Path (Θ₀ (0, 0, 0)) (S θ₀)) (ρ₀ k₁ : ℝ)
      (F' : Isotopy (ManifoldInterior (manifoldModel (k + 1)) L.manifold)
        (ManifoldInterior (manifoldModel (k + 1)) L.manifold)) (r K : ℝ)
      (Φ₀ : ManifoldInterior (manifoldModel (k + 1)) L.manifold ≃ₜ
        ManifoldInterior (manifoldModel (k + 1)) L.manifold) (γs : ℝ → ℝ)
      (Ps : SphereSum.Model (q + 2) (s + 2) → SphereSum.Model (q + 2) (s + 2))
      (τU : Path (S (chartShift θ₀ 0)) (compPD Θ₀ (ofDiffeo D₁) 0)),
      U ⊆ {z | L.incl z.val ∈ levelDomain ξ m.value ∧ L.incl z.val ∈ levelDomain ξ (1 / 16)} ∧
      (∀ τ' : Path (S θ₀) (S θ₀), range τ' ⊆ U → τ'.Homotopic (Path.refl (S θ₀))) ∧
      F.slice 0 = Homeomorph.refl (ManifoldInterior (manifoldModel (k + 1)) L.manifold) ∧
      (∀ z, D₁ z = F.slice 1 z) ∧
      (∀ t, ∀ z ∈ {z | L.incl z.val ∈ levelDomain ξ m.value ∧
          L.incl z.val ∈ levelDomain ξ (1 / 16)}ᶜ ∪ Θ₀ '' disc (q + 2) (s + 2), F.slice t z = z) ∧
      (∀ z ∈ {z | L.incl z.val ∈ levelDomain ξ m.value ∧
          L.incl z.val ∈ levelDomain ξ (1 / 16)}ᶜ ∪ Θ₀ '' disc (q + 2) (s + 2), D₁ z = z) ∧
      (∀ z ∈ {z : ManifoldInterior (manifoldModel (k + 1)) L.manifold |
          L.incl z.val ∈ levelDomain ξ m.value ∧ L.incl z.val ∈ levelDomain ξ (1 / 16)},
        D₁ z ∈ {z : ManifoldInterior (manifoldModel (k + 1)) L.manifold |
          L.incl z.val ∈ levelDomain ξ m.value ∧ L.incl z.val ∈ levelDomain ξ (1 / 16)}) ∧
      D₁ (Θ₀ (0, 0, 0)) = S θ₀ ∧ (∀ t, τp t = F.slice t (Θ₀ (0, 0, 0))) ∧
      (∀ hIMc : Continuous fun z : ManifoldInterior (manifoldModel (k + 1)) L.manifold =>
          L.incl z.val,
        Path.Homotopic.Quotient.mk (τp.map hIMc) = Path.Homotopic.Quotient.mk Pt) ∧
      0 < ρ₀ ∧ closedBall 0 ρ₀ ⊆ {a | chartShift θ₀ a ∉
        {θ | ∃ b, m.sphere i θ ∈ range (m.belt b)} ∪ {m.spherePoint}} ∧
      0 ≤ k₁ ∧ (∀ z : EuclideanSpace ℝ (Fin (q + 2)), k₁ ≤ ‖z‖ → dirSphere φ R (τ z) ∈ W) ∧
      F'.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, Fin (k + 1) → ℝ)
          (ManifoldInterior (manifoldModel (k + 1)) L.manifold))
        (DiffStructure.ofChartedSpace 𝓘(ℝ, Fin (k + 1) → ℝ)
          (ManifoldInterior (manifoldModel (k + 1)) L.manifold)) ∧
      F'.slice 0 = Homeomorph.refl (ManifoldInterior (manifoldModel (k + 1)) L.manifold) ∧
      IsCompact F'.support ∧ (∀ m' ∉ U, Φ₀ m' = m') ∧
      (∀ q' ∈ disc (q + 2) (s + 2), Φ₀ (compPD Θ₀ (ofDiffeo D₁) q') =
        compPD Θ₀ (ofDiffeo D₁) q') ∧
      Continuous γs ∧ γs 0 = 0 ∧ γs 1 = 1 ∧ Continuous Ps ∧ (∀ q', (Ps q').2.1 = q'.2.1) ∧
      (∀ q', 2 ≤ q'.2.1 → Ps q' = q') ∧
      (∀ y : EuclideanSpace ℝ (Fin (q + 2)), Ps (y, 0, 0) = (y, 0, 0)) ∧
      (∀ q', ‖(Ps q').1 - q'.1‖ ≤ 1) ∧
      (∀ y : EuclideanSpace ℝ (Fin (q + 2)), ‖y‖ ≤ 2 * r →
        y ∈ (chartShift θ₀).source ∧
          S (chartShift θ₀ y) = Φ₀ (compPD Θ₀ (ofDiffeo D₁) (y, 0, 0)) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, Ps (SphereSum.profile (s + 2) K r (t, y)) ∈
            (compPD Θ₀ (ofDiffeo D₁)).source) ∧
          ∀ l : unitInterval, F'.slice l (S (chartShift θ₀ y)) =
            Φ₀ (compPD Θ₀ (ofDiffeo D₁) (Ps (SphereSum.profile (s + 2) K r (γs l, y))))) ∧
      (∀ y, y ∉ chartShift θ₀ '' ball 0 r → ∀ l : unitInterval, F'.slice l (S y) = S y) ∧
      0 < r ∧ (∀ y, y ∉ chartShift θ₀ '' ball 0 r → F'.slice 1 (S y) = S y) ∧
      (∀ x : EuclideanSpace ℝ (Fin (q + 2)), ‖x‖ ≤ r / 2 →
        F'.slice 1 (S (chartShift θ₀ x)) =
          compPD Θ₀ (ofDiffeo D₁) (discPoint (s + 2) ((K / r) • x))) ∧
      (∀ x : EuclideanSpace ℝ (Fin (q + 2)), r / 2 ≤ ‖x‖ → ‖x‖ ≤ r →
        F'.slice 1 (S (chartShift θ₀ x)) ∈
          {z : ManifoldInterior (manifoldModel (k + 1)) L.manifold |
            L.incl z.val ∈ levelDomain ξ m.value ∧ L.incl z.val ∈ levelDomain ξ (1 / 16)}) ∧
      range τU ⊆ U ∧
      (∀ x : EuclideanSpace ℝ (Fin (q + 2)), ‖x‖ = r →
        ∃ (a : Path (S (chartShift θ₀ 0)) (S (chartShift θ₀ x)))
          (ν : Path (compPD Θ₀ (ofDiffeo D₁) (0, 4, 0)) (S (chartShift θ₀ x)))
          (ζ : Path (compPD Θ₀ (ofDiffeo D₁) 0) (compPD Θ₀ (ofDiffeo D₁) (0, 4, 0))),
          (∀ t : unitInterval, a t = S (chartShift θ₀ ((t : ℝ) • x))) ∧
          (∀ t : unitInterval, ν t = F'.slice 1 (S (chartShift θ₀ ((t : ℝ) • x)))) ∧
          (∀ t : unitInterval, ζ t = compPD Θ₀ (ofDiffeo D₁) (0, 4 * (t : ℝ), 0)) ∧
          Path.Homotopic a ((τU.trans ζ).trans ν)) ∧
      r ≤ ρ₀ ∧ r ≤ 1 / 4 ∧ 2 * k₁ + 1 ≤ K ∧ 4 ≤ K := by
  have : Nonempty L.manifold := ⟨(S θ₀).val⟩
  let IM : ManifoldInterior (manifoldModel (k + 1)) L.manifold → c.total := fun z => L.incl z.val
  let Y : Set (ManifoldInterior (manifoldModel (k + 1)) L.manifold) :=
    {z | IM z ∈ levelDomain ξ m.value ∧ IM z ∈ levelDomain ξ (1 / 16)}
  have hYo : IsOpen Y := ((isOpen_levelDomain hvreg).preimage
      (L.isSmoothEmbedding.isEmbedding.continuous.comp ManifoldInterior.continuous_val)).inter
    ((isOpen_levelDomain hbreg).preimage
      (L.isSmoothEmbedding.isEmbedding.continuous.comp ManifoldInterior.continuous_val))
  let z₀ := Θ₀ (0, 0, 0)
  let z₁ := S θ₀
  have hz₀Y : z₀ ∈ Y := hcoreY 0 ⟨le_rfl, by norm_num⟩
  let σ := chartShift θ₀
  have hσ0 : σ 0 = θ₀ := chartShift_zero θ₀
  have hσc : Continuous σ := (contMDiff_chartShift θ₀).continuous
  let sp := m.spherePoint
  let Δ : Set (ManifoldInterior (manifoldModel (k + 1)) L.manifold) :=
    Θ₀ '' disc (q + 2) (s + 2)
  have hfin : ∀ a : Fin α, {θ : HandleSphere (q + 3) | ∃ b, m.sphere a θ ∈ range (m.belt b)}.Finite := by
    intro a
    have h : ∀ b, {p : HandleSphere (q + 3) × HandleSphere (s + 4) |
        m.sphere a p.1 = m.belt b p.2}.Finite := fun b =>
      finite_crossings m.dim_eq (m.isSmoothEmbedding_sphere a)
        (fun z => m.sphere_interior a (mem_range_self z)) (m.isSmoothEmbedding_belt b)
        (fun z => m.belt_interior b (mem_range_self z)) (m.isTransverse a b)
    refine (finite_iUnion fun b => (h b).image Prod.fst).subset ?_
    rintro θ ⟨b, z, hz⟩
    exact mem_iUnion.2 ⟨b, (θ, z), hz.symm, rfl⟩
  obtain ⟨γ₁, hγ₁Y, hγ₁P⟩ := exists_level_path_slid m hlr hls i hv hval hw1 hw2 hwreg L z₀ z₁ hz₀Y
    hSY Pt
  obtain ⟨U, D₁, F, τp, hUo, hUc, hz₁U, hUY, hUΔ, htriv, hF0, hD₁v, hFfix, hD₁fix, hD₁Y, hD₁z₀,
    hτp, hτph⟩ := exists_disc_push Θ₀ hdiscs hYo z₁ hSY hz₀Y hz₀Δ hz₁Δ γ₁ hγ₁Y
  let Θ := compPD Θ₀ (ofDiffeo D₁)
  have hΘv : ∀ z, Θ z = D₁ (Θ₀ z) := fun _ => rfl
  have hΘs : ∀ z ∈ Θ₀.source, z ∈ Θ.source := fun z hz => ⟨hz, mem_univ _⟩
  have hΘΔ : ∀ z ∈ disc (q + 2) (s + 2), Θ z = Θ₀ z := fun z hz =>
    hD₁fix _ (Or.inr ⟨z, hz, rfl⟩)
  have hΘimg : Θ '' disc (q + 2) (s + 2) = Δ := image_congr hΘΔ
  have hF_i : {a : EuclideanSpace ℝ (Fin (q + 2)) | σ a ∉
      {θ | ∃ b, m.sphere i θ ∈ range (m.belt b)} ∪ {sp}} ∈ 𝓝 0 := by
    have hcl : IsClosed ({θ | ∃ b, m.sphere i θ ∈ range (m.belt b)} ∪ {sp}) :=
      ((hfin i).union (finite_singleton _)).isClosed
    refine (hcl.isOpen_compl.preimage hσc).mem_nhds ?_
    change σ 0 ∉ _
    rw [hσ0]
    rintro (h | h)
    · exact hθ₀F h
    · exact hθ₀sp h
  obtain ⟨ρ₀, hρ₀, hρ₀b⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hF_i
  have hk₁ := exists_bound_dirSphere φ R τ θN hR hWo hWN
  obtain ⟨k₁, hk₁0, hk₁W⟩ := hk₁
  obtain ⟨F', r, K, hF', hF'0, hF'c, -, ⟨Φ₀, γs, Ps, hΦ₀U, hΦ₀d, hγs, hγs0, hγs1, -, hPsc, hPst,
      hPsid, hPsz, hPsb, hsrcS', hfixS⟩, hr, hrρ', hK', hrball, hfix, hdsc, hneck, τU, hτU, hloop⟩ :=
    exists_sphereSum_supported (EM := Fin (k + 1) → ℝ) (M := ManifoldInterior (manifoldModel (k + 1))
      L.manifold) (p := q + 2) (n := s + 2) (by omega)
      (by
        rw [finrank_fin_fun]
        have := m.dim_eq
        omega)
      Θ (fun t ht => hΘs _ (hsegmem t ht)) (fun z hz => hΘs z (hdiscs hz)) hSemb
      (hΘimg ▸ hSdisc) σ (mem_univ _) hUo hUc (hσ0.symm ▸ hz₁U)
      (by
        change D₁ z₀ ∈ U
        rw [hD₁z₀]
        exact hz₁U)
      (hΘimg ▸ hUΔ) hYo hUY (fun t ht => hD₁Y _ (hcoreY t ht)) (lt_min hρ₀ (by norm_num : (0 : ℝ) < 1 / 4))
      (max (2 * k₁ + 1) 4)
  have hrρ : r ≤ ρ₀ := hrρ'.trans (min_le_left _ _)
  have hr4 : r ≤ 1 / 4 := hrρ'.trans (min_le_right _ _)
  have hK : 2 * k₁ + 1 ≤ K := (le_max_left _ _).trans hK'
  have hK4 : 4 ≤ K := (le_max_right _ _).trans hK'

  refine ⟨U, D₁, F, τp, ρ₀, k₁, F', r, K, Φ₀, γs, Ps, τU, hUY, htriv, hF0, hD₁v, hFfix, hD₁fix,
    hD₁Y, hD₁z₀, hτp, fun hIMc => ?_, hρ₀, hρ₀b, hk₁0, hk₁W, hF', hF'0, hF'c, hΦ₀U, hΦ₀d, hγs,
    hγs0, hγs1, hPsc, hPst, hPsid, hPsz, hPsb, hsrcS', hfixS, hr, hfix, hdsc, hneck, hτU, hloop,
    hrρ, hr4, hK, hK4⟩
  exact Path.Homotopic.Quotient.eq.mpr ((hτph.map ⟨IM, hIMc⟩).trans (hγ₁P hIMc))

end Novikov.SmoothCobordism.HandleSlide
