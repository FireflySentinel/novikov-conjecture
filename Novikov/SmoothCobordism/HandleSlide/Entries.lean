module

public import Novikov.SmoothCobordism.HandleSlide.SlideTools
public import Novikov.SmoothCobordism.HandleSlide.Finger
public import Novikov.SmoothCobordism.HandleSlide.Crossings
public import Novikov.SmoothCobordism.Slide.MarkingInterior
public import Novikov.SmoothCobordism.Slide.Sphere

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Slide Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem entry_slide (m : Marking ξ q s α β x) {i j : Fin α} (b : Fin β)
    (φ : HandleSphere (q + 3) ≃ₘ⟮𝓡 (q + 2), 𝓡 (q + 2)⟯ HandleSphere (q + 3))
    (R : EuclideanSpace ℝ (Fin (q + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 3)))
    (τ : EuclideanSpace ℝ (Fin (q + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 2)))
    (θ₀ θN : HandleSphere (q + 3))
    (hFneg : ∀ θ, (∃ b, m.sphere i θ ∈ range (m.belt b)) → θ ≠ -θ₀)
    (S' G₁ : HandleSphere (q + 3) → m.level.manifold)
    (hS'emb : Manifold.IsSmoothEmbedding (𝓡 (q + 2)) (manifoldModel (k + 1)) ∞ S')
    (hS'int : ∀ θ, (manifoldModel (k + 1)).IsInteriorPoint (S' θ))
    (hS'tr : IsTransverse (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
      (manifoldModel (k + 1)) S' (m.belt b))
    (hS'c : Continuous S') (hG₁c : Continuous G₁) (hsp : S' m.spherePoint = m.sphere i m.spherePoint)
    (Hp : Path (m.level.incl (m.sphere j m.spherePoint)) (m.level.incl (G₁ m.spherePoint)))
    {r K k₁ : ℝ} (hr : 0 < r) (hk₁0 : 0 ≤ k₁) (hK : 2 * k₁ + 1 ≤ K) (hKr : 0 < K / r)
    (hsgn : ((m.orient i).sign θ₀ : ℤ) *
      (SignType.sign (sphereDet (capMap φ R τ θ₀ 1) θ₀) : ℤ) *
      ((m.orient j).sign (dirSphere φ R 0) : ℤ) = 1)
    (W : Set (HandleSphere (q + 3))) (hWN : θN ∈ W)
    (hGW : ∀ θ ∈ W, ∀ b p, G₁ θ ≠ m.belt b p)
    (hR : R (cons (-1) 0) = (φ θN : EuclideanSpace ℝ (Fin (q + 3))))
    (hk₁W : ∀ z : EuclideanSpace ℝ (Fin (q + 2)), k₁ ≤ ‖z‖ → dirSphere φ R (τ z) ∈ W)
    (hS'evin : ∀ θ ∈ chartShift θ₀ '' ball 0 (r / 2), S' =ᶠ[𝓝 θ] G₁ ∘ capMap φ R τ θ₀ (K / r))
    (hS'evout : ∀ θ ∉ chartShift θ₀ '' closedBall 0 r, S' =ᶠ[𝓝 θ] m.sphere i)
    (hS'out : ∀ θ ∉ chartShift θ₀ '' ball 0 r, S' θ = m.sphere i θ)
    (hneckv : ∀ θ ∈ chartShift θ₀ '' closedBall 0 r, θ ∉ chartShift θ₀ '' ball 0 (r / 2) →
      ∀ b, S' θ ∉ range (m.belt b))
    (hrρ₀ : ∀ θ ∈ chartShift θ₀ '' closedBall 0 r, ∀ b, m.sphere i θ ∉ range (m.belt b))
    (havoid : ∀ θ ∈ (chartShift θ₀).target, θ ∉ chartShift θ₀ '' ball 0 r →
      ∃ pa : Path m.spherePoint θ, ∀ t, pa t ∉ chartShift θ₀ '' ball 0 r)
    (hdH : ∀ θ ∈ (chartShift θ₀).target, ∀ (p' : HandleSphere (s + 4)),
      S' =ᶠ[𝓝 θ] G₁ ∘ capMap φ R τ θ₀ (K / r) →
      crossingDerivative (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
          (manifoldModel (k + 1)) S' (m.belt b) θ p' =
        (crossingDerivative (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
          (manifoldModel (k + 1)) G₁ (m.belt b) (capMap φ R τ θ₀ (K / r) θ) p').comp
          (ContinuousLinearMap.prodMap (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ]
            EuclideanSpace ℝ (Fin (q + 2)) from
              mfderiv (𝓡 (q + 2)) (𝓡 (q + 2)) (capMap φ R τ θ₀ (K / r)) θ)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (s + 3))))))
    (hloopQ : ∀ z : EuclideanSpace ℝ (Fin (q + 2)), ‖z‖ < r / 2 →
      ∀ e₀ : m.level.incl (S' (chartShift θ₀ z)) =
        m.level.incl (G₁ (capMap φ R τ θ₀ (K / r) (chartShift θ₀ z))),
      Path.Homotopic.Quotient.mk (((m.arc i).cast rfl (congrArg m.level.incl hsp)).trans
          ((PathConnectedSpace.somePath (X := HandleSphere (q + 3)) m.spherePoint
            (chartShift θ₀ z)).map (m.continuous_incl.comp hS'c))) =
        Path.Homotopic.Quotient.mk ((((m.arc j).trans Hp).trans
          ((PathConnectedSpace.somePath (X := HandleSphere (q + 3)) m.spherePoint
            (capMap φ R τ θ₀ (K / r) (chartShift θ₀ z))).map
            (m.continuous_incl.comp hG₁c))).cast rfl e₀)) :
    m.entryWith S' hS'c (m.orient i) ((m.arc i).cast rfl (congrArg m.level.incl hsp)) b =
      m.entry i b + m.entryWith G₁ hG₁c (m.orient j) ((m.arc j).trans Hp) b := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 3))) = q + 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = chartShift θ₀ := ⟨_, rfl⟩
  obtain ⟨Hm, hHmdef⟩ : ∃ Hm, Hm = capMap φ R τ θ₀ (K / r) := ⟨_, rfl⟩
  let sp := m.spherePoint
  have hσ0 : σ 0 = θ₀ := hσ ▸ chartShift_zero θ₀
  have hσc : Continuous σ := hσ ▸ (contMDiff_chartShift θ₀).continuous
  have hHσ : ∀ z, Hm (σ z) = dirSphere φ R (τ ((K / r) • z)) := fun z => by
    rw [hHmdef, hσ]
    exact capMap_chartShift φ R τ θ₀ (K / r) z
  have hballsrc : ∀ ε' : ℝ, σ '' closedBall 0 ε' ⊆ σ.target := fun ε' => by
    rintro _ ⟨z, -, rfl⟩
    exact σ.map_source' (hσ ▸ mem_univ z)
  have hHm : ∀ θ ∈ σ.target, ContMDiffAt (𝓡 (q + 2)) (𝓡 (q + 2)) ∞ Hm θ := fun θ hθ => by
    rw [hHmdef]
    exact contMDiffAt_capMap φ R τ θ₀ (K / r) (hσ ▸ hθ)
  have hHmdet : ∀ θ ∈ σ.target, sphereDet Hm θ ≠ 0 := fun θ hθ => by
    rw [hHmdef]
    exact sphereDet_capMap_ne_zero φ R τ θ₀ hKr.ne' (hσ ▸ hθ)
  have hσt : σ.target = {-θ₀}ᶜ := hσ ▸ chartShift_target θ₀
  have hsimp : SimplyConnectedSpace (HandleSphere (q + 3)) := by
    have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1) :=
      pathConnectedSpace_handleSphere (q + 1)
    exact simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have hpcs : PathConnectedSpace (HandleSphere (q + 3)) := pathConnectedSpace_handleSphere (q + 1)
  have hFi : Continuous (m.level.incl ∘ m.sphere i) :=
    m.continuous_incl.comp (m.isSmoothEmbedding_sphere i).isEmbedding.continuous
  have hF' : Continuous (m.level.incl ∘ S') := m.continuous_incl.comp hS'c
  have hFG : Continuous (m.level.incl ∘ G₁) := m.continuous_incl.comp hG₁c
  have hsc : ∀ {a b : HandleSphere (q + 3)} (pa pb : Path a b), pa.Homotopic pb :=
    fun pa pb => SimplyConnectedSpace.paths_homotopic pa pb
  have hmapsc : ∀ (F₀ : HandleSphere (q + 3) → c.total) (hF₀ : Continuous F₀)
      {a b : HandleSphere (q + 3)} (pa pb : Path a b),
      Path.Homotopic.Quotient.mk (pa.map hF₀) = Path.Homotopic.Quotient.mk (pb.map hF₀) :=
    fun F₀ hF₀ a b pa pb => Path.Homotopic.Quotient.eq.mpr ((hsc pa pb).map ⟨F₀, hF₀⟩)
  rw [← hσ] at hS'evin hS'evout hS'out hneckv hrρ₀ havoid hdH hloopQ
  rw [← hHmdef] at hS'evin hdH hloopQ
  have hfinS' : {pr : HandleSphere (q + 3) × HandleSphere (s + 4) |
      S' pr.1 = m.belt b pr.2}.Finite :=
    finite_crossings m.dim_eq hS'emb hS'int (m.isSmoothEmbedding_belt b)
      (fun z => m.belt_interior b (mem_range_self z)) hS'tr
  have hfini : {pr : HandleSphere (q + 3) × HandleSphere (s + 4) |
      m.sphere i pr.1 = m.belt b pr.2}.Finite :=
    finite_crossings m.dim_eq (m.isSmoothEmbedding_sphere i)
      (fun z => m.sphere_interior i (mem_range_self z)) (m.isSmoothEmbedding_belt b)
      (fun z => m.belt_interior b (mem_range_self z)) (m.isTransverse i b)
  obtain ⟨T', hT'⟩ : ∃ T' : HandleSphere (q + 3) × HandleSphere (s + 4) →
      MonoidAlgebra ℤ (FundamentalGroup c.total x), T' = fun pr =>
    ∑ᶠ h : S' pr.1 = m.belt b pr.2, MonoidAlgebra.single
      (crossingElement (i := m.level.incl ∘ S') (j := m.level.incl ∘ m.belt b)
        (m.continuous_incl.comp hS'c) (m.continuous_incl_belt b)
        ((m.arc i).cast rfl (congrArg m.level.incl hsp)) (m.arc' b) pr.1 pr.2
        (congrArg m.level.incl h))⁻¹
      (intersectionSign m.model (m.orient i) (m.normal b) S' pr.1 pr.2) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : HandleSphere (q + 3) × HandleSphere (s + 4) →
      MonoidAlgebra ℤ (FundamentalGroup c.total x), T = fun pr =>
    ∑ᶠ h : m.sphere i pr.1 = m.belt b pr.2, MonoidAlgebra.single
      (crossingElement (i := m.level.incl ∘ m.sphere i) (j := m.level.incl ∘ m.belt b)
        (m.continuous_incl.comp (m.isSmoothEmbedding_sphere i).isEmbedding.continuous)
        (m.continuous_incl_belt b) (m.arc i) (m.arc' b) pr.1 pr.2 (congrArg m.level.incl h))⁻¹
      (intersectionSign m.model (m.orient i) (m.normal b) (m.sphere i) pr.1 pr.2) := ⟨_, rfl⟩
  obtain ⟨TG, hTG⟩ : ∃ TG : HandleSphere (q + 3) × HandleSphere (s + 4) →
      MonoidAlgebra ℤ (FundamentalGroup c.total x), TG = fun pr =>
    ∑ᶠ h : G₁ pr.1 = m.belt b pr.2, MonoidAlgebra.single
      (crossingElement (i := m.level.incl ∘ G₁) (j := m.level.incl ∘ m.belt b)
        (m.continuous_incl.comp hG₁c) (m.continuous_incl_belt b) ((m.arc j).trans Hp) (m.arc' b)
        pr.1 pr.2 (congrArg m.level.incl h))⁻¹
      (intersectionSign m.model (m.orient j) (m.normal b) G₁ pr.1 pr.2) := ⟨_, rfl⟩
  have eT' : (∑ᶠ pr, T' pr) = m.entryWith S' hS'c (m.orient i)
      ((m.arc i).cast rfl (congrArg m.level.incl hsp)) b := by
    rw [hT']
    rfl
  have eT : (∑ᶠ pr, T pr) = m.entry i b := by
    rw [hT]
    rfl
  have eTG : (∑ᶠ pr, TG pr) = m.entryWith G₁ hG₁c (m.orient j) ((m.arc j).trans Hp) b := by
    rw [hTG]
    rfl
  rw [← eT', ← eT, ← eTG]
  have hT'0 : ∀ pr, S' pr.1 ≠ m.belt b pr.2 → T' pr = 0 := fun pr h => by
    have : IsEmpty (S' pr.1 = m.belt b pr.2) := ⟨h⟩
    rw [hT']
    exact finsum_of_isEmpty _
  have hT0 : ∀ pr, m.sphere i pr.1 ≠ m.belt b pr.2 → T pr = 0 := fun pr h => by
    have : IsEmpty (m.sphere i pr.1 = m.belt b pr.2) := ⟨h⟩
    rw [hT]
    exact finsum_of_isEmpty _
  have hTG0 : ∀ pr, G₁ pr.1 ≠ m.belt b pr.2 → TG pr = 0 := fun pr h => by
    have : IsEmpty (G₁ pr.1 = m.belt b pr.2) := ⟨h⟩
    rw [hTG]
    exact finsum_of_isEmpty _
  set Bin : Set (HandleSphere (q + 3) × HandleSphere (s + 4)) :=
    (σ '' ball 0 (r / 2)) ×ˢ univ with hBin
  have hε : ∀ θ ∈ σ '' closedBall 0 r,
      ((m.orient i).sign θ : ℤ) * (SignType.sign (sphereDet Hm θ) : ℤ) *
        ((m.orient j).sign (Hm θ) : ℤ) = 1 := by
    let ε : HandleSphere (q + 3) → ℤ := fun θ =>
      ((m.orient i).sign θ : ℤ) * (SignType.sign (sphereDet Hm θ) : ℤ) *
        ((m.orient j).sign (Hm θ) : ℤ)
    let Cb := σ '' closedBall 0 r
    have hpre : IsPreconnected Cb :=
      (convex_closedBall _ _).isPreconnected.image _ hσc.continuousOn
    have : PreconnectedSpace Cb := isPreconnected_iff_preconnectedSpace.1 hpre
    have hlc : IsLocallyConstant fun θ : Cb => ε θ.1 := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun θ => ?_
      have hθ := hballsrc r θ.2
      have h := orientationSign_eventually (m.orient i) (m.orient j) (H := Hm) (x₁ := θ.1)
        (by
          filter_upwards [σ.open_target.mem_nhds hθ] with y' hy'
          exact hHm y' hy') (hHmdet _ hθ)
      exact (continuous_subtype_val.tendsto θ).eventually h
    have h0 : θ₀ ∈ Cb := ⟨0, mem_closedBall_self hr.le, hσ0⟩
    have hε0 : ε θ₀ = 1 := by
      have h₁ : Hm θ₀ = dirSphere φ R 0 := by
        have h := hHσ 0
        rwa [hσ0, smul_zero, map_zero] at h
      have h₂ : SignType.sign (sphereDet Hm θ₀) =
          SignType.sign (sphereDet (capMap φ R τ θ₀ 1) θ₀) := by
        rw [hHmdef]
        rw [sphereDet_capMap, sign_mul, sign_pos (pow_pos hKr _), one_mul]
      change ((m.orient i).sign θ₀ : ℤ) * (SignType.sign (sphereDet Hm θ₀) : ℤ) *
        ((m.orient j).sign (Hm θ₀) : ℤ) = 1
      rw [h₂, h₁]
      exact hsgn
    intro θ hθ
    exact (hlc.apply_eq_of_preconnectedSpace ⟨θ, hθ⟩ ⟨θ₀, h0⟩).trans hε0
  have hin : ∀ pr ∈ Bin, T' pr = TG (Prod.map Hm _root_.id pr) := by
    rintro ⟨θ, p'⟩ ⟨⟨z, hz, rfl⟩, -⟩
    rw [mem_ball_zero_iff] at hz
    have hzball : σ z ∈ σ '' ball 0 (r / 2) := ⟨z, mem_ball_zero_iff.2 hz, rfl⟩
    have hθt : σ z ∈ σ.target := σ.map_source' (hσ ▸ mem_univ z)
    have hev := hS'evin _ hzball
    have hpt : S' (σ z) = G₁ (Hm (σ z)) := hev.self_of_nhds
    have e₀ : m.level.incl (S' (σ z)) = m.level.incl (G₁ (Hm (σ z))) := congrArg _ hpt
    have hiff : (S' (σ z) = m.belt b p') = (G₁ (Hm (σ z)) = m.belt b p') := by rw [hpt]
    rw [hT', hTG]
    change (∑ᶠ h : S' (σ z) = m.belt b p', _) =
      ∑ᶠ h : G₁ (Hm (σ z)) = m.belt b p', _
    refine finsum_congr_Prop hiff fun h => Eq.symm ?_
    have hclosed : σ z ∈ σ '' closedBall 0 r :=
      ⟨z, mem_closedBall_zero_iff.2 (by linarith [norm_nonneg z]), rfl⟩
    have hsign : intersectionSign m.model (m.orient j) (m.normal b) G₁ (Hm (σ z)) p' =
        intersectionSign m.model (m.orient i) (m.normal b) S' (σ z) p' := by
      have hcd := hdH (σ z) hθt p' hev
      set X := (crossingDerivative (EuclideanSpace ℝ (Fin (q + 2)))
        (EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) G₁ (m.belt b)
        (Hm (σ z)) p') with hX
      set dHm : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) :=
        mfderiv (𝓡 (q + 2)) (𝓡 (q + 2)) Hm (σ z) with hdHm
      have hdet : LinearMap.det ((crossingDerivative (EuclideanSpace ℝ (Fin (q + 2)))
          (EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) S' (m.belt b) (σ z) p' :
            EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3)) →ₗ[ℝ]
              (Fin (k + 1) → ℝ)) ∘ₗ (m.model.symm : (Fin (k + 1) → ℝ) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3)))) =
          LinearMap.det ((X : EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3))
              →ₗ[ℝ] (Fin (k + 1) → ℝ)) ∘ₗ (m.model.symm : (Fin (k + 1) → ℝ) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3)))) *
            sphereDet Hm (σ z) := by
        set em : (EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3))) ≃ₗ[ℝ]
          (Fin (k + 1) → ℝ) := m.model.toLinearEquiv with hem
        set PP : EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3)) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3)) :=
          (dHm : EuclideanSpace ℝ (Fin (q + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (q + 2))).prodMap
            LinearMap.id with hPP
        have e₁ : (crossingDerivative (EuclideanSpace ℝ (Fin (q + 2)))
            (EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) S' (m.belt b) (σ z) p' :
              EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3)) →ₗ[ℝ]
                (Fin (k + 1) → ℝ)) ∘ₗ (em.symm : (Fin (k + 1) → ℝ) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3))) =
            ((X : EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3)) →ₗ[ℝ]
              (Fin (k + 1) → ℝ)) ∘ₗ (em.symm : (Fin (k + 1) → ℝ) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3)))) ∘ₗ
              ((em : _ →ₗ[ℝ] (Fin (k + 1) → ℝ)) ∘ₗ PP ∘ₗ (em.symm : (Fin (k + 1) → ℝ) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3)))) := by
          refine LinearMap.ext fun v => ?_
          change crossingDerivative _ _ _ S' (m.belt b) (σ z) p' (em.symm v) =
            X (em.symm (em (PP (em.symm v))))
          rw [em.symm_apply_apply, hcd]
          rfl
        have e₂ : LinearMap.det PP = sphereDet Hm (σ z) := by
          rw [hPP, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
          rfl
        change LinearMap.det (_ ∘ₗ (em.symm : (Fin (k + 1) → ℝ) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3)))) =
          LinearMap.det (_ ∘ₗ (em.symm : (Fin (k + 1) → ℝ) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3)))) * _
        rw [e₁, LinearMap.det_comp, LinearMap.det_conj, e₂]
      unfold intersectionSign
      rw [hdet, sign_mul, SignType.coe_mul]
      have h := hε (σ z) hclosed
      have hu : ((m.orient i).sign (σ z) : ℤ) * (m.orient i).sign (σ z) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      have hu' : ((m.orient j).sign (Hm (σ z)) : ℤ) * (m.orient j).sign (Hm (σ z)) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      have key : ((m.orient j).sign (Hm (σ z)) : ℤ) = (m.orient i).sign (σ z) *
          (SignType.sign (sphereDet Hm (σ z)) : ℤ) := by
        linear_combination (-((m.orient j).sign (Hm (σ z)) : ℤ)) * h +
          ((m.orient i).sign (σ z) : ℤ) * (SignType.sign (sphereDet Hm (σ z)) : ℤ) * hu'
      rw [key]
      ring
    have helem : crossingElement (i := m.level.incl ∘ G₁) (j := m.level.incl ∘ m.belt b)
          (m.continuous_incl.comp hG₁c) (m.continuous_incl_belt b) ((m.arc j).trans Hp) (m.arc' b)
          (Hm (σ z)) p' (congrArg m.level.incl h) =
        crossingElement (i := m.level.incl ∘ S') (j := m.level.incl ∘ m.belt b)
          (m.continuous_incl.comp hS'c) (m.continuous_incl_belt b)
          ((m.arc i).cast rfl (congrArg m.level.incl hsp)) (m.arc' b) (σ z) p'
          (congrArg m.level.incl (hiff.symm ▸ h)) := by
      refine (crossing_congr ((m.arc i).cast rfl (congrArg m.level.incl hsp))
        ((PathConnectedSpace.somePath sp (σ z)).map hF') ((m.arc j).trans Hp)
        ((PathConnectedSpace.somePath sp (Hm (σ z))).map hFG) e₀ _ _ (m.arc' b) ?_
        (hloopQ z hz e₀)).symm
      intro t
      rfl
    simp only [Prod.map_fst, Prod.map_snd, id_eq]
    rw [helem, hsign]
  have hout : ∀ pr ∉ Bin, T' pr = T pr := by
    rintro ⟨θ, p'⟩ hpr
    have h1 : θ ∉ σ '' ball 0 (r / 2) := fun h => hpr ⟨h, mem_univ _⟩
    by_cases h2 : θ ∈ σ '' closedBall 0 r
    · have e₁ : T' (θ, p') = 0 :=
        hT'0 (θ, p') fun h => hneckv θ h2 h1 b ⟨p', h.symm⟩
      have e₂ : T (θ, p') = 0 :=
        hT0 (θ, p') fun h => hrρ₀ θ h2 b ⟨p', h.symm⟩
      rw [e₁, e₂]
    have hev := hS'evout θ h2
    have hpt : S' θ = m.sphere i θ := hev.self_of_nhds
    have e₀ : m.level.incl (S' θ) = m.level.incl (m.sphere i θ) := congrArg _ hpt
    have hiff : (S' θ = m.belt b p') = (m.sphere i θ = m.belt b p') := by rw [hpt]
    rw [hT', hT]
    change (∑ᶠ h : S' θ = m.belt b p', _) = ∑ᶠ h : m.sphere i θ = m.belt b p', _
    refine finsum_congr_Prop hiff fun h => Eq.symm ?_
    have hsign : intersectionSign m.model (m.orient i) (m.normal b) (m.sphere i) θ p' =
        intersectionSign m.model (m.orient i) (m.normal b) S' θ p' := by
      unfold intersectionSign crossingDerivative
      rw [hev.mfderiv_eq]
      rfl
    have helem : crossingElement (i := m.level.incl ∘ m.sphere i) (j := m.level.incl ∘ m.belt b)
          (m.continuous_incl.comp (m.isSmoothEmbedding_sphere i).isEmbedding.continuous)
          (m.continuous_incl_belt b) (m.arc i) (m.arc' b) θ p' (congrArg m.level.incl h) =
        crossingElement (i := m.level.incl ∘ S') (j := m.level.incl ∘ m.belt b)
          (m.continuous_incl.comp hS'c) (m.continuous_incl_belt b)
          ((m.arc i).cast rfl (congrArg m.level.incl hsp)) (m.arc' b) θ p'
          (congrArg m.level.incl (hiff.symm ▸ h)) := by
      have hθt : θ ∈ σ.target := by
        rw [hσt]
        exact hFneg θ ⟨b, p', h.symm⟩
      obtain ⟨pa, hpa⟩ := havoid θ hθt fun h' => h2 (image_mono ball_subset_closedBall h')
      have h₁ : Path.Homotopic.Quotient.mk (((m.arc i).cast rfl
            (congrArg m.level.incl hsp)).trans ((PathConnectedSpace.somePath sp θ).map hF')) =
          Path.Homotopic.Quotient.mk (((m.arc i).trans
            ((PathConnectedSpace.somePath sp θ).map hFi)).cast rfl e₀) := by
        have e₃ : (pa.map hF').cast (congrArg m.level.incl hsp).symm e₀.symm = pa.map hFi :=
          Path.ext (funext fun t => congrArg m.level.incl (hS'out _ (hpa t)))
        have e₄ : Path.Homotopic.Quotient.mk (((PathConnectedSpace.somePath sp θ).map hF').cast
              (congrArg m.level.incl hsp).symm e₀.symm) =
            Path.Homotopic.Quotient.mk ((PathConnectedSpace.somePath sp θ).map hFi) := by
          refine (Path.Homotopic.Quotient.eq.mpr
            (((hsc (PathConnectedSpace.somePath sp θ) pa).map ⟨_, hF'⟩).pathCast _ _)).trans ?_
          change Path.Homotopic.Quotient.mk ((pa.map hF').cast
            (congrArg m.level.incl hsp).symm e₀.symm) = _
          rw [e₃]
          exact hmapsc _ hFi _ _
        exact path_trans_congr _ _ _ _ e₀ (fun _ => rfl) (congrArg m.level.incl hsp).symm e₄
      refine (crossing_congr ((m.arc i).cast rfl (congrArg m.level.incl hsp))
        ((PathConnectedSpace.somePath sp θ).map hF') (m.arc i)
        ((PathConnectedSpace.somePath sp θ).map hFi) e₀ _ _ (m.arc' b) ?_ h₁).symm
      intro t
      rfl
    rw [helem, hsign]
  have hsplit : ∀ pr, T' pr = T pr + Bin.indicator T' pr := by
    intro pr
    by_cases h : pr ∈ Bin
    · have e₁ : T pr = 0 := by
        refine hT0 pr fun h' => ?_
        have hc' : pr.1 ∈ σ '' closedBall 0 r := by
          obtain ⟨⟨z, hz, e'⟩, -⟩ := h
          exact ⟨z, mem_closedBall_zero_iff.2
            (by linarith [mem_ball_zero_iff.1 hz, norm_nonneg z]), e'⟩
        exact hrρ₀ _ hc' b ⟨pr.2, h'.symm⟩
      rw [indicator_of_mem h, e₁, zero_add]
    · rw [indicator_of_notMem h, add_zero]
      exact hout pr h
  have hsuppT : (Function.support T).Finite :=
    hfini.subset fun pr h => by
      by_contra h'
      exact h (hT0 pr h')
  have hsuppB : (Function.support (Bin.indicator T')).Finite :=
    hfinS'.subset fun pr h => by
      by_contra h'
      refine h ?_
      rw [indicator_apply_eq_zero]
      exact fun _ => hT'0 pr h'
  rw [finsum_congr hsplit, finsum_add_distrib hsuppT hsuppB]
  congr 1
  rw [← finsum_mem_def]
  have hbij : BijOn (Prod.map Hm _root_.id) Bin ((Hm '' (σ '' ball 0 (r / 2))) ×ˢ
      (univ : Set (HandleSphere (s + 4)))) := by
    refine ⟨fun pr h => ⟨mem_image_of_mem _ h.1, mem_univ _⟩, ?_, ?_⟩
    · rintro ⟨θ, p'⟩ ⟨⟨z, hz, rfl⟩, -⟩ ⟨θ', p''⟩ ⟨⟨z', hz', rfl⟩, -⟩ h
      have h₁ : Hm (σ z) = Hm (σ z') := congrArg Prod.fst h
      have h₂ : p' = p'' := congrArg Prod.snd h
      rw [hHσ, hHσ] at h₁
      have h₃ : z = z' := smul_right_injective (EuclideanSpace ℝ (Fin (q + 2))) hKr.ne'
        (τ.injective (dirSphere_injective φ R h₁))
      rw [h₃, h₂]
    · rintro ⟨θ, p'⟩ ⟨⟨θ', h, e'⟩, -⟩
      exact ⟨(θ', p'), ⟨h, mem_univ _⟩, Prod.ext e' rfl⟩
  rw [finsum_mem_eq_of_bijOn _ hbij hin, finsum_mem_def]
  refine finsum_congr fun pr => ?_
  refine congrFun (indicator_eq_self.2 fun pr' h => ?_) pr
  have hcr : G₁ pr'.1 = m.belt b pr'.2 := by
    by_contra h'
    exact h (hTG0 pr' h')
  have hW₁ : pr'.1 ∉ W := fun h' => hGW _ h' b pr'.2 hcr
  have hne : R.symm (φ pr'.1 : EuclideanSpace ℝ (Fin (q + 3))) ≠ cons (-1) 0 := by
    intro h'
    refine hW₁ ?_
    have h₁ : (φ pr'.1 : EuclideanSpace ℝ (Fin (q + 3))) = φ θN := by
      rw [← hR, ← h', R.apply_symm_apply]
    have h₂ : pr'.1 = θN := φ.injective (Subtype.ext h₁)
    exact h₂ ▸ hWN
  obtain ⟨z', hz'⟩ := exists_dirSphere_eq φ R hne
  have hz'k : ‖z'‖ < k₁ := by
    by_contra hc'
    have h := hk₁W (τ.symm z') (by rw [τ.symm.norm_map]; exact not_lt.1 hc')
    rw [τ.apply_symm_apply, hz'] at h
    exact hW₁ h
  obtain ⟨z, hz⟩ : ∃ z, z = (r / K) • τ.symm z' := ⟨_, rfl⟩
  have hK0 : 0 < K := by linarith
  have hzn : ‖z‖ < r / 2 := by
    rw [hz, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hK0.le), τ.symm.norm_map,
      div_mul_eq_mul_div, div_lt_iff₀ hK0]
    nlinarith [norm_nonneg z']
  refine ⟨⟨σ z, ⟨z, mem_ball_zero_iff.2 hzn, rfl⟩, ?_⟩, mem_univ _⟩
  rw [hHσ, hz, smul_smul, show K / r * (r / K) = 1 by field_simp, one_smul,
    τ.apply_symm_apply, hz']


end Novikov.SmoothCobordism.HandleSlide
