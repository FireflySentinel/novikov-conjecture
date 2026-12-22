module

public import Novikov.HomotopySphere.ArcTubeArc
public import Novikov.HomotopySphere.ArcTubeGlue
public import Novikov.HomotopySphere.ArcTubeLocal

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)
open SmoothCobordism.Slide (ManifoldInterior)
open SmoothCobordism.Whitney
open Novikov.WallSurgery
open Novikov.EndCollar (isLocalDiffeomorphAt_of_injective_fderiv)

variable {n : ℕ}


theorem exists_tube_of_collarArc
    (W : CompactManifold.{u} (manifoldModel (n + 1))) {M₀ M₁ : Type u} [TopologicalSpace M₀]
    [CompactSpace M₀] [ChartedSpace (Fin n → ℝ) M₀] [IsManifold (closedModel n) ∞ M₀]
    [TopologicalSpace M₁] [CompactSpace M₁] [ChartedSpace (Fin n → ℝ) M₁]
    [IsManifold (closedModel n) ∞ M₁]
    (κ₀ : M₀ × EuclideanHalfSpace 1 → W) (κ₁ : M₁ × EuclideanHalfSpace 1 → W)
    (h₀ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ₀)
    (h₁ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ₁)
    (T : (Fin n → ℝ) × ℝ → W) {e₀ : OpenPartialHomeomorph M₀ (Fin n → ℝ)}
    {e₁ : OpenPartialHomeomorph M₁ (Fin n → ℝ)} (u₀ u₁ : Fin n → ℝ)
    (A₀ A₁ : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₀)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁) {r t₀ t₁ η m₀ m₁ : ℝ}
    (hη0 : 0 < η) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (htη : t₀ + η < t₁ - η)
    (hA₀ : ∀ v ∈ ball (0 : Fin n → ℝ) r, u₀ + A₀ v ∈ e₀.target)
    (hA₁ : ∀ v ∈ ball (0 : Fin n → ℝ) r, u₁ + A₁ v ∈ e₁.target)
    (hlin₀ : ∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t < t₀ + η,
      T (v, t) = κ₀ (e₀.symm (u₀ + A₀ v), Collaring.atTime (m₀ * (t - t₀))))
    (hlin₁ : ∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t, t₁ - η < t →
      T (v, t) = κ₁ (e₁.symm (u₁ + A₁ v), Collaring.atTime (m₁ * (t₁ - t))))
    (hloc : ∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t ∈ Icc (t₀ + η) (t₁ - η),
      IsLocalDiffeomorphAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) (manifoldModel (n + 1)) ∞ T (v, t))
    (hr0 : 0 < r) (hcore : InjOn (fun t => T (0, t)) (Icc t₀ t₁)) :
    ∃ (d₀ : openUnitBall n → M₀) (d₁ : openUnitBall n → M₁) (τ : openUnitBall n × I → W),
      IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₀ ∧
      IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₁ ∧
      IsSmoothOpenEmbedding ((𝓡 n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) τ ∧
      (∀ v, τ (v, 0) = κ₀ (d₀ v, halfLine 0 le_rfl)) ∧
      ∀ v, τ (v, 1) = κ₁ (d₁ v, halfLine 0 le_rfl) := by
  obtain ⟨L⟩ : Nonempty ((Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = t₁ - t₀ := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by
    rw [hΔ]
    linarith
  obtain ⟨τh, hτh⟩ : ∃ τh : EuclideanSpace ℝ (Fin n) × I → W,
      τh = fun p => T (L.symm p.1, t₀ + (p.2 : ℝ) * Δ) := ⟨_, rfl⟩
  have hτhl : ∀ (z : EuclideanSpace ℝ (Fin n)) (s : I), L.symm z ∈ ball (0 : Fin n → ℝ) r →
      IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞ τh (z, s) := by
    intro z s hz
    rw [hτh]
    exact isLocalDiffeomorphAt_collarArc W κ₀ κ₁ h₀ h₁ T u₀ u₁ A₀ A₁ he₀ he₁ hη0 hm₀ hm₁ htη
      hA₀ hA₁ hlin₀ hlin₁ hloc L hΔ z s hz
  have hL0 : L.symm 0 = 0 := map_zero _
  have htI : ∀ s : I, t₀ + (s : ℝ) * Δ ∈ Icc t₀ t₁ := fun s => by
    refine ⟨le_add_of_nonneg_right (mul_nonneg s.2.1 hΔ0.le), ?_⟩
    have := mul_le_of_le_one_left hΔ0.le s.2.2
    linarith
  have hinj0 : InjOn τh ({0} ×ˢ univ) := by
    rintro ⟨z, s⟩ ⟨hz, -⟩ ⟨z', s'⟩ ⟨hz', -⟩ e
    obtain rfl : z = 0 := hz
    obtain rfl : z' = 0 := hz'
    rw [hτh] at e
    change T (L.symm 0, t₀ + (s : ℝ) * Δ) = T (L.symm 0, t₀ + (s' : ℝ) * Δ) at e
    rw [hL0] at e
    have h := add_left_cancel (hcore (htI s) (htI s') e)
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel₀ hΔ0.ne' h))
  have h0r : L.symm (0 : EuclideanSpace ℝ (Fin n)) ∈ ball (0 : Fin n → ℝ) r := by
    rw [hL0]
    exact mem_ball_self hr0
  have hK0 : IsCompact (({0} : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (univ : Set I)) :=
    isCompact_singleton.prod isCompact_univ
  obtain ⟨Ω, hΩ, hΩinj⟩ := hinj0.exists_mem_nhdsSet hK0
    (fun p hp => by
      obtain ⟨z, s⟩ := p
      obtain rfl : z = 0 := hp.1
      exact (hτhl 0 s h0r).contMDiffAt.continuousAt)
    (fun p hp => by
      obtain ⟨z, s⟩ := p
      obtain rfl : z = 0 := hp.1
      obtain ⟨Φ, hΦ, he⟩ := exists_partialDiffeomorph_of_isLocalDiffeomorph (hτhl 0 s h0r)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦ, fun x hx y hy h =>
        Φ.toPartialEquiv.injOn hx hy ((he hx).symm.trans (h.trans (he hy)))⟩)
  obtain ⟨U, J', hU, -, hKU, hKJ, hUJ⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin n)))) (isCompact_univ (X := I))
    isOpen_interior (subset_interior_iff_mem_nhdsSet.2 hΩ)
  obtain ⟨ρ₁, hρ₁, hρ₁U⟩ := Metric.isOpen_iff.1 hU 0 (hKU rfl)
  have hsmall : ∀ᶠ z : EuclideanSpace ℝ (Fin n) in 𝓝 0, L.symm z ∈ ball (0 : Fin n → ℝ) r := by
    refine L.symm.continuous.continuousAt.preimage_mem_nhds ?_
    rw [hL0]
    exact ball_mem_nhds _ hr0
  obtain ⟨ρ₂, hρ₂, hρ₂r⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min ρ₁ ρ₂ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact lt_min hρ₁ hρ₂
  have hρz : ∀ z : openUnitBall n, ρ • (z : EuclideanSpace ℝ (Fin n)) ∈ ball 0 ρ := fun z => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
    exact mul_lt_of_lt_one_right hρ0 (mem_ball_zero_iff.1 z.2)
  obtain ⟨sc, hsc⟩ : ∃ sc : openUnitBall n → EuclideanSpace ℝ (Fin n),
      sc = fun z : openUnitBall n => ρ • (z : EuclideanSpace ℝ (Fin n)) := ⟨_, rfl⟩
  have hscr : ∀ z, L.symm (sc z) ∈ ball (0 : Fin n → ℝ) r := fun z => by
    rw [hsc]
    exact hρ₂r _ (ball_subset_ball (hρ.le.trans (min_le_right _ _)) (hρz z))
  have hscl : ∀ z, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ sc z := by
    intro z
    rw [hsc]
    exact isLocalDiffeomorphAt_ballScale hρ0 z
  have hsci : Injective sc := by
    intro z z' h
    rw [hsc] at h
    exact Subtype.ext (smul_right_injective (EuclideanSpace ℝ (Fin n)) hρ0.ne' h)
  obtain ⟨τ, hτ⟩ : ∃ τ : openUnitBall n × I → W, τ = fun p => τh (sc p.1, p.2) := ⟨_, rfl⟩
  have hτa : ∀ z s, τ (z, s) = τh (sc z, s) := fun z s => by rw [hτ]
  have hτl : IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞ τ := by
    rintro ⟨z, s⟩
    have h := WallSurgery.Normal.isLocalDiffeomorphAt_prodMap (hscl z)
      (show IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (id : I → I) s from
        (Diffeomorph.refl (𝓡∂ 1) I ∞).isLocalDiffeomorph s)
    have k := IsLocalDiffeomorphAt.comp (hf := h) (hg := hτhl (sc z) s (hscr z))
    refine WallSurgery.Tori.isLocalDiffeomorphAt_congr k (Eventually.of_forall fun p => ?_)
    exact hτa p.1 p.2
  have hτi : Injective τ := by
    rintro ⟨z, s⟩ ⟨z', s'⟩ e
    have m : ∀ (z : openUnitBall n) (s : I), (sc z, s) ∈ Ω := fun z s => by
      refine interior_subset (hUJ ⟨hρ₁U ?_, hKJ (mem_univ s)⟩)
      rw [hsc]
      exact ball_subset_ball (hρ.le.trans (min_le_left _ _)) (hρz z)
    rw [hτa, hτa] at e
    have h := hΩinj (m z s) (m z' s') e
    exact Prod.ext (hsci (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  have hτo : IsSmoothOpenEmbedding ((𝓡 n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) τ :=
    ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hτl.contMDiff.continuous hτi
      hτl.isOpenMap, hτl⟩
  have hend₀ : ∀ z : openUnitBall n,
      τ (z, 0) = κ₀ (e₀.symm (u₀ + A₀ (L.symm (sc z))), halfLine 0 le_rfl) := by
    intro z
    have e : t₀ + ((0 : I) : ℝ) * Δ = t₀ := by rw [Icc.coe_zero, zero_mul, add_zero]
    have k : τ (z, 0) = T (L.symm (sc z), t₀) := by
      rw [hτa, hτh]
      exact congrArg (fun t => T (L.symm (sc z), t)) e
    rw [k, hlin₀ _ (hscr z) t₀ (lt_add_of_pos_right _ hη0), sub_self, mul_zero]
    refine congrArg κ₀ (Prod.ext rfl (Subtype.ext ?_))
    ext i
    exact max_self 0
  have hend₁ : ∀ z : openUnitBall n,
      τ (z, 1) = κ₁ (e₁.symm (u₁ + A₁ (L.symm (sc z))), halfLine 0 le_rfl) := by
    intro z
    have e : t₀ + ((1 : I) : ℝ) * Δ = t₁ := by rw [Icc.coe_one, one_mul, hΔ, add_sub_cancel]
    have k : τ (z, 1) = T (L.symm (sc z), t₁) := by
      rw [hτa, hτh]
      exact congrArg (fun t => T (L.symm (sc z), t)) e
    rw [k, hlin₁ _ (hscr z) t₁ (sub_lt_self _ hη0), sub_self, mul_zero]
    refine congrArg κ₁ (Prod.ext rfl (Subtype.ext ?_))
    ext i
    exact max_self 0
  have hd₀ : Injective fun z : openUnitBall n => e₀.symm (u₀ + A₀ (L.symm (sc z))) := by
    intro z z' h
    have e : τ (z, 0) = τ (z', 0) := by
      rw [hend₀, hend₀]
      exact congrArg (fun x => κ₀ (x, halfLine 0 le_rfl)) h
    exact congrArg Prod.fst (hτi e)
  have hd₁ : Injective fun z : openUnitBall n => e₁.symm (u₁ + A₁ (L.symm (sc z))) := by
    intro z z' h
    have e : τ (z, 1) = τ (z', 1) := by
      rw [hend₁, hend₁]
      exact congrArg (fun x => κ₁ (x, halfLine 0 le_rfl)) h
    exact congrArg Prod.fst (hτi e)
  exact ⟨_, _, τ, isSmoothOpenEmbedding_collarDisc he₀ u₀ A₀ L sc hscl
    (fun z => hA₀ _ (hscr z)) hd₀, isSmoothOpenEmbedding_collarDisc he₁ u₁ A₁ L sc hscl
    (fun z => hA₁ _ (hscr z)) hd₁, hτo, hend₀, hend₁⟩

theorem exists_collarArcTube (hn : 1 ≤ n)
    (W : CompactManifold.{u} (manifoldModel (n + 1))) {M₀ M₁ : Type u} [TopologicalSpace M₀]
    [CompactSpace M₀] [ChartedSpace (Fin n → ℝ) M₀] [IsManifold (closedModel n) ∞ M₀]
    [TopologicalSpace M₁] [CompactSpace M₁] [ChartedSpace (Fin n → ℝ) M₁]
    [IsManifold (closedModel n) ∞ M₁]
    (κ₀ : M₀ × EuclideanHalfSpace 1 → W) (κ₁ : M₁ × EuclideanHalfSpace 1 → W)
    (h₀ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ₀)
    (h₁ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ₁)
    [ConnectedSpace W] [Nonempty M₀] [Nonempty M₁]
    (hdisj : ∀ x y, κ₀ (x, halfLine 0 le_rfl) ≠ κ₁ (y, halfLine 0 le_rfl))
    (hbd : ∀ w ∈ (manifoldModel (n + 1)).boundary W,
      (∃ x, κ₀ (x, halfLine 0 le_rfl) = w) ∨ ∃ y, κ₁ (y, halfLine 0 le_rfl) = w) :
    ∃ (d₀ : openUnitBall n → M₀) (d₁ : openUnitBall n → M₁) (τ : openUnitBall n × I → W),
      IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₀ ∧
      IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₁ ∧
      IsSmoothOpenEmbedding ((𝓡 n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) τ ∧
      (∀ v, τ (v, 0) = κ₀ (d₀ v, halfLine 0 le_rfl)) ∧
      ∀ v, τ (v, 1) = κ₁ (d₁ v, halfLine 0 le_rfl) := by
  have : Nonempty (M₀ × EuclideanHalfSpace 1) :=
    ⟨(Classical.arbitrary M₀, halfLine 0 le_rfl)⟩
  have : Nonempty (M₁ × EuclideanHalfSpace 1) :=
    ⟨(Classical.arbitrary M₁, halfLine 0 le_rfl)⟩
  obtain ⟨g₀, hg₀, hg₀s⟩ := exists_smooth_inverse h₀
  obtain ⟨g₁, hg₁, hg₁s⟩ := exists_smooth_inverse h₁
  obtain ⟨H, hH, hsep⟩ := exists_collarSeparation κ₀ κ₁ h₀.isOpenEmbedding.continuous
    h₁.isOpenEmbedding.continuous hdisj
  have := connectedSpace_collarInterior W κ₀ κ₁ h₀ h₁ g₀ g₁ hg₀ hg₁ hg₀s hg₁s hH hsep hbd
  obtain ⟨γ, a, b, q₀, q₁, hγ, ha0, hab, hb1, hε₀, hε₀H, hε₁, hε₁H, hΓa, hΓb, hd₀, hd₁, hafter₀,
    hbefore₁⟩ := exists_leveledArc hn W κ₀ κ₁ h₀ h₁ g₀ g₁ hg₀ hg₁ hg₀s hg₁s hH hsep
  have : Nonempty (ManifoldInterior (manifoldModel (n + 1)) W) := ⟨γ 0⟩
  obtain ⟨O, N, hO, hseg, hcore, hNl⟩ := exists_arcChart γ hγ ha0 hab hb1
  obtain ⟨T, e₀, u₀, A₀, e₁, u₁, A₁, r, t₀, t₁, η, m₀, m₁, he₀, he₁, hr0, hη0, hm₀, hm₁, htη,
    hA₀, hA₁, hlin₀, hlin₁, hloc, hinj⟩ := exists_gluedCollarArc W κ₀ κ₁ h₀ h₁ g₀ g₁ hg₀ hg₁
      hg₀s hg₁s hsep (fun t => (γ t).val)
      (fun x hx y hy h => hγ.injOn hx hy (ManifoldInterior.val_injective h)) ha0 hab hb1 q₀ q₁
      hε₀ hε₀H hε₁ hε₁H hΓa hΓb hd₀ hd₁ hafter₀ hbefore₁ (fun z => (N z).val) hO hseg
      (fun t ht => congrArg ManifoldInterior.val (hcore t ht))
      (fun z hz => IsLocalDiffeomorphAt.comp (hf := hNl z hz)
        (hg := ManifoldInterior.isLocalDiffeomorphAt_val _))
  exact exists_tube_of_collarArc W κ₀ κ₁ h₀ h₁ T u₀ u₁ A₀ A₁ he₀ he₁ hη0 hm₀ hm₁ htη hA₀ hA₁
    hlin₀ hlin₁ hloc hr0 hinj

end Novikov.HomotopySphere
