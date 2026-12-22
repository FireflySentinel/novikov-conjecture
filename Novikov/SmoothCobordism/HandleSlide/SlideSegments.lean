module

public import Novikov.SmoothCobordism.HandleSlide.SlideTubes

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

theorem level_capPoint_slid (m : Marking ξ q s α β x) {j : Fin α}
    (D : ModelDisc ξ (m.high j) (q + 3)) {w : ℝ} (hwdef : w = f (m.high j) + D.radius ^ 2)
    (hwreg : ∀ p ∈ f.criticalPoints, f p ≠ w)
    {e : EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))} (he : ‖e‖ = 1) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρr : ρ < D.radius / 4)
    (φ : HandleSphere (q + 3) ≃ₘ⟮𝓡 (q + 2), 𝓡 (q + 2)⟯ HandleSphere (q + 3))
    (R : EuclideanSpace ℝ (Fin (q + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 3)))
    (τ : EuclideanSpace ℝ (Fin (q + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 2)))
    (G : ℝ → HandleSphere (q + 3) → m.level.manifold)
    (y : ℝ → EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))) (μ : ℝ) (hρe : ρ • e = y μ)
    (hGpt : ∀ μ θ, pushOffPoint D (φ θ : EuclideanSpace ℝ (Fin (q + 3))) (y μ) ∈
        Level.hitSet ξ m.value ∧ m.level.incl (G μ θ) =
          Level.hitPoint ξ m.value (pushOffPoint D (φ θ : EuclideanSpace ℝ (Fin (q + 3))) (y μ)))
    (L : f.Level w)
    (Θ₀ : PartialDiffeomorph 𝓘(ℝ, SphereSum.Model (q + 2) (s + 2)) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (SphereSum.Model (q + 2) (s + 2))
      (ManifoldInterior (manifoldModel (k + 1)) L.manifold) ∞)
    (hdiscs : disc (q + 2) (s + 2) ⊆ Θ₀.source)
    (hΘ₀v0 : ∀ z ∈ Θ₀.source, z.2.2 = 0 → L.incl (Θ₀ z).val =
      coreDiskPoint D e (ρ • R (cons (z.2.1 - 3) (τ z.1))))
    (hcore : ∀ z : EuclideanSpace ℝ (Fin (q + 3)), z ≠ 0 → ‖z‖ ≤ 3 * ρ →
      coreDiskPoint D e z = levelPush ξ w (pushOffPoint D (‖z‖⁻¹ • z) (‖z‖ • e)) ∧
      coreDiskPoint D e z ∈ levelDomain ξ m.value ∧
      levelPush ξ m.value (coreDiskPoint D e z) =
        Level.hitPoint ξ m.value (pushOffPoint D (‖z‖⁻¹ • z) (‖z‖ • e))) :
    ∀ θ, L.incl (Θ₀ (capPoint φ R τ θ)).val = levelPush ξ w (m.level.incl (G μ θ)) ∧
      L.incl (Θ₀ (capPoint φ R τ θ)).val ∈ levelDomain ξ m.value ∧
      levelPush ξ m.value (L.incl (Θ₀ (capPoint φ R τ θ)).val) = m.level.incl (G μ θ) := by
  let qd : HandleSphere (q + 3) → SphereSum.Model (q + 2) (s + 2) := capPoint φ R τ
  have hqdc : ∀ θ, cons ((qd θ).2.1 - 3) (τ (qd θ).1) =
      R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3))) := cons_capPoint φ R τ
  have hqdD : ∀ θ, qd θ ∈ disc (q + 2) (s + 2) := capPoint_mem_disc φ R τ
  let IM : ManifoldInterior (manifoldModel (k + 1)) L.manifold → c.total := fun z => L.incl z.val
  let G₁ := G μ
  let P : EuclideanSpace ℝ (Fin (q + 3)) → EuclideanSpace ℝ (Fin (k + 2 - (q + 3))) → c.total :=
    fun u z => pushOffPoint D u z
  have hu : ∀ θ : HandleSphere (q + 3), ‖(θ : EuclideanSpace ℝ (Fin (q + 3)))‖ = 1 := fun θ =>
    mem_sphere_zero_iff_norm.1 θ.2
  intro θ
  have hv' := hΘ₀v0 (qd θ) (hdiscs (hqdD θ)) rfl
  rw [hqdc, R.apply_symm_apply] at hv'
  let z : EuclideanSpace ℝ (Fin (q + 3)) := ρ • (φ θ : EuclideanSpace ℝ (Fin (q + 3)))
  have hz : z = ρ • (φ θ : EuclideanSpace ℝ (Fin (q + 3))) := rfl
  have hzn : ‖z‖ = ρ := by
    rw [hz, norm_smul, Real.norm_of_nonneg hρ0.le, hu, mul_one]
  have hz0 : z ≠ 0 := by
    rw [← norm_pos_iff, hzn]
    exact hρ0
  have h := hcore z hz0 (by rw [hzn]; linarith)
  have e₁ : ‖z‖⁻¹ • z = (φ θ : EuclideanSpace ℝ (Fin (q + 3))) := by
    rw [hzn, hz, inv_smul_smul₀ hρ0.ne']
  rw [e₁, hzn, hρe] at h
  have hpt := hGpt μ θ
  have e₂ : m.level.incl (G₁ θ) = levelPush ξ m.value (P (φ θ) (y μ)) := hpt.2
  have hPd : P (φ θ) (y μ) ∈ levelDomain ξ m.value := ⟨hpt.1.1, hpt.1.2.2⟩
  have hP01 : f (P (φ θ) (y μ)) ∈ Ioo (0 : ℝ) 1 := hpt.1.1
  have hPw : P (φ θ) (y μ) ∈ levelDomain ξ w := by
    refine ⟨hP01, ?_⟩
    have h' := h.1
    have hval' : f (coreDiskPoint D e z) = w := by
      rw [hwdef]
      exact value_coreDiskPoint D he (by rw [hzn]; linarith)
    rw [h'] at hval'
    exact ⟨_, hval'⟩
  refine ⟨?_, hv' ▸ h.2.1, ?_⟩
  · rw [hv', h.1, e₂]
    exact (levelPush_flow hwreg hP01 hPw _).symm
  · rw [hv', h.2.2, e₂]
    rfl

theorem core_segment_slid (m : Marking ξ q s α β x) {i j : Fin α}
    (D : ModelDisc ξ (m.high j) (q + 3)) {w : ℝ}
    {e : EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))} {ρ : ℝ} (hρ0 : 0 < ρ)
    (φ : HandleSphere (q + 3) ≃ₘ⟮𝓡 (q + 2), 𝓡 (q + 2)⟯ HandleSphere (q + 3))
    (R : EuclideanSpace ℝ (Fin (q + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 3)))
    (τ : EuclideanSpace ℝ (Fin (q + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 2)))
    (θN : HandleSphere (q + 3)) (hR : R (cons (-1) 0) = (φ θN : EuclideanSpace ℝ (Fin (q + 3))))
    (L : f.Level w)
    (Θ₀ : PartialDiffeomorph 𝓘(ℝ, SphereSum.Model (q + 2) (s + 2)) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (SphereSum.Model (q + 2) (s + 2))
      (ManifoldInterior (manifoldModel (k + 1)) L.manifold) ∞)
    (hΘ₀s : ∀ z : SphereSum.Model (q + 2) (s + 2), ‖cons (z.2.1 - 3) (τ z.1)‖ < 4 →
      z ∈ Θ₀.source)
    (hΘ₀v0 : ∀ z ∈ Θ₀.source, z.2.2 = 0 → L.incl (Θ₀ z).val =
      coreDiskPoint D e (ρ • R (cons (z.2.1 - 3) (τ z.1))))
    (hdiscs : disc (q + 2) (s + 2) ⊆ Θ₀.source)
    (hcore : ∀ z : EuclideanSpace ℝ (Fin (q + 3)), z ≠ 0 → ‖z‖ ≤ 3 * ρ →
      coreDiskPoint D e z = levelPush ξ w (pushOffPoint D (‖z‖⁻¹ • z) (‖z‖ • e)) ∧
      coreDiskPoint D e z ∈ levelDomain ξ m.value ∧
      levelPush ξ m.value (coreDiskPoint D e z) =
        Level.hitPoint ξ m.value (pushOffPoint D (‖z‖⁻¹ • z) (‖z‖ • e)))
    (htubeρ : ∀ t : ℝ, 0 ≤ t → t ≤ 3 * ρ →
      (∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1,
        pushOffPoint D u (t • e) ∈ Level.hitSet ξ m.value ∧
          Level.hitPoint ξ m.value (pushOffPoint D u (t • e)) ∈
            (range fun θ => m.level.incl (m.sphere i θ))ᶜ) ∧
      Level.hitPoint ξ m.value
        (pushOffPoint D (φ θN : EuclideanSpace ℝ (Fin (q + 3))) (t • e)) ∈ levelDomain ξ (1 / 16))
    (hcore0 : coreDiskPoint D e 0 ∉ levelDomain ξ m.value) :
    (∀ t : ℝ, t ∈ Icc (0 : ℝ) 2 → ((0, t, 0) : SphereSum.Model (q + 2) (s + 2)) ∈ Θ₀.source ∧
      L.incl (Θ₀ (0, t, 0)).val =
        coreDiskPoint D e ((ρ * (3 - t)) • (φ θN : EuclideanSpace ℝ (Fin (q + 3))))) ∧
    (∀ t : ℝ, t ∈ Icc (0 : ℝ) 2 → L.incl (Θ₀ (0, t, 0)).val ∈ levelDomain ξ m.value ∧
      L.incl (Θ₀ (0, t, 0)).val ∈ levelDomain ξ (1 / 16)) ∧
    ∀ z ∈ disc (q + 2) (s + 2), L.incl (Θ₀ z).val ∈ levelDomain ξ m.value →
      levelPush ξ m.value (L.incl (Θ₀ z).val) ∉
        range fun θ => m.level.incl (m.sphere i θ) := by
  let IM : ManifoldInterior (manifoldModel (k + 1)) L.manifold → c.total := fun z => L.incl z.val
  let P : EuclideanSpace ℝ (Fin (q + 3)) → EuclideanSpace ℝ (Fin (k + 2 - (q + 3))) → c.total :=
    fun u z => pushOffPoint D u z
  let uN : EuclideanSpace ℝ (Fin (q + 3)) := (φ θN : EuclideanSpace ℝ (Fin (q + 3)))
  have hu : ∀ θ : HandleSphere (q + 3), ‖(θ : EuclideanSpace ℝ (Fin (q + 3)))‖ = 1 := fun θ =>
    mem_sphere_zero_iff_norm.1 θ.2
  have hnorm1 : ∀ z ∈ disc (q + 2) (s + 2), ‖cons (z.2.1 - 3) (τ z.1)‖ ≤ 1 := fun _ hz =>
    norm_fingerArg_le τ hz
  let Y : Set (ManifoldInterior (manifoldModel (k + 1)) L.manifold) :=
    {z | IM z ∈ levelDomain ξ m.value ∧ IM z ∈ levelDomain ξ (1 / 16)}
  have hΘ₀v0' : ∀ z ∈ Θ₀.source, z.2.2 = 0 → IM (Θ₀ z) =
      coreDiskPoint D e (ρ • R (cons (z.2.1 - 3) (τ z.1))) := hΘ₀v0
  have hsegmem : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 2 →
      ((0, t, 0) : SphereSum.Model (q + 2) (s + 2)) ∈ Θ₀.source ∧
      IM (Θ₀ (0, t, 0)) = coreDiskPoint D e ((ρ * (3 - t)) • uN) := by
    intro t ht
    have e₁ : cons (t - 3) (τ (0 : EuclideanSpace ℝ (Fin (q + 2)))) =
        (3 - t) • (cons (-1) 0 : EuclideanSpace ℝ (Fin (q + 3))) := by
      rw [map_zero]
      ext l
      refine Fin.cases ?_ (fun l => ?_) l
      · change t - 3 = (3 - t) * (-1)
        ring
      · change (0 : ℝ) = (3 - t) * 0
        rw [mul_zero]
    have hn : ‖(cons (-1) 0 : EuclideanSpace ℝ (Fin (q + 3)))‖ = 1 := by
      rw [← R.norm_map, hR]
      exact hu _
    have h₁ : ((0, t, 0) : SphereSum.Model (q + 2) (s + 2)) ∈ Θ₀.source := by
      refine hΘ₀s _ ?_
      change ‖cons (t - 3) (τ (0 : EuclideanSpace ℝ (Fin (q + 2))))‖ < 4
      rw [e₁, norm_smul, hn, mul_one, Real.norm_of_nonneg (by linarith [ht.2])]
      linarith [ht.1]
    refine ⟨h₁, ?_⟩
    rw [hΘ₀v0' _ h₁ rfl]
    change coreDiskPoint D e (ρ • R (cons (t - 3) (τ (0 : EuclideanSpace ℝ (Fin (q + 2)))))) = _
    rw [e₁, map_smul, hR, smul_smul]
  have hcoreY : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 2 → Θ₀ (0, t, 0) ∈ Y := by
    intro t ht
    have h3 : 0 < ρ * (3 - t) := mul_pos hρ0 (by linarith [ht.2])
    have huNn : ‖uN‖ = 1 := hu _
    have hzn : ‖(ρ * (3 - t)) • uN‖ = ρ * (3 - t) := by
      rw [norm_smul, Real.norm_of_nonneg h3.le, huNn, mul_one]
    have h3ρ : ρ * (3 - t) ≤ 3 * ρ := by nlinarith [ht.1]
    have hz0 : (ρ * (3 - t)) • uN ≠ 0 := by
      rw [← norm_pos_iff, hzn]
      exact h3
    have h := hcore _ hz0 (hzn.trans_le h3ρ)
    rw [hzn, inv_smul_smul₀ h3.ne'] at h
    have hv' := (hsegmem t ht).2
    refine ⟨hv' ▸ h.2.1, ?_⟩
    rw [hv', h.1]
    refine (flow_mem_levelDomain_iff ξ _ _ _).2 ?_
    have hb' := (htubeρ _ h3.le h3ρ).2
    have hPh := ((htubeρ _ h3.le h3ρ).1 uN (mem_sphere_zero_iff_norm.2 huNn)).1
    exact (flow_mem_levelDomain_iff ξ _ _ _).1 hb'
  have hdiscv : ∀ z ∈ disc (q + 2) (s + 2), IM (Θ₀ z) ∈ levelDomain ξ m.value →
      levelPush ξ m.value (IM (Θ₀ z)) ∉ range fun θ => m.level.incl (m.sphere i θ) := by
    intro z hz hd
    have hv' := hΘ₀v0' z (hdiscs hz) hz.1
    obtain ⟨w', hw'⟩ : ∃ w', w' = ρ • R (cons (z.2.1 - 3) (τ z.1)) := ⟨_, rfl⟩
    rw [← hw'] at hv'
    have hw'n : ‖w'‖ ≤ ρ := by
      rw [hw', norm_smul, Real.norm_of_nonneg hρ0.le, R.norm_map]
      exact mul_le_of_le_one_right hρ0.le (hnorm1 z hz)
    have hw'0 : w' ≠ 0 := by
      intro h0
      rw [hv', h0] at hd
      exact hcore0 hd
    have h := hcore w' hw'0 (by linarith)
    have hzn : 0 < ‖w'‖ := norm_pos_iff.2 hw'0
    rw [hv', h.2.2]
    have hu1 : ‖‖w'‖⁻¹ • w'‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn.ne']
    exact ((htubeρ ‖w'‖ hzn.le (by linarith)).1 _ (mem_sphere_zero_iff_norm.2 hu1)).2
  exact ⟨hsegmem, hcoreY, hdiscv⟩

theorem exists_level_path_slid (m : Marking ξ q s α β x) [PathConnectedSpace V]
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v))
    (i : Fin α) (hv : m.value = 1 / 4)
    (hval : ∀ p ∈ f.criticalPoints, p ∈ ξ.criticalOfIndex (q + 2) ∧ f p = 1 / 8 ∨
      p ∈ ξ.criticalOfIndex (q + 3) ∧ p ≠ m.high i ∧ f p = 1 / 2 ∨
      p = m.high i ∧ f p = 3 / 4 ∨
      (∃ l, q + 4 ≤ l ∧ p ∈ ξ.criticalOfIndex l) ∧ 3 / 4 < f p)
    {w : ℝ} (hw1 : 1 / 2 < w) (hw2 : w < 5 / 8) (hwreg : ∀ p ∈ f.criticalPoints, f p ≠ w)
    (L : f.Level w)
    (z₀ z₁ : ManifoldInterior (manifoldModel (k + 1)) L.manifold)
    (hz₀Y : L.incl z₀.val ∈ levelDomain ξ m.value ∧ L.incl z₀.val ∈ levelDomain ξ (1 / 16))
    (hSY : L.incl z₁.val ∈ levelDomain ξ m.value ∧ L.incl z₁.val ∈ levelDomain ξ (1 / 16))
    (Pt : Path (L.incl z₀.val) (L.incl z₁.val)) :
    ∃ γ₁ : Path z₀ z₁, (∀ t, L.incl (γ₁ t).val ∈ levelDomain ξ m.value ∧
        L.incl (γ₁ t).val ∈ levelDomain ξ (1 / 16)) ∧
      ∀ hIMc : Continuous fun z : ManifoldInterior (manifoldModel (k + 1)) L.manifold =>
          L.incl z.val, (γ₁.map hIMc).Homotopic Pt := by
  have hcv : ∀ p ∈ f.criticalPoints, f p = 1 / 8 ∨ f p = 1 / 2 ∨ f p = 3 / 4 ∨ 3 / 4 < f p := by
    intro p hp
    rcases hval p hp with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  have hwI : w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hvI : m.value ∈ Ioo (0 : ℝ) 1 := ⟨m.value_pos, m.value_lt_one⟩
  let IM : ManifoldInterior (manifoldModel (k + 1)) L.manifold → c.total := fun z => L.incl z.val
  have hIMw : ∀ z, f (IM z) = w := fun z => by
    have h : L.incl z.val ∈ f.toFun ⁻¹' {w} := L.range_eq ▸ mem_range_self z.val
    exact h
  have hIMinj : Injective IM := fun a b h =>
    ManifoldInterior.val_injective (L.isSmoothEmbedding.isEmbedding.injective h)
  let Y : Set (ManifoldInterior (manifoldModel (k + 1)) L.manifold) :=
    {z | IM z ∈ levelDomain ξ m.value ∧ IM z ∈ levelDomain ξ (1 / 16)}
  have hlev : ∀ z : ManifoldInterior (manifoldModel (k + 1)) L.manifold,
      IM z ∈ levelSet f w := fun z =>
    ⟨hIMw z, fun h => (LevelGroup.isInteriorPoint_level_iff hwI hwreg ξ L _).1 z.val_mem h⟩
  obtain ⟨R₁, hR₁, hR₁P⟩ := exists_path_push ξ (a := m.value) (b := w) hwreg hvI (hlev z₀)
    (hlev z₁) Pt (levelDomain ξ (1 / 16)) (fun t x => flow_mem_levelDomain_iff ξ _ t x)
    (fun P' => by
      have hxv : ∀ z ∈ Y, levelPush ξ m.value (IM z) ∈ levelSet f m.value ∧
          levelPush ξ m.value (IM z) ∈ levelDomain ξ (1 / 16) ∧
          levelPush ξ m.value (IM z) ∈ levelDomain ξ w := by
        intro z hzY
        refine ⟨levelPush_mem_levelSet ξ hzY.1 (hlev z).2,
          (flow_mem_levelDomain_iff ξ _ _ _).2 hzY.2,
          (flow_mem_levelDomain_iff ξ _ _ _).2 (mem_levelDomain_of_mem_levelSet ξ hwI (hlev z))⟩
      have h₀ := hxv z₀ hz₀Y
      have h₁ := hxv z₁ hSY
      obtain ⟨Q, hQ, hQP⟩ := exists_path_level ξ (q := q) (s := s) m.dim_eq hlr hls
        (b := 1 / 16) (l := 1 / 8) (v := m.value) (h := 1 / 2) (w := w) (by norm_num)
        (by norm_num) (by rw [hv]; norm_num) (by rw [hv]; norm_num) hw1 (by linarith)
        (fun p hp => by
          rcases hcv p hp with e' | e' | e' | e'
          exacts [Or.inl e', Or.inr (Or.inl e'), Or.inr (Or.inr (by rw [e']; linarith)),
            Or.inr (Or.inr (by linarith))])
        (fun p hp e' => by
          rcases hval p hp with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
          · exact h
          all_goals linarith)
        (fun p hp e' => by
          rcases hval p hp with ⟨-, h⟩ | ⟨h, -, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
          · linarith
          · exact h
          all_goals linarith)
        h₀.1 h₁.1 h₀.2.1 h₁.2.1 h₀.2.2 h₁.2.2 P'
      exact ⟨Q, fun u => ⟨(hQ u).1, (hQ u).2.2, (hQ u).2.1⟩, hQP⟩)
  have hR₁L : ∀ t, R₁ t ∈ range L.incl := fun t => by
    rw [L.range_eq]
    exact (hR₁ t).1.1
  choose yR hyR using hR₁L
  have hyRc : Continuous yR := by
    refine L.isSmoothEmbedding.isEmbedding.continuous_iff.2 ?_
    have e' : L.incl ∘ yR = R₁ := funext hyR
    rw [e']
    exact R₁.continuous
  have hyRint : ∀ t, (manifoldModel (k + 1)).IsInteriorPoint (yR t) := fun t =>
    (LevelGroup.isInteriorPoint_level_iff hwI hwreg ξ L _).2 (by
      rw [hyR]
      exact (hR₁ t).1.2)
  let γ₁ : Path z₀ z₁ :=
    { toFun := fun t => ManifoldInterior.mk (yR t) (hyRint t)
      continuous_toFun := hyRc.subtype_mk hyRint
      source' := hIMinj (by
        change L.incl (yR 0) = IM z₀
        rw [hyR, R₁.source])
      target' := hIMinj (by
        change L.incl (yR 1) = IM z₁
        rw [hyR, R₁.target]) }
  have hγ₁R : ∀ t, IM (γ₁ t) = R₁ t := fun t => hyR t
  have hγ₁Y : ∀ t, γ₁ t ∈ Y := fun t => by
    refine ⟨?_, ?_⟩
    · rw [hγ₁R]
      exact (hR₁ t).2.1
    · rw [hγ₁R]
      exact (hR₁ t).2.2
  refine ⟨γ₁, hγ₁Y, fun hIMc => ?_⟩
  have e' : γ₁.map hIMc = R₁.cast (congrArg IM rfl) rfl := Path.ext (funext fun t => hγ₁R t)
  rw [e']
  exact hR₁P

end Novikov.SmoothCobordism.HandleSlide
