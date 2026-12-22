module

public import Novikov.SmoothCobordism.HandleSlide.SlideParts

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

theorem mem_levelDomain_bottom_iff (m : Marking ξ q s α β x) (i : Fin α) (hv : m.value = 1 / 4)
    (hval : ∀ p ∈ f.criticalPoints, p ∈ ξ.criticalOfIndex (q + 2) ∧ f p = 1 / 8 ∨
      p ∈ ξ.criticalOfIndex (q + 3) ∧ p ≠ m.high i ∧ f p = 1 / 2 ∨
      p = m.high i ∧ f p = 3 / 4 ∨
      (∃ l, q + 4 ≤ l ∧ p ∈ ξ.criticalOfIndex l) ∧ 3 / 4 < f p)
    (hflow : ∀ b, f (m.low b) = 1 / 8) (hbreg : ∀ p ∈ f.criticalPoints, f p ≠ 1 / 16)
    (hvreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value) :
    ∀ y : m.level.manifold, m.level.incl y ∈ levelDomain ξ (1 / 16) ↔
      ∀ b, y ∉ range (m.belt b) := by
  have hcv : ∀ p ∈ f.criticalPoints, f p = 1 / 8 ∨ f p = 1 / 2 ∨ f p = 3 / 4 ∨ 3 / 4 < f p := by
    intro p hp
    rcases hval p hp with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  have hbI : (1 / 16 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hvI : m.value ∈ Ioo (0 : ℝ) 1 := ⟨m.value_pos, m.value_lt_one⟩
  have hIV : ∀ y, f (m.level.incl y) = m.value := fun y => by
    have h : m.level.incl y ∈ f.toFun ⁻¹' {m.value} := m.level.range_eq ▸ mem_range_self y
    exact h
  have hlowm : ∀ b, m.low b ∈ ξ.criticalOfIndex (q + 2) := fun b =>
    m.range_low ▸ mem_range_self b
  intro y
  have key := notMem_levelDomain_iff_right (ξ := ξ) (s := 1 / 16) (t := m.value)
    hbreg hbI hvreg hvI (by rw [hv]; norm_num) (hIV y)
  constructor
  · intro h b hb
    refine key.2 ⟨m.low b, (hlowm b).1, ?_, ?_, ?_⟩ h
    · rw [hflow]
      norm_num
    · rw [hflow, hv]
      norm_num
    · rw [m.range_belt] at hb
      exact hb
  · intro h
    by_contra hc
    obtain ⟨p, hp, h₁, h₂, h₃⟩ := key.1 hc
    rw [hv] at h₂
    have hp8 : f p = 1 / 8 := by
      rcases hcv p hp with e | e | e | e <;> linarith
    have hpl : p ∈ ξ.criticalOfIndex (q + 2) := by
      rcases hval p hp with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact h
      all_goals linarith
    rw [← m.range_low] at hpl
    obtain ⟨b, rfl⟩ := hpl
    refine h b ?_
    rw [m.range_belt]
    exact h₃

theorem exists_tube_pushOff (m : Marking ξ q s α β x) {i j : Fin α} (hij : i ≠ j)
    (D : ModelDisc ξ (m.high j) (q + 3))
    (φ : HandleSphere (q + 3) ≃ₘ⟮𝓡 (q + 2), 𝓡 (q + 2)⟯ HandleSphere (q + 3))
    (G : ℝ → HandleSphere (q + 3) → m.level.manifold)
    (y : ℝ → EuclideanSpace ℝ (Fin (k + 2 - (q + 3))))
    (hG0 : G 0 = m.sphere j) (hy0 : y 0 = 0)
    (hGpt : ∀ μ θ, pushOffPoint D (φ θ : EuclideanSpace ℝ (Fin (q + 3))) (y μ) ∈
        Level.hitSet ξ m.value ∧ m.level.incl (G μ θ) =
          Level.hitPoint ξ m.value (pushOffPoint D (φ θ : EuclideanSpace ℝ (Fin (q + 3))) (y μ)))
    (hbelt : ∀ y : m.level.manifold, m.level.incl y ∈ levelDomain ξ (1 / 16) ↔
      ∀ b, y ∉ range (m.belt b))
    (θN : HandleSphere (q + 3))
    (hθN : θN ∉ {θ | ∃ b, m.sphere j θ ∈ range (m.belt b)})
    (hbreg : ∀ p ∈ f.criticalPoints, f p ≠ 1 / 16) :
    ∃ ε > 0, ∀ ⦃z : EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))⦄, dist z 0 < ε →
      (∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1,
        pushOffPoint D u z ∈ Level.hitSet ξ m.value ∧
          Level.hitPoint ξ m.value (pushOffPoint D u z) ∈
            (range fun θ => m.level.incl (m.sphere i θ))ᶜ) ∧
        Level.hitPoint ξ m.value (pushOffPoint D (φ θN : EuclideanSpace ℝ (Fin (q + 3))) z) ∈
          levelDomain ξ (1 / 16) := by
  have hr0 : 0 < D.radius := D.radius_pos
  have hIVc : Continuous m.level.incl := m.continuous_incl
  have hsphL : ∀ a y, m.level.incl (m.sphere a y) ∈ ξ.leftHandSet (m.high a) := by
    intro a y
    have h : m.sphere a y ∈ range (m.sphere a) := mem_range_self y
    rwa [m.range_sphere] at h
  have hu : ∀ θ : HandleSphere (q + 3), ‖(θ : EuclideanSpace ℝ (Fin (q + 3)))‖ = 1 := fun θ =>
    mem_sphere_zero_iff_norm.1 θ.2
  let uN : EuclideanSpace ℝ (Fin (q + 3)) := (φ θN : EuclideanSpace ℝ (Fin (q + 3)))
  have huN : uN = (φ θN : EuclideanSpace ℝ (Fin (q + 3))) := rfl
  let P : EuclideanSpace ℝ (Fin (q + 3)) → EuclideanSpace ℝ (Fin (k + 2 - (q + 3))) → c.total :=
    fun u z => pushOffPoint D u z
  have hP : P = fun u z => pushOffPoint D u z := rfl
  have hPc : ∀ u : EuclideanSpace ℝ (Fin (q + 3)), ‖u‖ = 1 →
      ContinuousAt (fun q' : EuclideanSpace ℝ (Fin (k + 2 - (q + 3))) ×
        EuclideanSpace ℝ (Fin (q + 3)) => P q'.2 q'.1) (0, u) := by
    intro u hu1
    have hg : Continuous fun q' : EuclideanSpace ℝ (Fin (k + 2 - (q + 3))) ×
        EuclideanSpace ℝ (Fin (q + 3)) => (√(D.radius ^ 2 + ‖q'.1‖ ^ 2) • q'.2, q'.1) := by
      fun_prop
    have hmem : (√(D.radius ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin (k + 2 - (q + 3))))‖ ^ 2) • u,
        (0 : EuclideanSpace ℝ (Fin (k + 2 - (q + 3))))) ∈ D.domain :=
      pushOff_mem_domain D hu1 (by rw [norm_zero]; exact hr0.le)
    exact (D.contMDiffOn.continuousOn.continuousAt (D.isOpen_domain.mem_nhds hmem)).comp
      (f := fun q' : EuclideanSpace ℝ (Fin (k + 2 - (q + 3))) ×
        EuclideanSpace ℝ (Fin (q + 3)) => (√(D.radius ^ 2 + ‖q'.1‖ ^ 2) • q'.2, q'.1))
      (x := (0, u)) hg.continuousAt
  have hP0 : ∀ θ : HandleSphere (q + 3), P (φ θ) 0 ∈ Level.hitSet ξ m.value ∧
      Level.hitPoint ξ m.value (P (φ θ) 0) = m.level.incl (m.sphere j θ) := by
    intro θ
    have h := hGpt 0 θ
    rw [hy0, hG0] at h
    exact ⟨h.1, h.2.symm⟩
  have hhit : ∀ u : EuclideanSpace ℝ (Fin (q + 3)), ‖u‖ = 1 →
      ∀ A : Set c.total, IsOpen A →
      (∀ θ : HandleSphere (q + 3), (θ : EuclideanSpace ℝ (Fin (q + 3))) = u →
        m.level.incl (m.sphere j (φ.symm θ)) ∈ A) →
      ∀ᶠ q' in 𝓝 ((0 : EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))), u),
        P q'.2 q'.1 ∈ Level.hitSet ξ m.value ∧
          Level.hitPoint ξ m.value (P q'.2 q'.1) ∈ A := by
    intro u hu1 A hA hmem
    let θ : HandleSphere (q + 3) := ⟨u, mem_sphere_zero_iff_norm.2 hu1⟩
    have hθ : θ = ⟨u, mem_sphere_zero_iff_norm.2 hu1⟩ := rfl
    have h0 := hP0 (φ.symm θ)
    rw [φ.apply_symm_apply] at h0
    have h₁ : ∀ᶠ q' in 𝓝 ((0 : EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))), u),
        P q'.2 q'.1 ∈ Level.hitSet ξ m.value :=
      (hPc u hu1).preimage_mem_nhds ((Level.isOpen_hitSet ξ _).mem_nhds h0.1)
    have h₂ : ContinuousAt (fun q' : EuclideanSpace ℝ (Fin (k + 2 - (q + 3))) ×
        EuclideanSpace ℝ (Fin (q + 3)) => Level.hitPoint ξ m.value (P q'.2 q'.1)) (0, u) :=
      ((Level.contMDiffOn_hitPoint ξ m.value).continuousOn.continuousAt
        ((Level.isOpen_hitSet ξ _).mem_nhds h0.1)).comp
        (f := fun q' : EuclideanSpace ℝ (Fin (k + 2 - (q + 3))) ×
          EuclideanSpace ℝ (Fin (q + 3)) => P q'.2 q'.1) (x := (0, u)) (hPc u hu1)
    have h₃ : Level.hitPoint ξ m.value (P u 0) ∈ A := by
      have e : Level.hitPoint ξ m.value (P u 0) = m.level.incl (m.sphere j (φ.symm θ)) := h0.2
      rw [e]
      exact hmem θ rfl
    filter_upwards [h₁, h₂.preimage_mem_nhds (hA.mem_nhds h₃)] with q' hq₁ hq₂
    exact ⟨hq₁, hq₂⟩
  have hKi : IsClosed (range fun θ => m.level.incl (m.sphere i θ)) :=
    (isCompact_range (hIVc.comp (m.isSmoothEmbedding_sphere i).isEmbedding.continuous)).isClosed
  have htube : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))),
      ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1,
        P u z ∈ Level.hitSet ξ m.value ∧
          Level.hitPoint ξ m.value (P u z) ∈ (range fun θ => m.level.incl (m.sphere i θ))ᶜ := by
    refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1).eventually_forall_of_forall_eventually
      fun u hu1 => ?_
    refine hhit u (mem_sphere_zero_iff_norm.1 hu1) _ hKi.isOpen_compl fun θ _ => ?_
    rintro ⟨θ', h⟩
    have h₁ := hsphL j (φ.symm θ)
    have h₂ := hsphL i θ'
    change m.level.incl (m.sphere i θ') = m.level.incl (m.sphere j (φ.symm θ)) at h
    rw [h] at h₂
    exact (ξ.disjoint_leftHandSet (m.high_injective.ne hij.symm)).le_bot ⟨h₁, h₂⟩
  have hSjb : m.level.incl (m.sphere j θN) ∈ levelDomain ξ (1 / 16) :=
    (hbelt _).2 fun b h => hθN ⟨b, h⟩
  have htubeN : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))),
      Level.hitPoint ξ m.value (P uN z) ∈ levelDomain ξ (1 / 16) := by
    have h := hhit uN (hu _) (levelDomain ξ (1 / 16)) (isOpen_levelDomain hbreg) (fun θ hθ => by
      have e : θ = φ θN := Subtype.ext hθ
      rw [e, φ.symm_apply_apply]
      exact hSjb)
    have ht : Tendsto (fun z : EuclideanSpace ℝ (Fin (k + 2 - (q + 3))) => (z, uN)) (𝓝 0)
        (𝓝 (0, uN)) := (continuous_id.prodMk continuous_const).tendsto _
    exact (ht.eventually h).mono fun z hz => hz.2
  exact Metric.eventually_nhds_iff.1 (htube.and htubeN)

theorem exists_bound_dirSphere
    (φ : HandleSphere (q + 3) ≃ₘ⟮𝓡 (q + 2), 𝓡 (q + 2)⟯ HandleSphere (q + 3))
    (R : EuclideanSpace ℝ (Fin (q + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 3)))
    (τ : EuclideanSpace ℝ (Fin (q + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 2)))
    (θN : HandleSphere (q + 3)) (hR : R (cons (-1) 0) = (φ θN : EuclideanSpace ℝ (Fin (q + 3))))
    {W : Set (HandleSphere (q + 3))} (hWo : IsOpen W) (hWN : θN ∈ W) :
    ∃ k₁ : ℝ, 0 ≤ k₁ ∧ ∀ z : EuclideanSpace ℝ (Fin (q + 2)), k₁ ≤ ‖z‖ →
      dirSphere φ R (τ z) ∈ W := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 3))) = q + 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have ht : Tendsto (fun z : EuclideanSpace ℝ (Fin (q + 2)) => dirSphere φ R (τ z))
      (comap (fun z => ‖z‖) atTop) (𝓝 θN) := by
    have h₁ : Tendsto (fun z : EuclideanSpace ℝ (Fin (q + 2)) => bdryDir (τ z))
        (comap (fun z => ‖z‖) atTop) (𝓝 (cons (-1) 0)) := by
      refine tendsto_bdryDir.comp (tendsto_comap_iff.2 ?_)
      have e' : (fun z => ‖z‖) ∘ (τ : EuclideanSpace ℝ (Fin (q + 2)) → _) = fun z => ‖z‖ :=
        funext τ.norm_map
      rw [e']
      exact tendsto_comap
    have h₂ : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1 => φ.symm u :=
      φ.symm.continuous
    have h₃ : Tendsto (fun z : EuclideanSpace ℝ (Fin (q + 2)) =>
        (⟨R (bdryDir (τ z)), map_bdryDir_mem R _⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1))
        (comap (fun z => ‖z‖) atTop) (𝓝 (φ θN)) := by
      refine tendsto_subtype_rng.2 ?_
      change Tendsto (fun z => R (bdryDir (τ z))) _ (𝓝 (φ θN : EuclideanSpace ℝ (Fin (q + 3))))
      rw [← hR]
      exact (R.continuous.tendsto _).comp h₁
    have h₄ := (h₂.tendsto (φ θN)).comp h₃
    rwa [φ.symm_apply_apply] at h₄
  have h := ht.eventually (hWo.mem_nhds hWN)
  rw [eventually_comap, eventually_atTop] at h
  obtain ⟨a, ha⟩ := h
  exact ⟨max a 0, le_max_right _ _, fun z hz => ha ‖z‖ ((le_max_left _ _).trans hz) z rfl⟩

end Novikov.SmoothCobordism.HandleSlide
