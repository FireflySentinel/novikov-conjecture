module

public import Novikov.WallSurgery.Odd.TrackLinearize
public import Novikov.WallSurgery.Odd.TrackSphere
public import Novikov.WallSurgery.Odd.TrackFingerData
public import Novikov.WallSurgery.Odd.HandleTube

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Sphere

variable {k : ℕ}

local notation "S" => HandleSphere (k + 1)

local notation "F₂" => EuclideanSpace ℝ (Fin k)

theorem exists_point_ne (hk : 2 ≤ k) (x y : S) : ∃ p : S, x ≠ p ∧ y ≠ p := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have : Infinite F₂ := Module.Free.infinite ℝ F₂
  obtain ⟨p, -, hp⟩ := (infinite_range_of_injective
    (capSphere_injective (k := k) false)).exists_notMem_finite (toFinite {x, y})
  exact ⟨p, fun h => hp (Or.inl h.symm), fun h => hp (Or.inr h.symm)⟩

structure IsSphereMove (φ : ℝ → S → S) : Prop where
  smooth : ContMDiff (𝓘(ℝ).prod (𝓡 k)) (𝓡 k) ∞ fun q : ℝ × S => φ q.1 q.2
  isLocalDiffeomorph : ∀ τ, IsLocalDiffeomorph (𝓡 k) (𝓡 k) ∞ (φ τ)
  injective : ∀ τ, Injective (φ τ)
  zero : ∀ a, φ 0 a = a

theorem isSphereMove_id : IsSphereMove (k := k) fun _ a => a where
  smooth := contMDiff_snd
  isLocalDiffeomorph _ := (Diffeomorph.refl (𝓡 k) S ∞).isLocalDiffeomorph
  injective _ := injective_id
  zero _ := rfl

theorem IsSphereMove.comp {φ ψ : ℝ → S → S} (h : IsSphereMove φ) (h' : IsSphereMove ψ) :
    IsSphereMove fun τ a => φ τ (ψ τ a) where
  smooth := h.smooth.comp (contMDiff_fst.prodMk h'.smooth)
  isLocalDiffeomorph τ a :=
    IsLocalDiffeomorphAt.comp (hf := h'.isLocalDiffeomorph τ a) (hg := h.isLocalDiffeomorph τ _)
  injective τ := (h.injective τ).comp (h'.injective τ)
  zero a := by rw [h'.zero, h.zero]

theorem exists_normalization (hk : 2 ≤ k) {ι : Type*} (i j : ι) (α β : F₂ → S)
    (hα : ContMDiff 𝓘(ℝ, F₂) (𝓡 k) ∞ α) (hβ : ContMDiff 𝓘(ℝ, F₂) (𝓡 k) ∞ β)
    (hαd : Injective (mfderiv 𝓘(ℝ, F₂) (𝓡 k) α 0))
    (hβd : Injective (mfderiv 𝓘(ℝ, F₂) (𝓡 k) β 0)) (hsep : i = j → α 0 ≠ β 0) :
    ∃ (φ : ι → ℝ → S → S) (L L' : F₂ ≃ₗᵢ[ℝ] F₂) (ρ : ℝ), (∀ l, IsSphereMove (φ l)) ∧ 0 < ρ ∧
      (∀ y : F₂, ‖y‖ ≤ ρ → φ i 1 (capSphere' false y) = α (L y)) ∧
      ∀ y : F₂, ‖y‖ ≤ ρ → φ j 1 (capSphere' true y) = β (L' y) := by
  classical
  have germ : ∀ (x γ : F₂ → S), ContMDiff 𝓘(ℝ, F₂) (𝓡 k) ∞ x →
      ContMDiff 𝓘(ℝ, F₂) (𝓡 k) ∞ γ → Injective (mfderiv 𝓘(ℝ, F₂) (𝓡 k) x 0) →
      Injective (mfderiv 𝓘(ℝ, F₂) (𝓡 k) γ 0) → ∀ p : S, x 0 ≠ p → γ 0 ≠ p →
      ∃ (φ : ℝ → S → S) (L : F₂ ≃ₗᵢ[ℝ] F₂), IsSphereMove φ ∧ (∀ᶠ a in 𝓝 p, ∀ t, φ t a = a) ∧
        ∀ᶠ y in 𝓝 (0 : F₂), φ 1 (x y) = γ (L y) := by
    intro x γ hx hγ hxd hγd p hxp hγp
    obtain ⟨φ, hs, hd, hb, h0, hfix, L, hL⟩ :=
      exists_sphereGerm hk x γ hx hγ hxd hγd p hxp hγp
    exact ⟨φ, L, ⟨hs, hd, fun τ => (hb τ).injective, h0⟩, hfix, hL⟩
  obtain ⟨p, hp₁, hp₂⟩ := exists_point_ne hk (capSphere' (d := k) false 0) (α 0)
  obtain ⟨φ₁, L, h₁, -, hg₁⟩ := germ (fun y => capSphere' false y) α (contMDiff_capSphere' false)
    hα (injective_mfderiv_capSphere false) hαd p hp₁ hp₂
  have hcont : ∀ᶠ y in 𝓝 (0 : F₂), φ₁ 1 (capSphere' false y) = α (L y) := hg₁
  have key : ∀ (g g' : F₂ → S) (M : F₂ ≃ₗᵢ[ℝ] F₂) (M' : F₂ ≃ₗᵢ[ℝ] F₂) (f f' : S → S),
      (∀ᶠ y in 𝓝 (0 : F₂), f (g y) = α (M y)) → (∀ᶠ y in 𝓝 (0 : F₂), f' (g' y) = β (M' y)) →
      ∃ ρ > 0, (∀ y : F₂, ‖y‖ ≤ ρ → f (g y) = α (M y)) ∧
        ∀ y : F₂, ‖y‖ ≤ ρ → f' (g' y) = β (M' y) := by
    intro g g' M M' f f' h h'
    obtain ⟨r, hr, h''⟩ := Metric.eventually_nhds_iff.1 (h.and h')
    have hm : ∀ y : F₂, ‖y‖ ≤ r / 2 → dist y 0 < r := fun y hy => by
      rw [dist_zero_right]
      exact hy.trans_lt (half_lt_self hr)
    exact ⟨r / 2, half_pos hr, fun y hy => (h'' (hm y hy)).1, fun y hy => (h'' (hm y hy)).2⟩
  by_cases hij : i = j
  · set x : F₂ → S := fun y => φ₁ 1 (capSphere' true y) with hx
    have hxs : ContMDiff 𝓘(ℝ, F₂) (𝓡 k) ∞ x :=
      (h₁.isLocalDiffeomorph 1).contMDiff.comp (contMDiff_capSphere' true)
    have hxd : Injective (mfderiv 𝓘(ℝ, F₂) (𝓡 k) x 0) := by
      have h := mfderiv_comp (I' := 𝓡 k) (0 : F₂) (g := φ₁ 1)
        (f := fun y : F₂ => capSphere' (d := k) true y)
        ((h₁.isLocalDiffeomorph 1).contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_capSphere' true).mdifferentiableAt (by simp))
      change Injective (mfderiv 𝓘(ℝ, F₂) (𝓡 k) (φ₁ 1 ∘ fun y : F₂ => capSphere' (d := k) true y) 0)
      rw [h]
      exact ((h₁.isLocalDiffeomorph 1 (capSphere' true 0)).mfderivToContinuousLinearEquiv
        (by simp)).injective.comp (injective_mfderiv_capSphere true)
    have hα0 : φ₁ 1 (capSphere' false 0) = α 0 := by
      have h := hcont.self_of_nhds
      rwa [map_zero] at h
    have hx0 : x 0 ≠ α 0 := by
      intro h
      exact capSphere_false_ne_true 0 (h₁.injective 1 (hα0.trans h.symm))
    obtain ⟨φ₂, L', h₂, hfix, hg₂⟩ := germ x β hxs hβ hxd hβd (α 0) hx0 (hsep hij).symm
    have hα' : ∀ᶠ y in 𝓝 (0 : F₂), φ₂ 1 (φ₁ 1 (capSphere' false y)) = α (L y) := by
      have hc : Tendsto (fun y : F₂ => α (L y)) (𝓝 0) (𝓝 (α 0)) := by
        have h := (hα.continuous.comp L.continuous).continuousAt (x := (0 : F₂))
        change Tendsto _ _ (𝓝 (α (L 0))) at h
        rwa [map_zero] at h
      filter_upwards [hcont, hc.eventually hfix] with y hy hy'
      rw [hy, hy']
    set φ : ι → ℝ → S → S := fun l => if l = i then fun τ a => φ₂ τ (φ₁ τ a) else fun _ a => a
      with hφ
    have hφi : φ i = fun τ a => φ₂ τ (φ₁ τ a) := ite_eq_left rfl
    have hφm : ∀ l, IsSphereMove (φ l) := by
      intro l
      by_cases hl : l = i
      · have e : φ l = fun τ a => φ₂ τ (φ₁ τ a) := ite_eq_left hl
        rw [e]
        exact h₂.comp h₁
      · have e : φ l = fun _ a => a := ite_eq_right hl
        rw [e]
        exact isSphereMove_id
    obtain ⟨ρ, hρ, e₁, e₂⟩ := key _ _ L L' _ _ hα' hg₂
    refine ⟨φ, L, L', ρ, hφm, hρ, fun y hy => ?_, fun y hy => ?_⟩
    · rw [hφi]
      exact e₁ y hy
    · rw [← hij, hφi]
      exact e₂ y hy
  · obtain ⟨p', hp₁', hp₂'⟩ := exists_point_ne hk (capSphere' (d := k) true 0) (β 0)
    obtain ⟨φ₂, L', h₂, -, hg₂⟩ := germ (fun y => capSphere' true y) β (contMDiff_capSphere' true)
      hβ (injective_mfderiv_capSphere true) hβd p' hp₁' hp₂'
    set φ : ι → ℝ → S → S := fun l => if l = i then φ₁ else if l = j then φ₂ else fun _ a => a
      with hφ
    have hφi : φ i = φ₁ := ite_eq_left rfl
    have hφj : φ j = φ₂ := (ite_eq_right (Ne.symm hij)).trans (ite_eq_left rfl)
    have hφm : ∀ l, IsSphereMove (φ l) := by
      intro l
      by_cases hl : l = i
      · have e : φ l = φ₁ := ite_eq_left hl
        rw [e]
        exact h₁
      by_cases hl' : l = j
      · have e : φ l = φ₂ := (ite_eq_right hl).trans (ite_eq_left hl')
        rw [e]
        exact h₂
      have e : φ l = fun _ a => a := (ite_eq_right hl).trans (ite_eq_right hl')
      rw [e]
      exact isSphereMove_id
    obtain ⟨ρ, hρ, e₁, e₂⟩ := key _ _ L L' _ _ hcont hg₂
    refine ⟨φ, L, L', ρ, hφm, hρ, fun y hy => ?_, fun y hy => ?_⟩
    · rw [hφi]
      exact e₁ y hy
    · rw [hφj]
      exact e₂ y hy

end Sphere

section Data

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y] [CWComplex (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "S" => HandleSphere (k + 1)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "V" => FingerSpace k

structure CrossData {M : Type u} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
    {U' : UniversalCover (Multiplicative (Fin d → ℤ)) Y} {φ : C(M, Y)} {ι : Type*}
    (K : ι → TubeTrack U' φ k) (i j : ι) (α β : F₂ → S) (Θ : V → M) (N : ℕ) : Prop where
  track : IsTubeTrack K
  isOpenEmbedding_sheetX : IsOpenEmbedding α
  isOpenEmbedding_sheetZ : IsOpenEmbedding β
  chart : IsPushChart Θ N
  inside : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x : F₂, ‖x‖ ≤ 20 →
    trackCore K (j, β x) τ = Θ (0, τ * fingerHeight x / 2 - 1, x)
  outside : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q : ι × S, ¬(q.1 = j ∧ q.2 ∈ β '' closedBall 0 20) →
    trackCore K q τ = trackCore K q 0
  avoid : ∀ q : ι × S, trackCore K q 0 ∈ Θ '' closedBall 0 20 →
    q.1 = i ∧ q.2 ∈ α '' closedBall 0 20 ∨ q.1 = j ∧ q.2 ∈ β '' closedBall 0 20
  injective : Injective fun q : ι × S => trackCore K q 0
  sheetX : ∀ u : F₂, ‖u‖ ≤ 20 → trackCore K (i, α u) 0 = Θ (u, 0, 0)
  separate : i = j → Disjoint (α '' closedBall 0 20) (β '' closedBall 0 20)

omit [CWComplex (univ : Set Y)] in
theorem CrossData.injective_of {M : Type u} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
    {U' : UniversalCover (Multiplicative (Fin d → ℤ)) Y} {φ : C(M, Y)} {ι : Type*}
    {K : ι → TubeTrack U' φ k} {i j : ι} {α β : F₂ → S} {Θ : V → M} {N : ℕ}
    (h : CrossData K i j α β Θ N) (c : ι × S → M) (P : F₂ → ℝ) (hP0 : P 0 ≠ 0)
    (hP : ∀ x, ‖x‖ ≤ 20 → |P x| ≤ 20) (hin : ∀ x, ‖x‖ ≤ 20 → c (j, β x) = Θ (0, P x, x))
    (hout : ∀ q : ι × S, ¬(q.1 = j ∧ q.2 ∈ β '' closedBall 0 20) → c q = trackCore K q 0) :
    Injective c :=
  injective_of_cores Θ h.chart.isOpenEmbedding.injective α β i j
    (fun q => trackCore K q 0) c h.injective h.avoid h.sheetX P hP0 hP hin hout

theorem exists_crossData (hk : 2 ≤ k) (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    {ι : Type} [Fintype ι] (K : ι → TubeTrack U P.map k) (hK : IsTubeTrack K) (i j : ι)
    (α β : F₂ → S) (Θ : V → P.manifold) (s t : ℝ) (hc : IsLinearCrossing K i j α β Θ s t)
    (h : ι → FramedTube U P.map k) (hh : P.IsTubeSystem h) (hs : IsShrinking K h s) :
    ∃ (β₀ : ι → F₁ → F₁) (K₀ : ι → TubeTrack U P.map k) (α' β' : F₂ → S)
      (Θ' : V → P.manifold) (N : ℕ) (φ : ι → ℝ → S → S) (ρ : ℝ),
      CrossData K₀ i j α' β' Θ' N ∧ (∀ l p, K₀ l (0, p) = h l p) ∧
      (∀ l τ a v, K₀ l (τ, (a, v)) = K l (s + τ * (t - s), (a, β₀ l v))) ∧
      (∀ l, ∃ sf : F₁ → ℝ, Continuous sf ∧ (∀ v, 0 < sf v) ∧ ∀ v, β₀ l v = sf v • v) ∧
      (∀ l, IsSphereMove (φ l)) ∧ 0 < ρ ∧
      (∀ y : F₂, ‖y‖ ≤ ρ → φ i 1 (capSphere' false y) = α' y) ∧
      ∀ y : F₂, ‖y‖ ≤ ρ → φ j 1 (capSphere' true y) = β' y := by
  choose β₀ hβs hβd hβr hβh using fun l => exists_fibre_map P K hK h hh s hs l
  have hρs : ∀ l, ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k))
      (𝓘(ℝ).prod (tubeModel (k + 1) k)) ∞
      fun q : ℝ × (S × F₁) => (s + q.1 * (t - s), (q.2.1, β₀ l q.2.2)) := by
    intro l
    have h₁ : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ) ∞
        fun q : ℝ × (S × F₁) => s + q.1 * (t - s) :=
      contMDiff_const.add (contMDiff_fst.mul contMDiff_const)
    have h₂ : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) (tubeModel (k + 1) k) ∞
        fun q : ℝ × (S × F₁) => (q.2.1, β₀ l q.2.2) :=
      (contMDiff_fst.comp contMDiff_snd).prodMk
        ((hβs l).contMDiff.comp (contMDiff_snd.comp contMDiff_snd))
    exact h₁.prodMk h₂
  set K₀ : ι → TubeTrack U P.map k := fun l =>
    (K l).comp ⟨fun q : ℝ × (S × F₁) => (s + q.1 * (t - s), (q.2.1, β₀ l q.2.2)), (hρs l).continuous⟩
    with hK₀
  have hK₀v : ∀ l τ a v, K₀ l (τ, (a, v)) = K l (s + τ * (t - s), (a, β₀ l v)) :=
    fun _ _ _ _ => rfl
  have htr : IsTubeTrack K₀ := by
    refine ⟨fun l => (hK.smooth l).comp (hρs l), fun l τ p => ?_⟩
    have h₁ : IsLocalDiffeomorphAt (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞
        (fun p : S × F₁ => (p.1, β₀ l p.2)) p :=
      isLocalDiffeomorphAt_prodMap ((Diffeomorph.refl (𝓡 k) S ∞).isLocalDiffeomorph p.1)
        (hβd l p.2)
    exact IsLocalDiffeomorphAt.comp (hf := h₁)
      (hg := hK.isLocalDiffeomorph l (s + τ * (t - s)) _)
  have hβ0 : ∀ l, β₀ l 0 = 0 := by
    intro l
    obtain ⟨sf, -, -, hsf⟩ := hβr l
    rw [hsf, smul_zero]
  have hcore : ∀ (q : ι × S) (τ : ℝ), trackCore K₀ q τ = trackCore K q (s + τ * (t - s)) := by
    intro q τ
    unfold trackCore
    rw [hK₀v, hβ0]
  have hcore0 : ∀ q : ι × S, trackCore K₀ q 0 = trackCore K q s := by
    intro q
    rw [hcore, zero_mul, add_zero]
  have htime : ∀ τ ∈ Icc (0 : ℝ) 1, s + τ * (t - s) ∈ Icc s t := by
    intro τ hτ
    have h₁ := mul_nonneg hτ.1 (sub_nonneg.2 hc.lt.le)
    have h₂ := mul_le_of_le_one_left (sub_nonneg.2 hc.lt.le) hτ.2
    constructor <;> linarith
  have hfrac : ∀ τ : ℝ, (s + τ * (t - s) - s) / (t - s) = τ := by
    intro τ
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.2 hc.lt.ne')]
  have hsep : i = j → α 0 ≠ β 0 := by
    intro hij e
    exact Set.disjoint_left.1 (hc.separate hij)
      ⟨0, mem_closedBall_zero_iff.2 (by rw [norm_zero]; norm_num), rfl⟩
      ⟨0, mem_closedBall_zero_iff.2 (by rw [norm_zero]; norm_num), e.symm⟩
  obtain ⟨φ, L, L', ρ, hφ, hρ, hg₁, hg₂⟩ := exists_normalization hk i j α β hc.smooth_sheetX
    hc.smooth_sheetZ (hc.bijective_sheetX 0).injective (hc.bijective_sheetZ 0).injective hsep
  set E : V ≃L[ℝ] V := L.toContinuousLinearEquiv.prodCongr
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L'.toContinuousLinearEquiv) with hE
  have hEv : ∀ v : V, E v = (L v.1, v.2.1, L' v.2.2) := fun _ => rfl
  have hEn : ∀ v : V, ‖E v‖ = ‖v‖ := by
    intro v
    rw [hEv]
    simp only [Prod.norm_def, L.norm_map, L'.norm_map]
  have hEb : E '' closedBall 0 20 = closedBall 0 20 := by
    refine Subset.antisymm ?_ fun v hv => ⟨E.symm v, ?_, E.apply_symm_apply v⟩
    · rintro _ ⟨v, hv, rfl⟩
      rw [mem_closedBall_zero_iff] at hv ⊢
      rwa [hEn]
    · rw [mem_closedBall_zero_iff] at hv ⊢
      rw [← hEn, E.apply_symm_apply]
      exact hv
  have hLb : ∀ (γ : F₂ → S) (M : F₂ ≃ₗᵢ[ℝ] F₂),
      (γ ∘ M) '' closedBall 0 20 = γ '' closedBall 0 20 := by
    intro γ M
    rw [image_comp, M.image_closedBall, map_zero]
  have hΘd : IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ Θ :=
    isLocalDiffeomorph_of_bijective_mfderiv hc.smooth_chart hc.bijective_chart
      fun v => isInteriorPoint_of_surjective
        (BoundarylessManifold.isInteriorPoint : 𝓘(ℝ, V).IsInteriorPoint v)
        ((hc.smooth_chart v).mdifferentiableAt (by simp)) (hc.bijective_chart v).surjective
  obtain ⟨N, hN, hpush⟩ := exists_shear_count k
  have hchart : IsPushChart (Θ ∘ E) N :=
    ⟨hc.smooth_chart.comp E.contDiff.contMDiff,
      hc.isOpenEmbedding_chart.comp E.toHomeomorph.isOpenEmbedding,
      fun v => IsLocalDiffeomorphAt.comp (hf := E.toDiffeomorph.isLocalDiffeomorph v)
        (hg := hΘd _), hN, hpush⟩
  have hheight : ∀ x : F₂, fingerHeight (L' x) = fingerHeight x := by
    intro x
    unfold fingerHeight
    rw [L'.norm_map]
  refine ⟨β₀, K₀, α ∘ L, β ∘ L', Θ ∘ E, N, φ, ρ, ?_, fun l p => (hβh l p.1 p.2).symm ▸ ?_, hK₀v,
    hβr, hφ, hρ, hg₁, hg₂⟩
  swap
  · change K l (s + 0 * (t - s), (p.1, β₀ l p.2)) = K l (s, (p.1, β₀ l p.2))
    rw [zero_mul, add_zero]
  refine ⟨htr, hc.isOpenEmbedding_sheetX.comp L.toHomeomorph.isOpenEmbedding,
    hc.isOpenEmbedding_sheetZ.comp L'.toHomeomorph.isOpenEmbedding, hchart,
    fun τ hτ x hx => ?_, fun τ hτ q hq => ?_, fun q hq => ?_, ?_, fun u hu => ?_, fun hij => ?_⟩
  · rw [hcore]
    change trackCore K (j, β (L' x)) (s + τ * (t - s)) =
      Θ (E (0, τ * fingerHeight x / 2 - 1, x))
    rw [hc.core_sheetZ _ (htime τ hτ) _ (by rwa [L'.norm_map]), hfrac, hheight, hEv, map_zero]
  · rw [hcore, hcore0]
    refine hc.static _ (htime τ hτ) q fun h => hq ⟨h.1, ?_⟩
    rw [hLb]
    exact image_mono (closedBall_subset_closedBall (by norm_num)) h.2
  · rw [hcore0, image_comp, hEb] at hq
    rw [hLb, hLb]
    exact hc.avoid q hq
  · refine fun q q' e => hc.injective_core ?_
    change trackCore K q s = trackCore K q' s
    rw [← hcore0, ← hcore0]
    exact e
  · rw [hcore0]
    change trackCore K (i, α (L u)) s = Θ (E (u, 0, 0))
    rw [hc.core_sheetX s (left_mem_Icc.2 hc.lt.le) _ (by rwa [L.norm_map]), hEv, map_zero]
  · rw [hLb, hLb]
    exact hc.separate hij

end Data

end Novikov.WallSurgery.Odd
