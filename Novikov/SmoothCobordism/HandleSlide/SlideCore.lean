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
public import Novikov.SmoothCobordism.HandleSlide.SlideSphereSum
public import Novikov.SmoothCobordism.HandleSlide.SlideField
public import Novikov.SmoothCobordism.HandleSlide.SlideWire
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
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Slide.Inverse Whitney LevelGroup SphereSum

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem exists_slide_core [PathConnectedSpace V]
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v))
    (m : Marking ξ q s α β x) (hord : ξ.IsOrdered) {i j : Fin α} (hij : i ≠ j)
    (hv : m.value = 1 / 4)
    (hval : ∀ p ∈ f.criticalPoints, p ∈ ξ.criticalOfIndex (q + 2) ∧ f p = 1 / 8 ∨
      p ∈ ξ.criticalOfIndex (q + 3) ∧ p ≠ m.high i ∧ f p = 1 / 2 ∨
      p = m.high i ∧ f p = 3 / 4 ∨
      (∃ l, q + 4 ≤ l ∧ p ∈ ξ.criticalOfIndex l) ∧ 3 / 4 < f p) :
    ∃ (η : f.GradientLikeField) (m' : Marking η q s α β x),
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧ η.IsOrdered ∧ m'.value = m.value ∧
      m'.low = m.low ∧ m'.high = m.high ∧
      (∀ a b, m'.entry a b = if a = i then m.entry i b + m.entry j b else m.entry a b) ∧
      ∀ [ConnectedSpace c.total] (u : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x))
        (z : OAI.Topology.SingularHomology.Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower)
          (q + 3)),
        m'.Represents u z ↔ m.Represents (Matrix.vecMul u (1 + Matrix.single i j 1)) z := by
  classical
  obtain ⟨D, w, L, Φ, θ₀, θN, φ, G, y, W, ε, μ, ρ, e, hD, hwdef, hΦs, hΦt, hΦv, hsrcS, hθ₀F,
    hθ₀sp, hθ₀neg, hFneg, hθN, hGs, hG0, hyc, hy0, hGemb, hGpt, hWo, hWN, hGW, hρ0, hρr5, hρε10,
    hεP, hyμs, hμtr, he, hρe, htubeρ, hcore, hcore0⟩ :=
    exists_slide_setup m hord hij hv hval
  have hρr : ρ < D.radius / 4 := by
    have := D.radius_pos
    linarith only [hρr5, this]
  have hk : 1 ≤ k := by
    have := m.dim_eq
    omega
  have hlowm : ∀ b, m.low b ∈ ξ.criticalOfIndex (q + 2) := fun b =>
    m.range_low ▸ mem_range_self b
  have hhighm : ∀ a, m.high a ∈ ξ.criticalOfIndex (q + 3) := fun a =>
    m.range_high ▸ mem_range_self a
  have huniq : ∀ (p : c.total) (l l' : ℕ), p ∈ ξ.criticalOfIndex l →
      p ∈ ξ.criticalOfIndex l' → l = l' := by
    rintro p l l' ⟨_, h⟩ ⟨_, h'⟩
    exact h.symm.trans h'
  have hflow : ∀ b, f (m.low b) = 1 / 8 := by
    intro b
    rcases hval _ (hlowm b).1 with ⟨-, h⟩ | ⟨h, -, -⟩ | ⟨h, -⟩ | ⟨⟨l, hl, h⟩, -⟩
    · exact h
    · exact absurd (huniq _ _ _ h (hlowm b)) (by omega)
    · exact absurd (huniq _ _ _ (h ▸ hhighm i) (hlowm b)) (by omega)
    · exact absurd (huniq _ _ _ h (hlowm b)) (by omega)
  have hfi : f (m.high i) = 3 / 4 := by
    rcases hval _ (hhighm i).1 with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨⟨l, hl, h⟩, -⟩
    · exact absurd (huniq _ _ _ h (hhighm i)) (by omega)
    · exact absurd rfl h
    · exact h
    · exact absurd (huniq _ _ _ h (hhighm i)) (by omega)
  have hfa : ∀ a, a ≠ i → f (m.high a) = 1 / 2 := by
    intro a ha
    rcases hval _ (hhighm a).1 with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨⟨l, hl, h⟩, -⟩
    · exact absurd (huniq _ _ _ h (hhighm a)) (by omega)
    · exact h
    · exact absurd (m.high_injective h) ha
    · exact absurd (huniq _ _ _ h (hhighm a)) (by omega)
  have hcv : ∀ p ∈ f.criticalPoints, f p = 1 / 8 ∨ f p = 1 / 2 ∨ f p = 3 / 4 ∨ 3 / 4 < f p := by
    intro p hp
    rcases hval p hp with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  have hsp : (q + 3 : ℕ) = q + 1 + 2 := by omega
  have hfj : f (m.high j) = 1 / 2 := hfa j hij.symm
  have hr0 : 0 < D.radius := D.radius_pos
  have hr2 : D.radius ^ 2 < 1 / 8 := by linarith only [hD, hfj]
  have hw1 : 1 / 2 < w := by
    rw [hwdef, hfj]
    linarith only [pow_pos hr0 2]
  have hw2 : w < 5 / 8 := by
    rw [hwdef, hfj]
    linarith only [hr2]
  have hwI : w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [hw1], by linarith only [hw2]⟩
  have hwreg : ∀ p ∈ f.criticalPoints, f p ≠ w := by
    intro p hp h
    rcases hcv p hp with e | e | e | e <;> linarith only [e, h, hw1, hw2]
  have hvI : m.value ∈ Ioo (0 : ℝ) 1 := ⟨m.value_pos, m.value_lt_one⟩
  have hvreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value := by
    intro p hp h
    rw [hv] at h
    rcases hcv p hp with e | e | e | e <;> linarith only [e, h, hw1, hw2]
  have hbreg : ∀ p ∈ f.criticalPoints, f p ≠ 1 / 16 := by
    intro p hp h
    rcases hcv p hp with e | e | e | e <;> linarith only [e, h, hw1, hw2]
  have hbI : (1 / 16 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hIV : ∀ y, f (m.level.incl y) = m.value := fun y => by
    have h : m.level.incl y ∈ f.toFun ⁻¹' {m.value} := m.level.range_eq ▸ mem_range_self y
    exact h
  have hIVc : Continuous m.level.incl := m.continuous_incl
  have hILc : Continuous L.incl := L.isSmoothEmbedding.isEmbedding.continuous
  have hsphL : ∀ a y, m.level.incl (m.sphere a y) ∈ ξ.leftHandSet (m.high a) := by
    intro a y
    have h : m.sphere a y ∈ range (m.sphere a) := mem_range_self y
    rwa [m.range_sphere] at h
  have hflowS : ∀ θ, m.level.incl (m.sphere i θ) ∈ Level.hitSet ξ w := by
    intro θ
    let z := m.level.incl (m.sphere i θ)
    have hz : z = m.level.incl (m.sphere i θ) := rfl
    have hzv : f z = m.value := hIV _
    have hz01 : f z ∈ Ioo (0 : ℝ) 1 := hzv.symm ▸ hvI
    have hlim : Tendsto (fun t => flow ξ t z) atTop (𝓝 (m.high i)) :=
      (mem_leftHandSet_iff ξ hz01 (hhighm i).1).1 (hsphL i θ)
    have hlim' : Tendsto (fun t => f (flow ξ t z)) atTop (𝓝 (3 / 4)) :=
      hfi ▸ (f.contMDiff.continuous.tendsto _).comp hlim
    obtain ⟨T, hT, hT0⟩ := ((hlim'.eventually (lt_mem_nhds (show w < 3 / 4 by linarith only [hw2]))).and
      (eventually_ge_atTop (0 : ℝ))).exists
    have hcont : Continuous fun t => f (flow ξ t z) :=
      f.contMDiff.continuous.comp ((continuous_flow ξ).comp (continuous_id.prodMk continuous_const))
    have h0 : f (flow ξ 0 z) ≤ w := by
      rw [flow_zero, hzv, hv]
      linarith only [hw1]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hT0 hcont.continuousOn ⟨h0, hT.le⟩
    refine ⟨hz01, fun h => hvreg z h hzv, t, ht⟩
  have hΦsymm : ∀ z ∈ Φ.target, Φ.invFun z ∈ Φ.source ∧ Φ (Φ.invFun z) = z ∧
      m.level.incl (Φ.invFun z) = Level.hitPoint ξ m.value (L.incl z) := by
    intro z hz
    have h₁ : Φ.invFun z ∈ Φ.source := Φ.map_target' hz
    have h₂ : Φ (Φ.invFun z) = z := Φ.right_inv' hz
    refine ⟨h₁, h₂, ?_⟩
    have h₃ := hΦv _ h₁
    rw [h₂] at h₃
    rw [hΦs] at h₁
    rw [h₃]
    exact (hitPoint_hitPoint hwI h₁ (hIV _)).2.symm
  have hloc : ∀ y ∈ Φ.source,
      IsLocalDiffeomorphAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Φ y :=
    fun y hy => PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Φ hy
  have hintS : ∀ θ, (manifoldModel (k + 1)).IsInteriorPoint (Φ (m.sphere i θ)) := fun θ =>
    ((hloc _ (hsrcS θ)).isInteriorPoint_iff (by simp)).mp
      (m.sphere_interior i (mem_range_self θ))
  let S : HandleSphere (q + 3) → ManifoldInterior (manifoldModel (k + 1)) L.manifold :=
    fun θ => ManifoldInterior.mk (Φ (m.sphere i θ)) (hintS θ)
  have hSemb : Manifold.IsSmoothEmbedding (𝓡 (q + 2)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ S :=
    ManifoldInterior.isSmoothEmbedding_mk
      (isSmoothEmbedding_comp_of_isLocalDiffeomorphAt (m.isSmoothEmbedding_sphere i) hsrcS hloc
        Φ.toPartialEquiv.injOn) hintS
  let IM : ManifoldInterior (manifoldModel (k + 1)) L.manifold → c.total :=
    fun z => L.incl z.val
  have hIMc : Continuous IM := hILc.comp ManifoldInterior.continuous_val
  have hSval : ∀ θ, IM (S θ) = Level.hitPoint ξ w (m.level.incl (m.sphere i θ)) := fun θ =>
    hΦv _ (hsrcS θ)
  have hSv : ∀ θ, IM (S θ) ∈ levelDomain ξ m.value ∧
      levelPush ξ m.value (IM (S θ)) = m.level.incl (m.sphere i θ) := by
    intro θ
    have h := hitPoint_hitPoint hwI (hflowS θ) (hIV _)
    rw [hSval]
    exact ⟨⟨h.1.1, h.1.2.2⟩, h.2⟩
  let Y : Set (ManifoldInterior (manifoldModel (k + 1)) L.manifold) :=
    {z | IM z ∈ levelDomain ξ m.value ∧ IM z ∈ levelDomain ξ (1 / 16)}
  have hYo : IsOpen Y := ((isOpen_levelDomain hvreg).preimage hIMc).inter
    ((isOpen_levelDomain hbreg).preimage hIMc)
  have hbelt := mem_levelDomain_bottom_iff m i hv hval hflow hbreg hvreg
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
  have hu : ∀ θ : HandleSphere (q + 3), ‖(θ : EuclideanSpace ℝ (Fin (q + 3)))‖ = 1 := fun θ =>
    mem_sphere_zero_iff_norm.1 θ.2
  let uN : EuclideanSpace ℝ (Fin (q + 3)) := (φ θN : EuclideanSpace ℝ (Fin (q + 3)))
  let P : EuclideanSpace ℝ (Fin (q + 3)) → EuclideanSpace ℝ (Fin (k + 2 - (q + 3))) → c.total :=
    fun u z => pushOffPoint D u z
  have hGc : Continuous fun q' : ℝ × HandleSphere (q + 3) => m.level.incl (G q'.1 q'.2) :=
    hIVc.comp hGs.continuous
  let G₁ : HandleSphere (q + 3) → m.level.manifold := G μ
  have hG₁c : Continuous G₁ := (hGemb μ).isEmbedding.continuous
  have : Nonempty m.level.manifold := ⟨m.sphere i m.spherePoint⟩
  have : Nonempty L.manifold := ⟨(S θ₀).val⟩
  obtain ⟨R, hR⟩ : ∃ R : EuclideanSpace ℝ (Fin (q + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 3)),
      R (cons (-1) 0) = uN := by
    refine ⟨_, Submodule.reflection_sub (v := cons (-1) 0) (w := uN) ?_⟩
    rw [hu]
    have h : ‖(cons (-1) 0 : EuclideanSpace ℝ (Fin (q + 3)))‖ ^ 2 = 1 := by
      rw [norm_sq_cons, norm_zero]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 3))) = q + 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let σ := chartShift θ₀
  have hσ0 : σ 0 = θ₀ := chartShift_zero θ₀
  have hσinj : Injective σ := injective_chartShift θ₀
  have hσs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (𝓡 (q + 2)) ∞ σ :=
    contMDiff_chartShift θ₀
  have hσc : Continuous σ := hσs.continuous
  have hθ₀σ : θ₀ ∈ σ.target := mem_chartShift_target θ₀
  have hσt : σ.target = {-θ₀}ᶜ := chartShift_target θ₀
  have hsimp : SimplyConnectedSpace (HandleSphere (q + 3)) := by
    have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1) :=
      pathConnectedSpace_handleSphere (q + 1)
    exact simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have hpcs : PathConnectedSpace (HandleSphere (q + 3)) := pathConnectedSpace_handleSphere (q + 1)
  obtain ⟨τ, hsgn⟩ := exists_capSign φ R θ₀ ((m.orient i).sign θ₀)
    ((m.orient j).sign (dirSphere φ R 0))

  have hcontr : ContractibleSpace (disc (q + 2) (s + 2)) :=
    (convex_disc (q + 2) (s + 2)).contractibleSpace
      ⟨(0, 3, 0), rfl, by
        change ‖(0 : EuclideanSpace ℝ (Fin (q + 2)))‖ ^ 2 + ((3 : ℝ) - 3) ^ 2 ≤ 1
        norm_num⟩
  obtain ⟨Θ₀, fb, hfb1, hfib0, hΘ₀s, hΘ₀src, hΘ₀v, hΘ₀v0⟩ :=
    exists_fingerChart m D hwdef hwI hwreg he hρ0 hρr R τ L
  have hdiscs : disc (q + 2) (s + 2) ⊆ Θ₀.source := fun z hz =>
    hΘ₀s z ((norm_fingerArg_le τ hz).trans_lt (by norm_num))
  let Δ : Set (ManifoldInterior (manifoldModel (k + 1)) L.manifold) :=
    Θ₀ '' disc (q + 2) (s + 2)
  have hΔ : Δ = Θ₀ '' disc (q + 2) (s + 2) := rfl
  have hΔc : IsCompact Δ :=
    (isCompact_disc _ _).image_of_continuousOn
      (Θ₀.contMDiffOn_toFun.continuousOn.mono hdiscs)
  obtain ⟨hsegmem, hcoreY, hdiscv⟩ := core_segment_slid m D hρ0 φ R τ θN hR L Θ₀ hΘ₀s hΘ₀v0 hdiscs
    hcore htubeρ hcore0
  have hSdisc : Disjoint (range S) Δ := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨θ, rfl⟩ ⟨z, hz, h⟩
    have h' := hdiscv z hz (h ▸ (hSv θ).1)
    rw [h, (hSv θ).2] at h'
    exact h' ⟨θ, rfl⟩
  have hSY : S θ₀ ∈ Y := by
    refine ⟨(hSv θ₀).1, ?_⟩
    have h : m.level.incl (m.sphere i θ₀) ∈ levelDomain ξ (1 / 16) :=
      (hbelt _).2 fun b hb => hθ₀F ⟨b, hb⟩
    rw [← (hSv θ₀).2] at h
    exact (flow_mem_levelDomain_iff ξ _ _ _).1 h
  let z₀ := Θ₀ (0, 0, 0)
  have hz₀ : z₀ = Θ₀ (0, 0, 0) := rfl
  let z₁ := S θ₀
  have hz₁ : z₁ = S θ₀ := rfl
  have h00 : ((0, 0, 0) : SphereSum.Model (q + 2) (s + 2)) ∈ Θ₀.source :=
    (hsegmem 0 ⟨le_rfl, by norm_num⟩).1
  have hz₀Δ : z₀ ∉ Δ := by
    rintro ⟨z, hz, h⟩
    have e₁ : z = (0, 0, 0) := Θ₀.toPartialEquiv.injOn (hdiscs hz) h00 h
    have h₂ := hz.2
    rw [e₁] at h₂
    change ‖(0 : EuclideanSpace ℝ (Fin (q + 2)))‖ ^ 2 + ((0 : ℝ) - 3) ^ 2 ≤ 1 at h₂
    norm_num at h₂
  have hz₁Δ : z₁ ∉ Δ := Set.disjoint_left.1 hSdisc (mem_range_self θ₀)
  let qd : HandleSphere (q + 3) → SphereSum.Model (q + 2) (s + 2) := capPoint φ R τ
  have hqdc : ∀ θ, cons ((qd θ).2.1 - 3) (τ (qd θ).1) =
      R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3))) := cons_capPoint φ R τ
  have hqdD : ∀ θ, qd θ ∈ disc (q + 2) (s + 2) := capPoint_mem_disc φ R τ
  have hqdv := level_capPoint_slid m D hwdef hwreg he hρ0 hρr φ R τ G y μ hρe hGpt L Θ₀ hdiscs
    hΘ₀v0 hcore
  have hsegc : Continuous fun t : unitInterval => Θ₀ (0, 2 * (t : ℝ), 0) := by
    refine Θ₀.contMDiffOn_toFun.continuousOn.comp_continuous (by fun_prop) fun t => ?_
    exact (hsegmem _ ⟨by linarith only [t.2.1], by linarith only [t.2.2]⟩).1
  let nn := Θ₀ (0, 2, 0)
  have hnn : nn = Θ₀ (0, 2, 0) := rfl
  have hq₂ : ((0, 2, 0) : SphereSum.Model (q + 2) (s + 2)) ∈ disc (q + 2) (s + 2) := by
    refine ⟨rfl, ?_⟩
    change ‖(0 : EuclideanSpace ℝ (Fin (q + 2)))‖ ^ 2 + ((2 : ℝ) - 3) ^ 2 ≤ 1
    norm_num
  have hnnΔ : nn ∈ Δ := ⟨_, hq₂, rfl⟩
  let seg : Path z₀ nn :=
    { toFun := fun t => Θ₀ (0, 2 * (t : ℝ), 0)
      continuous_toFun := hsegc
      source' := by
        rw [Set.Icc.coe_zero, mul_zero]
      target' := by
        rw [Set.Icc.coe_one, mul_one] }
  have hgc : Continuous fun z : disc (q + 2) (s + 2) => IM (Θ₀ z.1) :=
    hIMc.comp (Θ₀.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
      fun z => hdiscs z.2)
  let gD : C(disc (q + 2) (s + 2), c.total) := ⟨_, hgc⟩
  let d₂ : disc (q + 2) (s + 2) := ⟨_, hq₂⟩
  let dθ : HandleSphere (q + 3) → disc (q + 2) (s + 2) := fun θ => ⟨qd θ, hqdD θ⟩
  have hsimpD : SimplyConnectedSpace (disc (q + 2) (s + 2)) := inferInstance
  have hPD : PathConnectedSpace (disc (q + 2) (s + 2)) := inferInstance
  let sp := m.spherePoint
  have hspdef : sp = m.spherePoint := rfl
  let δ₀ : Path d₂ (dθ sp) := PathConnectedSpace.somePath _ _
  let κd : ∀ z : ManifoldInterior (manifoldModel (k + 1)) L.manifold,
      Path (IM z) (levelPush ξ m.value (IM z)) :=
    fun z => flowPath ξ (levelTime ξ m.value (IM z)) (IM z)
  let κ : ∀ θ, Path (m.level.incl (G₁ θ)) (gD (dθ θ)) := fun θ =>
    ((κd (Θ₀ (qd θ))).cast rfl (hqdv θ).2.2.symm).symm
  have hGH : Continuous fun t : unitInterval => m.level.incl (G ((t : ℝ) * μ) sp) :=
    hGc.comp ((continuous_subtype_val.mul continuous_const).prodMk continuous_const)
  let Hp : Path (m.level.incl (m.sphere j sp)) (m.level.incl (G₁ sp)) :=
    { toFun := fun t => m.level.incl (G ((t : ℝ) * μ) sp)
      continuous_toFun := hGH
      source' := by
        rw [Set.Icc.coe_zero, zero_mul, hG0]
      target' := by
        rw [Set.Icc.coe_one, one_mul] }
  let μ₀ : Path sp θ₀ := PathConnectedSpace.somePath _ _
  let lam0 : Path (m.level.incl (m.sphere i sp)) (m.level.incl (m.sphere i θ₀)) :=
    μ₀.map (hIVc.comp (m.isSmoothEmbedding_sphere i).isEmbedding.continuous)
  let κ₁ : Path (m.level.incl (m.sphere i θ₀)) (IM z₁) :=
    ((κd z₁).cast rfl (hSv θ₀).2.symm).symm
  let Pt : Path (IM z₀) (IM z₁) :=
    (seg.map hIMc).trans ((δ₀.map gD.continuous).trans ((κ sp).symm.trans (Hp.symm.trans
      ((m.arc j).symm.trans ((m.arc i).trans (lam0.trans κ₁))))))
  have hz₀Y : z₀ ∈ Y := hcoreY 0 ⟨le_rfl, by norm_num⟩
  obtain ⟨U, D₁, F, τp, ρ₀, k₁, F', r, K, Φ₀, γs, Ps, τU, hUY, htriv, hF0, hD₁v, hFfix, hD₁fix,
    hD₁Y, hD₁z₀, hτp, hτP, hρ₀, hρ₀b, hk₁0, hk₁W, hF', hF'0, hF'c, hΦ₀U, hΦ₀d, hγs, hγs0, hγs1,
    hPsc, hPst, hPsid, hPsz, hPsb, hsrcS', hfixS, hr, hfix, hdsc, hneck, hτU, hloop, hrρ, hr4, hK,
    hK4⟩ := exists_sphereSum_slid hlr hls m i hv hval hw1 hw2 hwreg hvreg L Θ₀ hdiscs hbreg S
      hSemb hSdisc θ₀ θN (hSY := hSY) (fun t ht => (hsegmem t ht).1) hcoreY hz₀Δ hz₁Δ Pt hθ₀F
      hθ₀sp φ R τ hR hWo hWN
  let Θ := compPD Θ₀ (ofDiffeo D₁)
  have hΘv : ∀ z, Θ z = D₁ (Θ₀ z) := fun _ => rfl
  have hΘΔ : ∀ z ∈ disc (q + 2) (s + 2), Θ z = Θ₀ z := fun z hz =>
    hD₁fix _ (Or.inr ⟨z, hz, rfl⟩)
  obtain ⟨w', G2, η, τr, S', hww', hw'34, hw'1, hG20, hG2F, hηidx, hηleft, hτr, hτr0, hτr1, htr,
    heqlo, heqhi, hdomF, hS'emb, hS'int, hS'c, hS'src, hS'Φ, hS'out, hhalf, hS'in, hS'evout, hS'evin,
    hneckv, hrρ₀, hsp⟩ := exists_slid_sphere m i L hwI hw1 hw2 hcv hvreg Φ hΦt hsrcS hΦsymm S
      (fun _ => rfl) hSv F' hF' hF'0 hF'c Θ₀ D₁ hΘΔ φ R τ θ₀ G₁ (fun θ => (hqdv θ).2) hr hK4
      hrρ hρ₀b hfix hdsc hneck hbelt
  let Hm : HandleSphere (q + 3) → HandleSphere (q + 3) := capMap φ R τ θ₀ (K / r)
  have hKr : 0 < K / r := div_pos (lt_of_lt_of_le four_pos hK4) hr
  have hHm : ∀ θ ∈ σ.target, ContMDiffAt (𝓡 (q + 2)) (𝓡 (q + 2)) ∞ Hm θ := fun θ hθ =>
    contMDiffAt_capMap φ R τ θ₀ (K / r) hθ
  have hF' : Continuous (m.level.incl ∘ S') := hIVc.comp hS'c
  have hFG : Continuous (m.level.incl ∘ G₁) := hIVc.comp hG₁c
  have havoid := avoid_chart_ball θ₀ sp hθ₀neg hr
    (fun h => (hrρ₀ sp (image_mono ball_subset_closedBall h)).2 rfl)
  have hτR := hτP hIMc
  have hloopQ := loopClass_slid m (i := i) (j := j) (w := w) L hvreg S hSv Θ₀ hdiscs G μ hG₁c φ R τ
    (fun θ => (hqdv θ).2) θ₀ (r := r) (K := K) hr D₁ (hD₁fix _ (Or.inr hnnΔ)) hD₁z₀ hΘΔ (U := U)
    htriv
    τU hτU F F' hF0 hD₁v (fun t => hFfix t _ (Or.inr hnnΔ)) τp hτp hdomF S' hS'c
    (fun θ => (hS'Φ θ).2) hS'out hhalf havoid hloop hsp seg (fun _ => rfl) hgc hq₂ δ₀ (κ sp)
    (fun _ => rfl) Hp μ₀ lam0 (fun _ => rfl) κ₁ (fun _ => rfl) hIMc hτR
  have hdH := crossingDerivative_slid m (S' := S') (T := σ.target)
    (fun θ => (hGemb μ).isImmersion.contMDiff.mdifferentiableAt (by simp)) hHm
  have hHmdet : ∀ θ ∈ σ.target, sphereDet Hm θ ≠ 0 := fun θ hθ =>
    sphereDet_capMap_ne_zero φ R τ θ₀ hKr.ne' hθ
  have hS'tr : ∀ b, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
      (EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) S' (m.belt b) :=
    isTransverse_slid m i θ₀ hμtr.1 hHmdet hdH hS'evin hS'evout hneckv
  have hvw : m.value ≤ w := by
    rw [hv]
    linarith only [hw1]
  have hleftlow : ∀ p, f p ≤ w → ξ.leftHandSet p = η.leftHandSet p := fun p hp =>
    leftHandSet_eq_of_eqOn ξ η heqlo hp
  have hrightlow : ∀ p z, f z ≤ w → (z ∈ ξ.rightHandSet p ↔ z ∈ η.rightHandSet p) :=
    fun p z hz => mem_rightHandSet_iff_of_eqOn ξ η heqlo hz
  have hpi : m.high i ∈ f.criticalPoints := (hhighm i).1
  obtain ⟨hLη, hrangeS'⟩ := leftHandSet_slid m i hord η L hv hw1 hw2 hval hfi hwreg hvreg Φ
    hΦs hΦt hΦv hΦsymm S (fun _ => rfl) hSval F' G2 hG2F hηleft heqlo S' hS'src
    (fun θ => (hS'Φ θ).1)
  have hord' : η.IsOrdered := isOrdered_slid m i hord η hηidx L hv hw1 hww' hw'34 hval hfi
    hleftlow hrightlow heqhi S F' hdomF hLη
  have hbelow : ∀ (ζ : f.GradientLikeField), (∀ l, ζ.criticalOfIndex l = ξ.criticalOfIndex l) →
      ζ.IsOrdered → ∀ a, ∀ p ∈ f.criticalPoints, Rearrange.Link ζ p (m.high a) →
        f p < m.value := fun ζ hζ ho a p hp h => link_value_lt m i hv hval ζ hζ ho a p hp h
  have hleft : ∀ a, a ≠ i → ξ.leftHandSet (m.high a) = η.leftHandSet (m.high a) := fun a ha =>
    hleftlow _ (by rw [hfa a ha]; exact hw1.le)
  have hbeltR : ∀ b, m.level.incl ⁻¹' ξ.rightHandSet (m.low b) =
      m.level.incl ⁻¹' η.rightHandSet (m.low b) := fun b =>
    Set.ext fun y' => hrightlow _ _ (by rw [hIV]; exact hvw)
  have hentry : ∀ b, m.entryWith S' hS'c (m.orient i)
      ((m.arc i).cast rfl (congrArg m.level.incl hsp)) b = m.entry i b + m.entry j b := fun b => by
    rw [← hμtr.2 Hp (fun _ => rfl) hG₁c b]
    exact entry_slide m b φ R τ θ₀ θN hFneg S' G₁ hS'emb hS'int (hS'tr b) hS'c hG₁c hsp Hp hr
      hk₁0 hK hKr hsgn W hWN
      (fun θ h b p e => (hbelt _).1 (hGW θ h) b ⟨p, e.symm⟩) hR hk₁W hS'evin hS'evout
      hS'out hneckv (fun θ hθ => (hrρ₀ θ hθ).1) havoid (fun θ hθ p' hev => hdH θ hθ b p' hev) hloopQ
  obtain ⟨m', h1, h2, h3, h4, h5⟩ := exists_slid_marking m hij η hηidx
    (hbelow ξ (fun _ => rfl) hord) (hbelow η hηidx hord') S' hS'c hS'emb hrangeS' hS'int hS'tr hsp
    hleft hbeltR hentry (fun ei ej hei hej => by
    refine exists_slide_coreMap_of_pushOff m η (i := i) (j := j) D (by rw [hv]; linarith only [hD])
      (by rw [← hwdef]; linarith only [hw2]) (w := w) (w' := w') hwdef hww' hw'1
      (fun p hp h => by rcases hcv p hp with e' | e' | e' | e' <;> linarith only [e', h.1, h.2, hw1, hw'34])
      hwreg hvreg (by rw [hfi]; exact hw'34) (hbelow ξ (fun _ => rfl) hord j) he (ε := ε) hρ0
      hρr5 hρε10 (fun z' hz' u' hu' => ?_) φ R τ G y μ hGs.continuous hG0 hyc hy0 hρe hyμs hGpt
      L G2 hG20 τr hτr hτr0 hτr1 htr heqlo heqhi (hηleft (m.high i) hpi (by rw [hfi]; linarith only [hw2]))
      S hSemb.isEmbedding.continuous (fun θ => hSval θ) F' hG2F hdomF S' hS'c
      (fun θ => (hS'Φ θ).2) hsp θ₀ hr hr4 hK4 γs hγs hγs0 hγs1 Ps hPsc hPst hPsid hPsz hPsb Θ₀
      hΘ₀src fb hfb1 hfib0 hΘ₀v D₁ D₁.continuous Φ₀ (Y := Y) (U := U)
      (fun z' hz' => hz'.1) hUY hD₁Y (fun z' hz' => hD₁fix z' (Or.inl hz')) hΦ₀U
      (fun z' hz' => hΦ₀d z' hz') (fun z' hz' => hΘΔ z' hz') hdiscs
      (fun a ha l => (hsrcS' a ha).2.2.2 l) hfixS
      (fun h => (hrρ₀ sp (image_mono ball_subset_closedBall h)).2 rfl) hsgn hS'in hG₁c Hp
      (fun _ => rfl) hloopQ ei ej hei hej
    · have hd : dist z' 0 < ε := by rwa [dist_zero_right]
      exact ((hεP hd).1 u' (mem_sphere_zero_iff_norm.2 hu')).1)
  exact ⟨η, m', hηidx, hord', h1, h2, h3, h4, h5⟩

end Novikov.SmoothCobordism.HandleSlide
