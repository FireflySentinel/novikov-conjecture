module

public import Novikov.SmoothCobordism.HandleSlide.SlideData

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

theorem isSliceAt_disc_image {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (Θ₀ : PartialDiffeomorph 𝓘(ℝ, SphereSum.Model (q + 2) (s + 2)) 𝓘(ℝ, E)
      (SphereSum.Model (q + 2) (s + 2)) M ∞)
    (hdiscs : disc (q + 2) (s + 2) ⊆ Θ₀.source) {Y : Set M} (hYo : IsOpen Y) (Sd : Set Y)
    (hSd : Sd = {z | z.1 ∈ Θ₀ '' disc (q + 2) (s + 2)}) : ∀ z ∈ Sd, IsSliceAt Sd z := by
  subst hSd
  set Sd : Set Y := {z | z.1 ∈ Θ₀ '' disc (q + 2) (s + 2)} with hSd
  rintro z ⟨q₀, hq₀, hqz⟩ N hN
  have hNm : Subtype.val '' N ∈ 𝓝 z.1 := hYo.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hN
  have hpre : Θ₀.source ∩ Θ₀ ⁻¹' (Subtype.val '' N) ∈ 𝓝 q₀ := by
    refine inter_mem (Θ₀.open_source.mem_nhds (hdiscs hq₀)) ?_
    refine (Θ₀.contMDiffOn_toFun.continuousOn.continuousAt
      (Θ₀.open_source.mem_nhds (hdiscs hq₀))).preimage_mem_nhds ?_
    rw [hqz]
    exact hNm
  obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhds_iff.1 hpre
  set B := ball q₀ δ' with hB
  have hBs : B ⊆ Θ₀.source := fun b hb => (hball hb).1
  have hinjB : InjOn Θ₀ B := Θ₀.toPartialEquiv.injOn.mono hBs
  have hBo : IsOpen (Θ₀ '' B) :=
    Θ₀.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball hBs
  have hBY : Θ₀ '' B ⊆ Y := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, -, ha⟩ := (hball hb).2
    rw [← ha]
    exact a.2
  set U' : Set Y := Subtype.val ⁻¹' (Θ₀ '' B) with hU'
  have hemb : IsEmbedding (Subtype.val : Y → M) :=
    IsEmbedding.subtypeVal
  have himg : Subtype.val '' U' = Θ₀ '' B := by
    rw [hU', image_preimage_eq_of_subset]
    rw [Subtype.range_coe]
    exact hBY
  have hbij : IsSimplyConnected (Θ₀ '' B) := by
    have hBsc : IsSimplyConnected B :=
      isSimplyConnected_of_convex (convex_ball _ _) (nonempty_ball.2 hδ')
    have hc' : Continuous fun b : B => Θ₀ b.1 :=
      Θ₀.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val fun b => hBs b.2
    have hce : IsEmbedding fun b : B => Θ₀ b.1 := by
      have h₁ : IsOpenEmbedding fun b : B => Θ₀ b.1 := by
        refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc'
          (fun a b h => Subtype.ext (hinjB a.2 b.2 h)) fun O hO => ?_
        have hO' : IsOpen (Subtype.val '' O) := isOpen_ball.isOpenMap_subtype_val O hO
        have h₂ := Θ₀.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO'
          ((Subtype.coe_image_subset _ _).trans hBs)
        rw [image_image] at h₂
        exact h₂
      exact h₁.isEmbedding
    have hr : range (fun b : B => Θ₀ b.1) = Θ₀ '' B := by
      rw [image_eq_range]
    have h₃ : IsSimplyConnected (univ : Set B) :=
      IsEmbedding.subtypeVal.isSimplyConnected_image.1 (by rwa [image_univ, Subtype.range_coe])
    have h₄ := hce.isSimplyConnected_image.2 h₃
    rwa [image_univ, hr] at h₄
  refine ⟨U', hBo.preimage continuous_subtype_val, ?_, ?_, ?_, ?_⟩
  · exact ⟨q₀, mem_ball_self hδ', hqz⟩
  · intro a ha
    obtain ⟨b, hb, hba⟩ := ha
    obtain ⟨a', ha', haa⟩ := (hball hb).2
    have : a' = a := Subtype.ext (haa.trans hba)
    exact this ▸ ha'
  · exact hemb.isSimplyConnected_image.1 (himg.symm ▸ hbij)
  · have hdiff : Subtype.val '' (U' \ Sd) = Θ₀ '' (B \ disc (q + 2) (s + 2)) := by
      ext a
      constructor
      · rintro ⟨u, ⟨⟨b, hb, hbu⟩, hu⟩, rfl⟩
        exact ⟨b, ⟨hb, fun h => hu ⟨b, h, hbu⟩⟩, hbu⟩
      · rintro ⟨b, ⟨hb, hbd⟩, rfl⟩
        refine ⟨⟨Θ₀ b, hBY ⟨b, hb, rfl⟩⟩, ⟨⟨b, hb, rfl⟩, ?_⟩, rfl⟩
        rintro ⟨b', hb', h⟩
        exact hbd (Θ₀.toPartialEquiv.injOn (hdiscs hb') (hBs hb) h ▸ hb')
    have hpc : IsPathConnected (Θ₀ '' (B \ disc (q + 2) (s + 2))) :=
      (isPathConnected_ball_diff_disc (by omega) hq₀.1 hδ' fun a ha => ha.1).image'
        (Θ₀.contMDiffOn_toFun.continuousOn.mono (sdiff_subset.trans hBs))
    rw [← hdiff] at hpc
    exact hemb.isInducing.isPathConnected_iff.2 hpc

theorem crossingDerivative_slid (m : Marking ξ q s α β x)
    {S' G₁ : HandleSphere (q + 3) → m.level.manifold}
    {Hm : HandleSphere (q + 3) → HandleSphere (q + 3)} {T : Set (HandleSphere (q + 3))}
    (hG : ∀ θ, MDifferentiableAt (𝓡 (q + 2)) (manifoldModel (k + 1)) G₁ θ)
    (hHm : ∀ θ ∈ T, ContMDiffAt (𝓡 (q + 2)) (𝓡 (q + 2)) ∞ Hm θ) :
    ∀ θ ∈ T, ∀ (b : Fin β) (p' : HandleSphere (s + 4)),
      S' =ᶠ[𝓝 θ] G₁ ∘ Hm →
      crossingDerivative (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
          (manifoldModel (k + 1)) S' (m.belt b) θ p' =
        (crossingDerivative (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
          (manifoldModel (k + 1)) G₁ (m.belt b) (Hm θ) p').comp
          (ContinuousLinearMap.prodMap (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ]
            EuclideanSpace ℝ (Fin (q + 2)) from mfderiv (𝓡 (q + 2)) (𝓡 (q + 2)) Hm θ)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (s + 3))))) := by
  intro θ hθ b p' hev
  have h₁ := mfderiv_comp θ (I' := 𝓡 (q + 2)) (g := G₁) (f := Hm) (hG _)
    ((hHm θ hθ).mdifferentiableAt (by simp))
  have h₂ := hev.mfderiv_eq (I := 𝓡 (q + 2)) (I' := manifoldModel (k + 1))
  refine ContinuousLinearMap.ext fun uv => ?_
  change (show Fin (k + 1) → ℝ from mfderiv (𝓡 (q + 2)) (manifoldModel (k + 1)) S' θ uv.1) + _ =
    (show Fin (k + 1) → ℝ from mfderiv (𝓡 (q + 2)) (manifoldModel (k + 1)) G₁ (Hm θ)
      (mfderiv (𝓡 (q + 2)) (𝓡 (q + 2)) Hm θ uv.1)) + _
  congr 1
  exact DFunLike.congr_fun (h₂.trans h₁) uv.1

theorem isTransverse_slid (m : Marking ξ q s α β x) (i : Fin α)
    {S' G₁ : HandleSphere (q + 3) → m.level.manifold}
    {Hm : HandleSphere (q + 3) → HandleSphere (q + 3)} (θ₀ : HandleSphere (q + 3)) {r : ℝ}
    (hμtr : ∀ b, IsTransverse (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
      (manifoldModel (k + 1)) G₁ (m.belt b))
    (hdet : ∀ θ ∈ (chartShift θ₀).target, sphereDet Hm θ ≠ 0)
    (hdH : ∀ θ ∈ (chartShift θ₀).target, ∀ (b : Fin β) (p' : HandleSphere (s + 4)),
      S' =ᶠ[𝓝 θ] G₁ ∘ Hm →
      crossingDerivative (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
          (manifoldModel (k + 1)) S' (m.belt b) θ p' =
        (crossingDerivative (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
          (manifoldModel (k + 1)) G₁ (m.belt b) (Hm θ) p').comp
          (ContinuousLinearMap.prodMap (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ]
            EuclideanSpace ℝ (Fin (q + 2)) from mfderiv (𝓡 (q + 2)) (𝓡 (q + 2)) Hm θ)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (s + 3))))))
    (hS'evin : ∀ θ ∈ chartShift θ₀ '' ball 0 (r / 2), S' =ᶠ[𝓝 θ] G₁ ∘ Hm)
    (hS'evout : ∀ θ ∉ chartShift θ₀ '' closedBall 0 r, S' =ᶠ[𝓝 θ] m.sphere i)
    (hneckv : ∀ θ ∈ chartShift θ₀ '' closedBall 0 r, θ ∉ chartShift θ₀ '' ball 0 (r / 2) →
      ∀ b, S' θ ∉ range (m.belt b)) :
    ∀ b, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
      (EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) S' (m.belt b) := by
  let σ := chartShift θ₀
  have hHmdet : ∀ θ ∈ σ.target, sphereDet Hm θ ≠ 0 := hdet
  have hballsrc : ∀ ε' : ℝ, σ '' closedBall 0 ε' ⊆ σ.target := fun ε' => by
    rintro _ ⟨z, -, rfl⟩
    exact σ.map_source' (mem_univ z)
  intro b θ p' h
  by_cases h1 : θ ∈ σ '' ball 0 (r / 2)
  · have hθ : θ ∈ σ.target := hballsrc (r / 2) (image_mono ball_subset_closedBall h1)
    have hev := hS'evin θ h1
    have h' : G₁ (Hm θ) = m.belt b p' := hev.self_of_nhds.symm.trans h
    intro w₀
    obtain ⟨uv, huv⟩ := hμtr b (Hm θ) p' h' w₀
    have hsurj : Surjective (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin (q + 2)) from mfderiv (𝓡 (q + 2)) (𝓡 (q + 2)) Hm θ) :=
      (LinearEquiv.ofIsUnitDet (M := EuclideanSpace ℝ (Fin (q + 2)))
        (f := (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ]
          EuclideanSpace ℝ (Fin (q + 2)) from mfderiv (𝓡 (q + 2)) (𝓡 (q + 2)) Hm θ).toLinearMap)
        (v := (EuclideanSpace.basisFun (Fin (q + 2)) ℝ).toBasis)
        (v' := (EuclideanSpace.basisFun (Fin (q + 2)) ℝ).toBasis)
        (by
          rw [LinearMap.det_toMatrix]
          exact isUnit_iff_ne_zero.2 (hHmdet θ hθ))).surjective
    obtain ⟨u', hu'⟩ := hsurj uv.1
    refine ⟨(u', uv.2), ?_⟩
    rw [hdH θ hθ b p' hev]
    change crossingDerivative _ _ _ G₁ (m.belt b) (Hm θ) p'
      ((show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) from
        mfderiv (𝓡 (q + 2)) (𝓡 (q + 2)) Hm θ) u', uv.2) = w₀
    rw [hu']
    exact huv
  by_cases h2 : θ ∈ σ '' closedBall 0 r
  · exact absurd ⟨p', h.symm⟩ (hneckv θ h2 h1 b)
  have hev := hS'evout θ h2
  have e' : crossingDerivative (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
        (manifoldModel (k + 1)) S' (m.belt b) θ p' =
      crossingDerivative (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
        (manifoldModel (k + 1)) (m.sphere i) (m.belt b) θ p' := by
    unfold crossingDerivative
    rw [hev.mfderiv_eq]
    rfl
  rw [e']
  exact m.isTransverse i b θ p' (hev.self_of_nhds.symm.trans h)

theorem leftHandSet_slid (m : Marking ξ q s α β x) (i : Fin α) (hord : ξ.IsOrdered)
    (η : f.GradientLikeField) {w : ℝ} (L : f.Level w) [Nonempty L.manifold]
    (hv : m.value = 1 / 4) (hw1 : 1 / 2 < w) (hw2 : w < 5 / 8)
    (hval : ∀ p ∈ f.criticalPoints, p ∈ ξ.criticalOfIndex (q + 2) ∧ f p = 1 / 8 ∨
      p ∈ ξ.criticalOfIndex (q + 3) ∧ p ≠ m.high i ∧ f p = 1 / 2 ∨
      p = m.high i ∧ f p = 3 / 4 ∨
      (∃ l, q + 4 ≤ l ∧ p ∈ ξ.criticalOfIndex l) ∧ 3 / 4 < f p)
    (hfi : f (m.high i) = 3 / 4)
    (hwreg : ∀ p ∈ f.criticalPoints, f p ≠ w) (hvreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value)
    (Φ : PartialDiffeomorph (manifoldModel (k + 1)) (manifoldModel (k + 1)) m.level.manifold
      L.manifold ∞)
    (hΦs : Φ.source = m.level.incl ⁻¹' Level.hitSet ξ w)
    (hΦt : Φ.target = L.incl ⁻¹' Level.hitSet ξ m.value)
    (hΦv : ∀ y ∈ Φ.source, L.incl (Φ y) = Level.hitPoint ξ w (m.level.incl y))
    (hΦsymm : ∀ z ∈ Φ.target, Φ.invFun z ∈ Φ.source ∧ Φ (Φ.invFun z) = z ∧
      m.level.incl (Φ.invFun z) = Level.hitPoint ξ m.value (L.incl z))
    (S : HandleSphere (q + 3) → ManifoldInterior (manifoldModel (k + 1)) L.manifold)
    (hSΦ : ∀ θ, (S θ).val = Φ (m.sphere i θ))
    (hSval : ∀ θ, L.incl (S θ).val = Level.hitPoint ξ w (m.level.incl (m.sphere i θ)))
    (F' : Isotopy (ManifoldInterior (manifoldModel (k + 1)) L.manifold)
      (ManifoldInterior (manifoldModel (k + 1)) L.manifold))
    (G2 : Isotopy L.manifold L.manifold)
    (hG2F : ∀ (t : unitInterval) (z : ManifoldInterior (manifoldModel (k + 1)) L.manifold),
      G2.slice t z.val = (F'.slice t z).val)
    (hηleft : ∀ p ∈ f.criticalPoints, w < f p →
      L.incl ⁻¹' η.leftHandSet p = G2.slice 1 '' (L.incl ⁻¹' ξ.leftHandSet p))
    (heqlo : ∀ z, f z ≤ w → ξ.toFun z = η.toFun z)
    (S' : HandleSphere (q + 3) → m.level.manifold) (hS'src : ∀ θ, S' θ ∈ Φ.source)
    (hS'Φ : ∀ θ, Φ (S' θ) = (F'.slice 1 (S θ)).val) :
    (∀ z : L.manifold, L.incl z ∈ η.leftHandSet (m.high i) ↔
      ∃ θ, z = (F'.slice 1 (S θ)).val) ∧
      range S' = m.level.incl ⁻¹' η.leftHandSet (m.high i) := by
  have hhighm : ∀ a, m.high a ∈ ξ.criticalOfIndex (q + 3) := fun a =>
    m.range_high ▸ mem_range_self a
  have hpi : m.high i ∈ f.criticalPoints := (hhighm i).1
  have noconn : ∀ (p p' : c.total) (l l' : ℕ), p ≠ p' → p ∈ ξ.criticalOfIndex l →
      p' ∈ ξ.criticalOfIndex l' → l' ≤ l → ∀ z, z ∈ ξ.rightHandSet p → z ∉ ξ.leftHandSet p' := by
    intro p p' l l' hne hp hp' hle z hz hz'
    exact absurd (hord l l' p p' hp hp' hne ⟨z, hz, hz'⟩) (not_lt.2 hle)
  have hwI : w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hvI : m.value ∈ Ioo (0 : ℝ) 1 := ⟨m.value_pos, m.value_lt_one⟩
  have hvw : m.value ≤ w := by
    rw [hv]
    linarith
  have hIV : ∀ y, f (m.level.incl y) = m.value := fun y => by
    have h : m.level.incl y ∈ f.toFun ⁻¹' {m.value} := m.level.range_eq ▸ mem_range_self y
    exact h
  have hIL : ∀ z, f (L.incl z) = w := fun z => by
    have h : L.incl z ∈ f.toFun ⁻¹' {w} := L.range_eq ▸ mem_range_self z
    exact h
  have hsphL : ∀ a y, m.level.incl (m.sphere a y) ∈ ξ.leftHandSet (m.high a) := by
    intro a y
    have h : m.sphere a y ∈ range (m.sphere a) := mem_range_self y
    rwa [m.range_sphere] at h
  have hΦmem : ∀ y, m.level.incl y ∈ Level.hitSet ξ w → y ∈ Φ.source := fun y hy => by
    rw [hΦs]
    exact hy
  let IM : ManifoldInterior (manifoldModel (k + 1)) L.manifold → c.total :=
    fun z => L.incl z.val
  have hLleft : ∀ z : L.manifold, L.incl z ∈ ξ.leftHandSet (m.high i) ↔ ∃ θ, z = (S θ).val := by
    intro z
    constructor
    · intro hz
      have hzd : L.incl z ∈ levelDomain ξ m.value := by
        by_contra h
        obtain ⟨p, hp, h₁, h₂, h₃⟩ := (notMem_levelDomain_iff_right (ξ := ξ) hvreg hvI hwreg hwI
          (by rw [hv]; linarith) (hIL z)).1 h
        rw [hv] at h₁
        have hp2 : f p = 1 / 2 ∧ p ∈ ξ.criticalOfIndex (q + 3) := by
          rcases hval p hp with ⟨-, e'⟩ | ⟨e₁, -, e'⟩ | ⟨-, e'⟩ | ⟨-, e'⟩
          · linarith
          · exact ⟨e', e₁⟩
          · linarith
          · linarith
        have hne : p ≠ m.high i := fun e' => by
          rw [e', hfi] at hp2
          norm_num at hp2
        exact noconn p (m.high i) (q + 3) (q + 3) hne hp2.2 (hhighm i) le_rfl _ h₃ hz
      have hzt : z ∈ Φ.target := by
        rw [hΦt]
        exact ⟨hzd.1, notMem_criticalPoints_of_mem_levelDomain hvreg hzd, hzd.2⟩
      obtain ⟨h₁, h₂, h₃⟩ := hΦsymm z hzt
      have hy : Φ.invFun z ∈ range (m.sphere i) := by
        rw [m.range_sphere]
        change m.level.incl (Φ.invFun z) ∈ ξ.leftHandSet (m.high i)
        rw [h₃]
        exact (LevelGroup.flow_mem_leftHandSet_iff ξ hzd.1 hpi _).2 hz
      obtain ⟨θ, hθ⟩ := hy
      refine ⟨θ, ?_⟩
      rw [hSΦ, hθ, h₂]
    · rintro ⟨θ, rfl⟩
      have h := hsphL i θ
      have h01 : f (m.level.incl (m.sphere i θ)) ∈ Ioo (0 : ℝ) 1 := (hIV _).symm ▸ hvI
      change L.incl (S θ).val ∈ _
      rw [hSval]
      exact (LevelGroup.flow_mem_leftHandSet_iff ξ h01 hpi _).2 h
  have hLη : ∀ z : L.manifold, L.incl z ∈ η.leftHandSet (m.high i) ↔
      ∃ θ, z = (F'.slice 1 (S θ)).val := by
    intro z
    have h := Set.ext_iff.1 (hηleft (m.high i) hpi (by rw [hfi]; linarith)) z
    change L.incl z ∈ η.leftHandSet (m.high i) ↔ _ at h
    rw [h]
    constructor
    · rintro ⟨z', hz', rfl⟩
      obtain ⟨θ, rfl⟩ := (hLleft z').1 hz'
      exact ⟨θ, hG2F 1 (S θ)⟩
    · rintro ⟨θ, rfl⟩
      exact ⟨(S θ).val, (hLleft _).2 ⟨θ, rfl⟩, hG2F 1 (S θ)⟩
  have hrangeS' : range S' = m.level.incl ⁻¹' η.leftHandSet (m.high i) := by
    ext y'
    change y' ∈ range S' ↔ m.level.incl y' ∈ η.leftHandSet (m.high i)
    have h01 : f (m.level.incl y') ∈ Ioo (0 : ℝ) 1 := (hIV _).symm ▸ hvI
    have hmono : ∀ (ζ : f.GradientLikeField), StrictMono fun t => f (flow ζ t (m.level.incl y')) :=
      fun ζ => strictMono_value_flow ζ h01 fun h => hvreg _ h (hIV _)
    have hiff : y' ∈ Φ.source → (L.incl (Φ y') ∈ η.leftHandSet (m.high i) ↔
        m.level.incl y' ∈ η.leftHandSet (m.high i)) := by
      intro hy'
      have hh : m.level.incl y' ∈ Level.hitSet ξ w := by
        rw [hΦs] at hy'
        exact hy'
      obtain ⟨T, hT⟩ := hh.2.2
      have hT0 : 0 ≤ T := by
        by_contra hc'
        have h₁ := hmono ξ (not_le.1 hc')
        change f (flow ξ T (m.level.incl y')) < f (flow ξ 0 (m.level.incl y')) at h₁
        rw [hT, flow_zero, hIV] at h₁
        linarith
      have e₁ : L.incl (Φ y') = flow ξ T (m.level.incl y') := by
        rw [hΦv _ hy']
        change flow ξ (Level.hitTime ξ w (m.level.incl y')) (m.level.incl y') = _
        rw [Level.hitTime_eq hh hT]
      have e₂ : flow ξ T (m.level.incl y') = flow η T (m.level.incl y') := by
        refine flow_congr η ξ hT0 fun t ht => (heqlo _ ?_).symm
        have h₁ := (hmono ξ).monotone ht.2
        change f (flow ξ t (m.level.incl y')) ≤ f (flow ξ T (m.level.incl y')) at h₁
        rw [hT] at h₁
        exact h₁
      rw [e₁, e₂]
      exact LevelGroup.flow_mem_leftHandSet_iff η h01 hpi _
    have hsrc' : m.level.incl y' ∈ η.leftHandSet (m.high i) → y' ∈ Φ.source := by
      intro hy'
      refine hΦmem _ ⟨h01, fun h => hvreg _ h (hIV _), ?_⟩
      have hlim : Tendsto (fun t => f (flow η t (m.level.incl y'))) atTop (𝓝 (3 / 4)) :=
        hfi ▸ (f.contMDiff.continuous.tendsto _).comp
          ((mem_leftHandSet_iff η h01 hpi).1 hy')
      obtain ⟨T, hT, hT0⟩ := ((hlim.eventually (lt_mem_nhds (show w < 3 / 4 by linarith))).and
        (eventually_ge_atTop (0 : ℝ))).exists
      have hcont : Continuous fun t => f (flow η t (m.level.incl y')) :=
        f.contMDiff.continuous.comp
          ((continuous_flow η).comp (continuous_id.prodMk continuous_const))
      have h0 : f (flow η 0 (m.level.incl y')) ≤ w := by
        rw [flow_zero, hIV]
        exact hvw
      obtain ⟨t, ht, htw⟩ := intermediate_value_Icc hT0 hcont.continuousOn ⟨h0, hT.le⟩
      have e₂ : flow η t (m.level.incl y') = flow ξ t (m.level.incl y') := by
        refine flow_congr ξ η ht.1 fun t' ht' => heqlo _ ?_
        have h₁ := (hmono η).monotone ht'.2
        change f (flow η t' (m.level.incl y')) ≤ f (flow η t (m.level.incl y')) at h₁
        have htw' : f (flow η t (m.level.incl y')) = w := htw
        rw [htw'] at h₁
        exact h₁
      have htw' : f (flow η t (m.level.incl y')) = w := htw
      exact ⟨t, e₂ ▸ htw'⟩
    constructor
    · rintro ⟨θ, rfl⟩
      refine (hiff (hS'src θ)).1 ?_
      rw [hS'Φ θ]
      exact (hLη _).2 ⟨θ, rfl⟩
    · intro hy'
      have h₁ := hsrc' hy'
      obtain ⟨θ, hθ⟩ := (hLη _).1 ((hiff h₁).2 hy')
      refine ⟨θ, Φ.toPartialEquiv.injOn (hS'src θ) h₁ ?_⟩
      exact (hS'Φ θ).trans hθ.symm
  exact ⟨hLη, hrangeS'⟩

theorem isOrdered_slid (m : Marking ξ q s α β x) (i : Fin α) (hord : ξ.IsOrdered)
    (η : f.GradientLikeField) (hηidx : ∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l)
    {w w' : ℝ} (L : f.Level w) [Nonempty L.manifold] (hv : m.value = 1 / 4)
    (hw1 : 1 / 2 < w) (hww' : w < w') (hw'34 : w' < 3 / 4)
    (hval : ∀ p ∈ f.criticalPoints, p ∈ ξ.criticalOfIndex (q + 2) ∧ f p = 1 / 8 ∨
      p ∈ ξ.criticalOfIndex (q + 3) ∧ p ≠ m.high i ∧ f p = 1 / 2 ∨
      p = m.high i ∧ f p = 3 / 4 ∨
      (∃ l, q + 4 ≤ l ∧ p ∈ ξ.criticalOfIndex l) ∧ 3 / 4 < f p)
    (hfi : f (m.high i) = 3 / 4)
    (hleftlow : ∀ p, f p ≤ w → ξ.leftHandSet p = η.leftHandSet p)
    (hrightlow : ∀ p z, f z ≤ w → (z ∈ ξ.rightHandSet p ↔ z ∈ η.rightHandSet p))
    (heqhi : ∀ z, w' ≤ f z → ξ.toFun z = η.toFun z)
    (S : HandleSphere (q + 3) → ManifoldInterior (manifoldModel (k + 1)) L.manifold)
    (F' : Isotopy (ManifoldInterior (manifoldModel (k + 1)) L.manifold)
      (ManifoldInterior (manifoldModel (k + 1)) L.manifold))
    (hdomF : ∀ θ, L.incl (F'.slice 1 (S θ)).val ∈ levelDomain ξ m.value)
    (hLη : ∀ z : L.manifold, L.incl z ∈ η.leftHandSet (m.high i) ↔
      ∃ θ, z = (F'.slice 1 (S θ)).val) :
    η.IsOrdered := by
  have hhighm : ∀ a, m.high a ∈ ξ.criticalOfIndex (q + 3) := fun a =>
    m.range_high ▸ mem_range_self a
  have hpi : m.high i ∈ f.criticalPoints := (hhighm i).1
  have huniq : ∀ (p : c.total) (l l' : ℕ), p ∈ ξ.criticalOfIndex l →
      p ∈ ξ.criticalOfIndex l' → l = l' := by
    rintro p l l' ⟨_, h⟩ ⟨_, h'⟩
    exact h.symm.trans h'
  intro l l' p p' hp hp' hne ⟨z, hz, hz'⟩
  rw [hηidx] at hp hp'
  by_cases h1 : f p' ≤ w
  · have hzw : f z ≤ w := (apply_le_of_mem_leftHandSet' η hz').trans h1
    rw [← hleftlow p' h1] at hz'
    rw [← hrightlow p z hzw] at hz
    exact hord l l' p p' hp hp' hne ⟨z, hz, hz'⟩
  by_cases h2 : w' ≤ f p
  · have hzw : w' ≤ f z := h2.trans (le_apply_of_mem_rightHandSet' η hz)
    exact hord l l' p p' hp hp' hne ⟨z, rightHandSet_of_eqOn_above η ξ
      (fun y' hy' => (heqhi y' hy').symm) h2 hz,
      leftHandSet_of_eqOn_above η ξ (fun y' hy' => (heqhi y' hy').symm) hzw hz'⟩
  have hp'w : w < f p' := not_le.1 h1
  have hpw : f p < w' := not_le.1 h2
  have hl' : p' = m.high i ∧ l' = q + 3 ∨ q + 4 ≤ l' := by
    rcases hval p' hp'.1 with ⟨-, e'⟩ | ⟨-, -, e'⟩ | ⟨e', -⟩ | ⟨⟨l₁, hl₁, e'⟩, -⟩
    · linarith
    · linarith
    · exact Or.inl ⟨e', huniq _ _ _ hp' (e' ▸ hhighm i)⟩
    · exact Or.inr (huniq _ _ _ e' hp' ▸ hl₁)
  rcases hval p hp.1 with ⟨hpl, -⟩ | ⟨hp3, -, hp12⟩ | ⟨-, hp34⟩ | ⟨-, hp34⟩
  rotate_left
  rotate_left
  · linarith
  · linarith
  · have := huniq _ _ _ hp hpl
    rcases hl' with ⟨-, h⟩ | h <;> omega
  have hl : l = q + 3 := huniq _ _ _ hp hp3
  rcases hl' with ⟨rfl, -⟩ | h
  swap
  · omega
  exfalso
  have hzp : f p ≤ f z := le_apply_of_mem_rightHandSet' η hz
  have hzp' : f z ≤ f (m.high i) := apply_le_of_mem_leftHandSet' η hz'
  have hz01 : f z ∈ Ioo (0 : ℝ) 1 := by
    rw [hp12] at hzp
    rw [hfi] at hzp'
    exact ⟨by linarith, by linarith⟩
  have hbot : Tendsto (fun t => f (flow η t z)) atBot (𝓝 (f p)) :=
    (f.contMDiff.continuous.tendsto _).comp ((mem_rightHandSet_iff η hz01 hp.1).1 hz)
  have htop : Tendsto (fun t => f (flow η t z)) atTop (𝓝 (f (m.high i))) :=
    (f.contMDiff.continuous.tendsto _).comp ((mem_leftHandSet_iff η hz01 hpi).1 hz')
  rw [hp12] at hbot
  rw [hfi] at htop
  obtain ⟨t₁, ht₁⟩ := (hbot.eventually (gt_mem_nhds (show 1 / 2 < w from hw1))).exists
  obtain ⟨t₂, ht₂⟩ := (htop.eventually (lt_mem_nhds (show w < 3 / 4 by linarith))).exists
  have hcont : Continuous fun t => f (flow η t z) :=
    f.contMDiff.continuous.comp ((continuous_flow η).comp (continuous_id.prodMk continuous_const))
  obtain ⟨t, ht⟩ : ∃ t, f (flow η t z) = w :=
    mem_range_of_exists_le_of_exists_ge hcont ⟨t₁, ht₁.le⟩ ⟨t₂, ht₂.le⟩
  have hzr : flow η t z ∈ η.rightHandSet p :=
    (Slide.flow_mem_rightHandSet_iff hz01 hp.1 t).2 hz
  have hzl : flow η t z ∈ η.leftHandSet (m.high i) :=
    (LevelGroup.flow_mem_leftHandSet_iff η hz01 hpi t).2 hz'
  obtain ⟨y₂, hy₂⟩ : flow η t z ∈ range L.incl := by
    rw [L.range_eq]
    exact ht
  rw [← hy₂] at hzl
  obtain ⟨θ, hθ⟩ := (hLη _).1 hzl
  have hd := hdomF θ
  change L.incl (F'.slice 1 (S θ)).val ∈ _ at hd
  rw [← hθ, hy₂] at hd
  rw [← hrightlow p _ ht.le] at hzr
  obtain ⟨t', ht'⟩ := hd.2
  have h₁ := le_apply_of_mem_rightHandSet' ξ
    ((Slide.flow_mem_rightHandSet_iff hd.1 hp.1 t').2 hzr)
  rw [ht', hp12, hv] at h₁
  norm_num at h₁

end Novikov.SmoothCobordism.HandleSlide
