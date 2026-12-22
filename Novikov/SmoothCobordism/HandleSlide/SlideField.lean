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

theorem exists_slid_sphere (m : Marking ξ q s α β x) (i : Fin α) {w : ℝ} (L : f.Level w)
    [Nonempty L.manifold] [Nonempty m.level.manifold]
    (hwI : w ∈ Ioo (0 : ℝ) 1) (hw1 : 1 / 2 < w) (hw2 : w < 5 / 8)
    (hcv : ∀ p ∈ f.criticalPoints, f p = 1 / 8 ∨ f p = 1 / 2 ∨ f p = 3 / 4 ∨ 3 / 4 < f p)
    (hvreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value)
    (Φ : PartialDiffeomorph (manifoldModel (k + 1)) (manifoldModel (k + 1)) m.level.manifold
      L.manifold ∞)
    (hΦt : Φ.target = L.incl ⁻¹' Level.hitSet ξ m.value)
    (hsrcS : ∀ θ, m.sphere i θ ∈ Φ.source)
    (hΦsymm : ∀ z ∈ Φ.target, Φ.invFun z ∈ Φ.source ∧ Φ (Φ.invFun z) = z ∧
      m.level.incl (Φ.invFun z) = Level.hitPoint ξ m.value (L.incl z))
    (S : HandleSphere (q + 3) → ManifoldInterior (manifoldModel (k + 1)) L.manifold)
    (hSΦ : ∀ θ, (S θ).val = Φ (m.sphere i θ))
    (hSv : ∀ θ, L.incl (S θ).val ∈ levelDomain ξ m.value ∧
      levelPush ξ m.value (L.incl (S θ).val) = m.level.incl (m.sphere i θ))
    (F' : Isotopy (ManifoldInterior (manifoldModel (k + 1)) L.manifold)
      (ManifoldInterior (manifoldModel (k + 1)) L.manifold))
    (hF' : F'.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, Fin (k + 1) → ℝ)
        (ManifoldInterior (manifoldModel (k + 1)) L.manifold))
      (DiffStructure.ofChartedSpace 𝓘(ℝ, Fin (k + 1) → ℝ)
        (ManifoldInterior (manifoldModel (k + 1)) L.manifold)))
    (hF'0 : F'.slice 0 = Homeomorph.refl (ManifoldInterior (manifoldModel (k + 1)) L.manifold))
    (hF'c : IsCompact F'.support)
    (Θ₀ : PartialDiffeomorph 𝓘(ℝ, SphereSum.Model (q + 2) (s + 2)) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (SphereSum.Model (q + 2) (s + 2))
      (ManifoldInterior (manifoldModel (k + 1)) L.manifold) ∞)
    (D₁ : ManifoldInterior (manifoldModel (k + 1)) L.manifold ≃ₘ⟮𝓘(ℝ, Fin (k + 1) → ℝ),
      𝓘(ℝ, Fin (k + 1) → ℝ)⟯ ManifoldInterior (manifoldModel (k + 1)) L.manifold)
    (hΘΔ : ∀ z ∈ disc (q + 2) (s + 2), D₁ (Θ₀ z) = Θ₀ z)
    (φ : HandleSphere (q + 3) ≃ₘ⟮𝓡 (q + 2), 𝓡 (q + 2)⟯ HandleSphere (q + 3))
    (R : EuclideanSpace ℝ (Fin (q + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 3)))
    (τ : EuclideanSpace ℝ (Fin (q + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 2)))
    (θ₀ : HandleSphere (q + 3))
    (G₁ : HandleSphere (q + 3) → m.level.manifold)
    (hqdv : ∀ θ, L.incl (Θ₀ (capPoint φ R τ θ)).val ∈ levelDomain ξ m.value ∧
      levelPush ξ m.value (L.incl (Θ₀ (capPoint φ R τ θ)).val) = m.level.incl (G₁ θ))
    {r K ρ₀ : ℝ} (hr : 0 < r) (hK4 : 4 ≤ K) (hrρ : r ≤ ρ₀)
    (hρ₀b : closedBall 0 ρ₀ ⊆ {a | chartShift θ₀ a ∉
      {θ | ∃ b, m.sphere i θ ∈ range (m.belt b)} ∪ {m.spherePoint}})
    (hfix : ∀ y, y ∉ chartShift θ₀ '' ball 0 r → F'.slice 1 (S y) = S y)
    (hdsc : ∀ x : EuclideanSpace ℝ (Fin (q + 2)), ‖x‖ ≤ r / 2 →
      F'.slice 1 (S (chartShift θ₀ x)) =
        compPD Θ₀ (ofDiffeo D₁) (discPoint (s + 2) ((K / r) • x)))
    (hneck : ∀ x : EuclideanSpace ℝ (Fin (q + 2)), r / 2 ≤ ‖x‖ → ‖x‖ ≤ r →
      L.incl (F'.slice 1 (S (chartShift θ₀ x))).val ∈ levelDomain ξ m.value ∧
        L.incl (F'.slice 1 (S (chartShift θ₀ x))).val ∈ levelDomain ξ (1 / 16))
    (hbelt : ∀ y : m.level.manifold, m.level.incl y ∈ levelDomain ξ (1 / 16) ↔
      ∀ b, y ∉ range (m.belt b)) :
    ∃ (w' : ℝ) (G2 : Isotopy L.manifold L.manifold) (η : f.GradientLikeField)
      (τr : ℝ → unitInterval) (S' : HandleSphere (q + 3) → m.level.manifold),
      w < w' ∧ w' < 3 / 4 ∧ w' < 1 ∧ G2.slice 0 = Homeomorph.refl L.manifold ∧
      (∀ (t : unitInterval) (z : ManifoldInterior (manifoldModel (k + 1)) L.manifold),
        G2.slice t z.val = (F'.slice t z).val) ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧
      (∀ p ∈ f.criticalPoints, w < f p →
        L.incl ⁻¹' η.leftHandSet p = G2.slice 1 '' (L.incl ⁻¹' ξ.leftHandSet p)) ∧
      Continuous τr ∧ τr 0 = 0 ∧ τr (w' - w) = 1 ∧
      (∀ y : L.manifold, ∀ t ∈ Icc 0 (w' - w), L.incl y ∈ Level.hitSet η (w + t) ∧
        L.incl ((G2.slice (τr t)).symm y) ∈ Level.hitSet ξ (w + t) ∧
        Level.hitPoint η (w + t) (L.incl y) =
          Level.hitPoint ξ (w + t) (L.incl ((G2.slice (τr t)).symm y))) ∧
      (∀ z, f z ≤ w → ξ.toFun z = η.toFun z) ∧ (∀ z, w' ≤ f z → ξ.toFun z = η.toFun z) ∧
      (∀ θ, L.incl (F'.slice 1 (S θ)).val ∈ levelDomain ξ m.value) ∧
      Manifold.IsSmoothEmbedding (𝓡 (q + 2)) (manifoldModel (k + 1)) ∞ S' ∧
      (∀ θ, (manifoldModel (k + 1)).IsInteriorPoint (S' θ)) ∧ Continuous S' ∧
      (∀ θ, S' θ ∈ Φ.source) ∧
      (∀ θ, Φ (S' θ) = (F'.slice 1 (S θ)).val ∧
        m.level.incl (S' θ) = levelPush ξ m.value (L.incl (F'.slice 1 (S θ)).val)) ∧
      (∀ θ ∉ chartShift θ₀ '' ball 0 r, S' θ = m.sphere i θ) ∧
      (∀ z : EuclideanSpace ℝ (Fin (q + 2)), ‖z‖ ≤ r / 2 →
        F'.slice 1 (S (chartShift θ₀ z)) =
          Θ₀ (capPoint φ R τ (capMap φ R τ θ₀ (K / r) (chartShift θ₀ z)))) ∧
      (∀ z : EuclideanSpace ℝ (Fin (q + 2)), ‖z‖ ≤ r / 2 → S' (chartShift θ₀ z) =
        G₁ (capMap φ R τ θ₀ (K / r) (chartShift θ₀ z))) ∧
      (∀ θ ∉ chartShift θ₀ '' closedBall 0 r, S' =ᶠ[𝓝 θ] m.sphere i) ∧
      (∀ θ ∈ chartShift θ₀ '' ball 0 (r / 2),
        S' =ᶠ[𝓝 θ] G₁ ∘ capMap φ R τ θ₀ (K / r)) ∧
      (∀ θ ∈ chartShift θ₀ '' closedBall 0 r, θ ∉ chartShift θ₀ '' ball 0 (r / 2) →
        ∀ b, S' θ ∉ range (m.belt b)) ∧
      (∀ θ ∈ chartShift θ₀ '' closedBall 0 r, (∀ b, m.sphere i θ ∉ range (m.belt b)) ∧
        θ ≠ m.spherePoint) ∧
      S' m.spherePoint = m.sphere i m.spherePoint := by
  let IM : ManifoldInterior (manifoldModel (k + 1)) L.manifold → c.total := fun z => L.incl z.val
  let σ := chartShift θ₀
  have hσ0 : σ 0 = θ₀ := chartShift_zero θ₀
  have hσc : Continuous σ := (contMDiff_chartShift θ₀).continuous
  let sp := m.spherePoint
  let qd : HandleSphere (q + 3) → SphereSum.Model (q + 2) (s + 2) := capPoint φ R τ
  let Θ := compPD Θ₀ (ofDiffeo D₁)
  have hΘv : ∀ z, Θ z = D₁ (Θ₀ z) := fun _ => rfl
  have hΘv' : ∀ z ∈ disc (q + 2) (s + 2), D₁ (Θ₀ z) = Θ₀ z := hΘΔ
  obtain ⟨G2, hG2, hG20, hG2supp, hG2F⟩ := exists_isotopy_extend F' hF' hF'0 hF'c
  obtain ⟨w', hw'def⟩ : ∃ w', w' = (w + 3 / 4) / 2 := ⟨_, rfl⟩
  have hww' : w < w' := by linarith
  have hw'34 : w' < 3 / 4 := by linarith
  have hw'1 : w' < 1 := by linarith
  obtain ⟨η, τr, hηeq, hηidx, hηleft, -, hτr, hτr0, hτr1, htr⟩ :=
    exists_field_of_isotopy_trace ξ (a := w) (b := w') L hwI.1 hww' hw'1 (fun p hp h => by
      rcases hcv p hp with e' | e' | e' | e' <;> linarith [h.1, h.2])
    G2 hG2 hG20 hG2supp
  have heqlo : ∀ z, f z ≤ w → ξ.toFun z = η.toFun z := fun z hz =>
    (hηeq (show z ∈ (f ⁻¹' Ioo w w')ᶜ from fun h => absurd h.1 (not_lt.2 hz))).symm
  have heqhi : ∀ z, w' ≤ f z → ξ.toFun z = η.toFun z := fun z hz =>
    (hηeq (show z ∈ (f ⁻¹' Ioo w w')ᶜ from fun h => absurd h.2 (not_lt.2 hz))).symm
  obtain ⟨E1, hE1⟩ := exists_diffeomorph_slice G2 hG2 1
  have hE1v : ∀ z : ManifoldInterior (manifoldModel (k + 1)) L.manifold,
      E1 z.val = (F'.slice 1 z).val := fun z =>
    (congrFun (congrArg DFunLike.coe hE1) z.val).trans (hG2F 1 z)
  let Ψt := compPD (compPD Φ (ofDiffeo E1)) (symmPD Φ)
  have hE1v' : ∀ θ, E1 (Φ (m.sphere i θ)) = (F'.slice 1 (S θ)).val := fun θ => by
    rw [← hSΦ]
    exact hE1v (S θ)
  have hdomF : ∀ θ, IM (F'.slice 1 (S θ)) ∈ levelDomain ξ m.value := by
    intro θ
    by_cases hθ : θ ∈ σ '' ball 0 r
    swap
    · rw [hfix θ hθ]
      exact (hSv θ).1
    obtain ⟨z, hz, rfl⟩ := hθ
    rw [mem_ball_zero_iff] at hz
    by_cases hz' : ‖z‖ ≤ r / 2
    · rw [hdsc z hz', hΘv, hΘv' _ (discPoint_mem_disc _ _)]
      have hd : discPoint (s + 2) ((K / r) • z) =
          qd (dirSphere φ R (τ ((K / r) • z))) := discPoint_eq_capPoint φ R τ _
      rw [hd]
      exact (hqdv _).1
    · exact (hneck z (le_of_not_ge hz') hz.le).1
  have hsrcΨ : ∀ θ, m.sphere i θ ∈ Ψt.source := by
    intro θ
    refine ⟨⟨hsrcS θ, mem_univ _⟩, ?_⟩
    change E1 (Φ (m.sphere i θ)) ∈ Φ.target
    have e' : E1 (Φ (m.sphere i θ)) = (F'.slice 1 (S θ)).val := hE1v' θ
    rw [e', hΦt]
    have hd := hdomF θ
    exact ⟨hd.1, notMem_criticalPoints_of_mem_levelDomain hvreg hd, hd.2⟩
  let S' : HandleSphere (q + 3) → m.level.manifold := Ψt ∘ m.sphere i
  have hS' : S' = Ψt ∘ m.sphere i := rfl
  have hlocΨ : ∀ y' ∈ Ψt.source,
      IsLocalDiffeomorphAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Ψt y' :=
    fun y' hy' => PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Ψt hy'
  have hS'emb : Manifold.IsSmoothEmbedding (𝓡 (q + 2)) (manifoldModel (k + 1)) ∞ S' :=
    isSmoothEmbedding_comp_of_isLocalDiffeomorphAt (m.isSmoothEmbedding_sphere i) hsrcΨ hlocΨ
      Ψt.toPartialEquiv.injOn
  have hS'c : Continuous S' := hS'emb.isEmbedding.continuous
  have hS'Φ : ∀ θ, Φ (S' θ) = (F'.slice 1 (S θ)).val ∧
      m.level.incl (S' θ) = levelPush ξ m.value (IM (F'.slice 1 (S θ))) := by
    intro θ
    have hm : (F'.slice 1 (S θ)).val ∈ Φ.target := by
      have h := (hsrcΨ θ).2
      change E1 (Φ (m.sphere i θ)) ∈ Φ.target at h
      exact (hE1v' θ) ▸ h
    have e' : S' θ = Φ.invFun (F'.slice 1 (S θ)).val := congrArg Φ.invFun (hE1v' θ)
    rw [e']
    exact ⟨(hΦsymm _ hm).2.1, (hΦsymm _ hm).2.2⟩
  have hS'out : ∀ θ ∉ σ '' ball 0 r, S' θ = m.sphere i θ := by
    intro θ hθ
    have h := (hS'Φ θ).1
    rw [hfix θ hθ] at h
    have h₁ : S' θ ∈ Φ.source := Φ.map_target' (by
      have h' := (hsrcΨ θ).2
      change E1 (Φ (m.sphere i θ)) ∈ Φ.target at h'
      exact h')
    exact Φ.toPartialEquiv.injOn h₁ (hsrcS θ) (h.trans (hSΦ θ))
  let Hm : HandleSphere (q + 3) → HandleSphere (q + 3) := capMap φ R τ θ₀ (K / r)
  have hKr : 0 < K / r := div_pos (by linarith) hr
  have hHσ : ∀ z, Hm (σ z) = dirSphere φ R (τ ((K / r) • z)) := capMap_chartShift φ R τ θ₀ (K / r)
  have hdp : ∀ z : EuclideanSpace ℝ (Fin (q + 2)),
      discPoint (s + 2) z = qd (dirSphere φ R (τ z)) := discPoint_eq_capPoint φ R τ
  have hhalf : ∀ z : EuclideanSpace ℝ (Fin (q + 2)), ‖z‖ ≤ r / 2 →
      F'.slice 1 (S (σ z)) = Θ₀ (qd (Hm (σ z))) := by
    intro z hz
    rw [hdsc z hz, hΘv, hΘv' _ (discPoint_mem_disc _ _), hdp, hHσ]
  have hS'in : ∀ z : EuclideanSpace ℝ (Fin (q + 2)), ‖z‖ ≤ r / 2 → S' (σ z) = G₁ (Hm (σ z)) := by
    intro z hz
    refine m.level.isSmoothEmbedding.isEmbedding.injective ?_
    rw [(hS'Φ _).2, hhalf z hz]
    exact (hqdv _).2
  have hσopen : ∀ ε' : ℝ, IsOpen (σ '' ball 0 ε') := fun ε' =>
    σ.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball (subset_univ _)
  have hσcl : ∀ ε' : ℝ, IsClosed (σ '' closedBall 0 ε') := fun ε' =>
    ((isCompact_closedBall _ _).image hσc).isClosed
  have hS'evout : ∀ θ ∉ σ '' closedBall 0 r, S' =ᶠ[𝓝 θ] m.sphere i := by
    intro θ hθ
    filter_upwards [(hσcl r).isOpen_compl.mem_nhds hθ] with θ' hθ'
    exact hS'out θ' fun h => hθ' (image_mono ball_subset_closedBall h)
  have hS'evin : ∀ θ ∈ σ '' ball 0 (r / 2), S' =ᶠ[𝓝 θ] G₁ ∘ Hm := by
    intro θ hθ
    filter_upwards [(hσopen (r / 2)).mem_nhds hθ] with θ' hθ'
    obtain ⟨z, hz, rfl⟩ := hθ'
    exact hS'in z (mem_ball_zero_iff.1 hz).le
  have hneckv : ∀ θ ∈ σ '' closedBall 0 r, θ ∉ σ '' ball 0 (r / 2) →
      ∀ b, S' θ ∉ range (m.belt b) := by
    rintro _ ⟨z, hz, rfl⟩ hθ b
    rw [mem_closedBall_zero_iff] at hz
    have hz' : r / 2 ≤ ‖z‖ := le_of_not_gt fun h => hθ ⟨z, mem_ball_zero_iff.2 h, rfl⟩
    refine (hbelt _).1 ?_ b
    rw [(hS'Φ _).2]
    exact (flow_mem_levelDomain_iff ξ _ _ _).2 (hneck z hz' hz).2
  have hrρ₀ : ∀ θ ∈ σ '' closedBall 0 r, (∀ b, m.sphere i θ ∉ range (m.belt b)) ∧ θ ≠ sp := by
    rintro _ ⟨z, hz, rfl⟩
    have h := hρ₀b (closedBall_subset_closedBall hrρ hz)
    exact ⟨fun b hb => h (Or.inl ⟨b, hb⟩), fun e' => h (Or.inr e')⟩
  have hsp : S' sp = m.sphere i sp := hS'out sp fun h =>
    (hrρ₀ sp (image_mono ball_subset_closedBall h)).2 rfl
  have hHm : ∀ θ ∈ σ.target, ContMDiffAt (𝓡 (q + 2)) (𝓡 (q + 2)) ∞ Hm θ := fun θ hθ =>
    contMDiffAt_capMap φ R τ θ₀ (K / r) hθ
  have hballsrc : ∀ ε' : ℝ, σ '' closedBall 0 ε' ⊆ σ.target := fun ε' => by
    rintro _ ⟨z, -, rfl⟩
    exact σ.map_source' (mem_univ z)

  have hS'int : ∀ θ, (manifoldModel (k + 1)).IsInteriorPoint (S' θ) := fun θ =>
    ((hlocΨ _ (hsrcΨ θ)).isInteriorPoint_iff (by simp)).mp
      (m.sphere_interior i (mem_range_self θ))
  refine ⟨w', G2, η, τr, S', hww', hw'34, hw'1, hG20, hG2F, hηidx, hηleft, hτr, hτr0, hτr1, htr,
    heqlo, heqhi, hdomF, hS'emb, hS'int, hS'c, fun θ => Φ.map_target' ?_, hS'Φ, hS'out, hhalf, hS'in,
    hS'evout, hS'evin, hneckv, hrρ₀, hsp⟩
  have h' := (hsrcΨ θ).2
  change E1 (Φ (m.sphere i θ)) ∈ Φ.target at h'
  exact h'

theorem avoid_chart_ball (θ₀ sp : HandleSphere (q + 3)) (hθ₀neg : θ₀ ≠ -sp) {r : ℝ} (hr : 0 < r)
    (hspr : sp ∉ chartShift θ₀ '' ball 0 r) :
    ∀ θ ∈ (chartShift θ₀).target, θ ∉ chartShift θ₀ '' ball 0 r →
      ∃ pa : Path sp θ, ∀ t, pa t ∉ chartShift θ₀ '' ball 0 r := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 3))) = q + 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let σ := chartShift θ₀
  have hσinj : Injective σ := injective_chartShift θ₀
  have hσc : Continuous σ := (contMDiff_chartShift θ₀).continuous
  have hσt : σ.target = {-θ₀}ᶜ := chartShift_target θ₀
  intro θ hθ hθr
  have hspχ : sp ∈ σ.target := by
    rw [hσt]
    intro h
    exact hθ₀neg (by rw [mem_singleton_iff.1 h, neg_neg])
  have hmem : ∀ θ' ∈ σ.target, θ' ∉ σ '' ball 0 r →
      σ.invFun θ' ∈ {w : EuclideanSpace ℝ (Fin (q + 2)) | r ≤ ‖w - 0‖} := by
    intro θ' h₁ h₂
    change r ≤ ‖σ.invFun θ' - 0‖
    rw [sub_zero]
    refine le_of_not_gt fun h => h₂ ⟨_, mem_ball_zero_iff.2 h, σ.right_inv' h₁⟩
  have h := (isPathConnected_compl_ball (d := q + 2) (by omega) 0 hr).joinedIn _
    (hmem sp hspχ hspr) _ (hmem θ hθ hθr)
  obtain ⟨γr, hγr⟩ := h
  refine ⟨(γr.map hσc).cast (σ.right_inv' hspχ).symm (σ.right_inv' hθ).symm, fun t => ?_⟩
  rintro ⟨z, hz, h⟩
  have e' : z = γr t := hσinj h
  have h₁ := hγr t
  change r ≤ ‖γr t - 0‖ at h₁
  rw [sub_zero, ← e'] at h₁
  exact absurd (mem_ball_zero_iff.1 hz) (not_lt.2 h₁)

end Novikov.SmoothCobordism.HandleSlide
