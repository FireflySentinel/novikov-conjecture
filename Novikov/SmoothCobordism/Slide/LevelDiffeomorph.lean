module

public import Novikov.SmoothCobordism.Level.Sphere
public import Novikov.SmoothCobordism.Slide.Orbit
public import Novikov.SmoothCobordism.Slide.FlowLevel
public import Mathlib.Geometry.Manifold.Diffeomorph

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}
  {f g : c.MorseFunction} {ξ : f.GradientLikeField} {η : g.GradientLikeField}

theorem contMDiffOn_to_level {a : ℝ} (L : f.Level a) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) N] {F : N → L.manifold} {s : Set N} (hs : IsOpen s)
    (h : ContMDiffOn (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ (L.incl ∘ F) s) :
    ContMDiffOn (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ F s := by
  intro x hx
  have h₁ : ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞
      (L.incl ∘ F ∘ ((↑) : (⟨s, hs⟩ : TopologicalSpace.Opens N) → N)) :=
    fun y => (contMDiffAt_subtype_iff (U := (⟨s, hs⟩ : TopologicalSpace.Opens N))).mpr
      ((h y.1 y.2).contMDiffAt (hs.mem_nhds y.2))
  have h₂ : ContMDiff (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞
      (F ∘ ((↑) : (⟨s, hs⟩ : TopologicalSpace.Opens N) → N)) :=
    (ContMDiff.iff_comp_isImmersion L.isSmoothEmbedding.isImmersion).mpr
      ⟨L.isSmoothEmbedding.isEmbedding.continuous_iff.mpr h₁.continuous, h₁⟩
  exact ((contMDiffAt_subtype_iff (U := (⟨s, hs⟩ : TopologicalSpace.Opens N))).mp
    (h₂ ⟨x, hx⟩)).contMDiffWithinAt

theorem criticalPoints_eq_of_toFun_eq (hη : η.toFun = ξ.toFun) :
    g.criticalPoints = f.criticalPoints := by
  have key : ∀ (f g : c.MorseFunction) (ξ : f.GradientLikeField) (η : g.GradientLikeField),
      η.toFun = ξ.toFun → f.criticalPoints ⊆ g.criticalPoints := by
    intro f g ξ η h x hx
    by_contra hc
    have h0 : ξ.toFun x = 0 := ξ.field_eq_zero_of_mem_criticalPoints hx
    have hpos := η.pos x hc
    rw [h, h0, map_zero] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  exact Subset.antisymm (key g f η ξ hη.symm) (key f g ξ η hη)

theorem hitPoint_mem_hitSet (hη : η.toFun = ξ.toFun) {v b : ℝ} {x : c.total}
    (hx : x ∈ hitSet η b) (hv : f x = v) :
    hitPoint η b x ∈ hitSet ξ v ∧ hitPoint ξ v (hitPoint η b x) = x := by
  have hxf : f x ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff g f x).mp hx.1
  obtain ⟨s, hs⟩ := exists_flow_eq_flow (η := η) hη hxf (hitTime η b x)
  have hz : hitPoint η b x = flow ξ s x := hs
  have hback : flow ξ (-s) (hitPoint η b x) = x := by rw [hz, flow_neg_flow]
  have hcrit : hitPoint η b x ∉ f.criticalPoints := by
    rw [← criticalPoints_eq_of_toFun_eq hη]
    exact flow_notMem_criticalPoints η hx.2.1 _
  have hmem : hitPoint η b x ∈ hitSet ξ v := by
    refine ⟨?_, hcrit, -s, by rw [hback, hv]⟩
    rw [hz]
    exact value_flow_mem_Ioo ξ hxf s
  refine ⟨hmem, ?_⟩
  change flow ξ (hitTime ξ v (hitPoint η b x)) (hitPoint η b x) = x
  rw [hitTime_eq hmem (t := -s) (by rw [hback, hv]), hback]

theorem exists_level_partialDiffeomorph (hη : η.toFun = ξ.toFun) {v b : ℝ} (L₀ : f.Level v)
    (L₁ : g.Level b) [Nonempty L₀.manifold] [Nonempty L₁.manifold] :
    ∃ Φ : PartialDiffeomorph (manifoldModel (k + 1)) (manifoldModel (k + 1)) L₀.manifold
        L₁.manifold ∞,
      Φ.source = L₀.incl ⁻¹' hitSet η b ∧ Φ.target = L₁.incl ⁻¹' hitSet ξ v ∧
      ∀ y ∈ Φ.source, L₁.incl (Φ y) = hitPoint η b (L₀.incl y) := by
  classical
  have hval₀ : ∀ y, f (L₀.incl y) = v := fun y => by
    have h : L₀.incl y ∈ f.toFun ⁻¹' {v} := L₀.range_eq ▸ mem_range_self y
    exact h
  have hval₁ : ∀ z, g (L₁.incl z) = b := fun z => by
    have h : L₁.incl z ∈ g.toFun ⁻¹' {b} := L₁.range_eq ▸ mem_range_self z
    exact h
  have hto : ∀ y, ∃ z, L₀.incl y ∈ hitSet η b → L₁.incl z = hitPoint η b (L₀.incl y) := by
    intro y
    by_cases hy : L₀.incl y ∈ hitSet η b
    · have h : hitPoint η b (L₀.incl y) ∈ g.toFun ⁻¹' {b} := value_hitPoint hy
      rw [← L₁.range_eq] at h
      obtain ⟨z, hz⟩ := h
      exact ⟨z, fun _ => hz⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hy⟩
  have hfrom : ∀ z, ∃ y, L₁.incl z ∈ hitSet ξ v → L₀.incl y = hitPoint ξ v (L₁.incl z) := by
    intro z
    by_cases hz : L₁.incl z ∈ hitSet ξ v
    · have h : hitPoint ξ v (L₁.incl z) ∈ f.toFun ⁻¹' {v} := value_hitPoint hz
      rw [← L₀.range_eq] at h
      obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hz⟩
  choose Φ hΦ using hto
  choose Ψ hΨ using hfrom
  have hΦmem : ∀ y, L₀.incl y ∈ hitSet η b →
      L₁.incl (Φ y) ∈ hitSet ξ v ∧ L₀.incl (Ψ (Φ y)) = L₀.incl y := by
    intro y hy
    obtain ⟨h₁, h₂⟩ := hitPoint_mem_hitSet (ξ := ξ) hη hy (hval₀ y)
    rw [← hΦ y hy] at h₁ h₂
    exact ⟨h₁, (hΨ _ h₁).trans h₂⟩
  have hΨmem : ∀ z, L₁.incl z ∈ hitSet ξ v →
      L₀.incl (Ψ z) ∈ hitSet η b ∧ L₁.incl (Φ (Ψ z)) = L₁.incl z := by
    intro z hz
    obtain ⟨h₁, h₂⟩ := hitPoint_mem_hitSet (f := g) (g := f) (ξ := η) (η := ξ) hη.symm hz
      (hval₁ z)
    rw [← hΨ z hz] at h₁ h₂
    exact ⟨h₁, (hΦ _ h₁).trans h₂⟩
  have hsource : IsOpen (L₀.incl ⁻¹' hitSet η b) :=
    (isOpen_hitSet η b).preimage L₀.isSmoothEmbedding.isEmbedding.continuous
  have htarget : IsOpen (L₁.incl ⁻¹' hitSet ξ v) :=
    (isOpen_hitSet ξ v).preimage L₁.isSmoothEmbedding.isEmbedding.continuous
  have hΦs : ContMDiffOn (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Φ
      (L₀.incl ⁻¹' hitSet η b) := by
    have h : ContMDiffOn (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ (L₁.incl ∘ Φ)
        (L₀.incl ⁻¹' hitSet η b) :=
      ((contMDiffOn_hitPoint η b).comp (t := hitSet η b)
        L₀.isSmoothEmbedding.isImmersion.contMDiff.contMDiffOn Subset.rfl).congr hΦ
    exact contMDiffOn_to_level L₁ hsource h
  have hΨs : ContMDiffOn (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Ψ
      (L₁.incl ⁻¹' hitSet ξ v) := by
    have h : ContMDiffOn (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ (L₀.incl ∘ Ψ)
        (L₁.incl ⁻¹' hitSet ξ v) :=
      ((contMDiffOn_hitPoint ξ v).comp (t := hitSet ξ v)
        L₁.isSmoothEmbedding.isImmersion.contMDiff.contMDiffOn Subset.rfl).congr hΨ
    exact contMDiffOn_to_level L₀ htarget h
  refine ⟨{ toFun := Φ
            invFun := Ψ
            source := L₀.incl ⁻¹' hitSet η b
            target := L₁.incl ⁻¹' hitSet ξ v
            map_source' := fun y hy => (hΦmem y hy).1
            map_target' := fun z hz => (hΨmem z hz).1
            left_inv' := fun y hy =>
              L₀.isSmoothEmbedding.isEmbedding.injective (hΦmem y hy).2
            right_inv' := fun z hz =>
              L₁.isSmoothEmbedding.isEmbedding.injective (hΨmem z hz).2
            open_source := hsource
            open_target := htarget
            contMDiffOn_toFun := hΦs
            contMDiffOn_invFun := hΨs }, rfl, rfl, hΦ⟩

theorem exists_level_homotopy (η : g.GradientLikeField) (b : ℝ)
    (hreg : ∀ p ∈ g.criticalPoints, g p ≠ b) {X : Type*} [TopologicalSpace X]
    (i : C(X, c.total)) (h : ∀ y, i y ∈ hitSet η b) :
    ∃ i₁ : C(X, c.total), (∀ y, i₁ y = hitPoint η b (i y)) ∧
      Nonempty (ContinuousMap.Homotopy i i₁) := by
  have hmem : ∀ y, i y ∈ levelDomain η b := fun y => ⟨(h y).1, (h y).2.2⟩
  have htime : ∀ y, levelTime η b (i y) = hitTime η b (i y) := fun y =>
    levelTime_eq hreg (h y).1 (value_hitPoint (h y))
  have hT : Continuous fun y => hitTime η b (i y) := by
    refine Continuous.congr ?_ htime
    exact (continuousOn_levelTime hreg).comp_continuous i.continuous hmem
  have hfl : Continuous fun p : unitInterval × X => flow η ((p.1 : ℝ) * hitTime η b (i p.2)) (i p.2) :=
    (continuous_flow η).comp (((continuous_subtype_val.comp continuous_fst).mul
      (hT.comp continuous_snd)).prodMk (i.continuous.comp continuous_snd))
  let i₁ : C(X, c.total) := ⟨fun y => hitPoint η b (i y),
    (continuous_flow η).comp (hT.prodMk i.continuous)⟩
  refine ⟨i₁, fun _ => rfl, ⟨⟨⟨_, hfl⟩, fun y => ?_, fun y => ?_⟩⟩⟩
  · change flow η (0 * hitTime η b (i y)) (i y) = i y
    rw [zero_mul, flow_zero]
  · change flow η (1 * hitTime η b (i y)) (i y) = hitPoint η b (i y)
    rw [one_mul]
    rfl

end Novikov.SmoothCobordism.Slide
