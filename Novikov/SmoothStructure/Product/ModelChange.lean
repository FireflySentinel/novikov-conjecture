module

public import Novikov.SmoothStructure.Product.Calculus

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.DiffStructure

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]

structure ModelEquiv (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') where
  base : H ≃ₜ H'
  linear : E ≃L[ℝ] E'
  comm : ∀ x, J (base x) = linear (I x)

def ModelEquiv.symm (φ : ModelEquiv I J) : ModelEquiv J I where
  base := φ.base.symm
  linear := φ.linear.symm
  comm y := by
    have h := φ.comm (φ.base.symm y)
    rw [φ.base.apply_symm_apply] at h
    rw [h, φ.linear.symm_apply_apply]

theorem ModelEquiv.back (φ : ModelEquiv I J) {w : E'} (hw : w ∈ range J) :
    I.symm (φ.linear.symm w) = φ.base.symm (J.symm w) ∧ φ.linear.symm w ∈ range I := by
  obtain ⟨y, rfl⟩ := hw
  obtain ⟨x, rfl⟩ := φ.base.surjective y
  rw [φ.comm, φ.linear.symm_apply_apply]
  refine ⟨?_, mem_range_self x⟩
  rw [I.left_inv, ← φ.comm, J.left_inv, φ.base.symm_apply_apply]

theorem ModelEquiv.contMDiff (φ : ModelEquiv I J) : ContMDiff I J ∞ φ.base := by
  refine contMDiff_iff.2 ⟨φ.base.continuous, fun x y => ?_⟩
  refine φ.linear.contDiff.contDiffOn.congr fun w hw => ?_
  have hw' : w ∈ range I := by
    have := hw.1
    exact extChartAt_target_subset_range x this
  obtain ⟨z, rfl⟩ := hw'
  change J (φ.base (I.symm (I z))) = φ.linear (I z)
  rw [I.left_inv, φ.comm]

theorem ModelEquiv.mem_contDiffGroupoid (φ : ModelEquiv I J) {t : OpenPartialHomeomorph H H}
    (ht : t ∈ contDiffGroupoid ∞ I) :
    (φ.base.symm.toOpenPartialHomeomorph.trans (t.trans φ.base.toOpenPartialHomeomorph) :
      OpenPartialHomeomorph H' H') ∈ contDiffGroupoid ∞ J := by
  have key : ∀ (f : H → H) (s : Set H),
      ContDiffOn ℝ ∞ (I ∘ f ∘ I.symm) (I.symm ⁻¹' s ∩ range I) →
      ContDiffOn ℝ ∞ (J ∘ (φ.base ∘ f ∘ φ.base.symm) ∘ J.symm)
        (J.symm ⁻¹' (φ.base.symm ⁻¹' s) ∩ range J) := by
    intro f s hf
    have maps : MapsTo φ.linear.symm (J.symm ⁻¹' (φ.base.symm ⁻¹' s) ∩ range J)
        (I.symm ⁻¹' s ∩ range I) := by
      intro w hw
      obtain ⟨e, m⟩ := φ.back hw.2
      refine ⟨?_, m⟩
      rw [mem_preimage, e]
      exact hw.1
    refine (φ.linear.contDiff.comp_contDiffOn
      (hf.comp φ.linear.symm.contDiff.contDiffOn maps)).congr fun w hw => ?_
    obtain ⟨e, -⟩ := φ.back hw.2
    change J (φ.base (f (φ.base.symm (J.symm w)))) = φ.linear (I (f (I.symm (φ.linear.symm w))))
    rw [e, φ.comm]
  refine ⟨?_, ?_⟩
  · refine (key t t.source ht.1).mono (inter_subset_inter_left _ (preimage_mono fun y hy => ?_))
    exact hy.2.1
  · refine (key t.symm t.target ht.2).mono
      (inter_subset_inter_left _ (preimage_mono fun y hy => ?_))
    exact hy.1.2

theorem transHomeomorph_symm_cancel {X : Type*} [TopologicalSpace X] (φ : ModelEquiv I J)
    (e : OpenPartialHomeomorph X H') :
    (e.transHomeomorph φ.base.symm).transHomeomorph φ.base = e := by
  refine OpenPartialHomeomorph.ext _ _ (fun x => φ.base.apply_symm_apply (e x)) (fun y => ?_) rfl
  change e.symm (φ.base (φ.base.symm y)) = e.symm y
  rw [φ.base.apply_symm_apply]

def changeModel (σ : DiffStructure I M) (φ : ModelEquiv I J) : DiffStructure J M where
  atlas := (fun e => e.transHomeomorph φ.base) '' σ.atlas
  cover x := by
    obtain ⟨e, he, hx⟩ := σ.cover x
    exact ⟨_, ⟨e, he, rfl⟩, hx⟩
  compatible := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have m := φ.mem_contDiffGroupoid (σ.compatible a ha b hb)
    refine (contDiffGroupoid ∞ J).mem_of_eqOnSource m ⟨?_, fun y _ => rfl⟩
    ext y
    change (φ.base.symm y ∈ a.target ∧ a.symm (φ.base.symm y) ∈ b.source) ↔
      y ∈ univ ∧ ((φ.base.symm y ∈ a.target ∧ a.symm (φ.base.symm y) ∈ b.source) ∧
        b (a.symm (φ.base.symm y)) ∈ univ)
    simp
  maximal c hc := by
    refine ⟨c.transHomeomorph φ.base.symm, σ.maximal _ fun e he => ?_,
      transHomeomorph_symm_cancel φ c⟩
    have m := φ.symm.mem_contDiffGroupoid (hc _ ⟨e, he, rfl⟩)
    refine (contDiffGroupoid ∞ I).mem_of_eqOnSource m ⟨?_, fun y _ => ?_⟩
    · ext y
      change (φ.base y ∈ c.target ∧ c.symm (φ.base y) ∈ e.source) ↔
        y ∈ univ ∧ ((φ.base y ∈ c.target ∧ c.symm (φ.base y) ∈ e.source) ∧
          φ.base (e (c.symm (φ.base y))) ∈ univ)
      simp
    · change e (c.symm (φ.base y)) = φ.base.symm (φ.base (e (c.symm (φ.base y))))
      rw [φ.base.symm_apply_apply]

theorem changeModel_symm (σ : DiffStructure I M) (φ : ModelEquiv I J) :
    (σ.changeModel φ).changeModel φ.symm = σ := by
  refine (eq_of_subset_atlas fun e he => ?_).symm
  refine ⟨e.transHomeomorph φ.base, ⟨e, he, rfl⟩, ?_⟩
  exact transHomeomorph_symm_cancel φ.symm e

theorem changeModel_comap {N : Type*} [TopologicalSpace N] (τ : DiffStructure I M)
    (φ : ModelEquiv I J) {f : N → M} (hf : IsOpenEmbedding f) :
    (τ.comap f hf).changeModel φ = (τ.changeModel φ).comap f hf := by
  cases isEmpty_or_nonempty N
  · exact Subsingleton.elim _ _
  refine eq_of_subset_atlas ?_
  rintro _ ⟨e, he, rfl⟩
  rw [mem_atlas_comap_iff]
  exact ⟨_, (mem_atlas_comap_iff τ hf e).1 he, rfl⟩

theorem changeModel_prod {E'' H'' N : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace N]
    (σ : DiffStructure I M) (τ : DiffStructure K N) (φ : ModelEquiv I J)
    (ψ : ModelEquiv (I.prod K) (J.prod K)) (hψ : ∀ x, ψ.base x = (φ.base x.1, x.2)) :
    (σ.prod τ).changeModel ψ = (σ.changeModel φ).prod τ := by
  refine eq_of_cover {e | ∃ c ∈ σ.atlas, ∃ d ∈ τ.atlas,
    e = (c.transHomeomorph φ.base).prod d} ?_ ?_ ?_
  · rintro _ ⟨c, hc, d, hd, rfl⟩
    refine ⟨c.prod d, prod_mem_atlas _ _ hc hd, ?_⟩
    refine OpenPartialHomeomorph.ext _ _ (fun x => hψ _) (fun y => ?_) rfl
    have e : ψ.base.symm y = (φ.base.symm y.1, y.2) := by
      apply ψ.base.injective
      rw [ψ.base.apply_symm_apply, hψ]
      exact Prod.ext (φ.base.apply_symm_apply _).symm rfl
    change (c.prod d).symm (ψ.base.symm y) = _
    rw [e]
    rfl
  · rintro _ ⟨c, hc, d, hd, rfl⟩
    exact prod_mem_atlas _ _ ⟨c, hc, rfl⟩ hd
  · intro x
    obtain ⟨c, hc, hx⟩ := σ.cover x.1
    obtain ⟨d, hd, hy⟩ := τ.cover x.2
    exact ⟨_, ⟨c, hc, d, hd, rfl⟩, hx, hy⟩

theorem Smooth.changeModel {E₁ H₁ E₂ H₂ N : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {J₁ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace N]
    {σ : DiffStructure I M} {τ : DiffStructure I₁ N} {f : M → N} (h : σ.Smooth τ f)
    (φ : ModelEquiv I J) (ψ : ModelEquiv I₁ J₁) :
    (σ.changeModel φ).Smooth (τ.changeModel ψ) f := by
  refine smooth_of_charts fun x => ?_
  obtain ⟨c, hc, hx⟩ := σ.cover x
  obtain ⟨d, hd, hy⟩ := τ.cover (f x)
  have rep := h.chartRep hc hd hx hy
  refine ⟨_, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, ψ.base ∘ (d ∘ f ∘ c.symm) ∘ φ.base.symm, hx,
    ?_, ?_, ?_⟩
  · have e : φ.base.symm (φ.base (c x)) = c x := φ.base.symm_apply_apply _
    change ContMDiffAt J J₁ ∞ (ψ.base ∘ (d ∘ f ∘ c.symm) ∘ φ.base.symm) (φ.base (c x))
    refine (ψ.contMDiff.contMDiffAt).comp _ (ContMDiffAt.comp (I' := I) _ ?_
      (φ.symm.contMDiff.contMDiffAt))
    rw [e]
    exact rep
  · change ψ.base (d (f (c.symm (φ.base.symm (φ.base (c x)))))) ∈
      ψ.base.symm ⁻¹' d.target
    rw [mem_preimage, ψ.base.symm_apply_apply, φ.base.symm_apply_apply, c.left_inv hx]
    exact d.map_source hy
  · have e1 : ∀ᶠ y in 𝓝 x, f y ∈ d.source :=
      h.continuous.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hy)
    filter_upwards [c.open_source.mem_nhds hx, e1] with y h1 h2
    change f y = d.symm (ψ.base.symm (ψ.base (d (f (c.symm (φ.base.symm (φ.base (c y))))))))
    rw [ψ.base.symm_apply_apply, φ.base.symm_apply_apply, c.left_inv h1, d.left_inv h2]

theorem hasProductCorners_changeModel {E'' H'' N : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace N] {Θ : DiffStructure (I.prod K) (M × N)} {A : Set M} {B : Set N}
    (h : Θ.HasProductCorners A B) (φ : ModelEquiv I J)
    (ψ : ModelEquiv (I.prod K) (J.prod K)) (hψ : ∀ x, ψ.base x = (φ.base x.1, x.2)) :
    (Θ.changeModel ψ).HasProductCorners A B := by
  rintro _ ⟨e, he, rfl⟩ z hz
  change J (ψ.base (e z)).1 ∈ frontier (range J) ∧ K (ψ.base (e z)).2 ∈ frontier (range K) ↔ _
  rw [hψ]
  refine Iff.trans (and_congr ?_ Iff.rfl) (h e he z hz)
  have r : range J = φ.linear '' range I := by
    rw [← range_comp]
    have c : J ∘ φ.base = φ.linear ∘ I := funext φ.comm
    rw [← c, φ.base.surjective.range_comp]
  have f : frontier (φ.linear '' range I) = φ.linear '' frontier (range I) :=
    (φ.linear.toHomeomorph.image_frontier (range I)).symm
  change J (φ.base (e z).1) ∈ _ ↔ _
  rw [φ.comm, r, f, φ.linear.injective.mem_set_image]

end Novikov.DiffStructure
