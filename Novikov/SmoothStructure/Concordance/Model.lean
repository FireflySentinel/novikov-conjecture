module

public import Novikov.SmoothStructure.Product.Local
public import Novikov.SmoothStructure.Handle.Fibre

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.DiffStructure

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

theorem contDiffOn_model {g : H → H'} {s : Set H} (h : ContMDiffOn I J ∞ g s) :
    ContDiffOn ℝ ∞ (J ∘ g ∘ I.symm) (I.symm ⁻¹' s ∩ range I) := by
  intro y hy
  have k := (contMDiffWithinAt_iff.1 (h (I.symm y) hy.1)).2
  simp only [mfld_simps] at k
  rw [I.right_inv hy.2] at k
  exact k

structure ModelTransfer (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    extends OpenPartialHomeomorph H H' where
  smooth : ContMDiffOn I J ∞ toFun source
  smooth_symm : ContMDiffOn J I ∞ invFun target

theorem ModelTransfer.mem_groupoid (φ : ModelTransfer I J) {t : OpenPartialHomeomorph H H}
    (ht : t ∈ contDiffGroupoid ∞ I) :
    (φ.toOpenPartialHomeomorph.symm.trans (t.trans φ.toOpenPartialHomeomorph) :
      OpenPartialHomeomorph H' H') ∈ contDiffGroupoid ∞ J := by
  set a := φ.toOpenPartialHomeomorph with ha
  have key : ∀ u : OpenPartialHomeomorph H H,
      ContDiffOn ℝ ∞ (I ∘ u ∘ I.symm) (I.symm ⁻¹' u.source ∩ range I) →
      ContDiffOn ℝ ∞ (J ∘ (a.symm.trans (u.trans a)) ∘ J.symm)
        (J.symm ⁻¹' (a.symm.trans (u.trans a)).source ∩ range J) := by
    intro u hu
    have h1 := contDiffOn_model (I := J) (J := I) φ.smooth_symm
    have h2 := contDiffOn_model (I := I) (J := J) φ.smooth
    have src : ∀ y ∈ (a.symm.trans (u.trans a)).source,
        y ∈ a.target ∧ a.symm y ∈ u.source ∧ u (a.symm y) ∈ a.source := fun y hy =>
      ⟨hy.1, hy.2.1, hy.2.2⟩
    have m1 : MapsTo (I ∘ a.symm ∘ J.symm)
        (J.symm ⁻¹' (a.symm.trans (u.trans a)).source ∩ range J)
        (I.symm ⁻¹' u.source ∩ range I) := fun y hy =>
      ⟨by
        change I.symm (I (a.symm (J.symm y))) ∈ u.source
        rw [I.left_inv]
        exact (src _ hy.1).2.1, mem_range_self _⟩
    have c1 : ContDiffOn ℝ ∞ (I ∘ a.symm ∘ J.symm)
        (J.symm ⁻¹' (a.symm.trans (u.trans a)).source ∩ range J) :=
      h1.mono fun y hy => ⟨(src _ hy.1).1, hy.2⟩
    have c2 := hu.comp c1 m1
    have m2 : MapsTo ((I ∘ u ∘ I.symm) ∘ (I ∘ a.symm ∘ J.symm))
        (J.symm ⁻¹' (a.symm.trans (u.trans a)).source ∩ range J)
        (I.symm ⁻¹' a.source ∩ range I) := fun y hy => by
      refine ⟨?_, mem_range_self _⟩
      change I.symm (I (u (I.symm (I (a.symm (J.symm y)))))) ∈ a.source
      rw [I.left_inv, I.left_inv]
      exact (src _ hy.1).2.2
    refine (h2.comp c2 m2).congr fun y _ => ?_
    change J (a (u (a.symm (J.symm y))))
      = J (a (I.symm (I (u (I.symm (I (a.symm (J.symm y))))))))
    rw [I.left_inv, I.left_inv]
  refine ⟨key t ht.1, ?_⟩
  have e : (a.symm.trans (t.trans a)).symm = a.symm.trans (t.symm.trans a) := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm,
      OpenPartialHomeomorph.trans_assoc]
  have k := key t.symm ht.2
  rw [← e] at k
  exact k

def transport (σ : DiffStructure I M) (φ : ModelTransfer I J)
    (cov : ∀ x : M, ∃ e ∈ σ.atlas, x ∈ e.source ∧ e x ∈ φ.source) : DiffStructure J M :=
  letI : ChartedSpace H' M :=
    { atlas := {c | ∃ e ∈ σ.atlas, c = e.trans φ.toOpenPartialHomeomorph}
      chartAt := fun x => (cov x).choose.trans φ.toOpenPartialHomeomorph
      mem_chart_source := fun x =>
        ⟨(cov x).choose_spec.2.1, (cov x).choose_spec.2.2⟩
      chart_mem_atlas := fun x => ⟨_, (cov x).choose_spec.1, rfl⟩ }
  haveI : HasGroupoid M (contDiffGroupoid ∞ J) := ⟨by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    have m := φ.mem_groupoid (σ.compatible a ha b hb)
    have e : (a.trans φ.toOpenPartialHomeomorph).symm.trans (b.trans φ.toOpenPartialHomeomorph)
        = φ.toOpenPartialHomeomorph.symm.trans
          ((a.symm.trans b).trans φ.toOpenPartialHomeomorph) := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_assoc, OpenPartialHomeomorph.trans_assoc]
    rw [e]
    exact m⟩
  haveI := IsManifold.mk' J ∞ M
  ofChartedSpace J M

variable (σ : DiffStructure I M) (φ : ModelTransfer I J)
  (cov : ∀ x : M, ∃ e ∈ σ.atlas, x ∈ e.source ∧ e x ∈ φ.source)

theorem mem_transport {e : OpenPartialHomeomorph M H} (he : e ∈ σ.atlas) :
    e.trans φ.toOpenPartialHomeomorph ∈ (σ.transport φ cov).atlas := by
  let : ChartedSpace H' M :=
    { atlas := {c | ∃ e ∈ σ.atlas, c = e.trans φ.toOpenPartialHomeomorph}
      chartAt := fun x => (cov x).choose.trans φ.toOpenPartialHomeomorph
      mem_chart_source := fun x => ⟨(cov x).choose_spec.2.1, (cov x).choose_spec.2.2⟩
      chart_mem_atlas := fun x => ⟨_, (cov x).choose_spec.1, rfl⟩ }
  have : HasGroupoid M (contDiffGroupoid ∞ J) := ⟨by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    have m := φ.mem_groupoid (σ.compatible a ha b hb)
    have e : (a.trans φ.toOpenPartialHomeomorph).symm.trans (b.trans φ.toOpenPartialHomeomorph)
        = φ.toOpenPartialHomeomorph.symm.trans
          ((a.symm.trans b).trans φ.toOpenPartialHomeomorph) := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_assoc, OpenPartialHomeomorph.trans_assoc]
    rw [e]
    exact m⟩
  have := IsManifold.mk' J ∞ M
  change _ ∈ IsManifold.maximalAtlas J ∞ M
  exact IsManifold.subset_maximalAtlas ⟨e, he, rfl⟩

theorem eq_transport {τ : DiffStructure J M} (S : Set (OpenPartialHomeomorph M H))
    (hS : S ⊆ σ.atlas) (hτ : ∀ e ∈ S, e.trans φ.toOpenPartialHomeomorph ∈ τ.atlas)
    (h : ∀ x : M, ∃ e ∈ S, x ∈ e.source ∧ e x ∈ φ.source) : σ.transport φ cov = τ := by
  refine eq_of_cover ((fun e => e.trans φ.toOpenPartialHomeomorph) '' S) ?_ ?_ fun x => ?_
  · rintro _ ⟨e, he, rfl⟩
    exact σ.mem_transport φ cov (hS he)
  · rintro _ ⟨e, he, rfl⟩
    exact hτ e he
  · obtain ⟨e, he, hx, hx'⟩ := h x
    exact ⟨_, ⟨e, he, rfl⟩, hx, hx'⟩

theorem cov_comap (σ : DiffStructure I M) (φ : ModelTransfer I J)
    (cov : ∀ x : M, ∃ e ∈ σ.atlas, x ∈ e.source ∧ e x ∈ φ.source) {f : N → M}
    (hf : IsOpenEmbedding f) (x : N) :
    ∃ e ∈ (σ.comap f hf).atlas, x ∈ e.source ∧ e x ∈ φ.source := by
  have : Nonempty N := ⟨x⟩
  obtain ⟨e, he, hx, hx'⟩ := cov (f x)
  exact ⟨_, σ.mem_atlas_comap hf he, ⟨mem_univ _, hx⟩, hx'⟩

theorem transport_comap {f : N → M} (hf : IsOpenEmbedding f) :
    (σ.comap f hf).transport φ (cov_comap σ φ cov hf) = (σ.transport φ cov).comap f hf := by
  cases isEmpty_or_nonempty N
  · exact Subsingleton.elim _ _
  refine eq_transport _ φ _ (fun c => ∃ e ∈ σ.atlas, c = (hf.toOpenPartialHomeomorph f).trans e)
    ?_ ?_ fun x => ?_
  · rintro _ ⟨e, he, rfl⟩
    exact σ.mem_atlas_comap hf he
  · rintro _ ⟨e, he, rfl⟩
    rw [OpenPartialHomeomorph.trans_assoc]
    exact (σ.transport φ cov).mem_atlas_comap hf (σ.mem_transport φ cov he)
  · obtain ⟨e, he, hx, hx'⟩ := cov (f x)
    exact ⟨_, ⟨e, he, rfl⟩, ⟨mem_univ _, hx⟩, hx'⟩

def interiorTime : ModelTransfer (𝓡∂ 1) 𝓘(ℝ, ℝ) where
  toFun := Collaring.time
  invFun := Collaring.atTime
  source := {v | 0 < Collaring.time v}
  target := Ioi 0
  map_source' _ hv := hv
  map_target' r hr := by
    change 0 < Collaring.time (Collaring.atTime r)
    rw [Collaring.time_atTime_of_nonneg (le_of_lt hr)]
    exact hr
  left_inv' v _ := Collaring.atTime_time v
  right_inv' _ hr := Collaring.time_atTime_of_nonneg (le_of_lt hr)
  open_source := isOpen_lt continuous_const Collaring.continuous_time
  open_target := isOpen_Ioi
  continuousOn_toFun := Collaring.continuous_time.continuousOn
  continuousOn_invFun := Collaring.continuous_atTime.continuousOn
  smooth := Collaring.contMDiff_time.contMDiffOn
  smooth_symm := Collaring.contMDiffOn_atTime.mono Ioi_subset_Ici_self

theorem contMDiffOn_interiorSecond (I : ModelWithCorners ℝ E H) :
    ContMDiffOn (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : H → H) Collaring.time) (univ ×ˢ {v | 0 < Collaring.time v}) :=
  (contMDiff_id.prodMap Collaring.contMDiff_time).contMDiffOn

theorem contMDiffOn_interiorSecond_symm (I : ModelWithCorners ℝ E H) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod (𝓡∂ 1)) ∞
      (Prod.map (id : H → H) Collaring.atTime) (univ ×ˢ Ioi 0) :=
  contMDiffOn_id.prodMap (Collaring.contMDiffOn_atTime.mono Ioi_subset_Ici_self)

def interiorSecond (I : ModelWithCorners ℝ E H) :
    ModelTransfer (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ, ℝ)) where
  toOpenPartialHomeomorph :=
    (OpenPartialHomeomorph.refl H).prod interiorTime.toOpenPartialHomeomorph
  smooth := by
    have h := contMDiffOn_interiorSecond I
    rw [chartedSpaceSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  smooth_symm := by
    have h := contMDiffOn_interiorSecond_symm I
    rw [chartedSpaceSelf_prod, chartedSpaceSelf_prod] at h
    exact h

def lineModel (n : ℕ) :
    ModelEquiv ((manifoldModel (n + 1)).prod 𝓘(ℝ, ℝ)) (manifoldModel (n + 2)) :=
  let lin : ((Fin (n + 1) → ℝ) × ℝ) ≃L[ℝ] (Fin (n + 2) → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => Fin.snoc (α := fun _ => ℝ) p.1 p.2
        invFun := fun v => (fun i => v i.castSucc, v (Fin.last (n + 1)))
        map_add' := fun p q => funext fun i => by
          induction i using Fin.lastCases with
          | last => simp
          | cast i => simp
        map_smul' := fun c p => funext fun i => by
          induction i using Fin.lastCases with
          | last => simp
          | cast i => simp
        left_inv := fun p => Prod.ext (funext fun i => by simp) (by simp)
        right_inv := fun v => funext fun i => by
          induction i using Fin.lastCases with
          | last => simp
          | cast i => simp }
  have zero : ∀ i : Fin (n + 2), i.val = 0 → i = (0 : Fin (n + 1)).castSucc := fun _ h => Fin.ext h
  have first : ∀ p, lin p (0 : Fin (n + 1)).castSucc = p.1 0 := fun p =>
    Fin.snoc_castSucc (α := fun _ => ℝ) p.2 p.1 0
  let half : ModelProd (ManifoldHalfSpace (n + 1)) ℝ ≃ₜ ManifoldHalfSpace (n + 2) :=
    { toFun := fun p => ⟨lin (p.1.1, p.2), fun i h => by
        rw [zero i h, first]
        exact p.1.2 0 rfl⟩
      invFun := fun w => (⟨(lin.symm w.1).1, fun i h => by
        obtain rfl : i = 0 := Fin.ext h
        rw [← first (lin.symm w.1), lin.apply_symm_apply]
        exact w.2 _ rfl⟩, (lin.symm w.1).2)
      left_inv := fun p => by
        have h := lin.symm_apply_apply (p.1.1, p.2)
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (lin.symm (lin (p.1.1, p.2))).1 = p.1.1
          rw [h]
        · change (lin.symm (lin (p.1.1, p.2))).2 = p.2
          rw [h]
      right_inv := fun w => Subtype.ext (lin.apply_symm_apply w.1)
      continuous_toFun := by
        refine Continuous.subtype_mk (lin.continuous.comp ?_) _
        exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      continuous_invFun := by
        have c : Continuous fun w : ManifoldHalfSpace (n + 2) => lin.symm w.1 :=
          lin.symm.continuous.comp continuous_subtype_val
        exact ((continuous_fst.comp c).subtype_mk _).prodMk (continuous_snd.comp c) }
  ⟨half, lin, fun _ => rfl⟩

end Novikov.DiffStructure
