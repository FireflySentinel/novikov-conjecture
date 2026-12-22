module

public import Novikov.Fibering.ChapterVI.CutTotal
public import Novikov.Fibering.ChapterVI.Ehresmann
public import Novikov.WallSurgery.Normal.Boundary

@[expose] public section

noncomputable section

open Set Function Topology Filter
open Novikov.SmoothCobordism Novikov.HomotopySphere Novikov.Fibering.ChapterII
open scoped Manifold ContDiff

namespace Novikov.Fibering.ChapterVI

universe u

variable {k : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 2))}
  {B : CompactManifold.{u} (closedModel (k + 1))} {β : BoundaryParametrization B M}
  {g : C(M, Circle)} (hg : RegularAtOne β g)

theorem contMDiff_total_fst :
    ContMDiff (cobordismModel (k + 1)) (manifoldModel (k + 2)) ∞
      (fun w : total hg => (w : Cut g).1.1) := by
  intro w
  obtain ⟨d, hd⟩ := exists_cutData hg (w : Cut g)
  set I := cobordismModel (k + 1)
  set J := manifoldModel (k + 2)
  have hsrc : (d.source : Set (total hg)) ∈ 𝓝 w := d.isOpen_source.mem_nhds hd
  have h1 : ContMDiffOn I 𝓘(ℝ, (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞
      (fun y : total hg => I (d.chart y)) d.source :=
    OpenPartialHomeomorph.contMDiffOn_extend (I := I) (M := (total hg).carrier)
      (chart_mem_maximalAtlas_total hg d)
  have h2 : ContMDiffOn I 𝓘(ℝ, Fin (k + 2) → ℝ) ∞
      (fun y : total hg => uncollar d.sign d.shift (I (d.chart y))) d.source :=
    (contDiff_uncollar d.sign d.shift).contMDiff.comp_contMDiffOn h1
  have h3 : ContMDiffOn 𝓘(ℝ, Fin (k + 2) → ℝ) J ∞ (d.e.extend J).symm (d.e.extend J).target := by
    rw [d.e.extend_target']
    exact contMDiffOn_extend_symm d.mem
  have hkey (y : total hg) (hy : (y : Cut g) ∈ d.source) :
      uncollar d.sign d.shift (I (d.chart y)) = d.e.extend J (y : Cut g).1.1 := by
    change uncollar d.sign d.shift (I (d.toY y)) = _
    rw [d.model_toY hy, uncollar_collar d.sign_mul_sign]
    rfl
  have h4 : ContMDiffOn I J ∞
      (fun y : total hg => (d.e.extend J).symm (uncollar d.sign d.shift (I (d.chart y))))
      d.source :=
    h3.comp h2 fun y hy => by
      rw [mem_preimage, hkey y hy]
      exact (d.e.extend J).map_source (by rw [d.e.extend_source]; exact hy.1)
  refine (h4.contMDiffAt hsrc).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with y hy
  rw [hkey y hy, (d.e.extend J).left_inv (by rw [d.e.extend_source]; exact hy.1)]

theorem contMDiff_total_snd :
    ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ (fun w : total hg => (w : Cut g).1.2) := by
  intro w
  set z := g (w : Cut g).1.1 with hz
  have hc : Continuous fun y : total hg => (y : Cut g).1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hmem : (w : Cut g).1.1 ∈ angleDomain g z := mem_angleDomain g _
  have h1 : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞
      (fun y : total hg => (w : Cut g).1.2 + angle g z (y : Cut g).1.1) w := by
    have h0 : ContMDiffAt (manifoldModel (k + 2)) 𝓘(ℝ) ∞ (angle g z) (w : Cut g).1.1 :=
      (contMDiffOn_angle hg.smooth z).contMDiffAt
        ((isOpen_angleDomain g.continuous z).mem_nhds hmem)
    have h2 : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞
        (fun y : total hg => angle g z (y : Cut g).1.1) w :=
      ContMDiffAt.comp (f := fun y : total hg => (y : Cut g).1.1) w h0
        (contMDiff_total_fst hg w)
    exact contMDiffAt_const.add h2
  refine h1.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ y : total hg in 𝓝 w,
      |(y : Cut g).1.2 - ((w : Cut g).1.2 + angle g z (y : Cut g).1.1)| < Real.pi := by
    have hcont : ContinuousAt (fun y : total hg =>
        |(y : Cut g).1.2 - ((w : Cut g).1.2 + angle g z (y : Cut g).1.1)|) w :=
      (hc.continuousAt.sub h1.continuousAt).abs
    refine hcont.eventually (gt_mem_nhds ?_)
    change |(w : Cut g).1.2 - ((w : Cut g).1.2 + angle g z (w : Cut g).1.1)| < Real.pi
    rw [hz, angle_self_value, add_zero, sub_self, abs_zero]
    exact Real.pi_pos
  filter_upwards [h3] with y hy
  have he : Circle.exp (y : Cut g).1.2 =
      Circle.exp ((w : Cut g).1.2 + angle g z (y : Cut g).1.1) := by
    rw [Circle.exp_add, (y : Cut g).2.1, (w : Cut g).2.1, ← hz]
    exact eq_mul_exp_angle g z _
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
  have h4 : n = 0 := by
    rw [hn, add_sub_cancel_left] at hy
    have hpi := Real.pi_pos
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at hy
    have h5 : |(n : ℝ)| < 1 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon)
        (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
      linarith
    have : |n| < 1 := by exact_mod_cast h5
    exact Int.abs_lt_one_iff.1 this
  rw [hn, h4, Int.cast_zero, zero_mul, add_zero]

theorem contMDiffAt_into_total {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {h : N → total hg} {x : N} (hc : ContinuousAt h x)
    (hh : ContMDiffAt I (manifoldModel (k + 2)) ∞ (fun x => (h x : Cut g).1.1) x) :
    ContMDiffAt I (cobordismModel (k + 1)) ∞ h x := by
  obtain ⟨d, hd⟩ := exists_cutData hg (h x : Cut g)
  set I' := cobordismModel (k + 1)
  set J := manifoldModel (k + 2)
  have hsrc : (d.source : Set (total hg)) ∈ 𝓝 (h x) := d.isOpen_source.mem_nhds hd
  have hev : ∀ᶠ y in 𝓝 x, (h y : Cut g) ∈ d.source := hc.preimage_mem_nhds hsrc
  have h1 : ContMDiffAt I 𝓘(ℝ, Fin (k + 2) → ℝ) ∞
      (fun y => d.e.extend J (h y : Cut g).1.1) x :=
    ((d.e.contMDiffOn_extend d.mem).contMDiffAt (d.e.open_source.mem_nhds hd.1)).comp x hh
  have h2 : ContMDiffAt I 𝓘(ℝ, (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞
      (fun y => collar d.sign d.shift (d.e.extend J (h y : Cut g).1.1)) x :=
    (contDiff_collar d.sign d.shift).contMDiff.contMDiffAt.comp x h1
  let ψ : OpenPartialHomeomorph (total hg)
      (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) := d.chart
  have he : ψ.extend I' (h x) = collar d.sign d.shift (d.e.extend J (h x : Cut g).1.1) :=
    d.model_toY hd
  have h3 : ContMDiffOn 𝓘(ℝ, (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) I' ∞
      (ψ.extend I').symm (ψ.extend I').target := by
    rw [OpenPartialHomeomorph.extend_target']
    exact contMDiffOn_extend_symm (I := I') (M := (total hg).carrier)
      (chart_mem_maximalAtlas_total hg d)
  have h4 : ContMDiffWithinAt 𝓘(ℝ, (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) I' ∞
      (ψ.extend I').symm (range I') (ψ.extend I' (h x)) := by
    have hm : ψ.extend I' (h x) ∈ (ψ.extend I').target :=
      (ψ.extend I').map_source (by rw [OpenPartialHomeomorph.extend_source]; exact hd)
    exact (h3 _ hm).mono_of_mem_nhdsWithin
      (OpenPartialHomeomorph.extend_target_mem_nhdsWithin (I := I')
        ψ hd)
  have h5 : ContMDiffAt I I' ∞
      (fun y => (ψ.extend I').symm
        (collar d.sign d.shift (d.e.extend J (h y : Cut g).1.1))) x := by
    refine ContMDiffWithinAt.contMDiffAt (s := univ) ?_ univ_mem
    rw [he] at h4
    refine (ContMDiffWithinAt.comp' x h4 h2.contMDiffWithinAt).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin ?_)
    rw [nhdsWithin_univ]
    filter_upwards [hev] with y hy
    change collar d.sign d.shift (d.e.extend J (h y : Cut g).1.1) ∈ range I'
    have e1 : I' (d.chart (h y)) = collar d.sign d.shift (d.e.extend J (h y : Cut g).1.1) :=
      d.model_toY hy
    rw [← e1]
    exact mem_range_self _
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [hev] with y hy
  have e1 : collar d.sign d.shift (d.e.extend J (h y : Cut g).1.1) = ψ.extend I' (h y) :=
    (d.model_toY hy).symm
  rw [e1]
  exact ((ψ.extend I').left_inv
    (by rw [OpenPartialHomeomorph.extend_source]; exact hy)).symm

theorem contMDiffAt_into_fibre {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {h : N → fibre hg} {x : N} (hc : ContinuousAt h x)
    (hh : ContMDiffAt I (manifoldModel (k + 2)) ∞ (fun x => (h x : {m : M // g m = 1}).1) x) :
    ContMDiffAt I (manifoldModel (k + 1)) ∞ h x := by
  let J := manifoldModel (k + 2)
  set m : {m : M // g m = 1} := h x with hm
  set e := adaptedChart hg m with he
  refine contMDiffAt_iff_target.2 ⟨hc, ?_⟩
  have h1 : ContMDiffAt I 𝓘(ℝ, Fin (k + 2) → ℝ) ∞
      (fun w => e.extend J (h w : {m : M // g m = 1}).1) x :=
    ((e.contMDiffOn_extend (adaptedChart_mem hg m)).contMDiffAt
      (e.open_source.mem_nhds (mem_adaptedChart_source hg m))).comp x hh
  exact contDiff_initL.contMDiff.contMDiffAt.comp x h1

theorem mem_boundary_fibre_iff (y : fibre hg) :
    y ∈ (manifoldModel (k + 1)).boundary (fibre hg).carrier ↔
      (y : {m : M // g m = 1}).1 ∈ (manifoldModel (k + 2)).boundary M := by
  let c : OpenPartialHomeomorph (fibre hg).carrier (ManifoldHalfSpace (k + 1)) :=
    fibreChart hg (y : {m : M // g m = 1})
  have h0 : c ∈ atlas (ManifoldHalfSpace (k + 1)) (fibre hg).carrier :=
    mem_range_self (f := fibreChart hg) (y : {m : M // g m = 1})
  have h1 := mem_boundary_iff_coordinate (W := (fibre hg).carrier) h0 (w := y)
    (mem_adaptedChart_source hg (y : {m : M // g m = 1}))
  refine h1.trans (Iff.symm ?_)
  exact mem_boundary_iff_adaptedChart hg (y : {m : M // g m = 1})
    (mem_adaptedChart_source hg (y : {m : M // g m = 1}))

include hg in
theorem exists_boundaryFlow
    (hbs : ∀ b, Surjective (mfderiv (closedModel (k + 1)) (𝓡 1) (g ∘ β) b)) :
    ∃ (S : Set M) (Φ : M → ℝ → M), IsOpen S ∧ (manifoldModel (k + 2)).boundary M ⊆ S ∧
      ContMDiff ((manifoldModel (k + 2)).prod 𝓘(ℝ)) (manifoldModel (k + 2)) ∞
        (fun z : M × ℝ => Φ z.1 z.2) ∧
      (∀ x, Φ x 0 = x) ∧ (∀ x s t, Φ (Φ x s) t = Φ x (s + t)) ∧
        (∀ x t, Φ x t ∈ (manifoldModel (k + 2)).boundary M ↔
          x ∈ (manifoldModel (k + 2)).boundary M) ∧
          ∀ x t, (∀ s ∈ uIcc 0 t, Φ x s ∈ S) → g (Φ x t) = g x * Circle.exp t := by
  have hsub : IsOpen {x : M | Surjective (mfderiv (manifoldModel (k + 2)) (𝓡 1) g x)} := by
    have h := isOpen_setOf_surjective_perturb (k := k + 1) (g := g) (ρ := 0) hg.smooth
      contMDiff_const
    have e : perturb g 0 0 = g := ContinuousMap.ext fun x => by
      change g x * Circle.exp (0 * 0) = g x
      rw [zero_mul, Circle.exp_zero, mul_one]
    have h2 := h.preimage (Continuous.prodMk_right (X := ℝ) (0 : ℝ))
    change IsOpen {x : M | Surjective
      (mfderiv (manifoldModel (k + 2)) (𝓡 1) (perturb g 0 0) x)} at h2
    rwa [e] at h2
  have hbsurj (b : B) : Surjective (mfderiv (manifoldModel (k + 2)) (𝓡 1) g (β b)) := by
    have h1 := mfderiv_comp b (I := closedModel (k + 1)) (I' := manifoldModel (k + 2))
      (I'' := 𝓡 1) (hg.smooth.mdifferentiableAt (by simp))
      (β.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
    have h2 := hbs b
    rw [h1] at h2
    exact Surjective.of_comp h2
  have hbsub : (manifoldModel (k + 2)).boundary M ⊆
      {x : M | Surjective (mfderiv (manifoldModel (k + 2)) (𝓡 1) g x)} := by
    intro x hx
    rw [← β.range_eq] at hx
    obtain ⟨b, rfl⟩ := hx
    exact hbsurj b
  have hbc : IsClosed ((manifoldModel (k + 2)).boundary M) :=
    (manifoldModel (k + 2)).isClosed_boundary (M := M) (n := ∞) (by simp)
  obtain ⟨S, hSo, hbS, hSc⟩ := normal_exists_closure_subset hbc hsub hbsub
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := exists_angularFlow (β := β) hg.smooth hSo fun x => by
    by_cases hx : x ∈ closure S
    · exact Or.inl ⟨hSc hx, fun b _ => hbs b⟩
    · exact Or.inr ⟨(closure S)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hx,
        fun y hy => ⟨fun h => hy (subset_closure h), fun h => hy (subset_closure (hbS h))⟩⟩
  exact ⟨S, Φ, hSo, hbS, h1, h2, h3, h4, h5⟩

theorem isSmoothEmbedding_comp_diffeo {E E' H G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace G] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' G}
    {P Q N : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [TopologicalSpace N]
    [ChartedSpace G N] [IsManifold J ∞ N] {f : Q → N}
    (hf : Manifold.IsSmoothEmbedding I J ∞ f) (ψ : P ≃ₘ⟮I, I⟯ Q) :
    Manifold.IsSmoothEmbedding I J ∞ (f ∘ ψ) := by
  refine ⟨?_, hf.isEmbedding.comp ψ.toHomeomorph.isEmbedding⟩
  have hi := hf.isImmersion.isImmersionOfComplement_complement
  refine Manifold.IsImmersionOfComplement.isImmersion
    (F := hf.isImmersion.complement) fun x => ?_
  set h := hi (ψ x) with hh
  set d := ψ.toHomeomorph.toOpenPartialHomeomorph.trans h.domChart with hd
  have hdm : d ∈ IsManifold.maximalAtlas I ∞ P := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn d ?_ ?_
    · have h1 : ContMDiffOn I I ∞ h.domChart h.domChart.source :=
        contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
      exact h1.comp ψ.contMDiff.contMDiffOn fun y hy => hy.2
    · have h1 : ContMDiffOn I I ∞ h.domChart.symm h.domChart.target :=
        contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
      exact ψ.symm.contMDiff.comp_contMDiffOn (h1.mono fun y hy => hy.1)
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (hf.isEmbedding.continuous.comp ψ.continuous).continuousAt h.equiv d h.codChart
    ⟨mem_univ _, h.mem_domChart_source⟩ h.mem_codChart_source hdm h.codChart_mem_maximalAtlas
    fun u hu => ?_
  rw [OpenPartialHomeomorph.extend_target] at hu
  have hu' : u ∈ (h.domChart.extend I).target := by
    rw [OpenPartialHomeomorph.extend_target]
    exact ⟨hu.1.1, hu.2⟩
  have hw := h.writtenInCharts hu'
  have e : ψ ((d.extend I).symm u) = (h.domChart.extend I).symm u :=
    ψ.apply_symm_apply _
  change (h.codChart.extend J) (f (ψ ((d.extend I).symm u))) = _
  rw [e]
  exact hw

end Novikov.Fibering.ChapterVI
