module

public import Novikov.SmoothStructure.Concordance.CornerCollar
public import Novikov.SmoothStructure.Concordance.Boundaryless
public import Novikov.SmoothStructure.Collar.Existence

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov.Concordance

open DiffStructure
open SmoothCobordism (closedModel)

def toHalf (k : ℕ) : ModelTransfer 𝓘(ℝ, Fin (k + 1) → ℝ) (manifoldModel (k + 1)) where
  toFun u := (manifoldModel (k + 1)).symm (Fin.cons (Real.exp (u 0)) (Fin.tail u))
  invFun v := Fin.cons (Real.log (v.1 0)) (Fin.tail v.1)
  source := univ
  target := {v | 0 < v.1 0}
  map_source' u _ := by
    have e : manifoldModel (k + 1) ((manifoldModel (k + 1)).symm
        (Fin.cons (Real.exp (u 0)) (Fin.tail u))) = Fin.cons (Real.exp (u 0)) (Fin.tail u) :=
      (manifoldModel (k + 1)).right_inv (mem_range_manifoldModel.2 (Real.exp_pos _).le)
    change 0 < (manifoldModel (k + 1) ((manifoldModel (k + 1)).symm
      (Fin.cons (Real.exp (u 0)) (Fin.tail u)))) 0
    rw [e]
    exact Real.exp_pos _
  map_target' _ _ := mem_univ _
  left_inv' u _ := by
    have e : ((manifoldModel (k + 1)).symm (Fin.cons (Real.exp (u 0)) (Fin.tail u))).1
        = Fin.cons (Real.exp (u 0)) (Fin.tail u) :=
      (manifoldModel (k + 1)).right_inv (mem_range_manifoldModel.2 (Real.exp_pos _).le)
    change Fin.cons (Real.log (((manifoldModel (k + 1)).symm
      (Fin.cons (Real.exp (u 0)) (Fin.tail u))).1 0)) (Fin.tail ((manifoldModel (k + 1)).symm
      (Fin.cons (Real.exp (u 0)) (Fin.tail u))).1) = u
    rw [e, Fin.cons_zero, Real.log_exp, Fin.tail_cons, Fin.cons_self_tail]
  right_inv' v hv := by
    have e : Fin.cons (Real.exp ((Fin.cons (Real.log (v.1 0)) (Fin.tail v.1) :
          Fin (k + 1) → ℝ) 0)) (Fin.tail (Fin.cons (Real.log (v.1 0)) (Fin.tail v.1) :
          Fin (k + 1) → ℝ)) = v.1 := by
      rw [Fin.cons_zero, Real.exp_log hv, Fin.tail_cons, Fin.cons_self_tail]
    change (manifoldModel (k + 1)).symm _ = v
    rw [e]
    exact (manifoldModel (k + 1)).left_inv v
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)
  continuousOn_toFun := by
    refine ((manifoldModel (k + 1)).continuous_symm.comp ?_).continuousOn
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero => exact Real.continuous_exp.comp (continuous_apply 0)
    | succ j => exact continuous_apply j.succ
  continuousOn_invFun := by
    refine continuousOn_pi.2 fun i => ?_
    induction i using Fin.cases with
    | zero =>
      exact ((continuous_apply 0).comp continuous_subtype_val).continuousOn.log
        fun v hv => ne_of_gt hv
    | succ j => exact ((continuous_apply j.succ).comp continuous_subtype_val).continuousOn
  smooth := by
    have s : ContDiff ℝ ∞ fun u : Fin (k + 1) → ℝ =>
        (Fin.cons (Real.exp (u 0)) (Fin.tail u) : Fin (k + 1) → ℝ) := by
      refine contDiff_pi.2 fun i => ?_
      induction i using Fin.cases with
      | zero =>
        change ContDiff ℝ ∞ fun u : Fin (k + 1) → ℝ => Real.exp (u 0)
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) 0).contDiff.exp
      | succ j =>
        change ContDiff ℝ ∞ fun u : Fin (k + 1) → ℝ => u j.succ
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) j.succ).contDiff
    refine (((manifoldModel (k + 1)).contMDiffOn_symm (n := ∞)).comp_contMDiff s.contMDiff
      fun u => ?_).contMDiffOn
    exact mem_range_manifoldModel.2 (Real.exp_pos _).le
  smooth_symm := by
    have s : ContDiffOn ℝ ∞ (fun w : Fin (k + 1) → ℝ =>
        (Fin.cons (Real.log (w 0)) (Fin.tail w) : Fin (k + 1) → ℝ)) {w | 0 < w 0} := by
      refine contDiffOn_pi.2 fun i => ?_
      induction i using Fin.cases with
      | zero =>
        change ContDiffOn ℝ ∞ (fun w : Fin (k + 1) → ℝ => Real.log (w 0)) {w | 0 < w 0}
        exact (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (k + 1) => ℝ) 0).contDiff.contDiffOn.log fun w hw => ne_of_gt hw
      | succ j =>
        change ContDiffOn ℝ ∞ (fun w : Fin (k + 1) → ℝ => w j.succ) {w | 0 < w 0}
        exact (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (k + 1) => ℝ) j.succ).contDiff.contDiffOn
    exact s.contMDiffOn.comp ((manifoldModel (k + 1)).contMDiff (n := ∞)).contMDiffOn
      fun v hv => hv

def prodRefl {E H E' H' E'' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} (φ : ModelTransfer I J)
    (K : ModelWithCorners ℝ E'' H'') : ModelTransfer (I.prod K) (J.prod K) where
  toOpenPartialHomeomorph := φ.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl H'')
  smooth := by
    have a : ContMDiffOn (I.prod K) J ∞ (fun p : H × H'' => φ.toOpenPartialHomeomorph p.1)
        (φ.source ×ˢ univ) := φ.smooth.comp contMDiff_fst.contMDiffOn fun _ h => h.1
    have b := a.prodMk (I' := J) (J' := K) (g := Prod.snd) contMDiff_snd.contMDiffOn
    rw [chartedSpaceSelf_prod, chartedSpaceSelf_prod] at b
    exact b
  smooth_symm := by
    have a : ContMDiffOn (J.prod K) I ∞ (fun p : H' × H'' => φ.toOpenPartialHomeomorph.symm p.1)
        (φ.target ×ˢ univ) := φ.smooth_symm.comp contMDiff_fst.contMDiffOn fun _ h => h.1
    have b := a.prodMk (I' := I) (J' := K) (g := Prod.snd) contMDiff_snd.contMDiffOn
    rw [chartedSpaceSelf_prod, chartedSpaceSelf_prod] at b
    exact b

theorem transport_inj {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X]
    {σ τ : DiffStructure I X} (φ : ModelTransfer I J)
    (c : ∀ x : X, ∃ e ∈ σ.atlas, x ∈ e.source ∧ e x ∈ φ.source)
    (d : ∀ x : X, ∃ e ∈ τ.atlas, x ∈ e.source ∧ e x ∈ φ.source)
    (h : σ.transport φ c = τ.transport φ d) : σ = τ := by
  refine eq_of_smooth_id ?_ ?_
  · have a := (smooth_transport σ φ c).1
    rw [h] at a
    exact (smooth_transport τ φ d).2.comp a
  · have a := (smooth_transport τ φ d).1
    rw [← h] at a
    exact (smooth_transport σ φ c).2.comp a

theorem prod_ofChartedSpace {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (X Y : Type*)
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [TopologicalSpace Y]
    [ChartedSpace H' Y] [IsManifold J ∞ Y] :
    (ofChartedSpace I X).prod (ofChartedSpace J Y) = ofChartedSpace (I.prod J) (X × Y) := by
  refine eq_of_cover {c | ∃ a ∈ atlas H X, ∃ b ∈ atlas H' Y, c = a.prod b} ?_ ?_ fun x => ?_
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact prod_mem_atlas _ _ (IsManifold.subset_maximalAtlas ha)
      (IsManifold.subset_maximalAtlas hb)
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact IsManifold.mem_maximalAtlas_prod (IsManifold.subset_maximalAtlas ha)
      (IsManifold.subset_maximalAtlas hb)
  · exact ⟨_, ⟨chartAt H x.1, chart_mem_atlas H x.1, chartAt H' x.2, chart_mem_atlas H' x.2, rfl⟩,
      mem_chart_source H x.1, mem_chart_source H' x.2⟩

theorem ofChartedSpace_self {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    (σ : DiffStructure I X) :
    letI := σ.chartedSpace
    haveI := σ.isManifold
    ofChartedSpace I X = σ := by
  let _ := σ.chartedSpace
  have := σ.isManifold
  refine (eq_of_subset_atlas fun e he => ?_).symm
  exact IsManifold.subset_maximalAtlas he

def collarBase (n : ℕ) :
    ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1) ≃ₜ ManifoldHalfSpace (n + 1) where
  toFun p := ⟨Fin.cons (p.2.1 0) p.1, fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact p.2.2⟩
  invFun q := (Fin.tail q.1, ⟨EuclideanSpace.single 0 (q.1 0), by simpa using q.2 0 rfl⟩)
  left_inv p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change (EuclideanSpace.single (0 : Fin 1) (p.2.1 0)) 0 = p.2.1 0
    simp
  right_inv q := by
    refine Subtype.ext ?_
    change Fin.cons ((EuclideanSpace.single (0 : Fin 1) (q.1 0)) 0) (Fin.tail q.1) = q.1
    have e : (EuclideanSpace.single (0 : Fin 1) (q.1 0)) 0 = q.1 0 := by simp
    rw [e, Fin.cons_self_tail]
  continuous_toFun := by
    have h : Continuous fun p : (Fin n → ℝ) × EuclideanHalfSpace 1 =>
        (Fin.cons (p.2.1 0) p.1 : Fin (n + 1) → ℝ) := by
      refine continuous_pi fun i => ?_
      induction i using Fin.cases with
      | zero =>
        exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)
      | succ j => exact (continuous_apply j).comp continuous_fst
    exact h.subtype_mk _
  continuous_invFun := by
    have a : Continuous fun q : ManifoldHalfSpace (n + 1) => q.1 := continuous_subtype_val
    have t : Continuous fun q : ManifoldHalfSpace (n + 1) => Fin.tail q.1 :=
      continuous_pi fun i => (continuous_apply i.succ).comp a
    have s : Continuous fun q : ManifoldHalfSpace (n + 1) =>
        EuclideanSpace.single (0 : Fin 1) (q.1 0) := by
      have e : (fun q : ManifoldHalfSpace (n + 1) => EuclideanSpace.single (0 : Fin 1) (q.1 0))
          = fun q => q.1 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        funext q
        ext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp
      rw [e]
      exact ((continuous_apply 0).comp a).smul continuous_const
    exact t.prodMk (s.subtype_mk _)

def collarLinear (n : ℕ) :
    ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun p := Fin.cons (p.2 0) p.1
  invFun q := (Fin.tail q, EuclideanSpace.single 0 (q 0))
  map_add' a b := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  map_smul' c a := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  left_inv p := by
    refine Prod.ext rfl ?_
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change (EuclideanSpace.single (0 : Fin 1) (p.2 0)) 0 = p.2 0
    simp
  right_inv q := by
    change Fin.cons ((EuclideanSpace.single (0 : Fin 1) (q 0)) 0) (Fin.tail q) = q
    have e : (EuclideanSpace.single (0 : Fin 1) (q 0)) 0 = q 0 := by simp
    rw [e, Fin.cons_self_tail]

def collarEquiv (n : ℕ) : ModelEquiv ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) where
  base := collarBase n
  linear := (collarLinear n).toContinuousLinearEquiv
  comm _ := rfl

section Collar

variable {n : ℕ} {X : Type*} [MetricSpace X]

theorem exists_structure_collar (σ : DiffStructure (manifoldModel (n + 1)) X) :
    letI := σ.chartedSpace
    haveI := σ.isManifold
    ∃ (c : (manifoldModel (n + 1)).boundary X × Collaring.Time → X) (co : IsOpenEmbedding c),
      (∀ b, c (b, 0) = b.1) ∧
      σ.comap c co = ((ofChartedSpace (closedModel n)
        ((manifoldModel (n + 1)).boundary X)).prod halfline).changeModel (collarEquiv n) := by
  let _ := σ.chartedSpace
  have := σ.isManifold
  obtain ⟨c, cs, c0⟩ := Collaring.exists_boundary_collar (n := n) (M := X)
  refine ⟨c, cs.isOpenEmbedding, c0, ?_⟩
  cases isEmpty_or_nonempty ((manifoldModel (n + 1)).boundary X × Collaring.Time) with
  | inl h =>
    refine DiffStructure.ext (Set.ext fun a => iff_of_eq ?_)
    exact congrArg (fun τ => a ∈ DiffStructure.atlas τ) (Subsingleton.elim _ _)
  | inr h =>
  have p : (ofChartedSpace (closedModel n) ((manifoldModel (n + 1)).boundary X)).prod halfline
      = ofChartedSpace ((closedModel n).prod (𝓡∂ 1))
        ((manifoldModel (n + 1)).boundary X × Collaring.Time) :=
    prod_ofChartedSpace _ _ _ _
  have s : ofChartedSpace (manifoldModel (n + 1)) X = σ := ofChartedSpace_self σ
  rw [p]
  have id1 := smooth_id_changeModel (ofChartedSpace ((closedModel n).prod (𝓡∂ 1))
    ((manifoldModel (n + 1)).boundary X × Collaring.Time)) (collarEquiv n)
  refine comap_eq_of_smooth cs.isOpenEmbedding ?_
    (leftInverse_invFun cs.isOpenEmbedding.injective) ?_
  · have a : (ofChartedSpace ((closedModel n).prod (𝓡∂ 1))
        ((manifoldModel (n + 1)).boundary X × Collaring.Time)).Smooth
          (ofChartedSpace (manifoldModel (n + 1)) X) c :=
      smooth_ofChartedSpace cs.isLocalDiffeomorph.contMDiff
    rw [s] at a
    exact a.comp id1.2
  · have a : (ofChartedSpace (manifoldModel (n + 1)) X).SmoothOn (ofChartedSpace
        ((closedModel n).prod (𝓡∂ 1)) ((manifoldModel (n + 1)).boundary X × Collaring.Time))
          (invFun c) (range c) := by
      refine smoothOn_ofChartedSpace cs.isOpenEmbedding.isOpen_range ?_
      rintro _ ⟨x, rfl⟩
      have hx := cs.isLocalDiffeomorph x
      have y : c x ∈ hx.localInverse.source := hx.localInverse_mem_source
      have s' : ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞
          hx.localInverse (c x) :=
        hx.localInverse.contMDiffOn_toFun.contMDiffAt
          (hx.localInverse_open_source.mem_nhds y)
      refine (s'.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hx.localInverse_open_source.mem_nhds y] with z hz
      have e : c (hx.localInverse z) = z := hx.localInverse_right_inv hz
      conv_lhs => rw [← e]
      exact leftInverse_invFun cs.isOpenEmbedding.injective _
    rw [s] at a
    exact SmoothOn.trans (f := invFun c) (g := id) a (Smooth.smoothOn id1.1 univ)
      (mapsTo_univ _ _)

end Collar

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]

theorem exists_boundary_product_collar (σ : DiffStructure (manifoldModel (n + 1)) M) :
    ∃ (c : (manifoldModel (n + 1)).boundary M × Collaring.Time → M) (co : IsOpenEmbedding c),
      (∀ b, c (b, 0) = b.1) ∧
      σ.comap c co = (((boundaryFaceData σ).structure').prod halfline).changeModel
        (collarEquiv n) := by
  have bq : @ModelWithCorners.boundary ℝ _ _ _ _ _ _ (manifoldModel (n + 1)) M _ σ.chartedSpace
      = (manifoldModel (n + 1)).boundary M := DiffStructure.boundary_eq σ
  obtain ⟨c, co, c0, ce⟩ := exists_structure_collar σ
  set e := Homeomorph.setCongr bq.symm with he
  have eo : IsOpenEmbedding (Prod.map e (id : Collaring.Time → Collaring.Time)) :=
    e.isOpenEmbedding.prodMap IsOpenEmbedding.id
  have face : (boundaryFaceData σ).structure'
      = (letI := σ.chartedSpace
        haveI := σ.isManifold
        (ofChartedSpace (closedModel n)
          ((manifoldModel (n + 1)).boundary M)).comap e e.isOpenEmbedding) := by
    cases isEmpty_or_nonempty ((manifoldModel (n + 1)).boundary M) with
    | inl h =>
      refine DiffStructure.ext (Set.ext fun a => iff_of_eq ?_)
      exact congrArg (fun τ => a ∈ DiffStructure.atlas τ) (Subsingleton.elim _ _)
    | inr h =>
    set F := boundaryFaceData σ with hF
    have ad : ∀ a : OpenPartialHomeomorph M (ManifoldHalfSpace (n + 1)), F.Adapted a :=
      fun a p hp => by
        rw [Subtype.range_coe]
        exact mem_boundary_iff_coord hp
    refine eq_of_cover (range fun y : (manifoldModel (n + 1)).boundary M =>
      F.chart (σ.cover y.1).choose (ad _)) ?_ ?_ fun y => ⟨_, ⟨y, rfl⟩, ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact F.chart_mem_atlas (σ.cover y.1).choose_spec.1 (ad _)
    · rintro _ ⟨y, rfl⟩
      let _ := σ.chartedSpace
      have := σ.isManifold
      set τ₀ := ofChartedSpace (closedModel n)
        (@ModelWithCorners.boundary ℝ _ _ _ _ _ _ (manifoldModel (n + 1)) M _ σ.chartedSpace)
        with hτ
      have bm : Collaring.boundaryChart (e y) ∈ τ₀.atlas :=
        IsManifold.subset_maximalAtlas (chart_mem_atlas (Fin n → ℝ) (e y))
      have : Nonempty (@ModelWithCorners.boundary ℝ _ _ _ _ _ _ (manifoldModel (n + 1)) M _
          σ.chartedSpace) := ⟨e y⟩
      refine mem_atlas_of_eqOnSource _ (τ₀.mem_atlas_comap e.isOpenEmbedding bm) ⟨?_, ?_⟩
      · ext z
        change z.1 ∈ (σ.cover y.1).choose.source ↔ z ∈ univ ∧ _
        exact (true_and _).symm ▸ Iff.rfl
      · intro z _
        rfl
    · exact (σ.cover y.1).choose_spec.2
  refine ⟨c ∘ Prod.map e id, co.comp eo, fun b => c0 (e b), ?_⟩
  rw [← comap_comp σ eo co, ce, ← changeModel_comap,
    comap_prod _ halfline e.isOpenEmbedding IsOpenEmbedding.id, DiffStructure.comap_id, face]

theorem face_restrict_prod (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ((manifoldModel (n + 1)).boundary M) interval.boundary)
    (σ : DiffStructure (manifoldModel (n + 1)) M) (Q : Opens (M × unitInterval))
    (h : Θ.restrict Q = (σ.prod interval).restrict Q)
    (R : Opens ((manifoldModel (n + 1)).boundary M × unitInterval))
    (hR : ∀ z ∈ R, faceIncl n M z ∈ Q) :
    ((cornerData Θ hc).structure').restrict R
      = (((boundaryFaceData σ).structure').prod interval).restrict R := by
  set F := cornerData Θ hc with hF
  set E := boundaryFaceData σ with hE
  set γ := F.structure' with hγ
  set β := E.structure' with hβ
  refine restrict_eq_of_smoothOn ?_ ?_
  · have a : γ.SmoothOn Θ (faceIncl n M) R := Smooth.smoothOn F.smooth_incl R
    have b : γ.SmoothOn (σ.prod interval) (faceIncl n M) R :=
      SmoothOn.trans (f := faceIncl n M) (g := id) a (smoothOn_id_of_restrict_eq h) hR
    refine (smoothOn_iff_restrict γ (β.prod interval) id R).2 (Smooth.prodMk ?_ ?_)
    · refine E.smooth_lift ?_
      have d := SmoothOn.trans (f := faceIncl n M) (g := Prod.fst) b
        (Smooth.smoothOn (smooth_fst σ interval) univ) (mapsTo_univ _ _)
      exact (smoothOn_iff_restrict γ σ _ R).1 d
    · have d := SmoothOn.trans (f := faceIncl n M) (g := Prod.snd) b
        (Smooth.smoothOn (smooth_snd σ interval) univ) (mapsTo_univ _ _)
      exact (smoothOn_iff_restrict γ interval _ R).1 d
  · refine F.smoothOn_lift R.isOpen ?_
    have a : (β.prod interval).Smooth (σ.prod interval) (faceIncl n M) :=
      (E.smooth_incl.comp (smooth_fst β interval)).prodMk (smooth_snd β interval)
    exact SmoothOn.trans (f := faceIncl n M) (g := id) (Smooth.smoothOn a R)
      (smoothOn_id_of_restrict_eq h.symm) hR

theorem transport_boundary {k : ℕ} {X : Type*} [TopologicalSpace X]
    (σ : DiffStructure 𝓘(ℝ, Fin (k + 1) → ℝ) X)
    (cov : ∀ x : X, ∃ e ∈ σ.atlas, x ∈ e.source ∧ e x ∈ (toHalf k).source) :
    (σ.transport (toHalf k) cov).boundary = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨e, he, xe, es⟩ := cov x
  let _ := (σ.transport (toHalf k) cov).chartedSpace
  have z := (mem_boundary_iff_coord (n := k) (c := e.trans (toHalf k).toOpenPartialHomeomorph)
    (x := x) ⟨xe, es⟩).1 hx
  have a : manifoldModel (k + 1) ((manifoldModel (k + 1)).symm
      (Fin.cons (Real.exp (e x 0)) (Fin.tail (e x))))
      = Fin.cons (Real.exp (e x 0)) (Fin.tail (e x)) :=
    (manifoldModel (k + 1)).right_inv (mem_range_manifoldModel.2 (Real.exp_pos _).le)
  have b := congrFun a 0
  rw [Fin.cons_zero] at b
  exact (Real.exp_pos (e x 0)).ne' (b.symm.trans z)

end Novikov.Concordance
