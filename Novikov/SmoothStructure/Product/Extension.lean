module

public import Novikov.SmoothStructure.Product.Glue
public import Novikov.SmoothCobordism.MorseExistence.Quadrant
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff ENNReal

namespace Novikov

open DiffStructure

theorem exists_homeomorph_extend {X Y : Type*} [PseudoEMetricSpace X] [TopologicalSpace Y]
    {j : Y → X} (hj : IsOpenEmbedding j) (φ : Y ≃ₜ Y)
    (h : ∀ y, edist (j (φ y)) (j y) < infEDist (j y) (range j)ᶜ / 2) :
    ∃ H : X ≃ₜ X, (∀ y, H (j y) = j (φ y)) ∧ ∀ x ∉ range j, H x = x := by
  classical
  let f : (Y ≃ₜ Y) → X → X := fun ψ x => if hx : x ∈ range j then j (ψ hx.choose) else x
  have fj : ∀ (ψ : Y ≃ₜ Y) y, f ψ (j y) = j (ψ y) := by
    intro ψ y
    have hy : j y ∈ range j := mem_range_self y
    have e : hy.choose = y := hj.injective hy.choose_spec
    simp only [f, dite_eq_left hy, e]
  have fc : ∀ (ψ : Y ≃ₜ Y) x, x ∉ range j → f ψ x = x := fun ψ x hx => dite_eq_right hx
  have inv : ∀ ψ : Y ≃ₜ Y, LeftInverse (f ψ.symm) (f ψ) := by
    intro ψ x
    by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      rw [fj, fj, ψ.symm_apply_apply]
    · rw [fc _ _ hx, fc _ _ hx]
  have cont : ∀ ψ : Y ≃ₜ Y, (∀ y, ∀ z ∉ range j, edist (j (ψ y)) z ≤ 2 * edist (j y) z) →
      Continuous (f ψ) := by
    intro ψ hψ
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      have : ContinuousAt (f ψ ∘ j) y := by
        have e : f ψ ∘ j = j ∘ ψ := funext (fj ψ)
        rw [e]
        exact (hj.continuous.comp ψ.continuous).continuousAt
      exact hj.continuousAt_iff.1 this
    · refine EMetric.tendsto_nhds.2 fun δ hδ => ?_
      have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
      filter_upwards [Metric.eball_mem_nhds x hδ2] with z hz
      rw [fc ψ x hx]
      have key : edist (f ψ z) x ≤ 2 * edist z x := by
        by_cases hz' : z ∈ range j
        · obtain ⟨y, rfl⟩ := hz'
          rw [fj]
          exact hψ y x hx
        · rw [fc ψ z hz', two_mul]
          exact le_self_add
      refine key.trans_lt ?_
      rw [mem_eball] at hz
      calc 2 * edist z x < 2 * (δ / 2) :=
            (ENNReal.mul_lt_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).2 hz
        _ = δ := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  have near : ∀ y, ∀ z ∉ range j, 2 * edist (j (φ y)) (j y) ≤ edist (j y) z := by
    intro y z hz
    have h1 : edist (j (φ y)) (j y) ≤ infEDist (j y) (range j)ᶜ / 2 := (h y).le
    have h2 : infEDist (j y) (range j)ᶜ ≤ edist (j y) z := infEDist_le_edist_of_mem hz
    calc 2 * edist (j (φ y)) (j y) ≤ 2 * (edist (j y) z / 2) :=
          mul_le_mul_right (h1.trans (ENNReal.div_le_div_right h2 2)) 2
      _ = edist (j y) z := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  have c1 : Continuous (f φ) := by
    refine cont φ fun y z hz => ?_
    calc edist (j (φ y)) z ≤ edist (j (φ y)) (j y) + edist (j y) z := edist_triangle _ _ _
      _ ≤ edist (j y) z + edist (j y) z := by
          have a2 : edist (j (φ y)) (j y) ≤ 2 * edist (j (φ y)) (j y) := by
            rw [two_mul]
            exact le_self_add
          exact add_le_add (a2.trans (near y z hz)) le_rfl
      _ = 2 * edist (j y) z := (two_mul _).symm
  have c2 : Continuous (f φ.symm) := by
    refine cont φ.symm fun y z hz => ?_
    obtain ⟨w, rfl⟩ := φ.surjective y
    rw [φ.symm_apply_apply]
    have h2 := near w z hz
    set a := edist (j (φ w)) (j w) with ha
    set b := edist (j w) z with hb
    set c := edist (j (φ w)) z with hc
    have t1 : b ≤ a + c := by
      rw [ha, hb, hc, edist_comm (j (φ w)) (j w)]
      exact edist_triangle _ _ _
    have af : a ≠ ⊤ := ((h w).trans_le le_top).ne
    have ac : a ≤ c := by
      have : a + a ≤ a + c := by
        rw [← two_mul]
        exact h2.trans t1
      exact (ENNReal.add_le_add_iff_left af).1 this
    calc b ≤ a + c := t1
      _ ≤ c + c := add_le_add ac le_rfl
      _ = 2 * c := (two_mul _).symm
  exact ⟨⟨⟨f φ, f φ.symm, inv φ, inv φ.symm⟩, c1, c2⟩, fj φ, fc φ⟩

namespace DiffStructure

theorem isSmoothImmersion_comap {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N M' N' : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace M'] [TopologicalSpace N']
    (σ : DiffStructure I M) (τ : DiffStructure J N) {f : M' → M} {F : N' → N}
    (hf : IsOpenEmbedding f) (hF : IsOpenEmbedding F) {g : M → N} {g' : M' → N'}
    (hg : F ∘ g' = g ∘ f)
    (h : letI := σ.chartedSpace
      letI := τ.chartedSpace
      ContMDiff I J ∞ g ∧ ∀ x, Injective (mfderiv I J g x)) :
    letI := (σ.comap f hf).chartedSpace
    letI := (τ.comap F hF).chartedSpace
    ContMDiff I J ∞ g' ∧ ∀ x, Injective (mfderiv I J g' x) := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  let _ := (σ.comap f hf).chartedSpace
  let _ := (τ.comap F hF).chartedSpace
  have := σ.isManifold
  have := τ.isManifold
  have := (σ.comap f hf).isManifold
  have := (τ.comap F hF).isManifold
  cases isEmpty_or_nonempty M'
  · exact ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  have : Nonempty N' := ⟨g' (Classical.arbitrary M')⟩
  have : Nonempty M := ⟨f (Classical.arbitrary M')⟩
  have sf : ContMDiff I I ∞ f :=
    contMDiffOn_univ.1 (σ.smoothOn_comap hf)
  have sF : ContMDiff J J ∞ F := contMDiffOn_univ.1 (τ.smoothOn_comap hF)
  have sfi : ContMDiffOn I I ∞ (invFun f) (range f) := σ.smoothOn_invFun_comap hf
  have sFi : ContMDiffOn J J ∞ (invFun F) (range F) := τ.smoothOn_invFun_comap hF
  have eg : g' = invFun F ∘ g ∘ f := by
    funext x
    have e : F (g' x) = g (f x) := congrFun hg x
    rw [comp_apply, comp_apply, ← e, leftInverse_invFun hF.injective]
  have sg' : ContMDiff I J ∞ g' := by
    rw [eg]
    intro x
    have m : g (f x) ∈ range F := ⟨g' x, congrFun hg x⟩
    exact (sFi.contMDiffAt (hF.isOpen_range.mem_nhds m)).comp x ((h.1.comp sf) x)
  refine ⟨sg', fun x => ?_⟩
  have d1 := mfderiv_comp x ((sF (g' x)).mdifferentiableAt (by simp))
    ((sg' x).mdifferentiableAt (by simp))
  have d2 := mfderiv_comp x ((h.1 (f x)).mdifferentiableAt (by simp))
    ((sf x).mdifferentiableAt (by simp))
  have df : Injective (mfderiv I I f x) := by
    have si := (sfi.contMDiffAt (hf.isOpen_range.mem_nhds (mem_range_self x))).mdifferentiableAt
      (n := ∞) (by simp)
    have c := mfderiv_comp x si ((sf x).mdifferentiableAt (by simp))
    have e : invFun f ∘ f = id := (leftInverse_invFun hf.injective).comp_eq_id
    rw [e, mfderiv_id] at c
    intro u v huv
    have h1 := DFunLike.congr_fun c u
    have h2 := DFunLike.congr_fun c v
    exact h1.trans ((congrArg _ huv).trans h2.symm)
  intro u v huv
  rw [hg] at d1
  have key : mfderiv I J (g ∘ f) x u = mfderiv I J (g ∘ f) x v := by
    have h1 := DFunLike.congr_fun d1 u
    have h2 := DFunLike.congr_fun d1 v
    exact h1.trans ((congrArg _ huv).trans h2.symm)
  have h1 := DFunLike.congr_fun d2 u
  have h2 := DFunLike.congr_fun d2 v
  exact df (h.2 (f x) (h1.symm.trans (key.trans h2)))

theorem IsSliceOf.comap {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M M' P : Type*}
    [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace P]
    {σ : DiffStructure I M} {Θ : DiffStructure (I.prod J) (M × P)} {p : P}
    (h : σ.IsSliceOf Θ p) {f : M' → M} (hf : IsOpenEmbedding f) {F : M' × P → M × P}
    (hF : IsOpenEmbedding F) (e : ∀ x, F (x, p) = (f x, p)) :
    (σ.comap f hf).IsSliceOf (Θ.comap F hF) p :=
  isSmoothImmersion_comap σ Θ hf hF (g := fun x => (x, p)) (g' := fun x => (x, p))
    (funext e) h

theorem isSmoothImmersionAt_of_comap {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N M' N' : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace M']
    [TopologicalSpace N'] (σ : DiffStructure I M) (τ : DiffStructure J N) {f : M' → M}
    {F : N' → N} (hf : IsOpenEmbedding f) (hF : IsOpenEmbedding F) {g : M → N} {g' : M' → N'}
    (hg : F ∘ g' = g ∘ f)
    (h : letI := (σ.comap f hf).chartedSpace
      letI := (τ.comap F hF).chartedSpace
      ContMDiff I J ∞ g' ∧ ∀ x, Injective (mfderiv I J g' x)) (x : M') :
    letI := σ.chartedSpace
    letI := τ.chartedSpace
    ContMDiffAt I J ∞ g (f x) ∧ Injective (mfderiv I J g (f x)) := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  let _ := (σ.comap f hf).chartedSpace
  let _ := (τ.comap F hF).chartedSpace
  have := σ.isManifold
  have := τ.isManifold
  have := (σ.comap f hf).isManifold
  have := (τ.comap F hF).isManifold
  have : Nonempty M' := ⟨x⟩
  have : Nonempty N' := ⟨g' x⟩
  have sf : ContMDiff I I ∞ f := contMDiffOn_univ.1 (σ.smoothOn_comap hf)
  have sF : ContMDiff J J ∞ F := contMDiffOn_univ.1 (τ.smoothOn_comap hF)
  have sfi : ContMDiffOn I I ∞ (invFun f) (range f) := σ.smoothOn_invFun_comap hf
  have sFi : ContMDiffOn J J ∞ (invFun F) (range F) := τ.smoothOn_invFun_comap hF
  have fi : ContMDiffAt I I ∞ (invFun f) (f x) :=
    sfi.contMDiffAt (hf.isOpen_range.mem_nhds (mem_range_self x))
  have back : f (invFun f (f x)) = f x := by rw [leftInverse_invFun hf.injective x]
  have ev : g =ᶠ[𝓝 (f x)] F ∘ g' ∘ invFun f := by
    filter_upwards [hf.isOpen_range.mem_nhds (mem_range_self x)] with y hy
    obtain ⟨z, rfl⟩ := hy
    rw [comp_apply, comp_apply, leftInverse_invFun hf.injective z]
    exact (congrFun hg z).symm
  have sg : ContMDiffAt I J ∞ g (f x) :=
    (((sF.comp h.1).contMDiffAt).comp (f x) fi).congr_of_eventuallyEq ev
  refine ⟨sg, ?_⟩
  have sdf : Surjective (mfderiv I I f x) := by
    have e : f ∘ invFun f =ᶠ[𝓝 (f x)] id := by
      filter_upwards [hf.isOpen_range.mem_nhds (mem_range_self x)] with y hy
      exact invFun_eq hy
    have h1 := ((sf (invFun f (f x))).mdifferentiableAt (by simp)).hasMFDerivAt.comp (f x)
      (fi.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (hasMFDerivAt_id (I := I) (f x)).congr_of_eventuallyEq e
    have key : ∀ u, mfderiv I I f (invFun f (f x)) (mfderiv I I (invFun f) (f x) u) = u :=
      fun u => DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) u
    rw [leftInverse_invFun hf.injective x] at key
    intro u
    exact ⟨mfderiv I I (invFun f) (f x) u, key u⟩
  have dF : Injective (mfderiv J J F (g' x)) := by
    have si := (sFi.contMDiffAt
      (hF.isOpen_range.mem_nhds (mem_range_self (g' x)))).mdifferentiableAt (n := ∞) (by simp)
    have c := mfderiv_comp (g' x) si ((sF (g' x)).mdifferentiableAt (by simp))
    have e : invFun F ∘ F = id := (leftInverse_invFun hF.injective).comp_eq_id
    rw [e, mfderiv_id] at c
    intro u v huv
    have h1 := DFunLike.congr_fun c u
    have h2 := DFunLike.congr_fun c v
    exact h1.trans ((congrArg _ huv).trans h2.symm)
  intro u v huv
  obtain ⟨a, rfl⟩ := sdf u
  obtain ⟨b, rfl⟩ := sdf v
  have d1 := mfderiv_comp x ((sF (g' x)).mdifferentiableAt (by simp))
    ((h.1 x).mdifferentiableAt (by simp))
  have d2 := mfderiv_comp x (sg.mdifferentiableAt (by simp)) ((sf x).mdifferentiableAt (by simp))
  rw [hg] at d1
  have key : mfderiv I J (g ∘ f) x a = mfderiv I J (g ∘ f) x b :=
    (DFunLike.congr_fun d2 a).trans (huv.trans (DFunLike.congr_fun d2 b).symm)
  rw [h.2 x (dF ((DFunLike.congr_fun d1 a).symm.trans
    (key.trans (DFunLike.congr_fun d1 b))))]

theorem isSliceOf_prod {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M P : Type*}
    [TopologicalSpace M] [TopologicalSpace P] (σ : DiffStructure I M) (τ : DiffStructure J P)
    (p : P) : σ.IsSliceOf (σ.prod τ) p := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  let _ := (σ.prod τ).chartedSpace
  have := σ.isManifold
  have := τ.isManifold
  have := (σ.prod τ).isManifold
  obtain ⟨d, hd, hp⟩ := τ.cover p
  have loc : ∀ x : M,
      ContMDiffAt I (I.prod J) ∞ (fun y : M => (y, p)) x ∧
        Injective (mfderiv I (I.prod J) (fun y : M => (y, p)) x) := by
    intro x
    obtain ⟨c, hc, hx⟩ := σ.cover x
    have cd := prod_mem_atlas σ τ hc hd
    have mc : c ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.subset_maximalAtlas hc
    have mcd : c.prod d ∈ IsManifold.maximalAtlas (I.prod J) ∞ (M × P) :=
      IsManifold.subset_maximalAtlas cd
    have sc : ContMDiffAt I I ∞ c x := contMDiffAt_of_mem_maximalAtlas mc hx
    have sci : ContMDiffAt I I ∞ c.symm (c x) :=
      contMDiffAt_symm_of_mem_maximalAtlas mc (c.map_source hx)
    have scd : ContMDiffAt (I.prod J) (I.prod J) ∞ (c.prod d) (x, p) := by
      rw [chartedSpaceSelf_prod]
      exact contMDiffAt_of_mem_maximalAtlas mcd ⟨hx, hp⟩
    have scdi : ContMDiffAt (I.prod J) (I.prod J) ∞ (c.prod d).symm (c x, d p) := by
      rw [chartedSpaceSelf_prod]
      exact contMDiffAt_symm_of_mem_maximalAtlas mcd
        ((c.prod d).map_source (x := (x, p)) ⟨hx, hp⟩)
    have si : ContMDiffAt I (I.prod J) ∞ (fun y : M => (y, p)) x := by
      have m1 : ContMDiffAt I (I.prod J) ∞ (fun y : M => (c y, d p)) x :=
        sc.prodMk contMDiffAt_const
      refine (scdi.comp x m1).congr_of_eventuallyEq ?_
      filter_upwards [c.open_source.mem_nhds hx] with y hy
      exact ((c.prod d).left_inv (x := (y, p)) ⟨hy, hp⟩).symm
    have sfst : ContMDiffAt (I.prod J) I ∞ (Prod.fst : M × P → M) (x, p) := by
      have m1 : ContMDiffAt (I.prod J) I ∞ (fun w : M × P => ((c.prod d) w).1) (x, p) :=
        contMDiffAt_fst.comp _ scd
      refine (sci.comp (x, p) m1).congr_of_eventuallyEq ?_
      filter_upwards [(c.prod d).open_source.mem_nhds (x := (x, p)) ⟨hx, hp⟩] with w hw
      exact (c.left_inv hw.1).symm
    refine ⟨si, ?_⟩
    have c1 := mfderiv_comp x (g := (Prod.fst : M × P → M)) (f := fun y : M => (y, p))
      (sfst.mdifferentiableAt (by simp)) (si.mdifferentiableAt (by simp))
    have e : (Prod.fst : M × P → M) ∘ (fun y : M => (y, p)) = id := rfl
    rw [e, mfderiv_id] at c1
    intro u v huv
    exact (DFunLike.congr_fun c1 u).trans ((congrArg _ huv).trans (DFunLike.congr_fun c1 v).symm)
  exact ⟨fun x => (loc x).1, fun x => (loc x).2⟩

def CornerAt {m : ℕ} {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M (ModelProd (ManifoldHalfSpace m) (EuclideanHalfSpace 1)))
    (z : M) : Prop :=
  manifoldModel m (e z).1 ∈ frontier (range (manifoldModel m)) ∧
    (𝓡∂ 1) (e z).2 ∈ frontier (range (𝓡∂ 1))

theorem CornerAt.of_atlas {k : ℕ} {W : Type*} [TopologicalSpace W]
    (Θ : DiffStructure ((manifoldModel (k + 1)).prod (𝓡∂ 1)) W)
    {e e' : OpenPartialHomeomorph W
      (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))}
    (he : e ∈ Θ.atlas) (he' : e' ∈ Θ.atlas) {x : W} (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (hc : CornerAt e x) : CornerAt e' x := by
  classical
  let _ : ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W :=
    { atlas := Θ.atlas
      chartAt := fun y => if y ∈ e.source then e else (Θ.cover y).choose
      mem_chart_source := fun y => by
        split_ifs with h
        exacts [h, (Θ.cover y).choose_spec.2]
      chart_mem_atlas := fun y => by
        split_ifs
        exacts [he, (Θ.cover y).choose_spec.1] }
  have : HasGroupoid W (contDiffGroupoid ∞ ((manifoldModel (k + 1)).prod (𝓡∂ 1))) :=
    ⟨fun h h' => Θ.compatible _ h _ h'⟩
  have : IsManifold ((manifoldModel (k + 1)).prod (𝓡∂ 1)) ∞ W := IsManifold.mk' _ _ _
  have cx : chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) x = e :=
    ite_eq_left hx
  have c : SmoothCobordism.IsCorner (n := k + 1) x := by
    unfold SmoothCobordism.IsCorner
    rw [cx]
    exact hc
  have z := SmoothCobordism.MorseExistence.coord_extend_eq_zero_of_isCorner
    (e := e') (IsManifold.subset_maximalAtlas he') hx' c
  have h0 : manifoldModel (k + 1) (e' x).1 0 = 0 := z 0
  have h1 : (𝓡∂ 1) (e' x).2 0 = 0 := z 1
  constructor
  · have fr : frontier (range (manifoldModel (k + 1))) = {w : Fin (k + 1) → ℝ | w 0 = 0} := by
      have := (isOpenMap_eval (X := fun _ : Fin (k + 1) => ℝ) 0).preimage_frontier_eq_frontier_preimage
        (continuous_apply (A := fun _ : Fin (k + 1) => ℝ) 0) (Ici (0 : ℝ))
      rw [frontier_Ici] at this
      rw [SmoothCobordism.MorseExistence.range_manifoldModel]
      exact this.symm
    rw [fr]
    exact h0
  · rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    exact h1.symm

theorem hasProductCorners_of_charts {k : ℕ} {M : Type*} [TopologicalSpace M]
    {Θ : DiffStructure ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (M × unitInterval)}
    {A : Set M} {B : Set unitInterval}
    (h : ∀ z : M × unitInterval, ∃ e ∈ Θ.atlas, z ∈ e.source ∧
      (CornerAt e z ↔ z.1 ∈ A ∧ z.2 ∈ B)) :
    Θ.HasProductCorners A B := by
  intro e he z hz
  obtain ⟨e', he', hz', iff⟩ := h z
  change CornerAt e z ↔ _
  rw [← iff]
  exact ⟨CornerAt.of_atlas Θ he he' hz hz', CornerAt.of_atlas Θ he' he hz' hz⟩

theorem hasProductCorners_prod_interval {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (m + 1)) M]
    (σ : DiffStructure (manifoldModel (m + 1)) M) :
    (σ.prod interval).HasProductCorners ((manifoldModel (m + 1)).boundary M)
      interval.boundary := by
  refine hasProductCorners_of_charts fun z => ?_
  obtain ⟨c, hc, hx⟩ := σ.cover z.1
  obtain ⟨d, hd, ht⟩ := interval.cover z.2
  refine ⟨c.prod d, prod_mem_atlas _ _ hc hd, ⟨hx, ht⟩, ?_⟩
  have b1 := mem_boundary_iff_of_chart (I := manifoldModel (m + 1)) hx
  have b2 : z.2 ∈ interval.boundary ↔ (𝓡∂ 1) (d z.2) ∈ frontier (range (𝓡∂ 1)) := by
    let _ := interval.chartedSpace
    exact mem_boundary_iff_of_chart ht
  rw [b1, b2]
  rfl

theorem exists_chart_of_comap {k : ℕ} {M M' : Type*} [TopologicalSpace M]
    [TopologicalSpace M']
    {Θ : DiffStructure ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (M × unitInterval)}
    {A : Set M} {B : Set unitInterval} {f : M' → M}
    {F : M' × unitInterval → M × unitInterval} (hF : IsOpenEmbedding F)
    (e : ∀ w, F w = (f w.1, w.2))
    (h : (Θ.comap F hF).HasProductCorners (f ⁻¹' A) B) (w : M' × unitInterval) :
    ∃ c ∈ Θ.atlas, F w ∈ c.source ∧ (CornerAt c (F w) ↔ (F w).1 ∈ A ∧ (F w).2 ∈ B) := by
  obtain ⟨c, hc, hw⟩ := (Θ.comap F hF).cover w
  have : Nonempty (M' × unitInterval) := ⟨w⟩
  set g := hF.toOpenPartialHomeomorph F with hg
  have gl : g.symm (F w) = w := g.left_inv (by simp [hg])
  refine ⟨g.symm.trans c, (mem_atlas_comap_iff Θ hF c).1 hc, ⟨by simp [hg], by
    change g.symm (F w) ∈ c.source
    rwa [gl]⟩, ?_⟩
  have t : CornerAt (g.symm.trans c) (F w) = CornerAt c w := by
    change (manifoldModel (k + 1) (c (g.symm (F w))).1 ∈ _ ∧
      (𝓡∂ 1) (c (g.symm (F w))).2 ∈ _) = _
    rw [gl]
    rfl
  rw [t, e]
  exact h c hc w hw

theorem HasProductCorners.comap {k : ℕ} {M M' : Type*} [TopologicalSpace M]
    [TopologicalSpace M']
    {Θ : DiffStructure ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (M × unitInterval)}
    {A : Set M} {B : Set unitInterval} (h : Θ.HasProductCorners A B) {f : M' → M}
    {F : M' × unitInterval → M × unitInterval} (hF : IsOpenEmbedding F)
    (e : ∀ w, F w = (f w.1, w.2)) : (Θ.comap F hF).HasProductCorners (f ⁻¹' A) B := by
  refine hasProductCorners_of_charts fun w => ?_
  obtain ⟨c, hc, hw⟩ := Θ.cover (F w)
  have : Nonempty (M' × unitInterval) := ⟨w⟩
  set g := hF.toOpenPartialHomeomorph F with hg
  refine ⟨g.trans c, Θ.mem_atlas_comap hF hc, ⟨by simp [hg], hw⟩, ?_⟩
  refine (h c hc (F w) hw).trans ?_
  rw [e]
  rfl

end DiffStructure

end Novikov
