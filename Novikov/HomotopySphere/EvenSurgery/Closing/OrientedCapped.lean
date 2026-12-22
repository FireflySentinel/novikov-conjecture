module

public import Novikov.HomotopySphere.EvenSurgery.Closing.CappedFrame
public import Novikov.HomotopySphere.Framed.Parallelizable.Orient
public import Novikov.FundamentalClass

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module
open scoped Manifold ContDiff

namespace Novikov

theorem TubularEmbedding.range_mfderiv_embed {M : Type} [TopologicalSpace M] {n N : ℕ}
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    (T : TubularEmbedding M n N) (x : M) :
    LinearMap.range (show (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) from
        mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin N → ℝ) T.embed x).toLinearMap =
      LinearMap.range (fderiv ℝ T.retraction (T.embed x)).toLinearMap ∧
    Injective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin N → ℝ) T.embed x) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set e : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) :=
    mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin N → ℝ) T.embed x with he
  have near : T.neighbourhood ∈ 𝓝 (T.embed x) :=
    T.isOpen_neighbourhood.mem_nhds (T.embed_mem_neighbourhood x)
  have embed := (T.contMDiff_embed.mdifferentiableAt (x := x) h1).hasMFDerivAt
  have retraction : DifferentiableAt ℝ T.retraction (T.embed x) :=
    (T.contDiffOn_retraction.contDiffAt near).differentiableAt h1
  have base : T.proj (T.embed x) = x :=
    T.isEmbedding.injective ((T.embed_proj _ (T.embed_mem_neighbourhood x)).trans
      (T.retraction_embed x))
  have proj : MDifferentiableAt 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ, Fin n → ℝ) T.proj (T.embed x) :=
    (T.contMDiffOn_proj.contMDiffAt near).mdifferentiableAt h1
  have fixed : ∀ v, fderiv ℝ T.retraction (T.embed x) (e v) = e v := by
    intro v
    have c := mfderiv_comp_of_eq (I := 𝓘(ℝ, Fin n → ℝ)) (I' := 𝓘(ℝ, Fin N → ℝ))
      (I'' := 𝓘(ℝ, Fin N → ℝ)) (g := T.retraction) (f := T.embed) (x := x)
      retraction.mdifferentiableAt (T.contMDiff_embed.mdifferentiableAt h1) rfl
    rw [show T.retraction ∘ T.embed = T.embed from funext T.retraction_embed,
      mfderiv_eq_fderiv] at c
    exact (DFunLike.congr_fun c v).symm
  have through : ∀ w, ∃ v, e v = fderiv ℝ T.retraction (T.embed x) w := by
    intro w
    have c := mfderiv_comp_of_eq (I := 𝓘(ℝ, Fin N → ℝ)) (I' := 𝓘(ℝ, Fin n → ℝ))
      (I'' := 𝓘(ℝ, Fin N → ℝ)) (g := T.embed) (f := T.proj) (x := T.embed x)
      (T.contMDiff_embed.mdifferentiableAt h1) proj base
    have same : T.embed ∘ T.proj =ᶠ[𝓝 (T.embed x)] T.retraction := by
      filter_upwards [near] with y hy using T.embed_proj y hy
    rw [same.mfderiv_eq, mfderiv_eq_fderiv] at c
    have base_eq : ∀ y : M, y = x → ∀ v : Fin n → ℝ,
        (show Fin N → ℝ from mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin N → ℝ) T.embed y v) = e v := by
      rintro y rfl v
      rfl
    exact ⟨(show Fin n → ℝ from mfderiv 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ, Fin n → ℝ) T.proj (T.embed x) w),
      (base_eq _ base _).symm.trans (DFunLike.congr_fun c w).symm⟩
  have ranges : LinearMap.range e.toLinearMap =
      LinearMap.range (fderiv ℝ T.retraction (T.embed x)).toLinearMap := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨_, fixed v⟩
    · rintro _ ⟨w, rfl⟩
      exact through w
  refine ⟨ranges, ?_⟩
  have rank := LinearMap.finrank_range_add_finrank_ker e.toLinearMap
  rw [ranges, T.finrank_tangent, finrank_fin_fun] at rank
  have kernel : LinearMap.ker e.toLinearMap = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  exact LinearMap.ker_eq_bot.mp kernel

namespace HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold)

theorem contMDiff_of_local_factor {d : ℕ} {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℝ) X] [TopologicalSpace Y] [ChartedSpace (Fin d → ℝ) Y] (g : X → Y)
    (h : ∀ x, ∃ (a : X → Fin d → ℝ) (b : (Fin d → ℝ) → Y),
      ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ a x ∧
      ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ b (a x) ∧ g =ᶠ[𝓝 x] b ∘ a) :
    ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ g := fun x => by
  obtain ⟨a, b, ha, hb, e⟩ := h x
  exact (ContMDiffAt.comp x hb ha).congr_of_eventuallyEq e

theorem exists_positivelyOriented_of_density {d : ℕ} [NeZero d] {X : Type} [TopologicalSpace X]
    [cs : ChartedSpace (Fin d → ℝ) X] [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ X] (δ : X → X → ℝ)
    (cont : ∀ c, ContinuousOn (δ c) (chartAt (Fin d → ℝ) c).source)
    (ne : ∀ c z, z ∈ (chartAt (Fin d → ℝ) c).source → δ c z ≠ 0)
    (change_ : ∀ c c' z, z ∈ (chartAt (Fin d → ℝ) c).source →
      z ∈ (chartAt (Fin d → ℝ) c').source → δ c' z = δ c z *
        (fderiv ℝ ((chartAt (Fin d → ℝ) c').symm.trans (chartAt (Fin d → ℝ) c))
          (chartAt (Fin d → ℝ) c' z)).det) :
    ∃ cs' : ChartedSpace (Fin d → ℝ) X,
      @IsManifold ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) ∞ X _ cs' ∧
      @PositivelyOriented d X _ cs' ∧
      @ContMDiff ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) X _ cs _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) X _ cs' ∞ id ∧
      @ContMDiff ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) X _ cs' _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) X _ cs ∞ id := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have shrink : ∀ x : X, ∃ (φ : OpenPartialHomeomorph X (Fin d → ℝ))
      (L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)), x ∈ φ.source ∧
      φ.source ⊆ (chartAt (Fin d → ℝ) x).source ∧
      (∀ z, φ z = L (chartAt (Fin d → ℝ) x z)) ∧
      (∀ w, φ.symm w = (chartAt (Fin d → ℝ) x).symm (L.symm w)) ∧
      ∀ z ∈ φ.source, 0 < δ x z * (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).det := by
    intro x
    set χ := chartAt (Fin d → ℝ) x with hχ
    have hx : x ∈ χ.source := mem_chart_source _ x
    obtain ⟨r, r0, sub⟩ := Metric.isOpen_iff.mp χ.open_target _ (χ.map_source hx)
    set U : Set X := χ.symm '' ball (χ x) r with hU
    have Usub : U ⊆ χ.source := by
      rintro _ ⟨w, hw, rfl⟩
      exact χ.map_target (sub hw)
    have Uopen : IsOpen U := χ.symm.isOpen_image_of_subset_source isOpen_ball sub
    have xU : x ∈ U := ⟨χ x, mem_ball_self r0, χ.left_inv hx⟩
    have conn : IsPreconnected U :=
      (convex_ball (χ x) r).isPreconnected.image _ (χ.continuousOn_symm.mono sub)
    have sign : (∀ z ∈ U, 0 < δ x z) ∨ ∀ z ∈ U, δ x z < 0 := by
      rcases lt_or_gt_of_ne (ne x x hx) with neg | pos
      · refine Or.inr fun z hz => not_le.mp fun c => ?_
        obtain ⟨w, hw, e⟩ := conn.intermediate_value xU hz ((cont x).mono Usub) ⟨neg.le, c⟩
        exact ne x w (Usub hw) e
      · refine Or.inl fun z hz => not_le.mp fun c => ?_
        obtain ⟨w, hw, e⟩ := conn.intermediate_value hz xU ((cont x).mono Usub) ⟨c, pos.le⟩
        exact ne x w (Usub hw) e
    have build : ∀ L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ),
        (∀ z ∈ U, 0 < δ x z * (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).det) →
        ∃ (φ : OpenPartialHomeomorph X (Fin d → ℝ))
          (L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)), x ∈ φ.source ∧ φ.source ⊆ χ.source ∧
          (∀ z, φ z = L (χ z)) ∧ (∀ w, φ.symm w = χ.symm (L.symm w)) ∧
          ∀ z ∈ φ.source, 0 < δ x z * (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).det := by
      intro L pos
      refine ⟨(χ.restrOpen U Uopen).transHomeomorph L.toHomeomorph, L, ⟨hx, xU⟩,
        fun z hz => hz.1, fun _ => rfl, fun _ => rfl, fun z hz => pos z hz.2⟩
    rcases sign with pos | neg
    · refine build (ContinuousLinearEquiv.refl ℝ _) fun z hz => ?_
      have one : ((ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)) :
          (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).det = 1 := LinearMap.det_id
      rw [one, mul_one]
      exact pos z hz
    · refine build (coordinateReflection d) fun z hz => ?_
      rw [det_coordinateReflection]
      exact mul_pos_of_neg_of_neg (neg z hz) (by norm_num)
  choose φ L mem sub value inverse positive using shrink
  set χ₀ : X → OpenPartialHomeomorph X (Fin d → ℝ) := fun x => chartAt (Fin d → ℝ) x with hχ₀
  have smooth : ∀ x, ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ (φ x) (φ x).source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ (φ x).symm (φ x).target := by
    intro x
    constructor
    · refine ((L x).contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_chart.mono (sub x))).congr fun z _ => value x z
    · have maps : MapsTo (L x).symm (φ x).target (chartAt (Fin d → ℝ) x).target := by
        intro w hw
        have h := sub x ((φ x).map_target hw)
        have e : (chartAt (Fin d → ℝ) x) ((φ x).symm w) = (L x).symm w := by
          apply (L x).injective
          rw [← value, (φ x).right_inv hw, (L x).apply_symm_apply]
        rw [← e]
        exact (chartAt (Fin d → ℝ) x).map_source h
      exact ((contMDiffOn_chart_symm.comp (L x).symm.contDiff.contMDiff.contMDiffOn maps).congr
        fun w _ => inverse x w)
  have transition : ∀ x y, ContDiffOn ℝ ∞ ((φ x).symm.trans (φ y)) ((φ x).symm.trans (φ y)).source :=
    fun x y => contMDiffOn_iff_contDiffOn.mp
      ((smooth y).1.comp ((smooth x).2.mono inter_subset_left) fun _ h => h.2)
  have middle : ∀ x y p, p ∈ (χ₀ x).source → p ∈ (χ₀ y).source →
      DifferentiableAt ℝ ((χ₀ x).symm.trans (χ₀ y)) (χ₀ x p) := by
    intro x y p px py
    have old : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ ((χ₀ x).symm.trans (χ₀ y))
        ((χ₀ x).symm.trans (χ₀ y)).source :=
      contMDiffOn_chart.comp (contMDiffOn_chart_symm.mono inter_subset_left) fun _ h => h.2
    refine ((contMDiffOn_iff_contDiffOn.mp old).contDiffAt
      (((χ₀ x).symm.trans (χ₀ y)).open_source.mem_nhds
        ⟨(χ₀ x).map_source px, ?_⟩)).differentiableAt h1
    change (χ₀ x).symm (χ₀ x p) ∈ (χ₀ y).source
    rwa [(χ₀ x).left_inv px]
  have old_forward : ∀ x, ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ (φ x) x := fun x =>
    (smooth x).1.contMDiffAt ((φ x).open_source.mem_nhds (mem x))
  have old_backward : ∀ x, ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ (φ x).symm (φ x x) :=
    fun x => (smooth x).2.contMDiffAt ((φ x).open_target.mem_nhds ((φ x).map_source (mem x)))
  let cs' : ChartedSpace (Fin d → ℝ) X :=
    { atlas := range φ
      chartAt := φ
      mem_chart_source := mem
      chart_mem_atlas := mem_range_self }
  have manifold : @IsManifold ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) ∞ X _ cs' := by
    refine @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) ∞ X _ cs' ?_
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    simpa only [mfld_simps] using transition x y
  have new_backward : ∀ x, @ContMDiffAt ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) _ _ _ _ _ _ _
      𝓘(ℝ, Fin d → ℝ) X _ cs' ∞ (φ x).symm (φ x x) := by
    intro x
    let _ := cs'
    have := manifold
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin d → ℝ)) (n := ∞)
      (x := x)).contMDiffAt ((φ x).open_target.mem_nhds ((φ x).map_source (mem x)))
  have new_forward : ∀ x, @ContMDiffAt ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) X _ cs' _ _ _ _ _
      𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) _ _ ∞ (φ x) x := by
    intro x
    let _ := cs'
    have := manifold
    exact (contMDiffOn_chart (I := 𝓘(ℝ, Fin d → ℝ)) (n := ∞)
      (x := x)).contMDiffAt ((φ x).open_source.mem_nhds (mem x))
  have same : ∀ x, (id : X → X) =ᶠ[𝓝 x] (φ x).symm ∘ φ x := fun x => by
    filter_upwards [(φ x).open_source.mem_nhds (mem x)] with z hz using ((φ x).left_inv hz).symm
  refine ⟨cs', manifold, ?_, @contMDiff_of_local_factor d X X _ cs _ cs' id
      (fun x => ⟨φ x, (φ x).symm, old_forward x, new_backward x, same x⟩),
    @contMDiff_of_local_factor d X X _ cs' _ cs id
      (fun x => ⟨φ x, (φ x).symm, new_forward x, old_backward x, same x⟩)⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ z hz
    set p := (φ x).symm z with hp
    have px : p ∈ (φ x).source := (φ x).map_target hz.1
    have py : p ∈ (φ y).source := hz.2
    have pχx : p ∈ (χ₀ x).source := sub x px
    have pχy : p ∈ (χ₀ y).source := sub y py
    have base : (L x).symm z = χ₀ x p := by
      apply (L x).injective
      rw [(L x).apply_symm_apply]
      exact ((φ x).right_inv hz.1).symm.trans (value x p)
    have same : ((φ x).symm.trans (φ y) : (Fin d → ℝ) → (Fin d → ℝ)) =
        L y ∘ ((χ₀ x).symm.trans (χ₀ y)) ∘ (L x).symm :=
      funext fun w => (value y _).trans (congrArg (fun q => L y (χ₀ y q)) (inverse x w))
    have derivative : fderiv ℝ ((φ x).symm.trans (φ y)) z =
        (L y : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) ∘L fderiv ℝ ((χ₀ x).symm.trans (χ₀ y)) (χ₀ x p) ∘L
          ((L x).symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) := by
      rw [same, (L y).comp_fderiv, (L x).symm.comp_right_fderiv, base]
    have inv : (L x : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).det *
        ((L x).symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).det = 1 := by
      change LinearMap.det _ * LinearMap.det _ = 1
      rw [← LinearMap.det_comp]
      have e : ((L x : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ∘ₗ
          (((L x).symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
          LinearMap.id := LinearMap.ext (L x).apply_symm_apply
      rw [e, LinearMap.det_id]
    have relation : δ x p = δ y p * (fderiv ℝ ((χ₀ x).symm.trans (χ₀ y)) (χ₀ x p)).det :=
      change_ y x p pχy pχx
    have a := positive x p px
    have b := positive y p py
    rw [derivative]
    change 0 < LinearMap.det (_ ∘ₗ _ ∘ₗ _)
    rw [LinearMap.det_comp, LinearMap.det_comp]
    change 0 < (L y : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).det *
      ((fderiv ℝ ((χ₀ x).symm.trans (χ₀ y)) (χ₀ x p)).det *
        ((L x).symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).det)
    rw [relation] at a
    set D := (fderiv ℝ ((χ₀ x).symm.trans (χ₀ y)) (χ₀ x p)).det
    set lx := (L x : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).det
    set ly := (L y : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).det
    set mx := ((L x).symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).det
    have key : (δ y p * D * lx) * (δ y p * ly) =
        (δ y p * lx) ^ 2 * (ly * (D * mx)) := by
      linear_combination (-(δ y p ^ 2 * D * ly * lx)) * inv
    have positive_ : 0 < (δ y p * lx) ^ 2 * (ly * (D * mx)) := key ▸ mul_pos a b
    exact pos_of_mul_pos_right positive_ (sq_nonneg _)
theorem GluedFrame.exists_oriented_atlas {n s Q : ℕ}
    {M : CompactManifold.{0} (closedModel (n + 1))} {d : Disc M} {V : Type}
    [TopologicalSpace V] [CompactSpace V] [Nonempty V] {ι : V → M}
    {i : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → V}
    {D : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Matrix (Fin (n + 1 + s)) (Fin (n + 1 + s)) ℝ} {f : M → Fin Q → ℝ}
    (G : GluedFrame s d ι i D f) (Ddet : ∀ u, (D u).det = 1) (hι : IsEmbedding ι)
    (range_eq : range ι = (d.toFun '' ball 0 1)ᶜ)
    (hi : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ι (i u) = d.toFun (u : EuclideanSpace ℝ (Fin (n + 1))))
    (hf : ContMDiff (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) ∞ f)
    (hfi : ∀ x, Injective (mfderiv (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) f x)) :
    ∃ cs' : ChartedSpace (Fin (n + 1) → ℝ) M,
      @IsManifold ℝ _ _ _ _ _ _ (closedModel (n + 1)) ∞ M _ cs' ∧
      @PositivelyOriented (n + 1) M _ cs' ∧
      @ContMDiff ℝ _ _ _ _ _ _ (closedModel (n + 1)) M _ M.charts _ _ _ _ _ (closedModel (n + 1))
        M _ cs' ∞ id ∧
      @ContMDiff ℝ _ _ _ _ _ _ (closedModel (n + 1)) M _ cs' _ _ _ _ _ (closedModel (n + 1))
        M _ M.charts ∞ id := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have cover : ∀ x : M, (∃ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      d.toFun y = x) ∨ ∃ v, ι v = x := by
    intro x
    by_cases m : x ∈ d.toFun '' ball 0 1
    · obtain ⟨y, hy, e⟩ := m
      exact Or.inl ⟨y, ball_subset_closedBall hy, e⟩
    · exact Or.inr (show x ∈ range ι from range_eq ▸ m)
  let J (c x : M) : Matrix (Fin Q) (Fin (n + 1)) ℝ :=
    LinearMap.toMatrix' (fderiv ℝ (f ∘ (chartAt (Fin (n + 1) → ℝ) c).symm)
      (chartAt (Fin (n + 1) → ℝ) c x)).toLinearMap
  have fsmooth : ∀ c : M, ContDiffOn ℝ ∞ (f ∘ (chartAt (Fin (n + 1) → ℝ) c).symm)
      (chartAt (Fin (n + 1) → ℝ) c).target := fun c =>
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn contMDiffOn_chart_symm)
  have Jc : ∀ c : M, ContinuousOn (J c) (chartAt (Fin (n + 1) → ℝ) c).source := by
    intro c
    set χ := chartAt (Fin (n + 1) → ℝ) c with hχ
    have derivative : ContinuousOn (fun x => fderiv ℝ (f ∘ χ.symm) (χ x)) χ.source :=
      ((fsmooth c).continuousOn_fderiv_of_isOpen χ.open_target (by simp)).comp χ.continuousOn
        χ.mapsTo
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    have h := (continuous_apply a).comp_continuousOn
      (derivative.clm_apply (continuousOn_const (c := (Pi.single b 1 : Fin (n + 1) → ℝ))))
    refine h.congr fun x _ => ?_
    have e := congrFun (LinearMap.toMatrix'_mulVec
      (fderiv ℝ (f ∘ χ.symm) (χ x)).toLinearMap (Pi.single b 1)) a
    rw [Matrix.mulVec_single_one] at e
    exact e
  have J_mul : ∀ (c c' x : M), x ∈ (chartAt (Fin (n + 1) → ℝ) c).source →
      x ∈ (chartAt (Fin (n + 1) → ℝ) c').source →
      J c' x = J c x * LinearMap.toMatrix' (fderiv ℝ
        ((chartAt (Fin (n + 1) → ℝ) c').symm.trans (chartAt (Fin (n + 1) → ℝ) c))
        (chartAt (Fin (n + 1) → ℝ) c' x)).toLinearMap := by
    intro c c' x hx hx'
    set χ := chartAt (Fin (n + 1) → ℝ) c with hχ
    set χ' := chartAt (Fin (n + 1) → ℝ) c' with hχ'
    have dom : χ' x ∈ (χ'.symm.trans χ).source := ⟨χ'.map_source hx', by
      change χ'.symm (χ' x) ∈ χ.source
      rwa [χ'.left_inv hx']⟩
    have value : (χ'.symm.trans χ) (χ' x) = χ x := congrArg χ (χ'.left_inv hx')
    have middle : DifferentiableAt ℝ (χ'.symm.trans χ) (χ' x) := by
      have old : ContMDiffOn (closedModel (n + 1)) (closedModel (n + 1)) ∞ (χ'.symm.trans χ)
          (χ'.symm.trans χ).source :=
        contMDiffOn_chart.comp (contMDiffOn_chart_symm.mono inter_subset_left) fun _ h => h.2
      exact ((contMDiffOn_iff_contDiffOn.mp old).contDiffAt
        ((χ'.symm.trans χ).open_source.mem_nhds dom)).differentiableAt h1
    have outer : DifferentiableAt ℝ (f ∘ χ.symm) ((χ'.symm.trans χ) (χ' x)) := by
      rw [value]
      exact ((fsmooth c).contDiffAt (χ.open_target.mem_nhds (χ.map_source hx))).differentiableAt h1
    have same : f ∘ χ'.symm =ᶠ[𝓝 (χ' x)] (f ∘ χ.symm) ∘ (χ'.symm.trans χ) := by
      filter_upwards [(χ'.symm.trans χ).open_source.mem_nhds dom] with w hw
      exact (congrArg f (χ.left_inv hw.2)).symm
    have chain := same.fderiv_eq.trans (fderiv_comp _ outer middle)
    rw [value] at chain
    change LinearMap.toMatrix' (fderiv ℝ (f ∘ χ'.symm) (χ' x)).toLinearMap = _
    rw [chain]
    exact LinearMap.toMatrix'_comp _ _
  have J_tangent : ∀ c x : M, x ∈ (chartAt (Fin (n + 1) → ℝ) c).source →
      Injective (J c x).mulVec ∧
        LinearMap.range (J c x).mulVecLin = derivativeRange (n + 1) f x := by
    intro c x hx
    set χ := chartAt (Fin (n + 1) → ℝ) c with hχ
    have inverse : MDifferentiableAt (closedModel (n + 1)) (closedModel (n + 1)) χ.symm (χ x) :=
      (contMDiffOn_chart_symm.contMDiffAt
        (χ.open_target.mem_nhds (χ.map_source hx))).mdifferentiableAt h1
    have chart : χ ∈ IsManifold.maximalAtlas (closedModel (n + 1)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas c
    have bij : Bijective (mfderiv (closedModel (n + 1)) (closedModel (n + 1)) χ.symm (χ x)) := by
      have forward : MDifferentiableAt (closedModel (n + 1)) (closedModel (n + 1)) χ x :=
        (contMDiffOn_chart.contMDiffAt (χ.open_source.mem_nhds hx)).mdifferentiableAt h1
      have e : χ.MDifferentiable (closedModel (n + 1)) (closedModel (n + 1)) :=
        mdifferentiable_of_mem_atlas (chart_mem_atlas _ c)
      exact (e.symm.mfderiv (χ.map_source hx)).bijective
    have chain : (J c x).mulVecLin = (show (Fin (n + 1) → ℝ) →L[ℝ] (Fin Q → ℝ) from
        mfderiv (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) f x).toLinearMap ∘ₗ
        (show (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) from
          mfderiv (closedModel (n + 1)) (closedModel (n + 1)) χ.symm (χ x)).toLinearMap := by
      refine LinearMap.ext fun z => ?_
      have c' := mfderiv_comp_of_eq (I := closedModel (n + 1)) (I' := closedModel (n + 1))
        (I'' := 𝓘(ℝ, Fin Q → ℝ)) (g := f) (f := χ.symm) (x := χ x)
        (hf.mdifferentiableAt (x := x) h1) inverse (χ.left_inv hx)
      rw [mfderiv_eq_fderiv] at c'
      have base : ∀ y : M, y = x → ∀ a : Fin (n + 1) → ℝ,
          (show Fin Q → ℝ from mfderiv (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) f y a) =
            mfderiv (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) f x a := by
        rintro y rfl a
        rfl
      exact (LinearMap.toMatrix'_mulVec _ _).trans
        ((DFunLike.congr_fun c' z).trans (base _ (χ.left_inv hx) _))
    constructor
    · intro a b hab
      have e := (LinearMap.congr_fun chain a).symm.trans (hab.trans (LinearMap.congr_fun chain b))
      exact bij.1 (hfi x e)
    · rw [chain]
      exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr bij.2)
  let δin (c : M) (p : EuclideanSpace ℝ (Fin (n + 1)) × Unit) : ℝ :=
    Matrix.det ((G.inner p.1)ᵀ * blockMatrix (J c (d.toFun p.1)) (1 : Matrix (Fin s) (Fin s) ℝ))
  let δout (c : M) (p : V × Unit) : ℝ :=
    Matrix.det ((G.outer p.1)ᵀ * blockMatrix (J c (ι p.1)) (1 : Matrix (Fin s) (Fin s) ℝ))
  let δ (c x : M) : ℝ := glue d (δin c) (δout c) ι (x, ())
  have det_D : ∀ (c : M) (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (w : Unit),
      δin c ((u : EuclideanSpace ℝ (Fin (n + 1))), w) = δout c (i u, w) := by
    intro c u w
    change Matrix.det ((G.inner u)ᵀ * blockMatrix (J c (d.toFun u)) 1) =
      Matrix.det ((G.outer (i u))ᵀ * blockMatrix (J c (ι (i u))) 1)
    have key : ∀ (A B : Matrix (Fin (Q + s)) (Fin (n + 1 + s)) ℝ)
        (C : Matrix (Fin (n + 1 + s)) (Fin (n + 1 + s)) ℝ), C.det = 1 →
        Matrix.det ((A * C)ᵀ * B) = Matrix.det (Aᵀ * B) := by
      intro A B C h
      have e : (A * C)ᵀ * B = Cᵀ * (Aᵀ * B) := by
        rw [← Matrix.mul_assoc, ← Matrix.transpose_mul]
      rw [e, Matrix.det_mul, Matrix.det_transpose, h, one_mul]
    rw [G.agree, key _ _ _ (Ddet u), hi]
  have δ_inner : ∀ c : M, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      δ c (d.toFun y) = δin c (y, ()) := fun c y hy => glue_inner d _ _ hy ()
  have δ_outer : ∀ (c : M) (v : V), δ c (ι v) = δout c (v, ()) := fun c v =>
    glue_outer d _ _ hι.injective range_eq i hi (det_D c) v ()
  refine exists_positivelyOriented_of_density δ (fun c => ?_) (fun c x hx => ?_)
    (fun c c' x hx hx' => ?_)
  · have inner : ContinuousOn (δin c)
        ((closedBall 0 1 ∩ d.toFun ⁻¹' (chartAt (Fin (n + 1) → ℝ) c).source) ×ˢ univ) := by
      have j : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × Unit => J c (d.toFun p.1))
          ((closedBall 0 1 ∩ d.toFun ⁻¹' (chartAt (Fin (n + 1) → ℝ) c).source) ×ˢ univ) :=
        (Jc c).comp (d.continuous.comp continuous_fst).continuousOn fun p hp => hp.1.2
      exact continuous_id.matrix_det.comp_continuousOn
        ((continuous_fst.matrix_mul continuous_snd).comp_continuousOn
          (((G.continuous_inner.comp continuous_fst).matrix_transpose.continuousOn).prodMk
            (continuousOn_blockMatrix j 1)))
    have outer : ContinuousOn (δout c)
        ((ι ⁻¹' (chartAt (Fin (n + 1) → ℝ) c).source) ×ˢ univ) := by
      have j : ContinuousOn (fun p : V × Unit => J c (ι p.1))
          ((ι ⁻¹' (chartAt (Fin (n + 1) → ℝ) c).source) ×ˢ univ) :=
        (Jc c).comp (hι.continuous.comp continuous_fst).continuousOn fun p hp => hp.1
      exact continuous_id.matrix_det.comp_continuousOn
        ((continuous_fst.matrix_mul continuous_snd).comp_continuousOn
          (((G.continuous_outer.comp continuous_fst).matrix_transpose.continuousOn).prodMk
            (continuousOn_blockMatrix j 1)))
    have glued : ContinuousOn (fun p : M × Unit => glue d (δin c) (δout c) ι p)
        ((chartAt (Fin (n + 1) → ℝ) c).source ×ˢ univ) := by
      refine continuousOn_glue d ι Unit ℝ hι range_eq ?_ ?_
      · exact inner.congr fun p hp => δ_inner c p.1 hp.1.1
      · exact outer.congr fun p _ => δ_outer c p.1
    exact glued.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, trivial⟩
  · obtain ⟨inj, ran⟩ := J_tangent c x hx
    rcases cover x with ⟨y, hy, rfl⟩ | ⟨v, rfl⟩
    · rw [δ_inner c y hy]
      exact (G.inner_tangent y).det_transpose_mul_ne_zero inj ran
    · rw [δ_outer c v]
      exact (G.outer_tangent v).det_transpose_mul_ne_zero inj ran
  · have block : ∀ R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        (blockMatrix R (1 : Matrix (Fin s) (Fin s) ℝ)).det = R.det := by
      intro R
      unfold blockMatrix
      rw [det_reindex_self, det_fromBlocks_zero₁₂, det_one, mul_one]
    have product : ∀ A : Matrix (Fin (Q + s)) (Fin (n + 1 + s)) ℝ,
        Matrix.det (Aᵀ * blockMatrix (J c' x) (1 : Matrix (Fin s) (Fin s) ℝ)) =
          Matrix.det (Aᵀ * blockMatrix (J c x) (1 : Matrix (Fin s) (Fin s) ℝ)) *
            (fderiv ℝ ((chartAt (Fin (n + 1) → ℝ) c').symm.trans (chartAt (Fin (n + 1) → ℝ) c))
              (chartAt (Fin (n + 1) → ℝ) c' x)).det := by
      intro A
      set R := LinearMap.toMatrix' (fderiv ℝ
        ((chartAt (Fin (n + 1) → ℝ) c').symm.trans (chartAt (Fin (n + 1) → ℝ) c))
        (chartAt (Fin (n + 1) → ℝ) c' x)).toLinearMap with hR
      have split : blockMatrix (J c x * R) (1 : Matrix (Fin s) (Fin s) ℝ) =
          blockMatrix (J c x) (1 : Matrix (Fin s) (Fin s) ℝ) *
            blockMatrix R (1 : Matrix (Fin s) (Fin s) ℝ) := by
        rw [blockMatrix_mul, Matrix.one_mul]
      rw [J_mul c c' x hx hx', ← hR, split, ← Matrix.mul_assoc,
        Matrix.det_mul (Aᵀ * blockMatrix (J c x) 1), block, hR, LinearMap.det_toMatrix']
    rcases cover x with ⟨y, hy, rfl⟩ | ⟨v, rfl⟩
    · rw [δ_inner c y hy, δ_inner c' y hy]
      exact product (G.inner y)
    · rw [δ_outer c v, δ_outer c' v]
      exact product (G.outer v)

end HomotopySphere.EvenSurgery.Closing

end Novikov
