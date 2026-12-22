module

public import Novikov.SmoothStructure.Product.ModelChange
public import Novikov.SmoothStructure.Product.Windowblind
public import Novikov.SmoothStructure.Handle.Inverse
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff ENNReal

namespace Novikov.DiffStructure

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]

def ModelEquiv.prodRight {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] (φ : ModelEquiv I J) (K : ModelWithCorners ℝ E'' H'') :
    ModelEquiv (I.prod K) (J.prod K) where
  base := φ.base.prodCongr (Homeomorph.refl H'')
  linear := φ.linear.prodCongr (ContinuousLinearEquiv.refl ℝ E'')
  comm x := Prod.ext (φ.comm x.1) rfl

theorem smooth_id_changeModel (σ : DiffStructure I M) (φ : ModelEquiv I J) :
    σ.Smooth (σ.changeModel φ) id ∧ (σ.changeModel φ).Smooth σ id := by
  constructor
  · refine smooth_of_charts fun x => ?_
    obtain ⟨c, hc, hx⟩ := σ.cover x
    refine ⟨c, hc, _, ⟨c, hc, rfl⟩, φ.base, hx, φ.contMDiff.contMDiffAt, ?_, ?_⟩
    · change φ.base (c x) ∈ φ.base.symm ⁻¹' c.target
      rw [mem_preimage, φ.base.symm_apply_apply]
      exact c.map_source hx
    · filter_upwards [c.open_source.mem_nhds hx] with y hy
      change y = c.symm (φ.base.symm (φ.base (c y)))
      rw [φ.base.symm_apply_apply, c.left_inv hy]
  · refine smooth_of_charts fun x => ?_
    obtain ⟨c, hc, hx⟩ := σ.cover x
    refine ⟨_, ⟨c, hc, rfl⟩, c, hc, φ.base.symm, hx, φ.symm.contMDiff.contMDiffAt, ?_, ?_⟩
    · change φ.base.symm (φ.base (c x)) ∈ c.target
      rw [φ.base.symm_apply_apply]
      exact c.map_source hx
    · filter_upwards [c.open_source.mem_nhds hx] with y hy
      change y = c.symm (φ.base.symm (φ.base (c y)))
      rw [φ.base.symm_apply_apply, c.left_inv hy]

theorem injective_mfderiv_of_leftInverse {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {α : DiffStructure I A} {β : DiffStructure J B} {f : A → B} {g : B → A}
    (hf : α.Smooth β f) (hg : β.Smooth α g) (h : LeftInverse g f) (x : A) :
    letI := α.chartedSpace
    letI := β.chartedSpace
    Injective (mfderiv I J f x) := by
  let _ := α.chartedSpace
  let _ := β.chartedSpace
  have := α.isManifold
  have := β.isManifold
  have mf : ContMDiff I J ∞ f := hf
  have mg : ContMDiff J I ∞ g := hg
  have c := mfderiv_comp x ((mg (f x)).mdifferentiableAt (by simp))
    ((mf x).mdifferentiableAt (by simp))
  have e : g ∘ f = id := funext h
  rw [e, mfderiv_id] at c
  intro u v huv
  have h1 := DFunLike.congr_fun c u
  have h2 := DFunLike.congr_fun c v
  exact h1.trans ((congrArg _ huv).trans h2.symm)

theorem IsSliceOf.changeModel {E'' H'' P : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P]
    {σ : DiffStructure I M} {Θ : DiffStructure (I.prod K) (M × P)} {p : P}
    (h : σ.IsSliceOf Θ p) (φ : ModelEquiv I J) (ψ : ModelEquiv (I.prod K) (J.prod K)) :
    (σ.changeModel φ).IsSliceOf (Θ.changeModel ψ) p := by
  have a := (smooth_id_changeModel σ φ)
  have b := (smooth_id_changeModel Θ ψ)
  have s : σ.Smooth Θ fun x => (x, p) := h.1
  have s' : (σ.changeModel φ).Smooth (Θ.changeModel ψ) fun x => (x, p) := s.changeModel φ ψ
  refine ⟨s', fun x => ?_⟩
  have i1 := injective_mfderiv_of_leftInverse a.2 a.1 (fun _ => rfl) x
  have i2 := injective_mfderiv_of_leftInverse b.1 b.2 (fun _ => rfl) (x, p)
  let _ := σ.chartedSpace
  let _ := Θ.chartedSpace
  let _ := (σ.changeModel φ).chartedSpace
  let _ := (Θ.changeModel ψ).chartedSpace
  have := σ.isManifold
  have := Θ.isManifold
  have := (σ.changeModel φ).isManifold
  have := (Θ.changeModel ψ).isManifold
  have m1 : ContMDiff J I ∞ (id : M → M) := a.2
  have m2 : ContMDiff (I.prod K) (J.prod K) ∞ (id : M × P → M × P) := b.1
  have ms : ContMDiff I (I.prod K) ∞ (fun x : M => (x, p)) := s
  have c1 := mfderiv_comp x (g := (id : M × P → M × P)) (f := fun x : M => (x, p))
    ((m2 (x, p)).mdifferentiableAt (by simp)) ((ms x).mdifferentiableAt (by simp))
  have c2 := mfderiv_comp x (g := fun x : M => (x, p)) (f := (id : M → M))
    ((ms x).mdifferentiableAt (by simp)) ((m1 x).mdifferentiableAt (by simp))
  intro u v huv
  have c3 : mfderiv J (J.prod K) ((fun x : M => (x, p)) ∘ id) x =
      mfderiv J (J.prod K) (fun x : M => (x, p)) x := rfl
  have k : ∀ w, mfderiv J (J.prod K) (fun x : M => (x, p)) x w =
      mfderiv (I.prod K) (J.prod K) id (x, p)
        (mfderiv I (I.prod K) (fun x : M => (x, p)) x (mfderiv J I id x w)) := by
    intro w
    have m3 : ContMDiff I (J.prod K) ∞ ((id : M × P → M × P) ∘ fun x : M => (x, p)) :=
      m2.comp ms
    have c4 := mfderiv_comp x (g := (id : M × P → M × P) ∘ fun x : M => (x, p))
      (f := (id : M → M)) ((m3 x).mdifferentiableAt (by simp))
      ((m1 x).mdifferentiableAt (by simp))
    have h1 := DFunLike.congr_fun c4 w
    refine h1.trans ?_
    exact DFunLike.congr_fun c1 (mfderiv J I id x w)
  rw [k u, k v] at huv
  exact i1 (h.2 x (i2 huv))

theorem boundary_changeModel [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (σ : DiffStructure I M) (φ : ModelEquiv I J) : (σ.changeModel φ).boundary = σ.boundary := by
  ext x
  obtain ⟨c, hc, hx⟩ := σ.cover x
  have h1 : x ∈ σ.boundary ↔ I (c x) ∈ frontier (range I) := by
    let _ := σ.chartedSpace
    exact mem_boundary_iff_of_chart hx
  have h2 : x ∈ (σ.changeModel φ).boundary ↔ J (φ.base (c x)) ∈ frontier (range J) := by
    let _ := (σ.changeModel φ).chartedSpace
    exact mem_boundary_iff_of_chart (e := c.transHomeomorph φ.base) hx
  have r : range J = φ.linear '' range I := by
    rw [← range_comp]
    have e : J ∘ φ.base = φ.linear ∘ I := funext φ.comm
    rw [← e, φ.base.surjective.range_comp]
  have f : frontier (φ.linear '' range I) = φ.linear '' frontier (range I) :=
    (φ.linear.toHomeomorph.image_frontier (range I)).symm
  rw [h1, h2, φ.comm, r, f, φ.linear.injective.mem_set_image]

theorem injective_mfderiv_of_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {α : DiffStructure I A} {β : DiffStructure I B} {γ : DiffStructure J C}
    {k : A → B} {g : B → C} (hk : α.Smooth β k) (hg : β.Smooth γ g) (x : A)
    (h : letI := α.chartedSpace
      letI := γ.chartedSpace
      Injective (mfderiv I J (g ∘ k) x)) :
    letI := α.chartedSpace
    letI := β.chartedSpace
    Injective (mfderiv I I k x) := by
  let _ := α.chartedSpace
  let _ := β.chartedSpace
  let _ := γ.chartedSpace
  have := α.isManifold
  have := β.isManifold
  have := γ.isManifold
  have mk : ContMDiff I I ∞ k := hk
  have mg : ContMDiff I J ∞ g := hg
  have c := mfderiv_comp x ((mg (k x)).mdifferentiableAt (by simp))
    ((mk x).mdifferentiableAt (by simp))
  intro u v huv
  have h1 := DFunLike.congr_fun c u
  have h2 := DFunLike.congr_fun c v
  exact h (h1.trans ((congrArg _ huv).trans h2.symm))

theorem eq_of_smooth_of_immersion [FiniteDimensional ℝ E] {σ τ : DiffStructure I M}
    (h : σ.Smooth τ id) {C : Type*} [TopologicalSpace C] {β : DiffStructure J C} {j : M → C}
    (hj : τ.Smooth β j)
    (hi : letI := σ.chartedSpace
      letI := β.chartedSpace
      ∀ x, Injective (mfderiv I J j x)) : σ = τ := by
  refine eq_of_smooth_id h ?_
  have sur : ∀ A : E →L[ℝ] E, Injective A → Surjective A := fun A k =>
    LinearMap.injective_iff_surjective.1 (show Injective A.toLinearMap from k)
  have inj := fun x => injective_mfderiv_of_comp (k := id) h hj x (hi x)
  have r := @contMDiffOn_of_rightInverse E H H _ _ _ _ _ I I M M _ σ.chartedSpace σ.isManifold _
    τ.chartedSpace τ.isManifold id id univ univ isOpen_univ isOpen_univ (h.smoothOn univ)
    continuousOn_id (mapsTo_univ _ _) (fun _ _ => rfl) (fun x _ => inj x)
    (fun x _ => sur _ (inj x))
  exact (@contMDiffOn_univ ℝ _ E _ _ H _ I M _ τ.chartedSpace E _ _ H _ I M _ σ.chartedSpace id
    ∞).1 r

theorem eq_restrict_of_slice [FiniteDimensional ℝ E] {E'' H'' P : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace P] {σ : DiffStructure I M} {Θ : DiffStructure (I.prod K) (M × P)}
    {κ : DiffStructure K P} {p : P} (h : σ.IsSliceOf Θ p) {U : Opens M} {V : Opens P}
    (hp : p ∈ V) {ρ : DiffStructure I U}
    (e : Θ.comap (Prod.map Subtype.val Subtype.val)
      (U.isOpen.isOpenEmbedding_subtypeVal.prodMap V.isOpen.isOpenEmbedding_subtypeVal)
      = ρ.prod (κ.restrict V)) : σ.restrict U = ρ := by
  have hU : IsOpenEmbedding (Subtype.val : U → M) := U.isOpen.isOpenEmbedding_subtypeVal
  have hW : IsOpenEmbedding (Prod.map (Subtype.val : U → M) (Subtype.val : V → P)) :=
    hU.prodMap V.isOpen.isOpenEmbedding_subtypeVal
  have im : (σ.restrict U).IsSliceOf (Θ.comap _ hW) ⟨p, hp⟩ :=
    isSmoothImmersion_comap σ Θ hU hW (g := fun x => (x, p))
      (g' := fun x : U => (x, (⟨p, hp⟩ : V))) rfl h
  have im' : (σ.restrict U).IsSliceOf (ρ.prod (κ.restrict V)) ⟨p, hp⟩ := e ▸ im
  have s : (σ.restrict U).Smooth (ρ.prod (κ.restrict V)) fun x => (x, ⟨p, hp⟩) := im'.1
  have i : (σ.restrict U).Smooth ρ id := (smooth_fst ρ (κ.restrict V)).comp s
  have j : ρ.Smooth (ρ.prod (κ.restrict V)) fun x => (x, ⟨p, hp⟩) :=
    (isSliceOf_prod ρ (κ.restrict V) ⟨p, hp⟩).1
  exact eq_of_smooth_of_immersion i j im'.2

def thirds (t : unitInterval) : unitInterval :=
  ⟨max 0 (min 1 (3 * (t : ℝ) - 1)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_thirds : Continuous thirds := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.max (continuous_const.min
    ((continuous_const.mul continuous_subtype_val).sub continuous_const))

theorem thirds_of_le {t : unitInterval} (h : (t : ℝ) ≤ 1 / 3) : thirds t = 0 := by
  refine Subtype.ext ?_
  change max 0 (min 1 (3 * (t : ℝ) - 1)) = 0
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem thirds_of_ge {t : unitInterval} (h : 2 / 3 ≤ (t : ℝ)) : thirds t = 1 := by
  refine Subtype.ext ?_
  change max 0 (min 1 (3 * (t : ℝ) - 1)) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem mem_boundary_homeomorph [FiniteDimensional ℝ E] (σ : DiffStructure I M) (k : M ≃ₜ M)
    (x : M) : x ∈ σ.boundary ↔ k x ∈ σ.boundary := by
  obtain ⟨c, hc, hx⟩ := σ.cover (k x)
  let _ := σ.chartedSpace
  have h1 := mem_boundary_iff_of_chart (I := I) (e := c) hx
  have h2 := mem_boundary_iff_of_chart (I := I) (e := k.toOpenPartialHomeomorph.trans c) (x := x)
    ⟨mem_univ _, hx⟩
  exact h2.trans h1.symm

theorem exists_concordance_of_isotopy [FiniteDimensional ℝ E] {k : ℕ}
    (μ : ModelEquiv I (manifoldModel (k + 1))) (σ : DiffStructure I M) (K : Isotopy M M)
    (h0 : K.slice 0 = Homeomorph.refl M) :
    ∃ Γ : σ.Concordance (σ.comap (K.slice 1).symm (K.slice 1).symm.isOpenEmbedding),
      Γ.IsConditioned ∧ ∀ S, K.IsRel S → Γ.IsRel S := by
  let G : M × unitInterval ≃ₜ M × unitInterval :=
    { toFun := fun z => (K.slice (thirds z.2) z.1, z.2)
      invFun := fun z => ((K.slice (thirds z.2)).symm z.1, z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := by
        refine Continuous.prodMk ?_ continuous_snd
        exact continuous_snd.comp (K.toHomeomorph.continuous.comp
          ((continuous_thirds.comp continuous_snd).prodMk continuous_fst))
      continuous_invFun := by
        refine Continuous.prodMk ?_ continuous_snd
        exact continuous_snd.comp (K.toHomeomorph.symm.continuous.comp
          ((continuous_thirds.comp continuous_snd).prodMk continuous_fst)) }
  have Go : IsOpenEmbedding G.symm := G.symm.isOpenEmbedding
  set Θ := (σ.prod interval).comap G.symm Go with hΘ
  have t0 : thirds 0 = 0 := thirds_of_le (by norm_num)
  have t1 : thirds 1 = 1 := thirds_of_ge (by norm_num)
  have G0 : ∀ x, G.symm (x, 0) = (x, 0) := by
    intro x
    change ((K.slice (thirds 0)).symm x, (0 : unitInterval)) = (x, 0)
    rw [t0, h0]
    rfl
  have G1 : ∀ x, G.symm (x, 1) = ((K.slice 1).symm x, 1) := by
    intro x
    change ((K.slice (thirds 1)).symm x, (1 : unitInterval)) = _
    rw [t1]
  have corners : Θ.HasProductCorners σ.boundary interval.boundary := by
    refine hasProductCorners_of_model (L := μ.linear) (φ := μ.base) μ.comm fun z => ?_
    obtain ⟨c, hc, hx⟩ := σ.cover (G.symm z).1
    obtain ⟨d, hd, ht⟩ := interval.cover (G.symm z).2
    have : Nonempty (M × unitInterval) := ⟨z⟩
    set g := Go.toOpenPartialHomeomorph G.symm with hg
    refine ⟨g.trans (c.prod d), (σ.prod interval).mem_atlas_comap Go (prod_mem_atlas _ _ hc hd),
      ⟨by simp [hg], hx, ht⟩, ?_⟩
    have b1 : (G.symm z).1 ∈ σ.boundary ↔ I (c (G.symm z).1) ∈ frontier (range I) := by
      let _ := σ.chartedSpace
      exact mem_boundary_iff_of_chart hx
    have b2 : (G.symm z).2 ∈ interval.boundary ↔
        (𝓡∂ 1) (d (G.symm z).2) ∈ frontier (range (𝓡∂ 1)) := by
      let _ := interval.chartedSpace
      exact mem_boundary_iff_of_chart ht
    have b3 : (G.symm z).1 ∈ σ.boundary ↔ z.1 ∈ σ.boundary :=
      (mem_boundary_homeomorph σ (K.slice (thirds z.2)) _).trans (by
        change K.slice (thirds z.2) ((K.slice (thirds z.2)).symm z.1) ∈ σ.boundary ↔ _
        rw [(K.slice (thirds z.2)).apply_symm_apply])
    exact (and_congr b1.symm b2.symm).trans (and_congr b3 Iff.rfl)
  have s0 : σ.IsSliceOf Θ 0 := by
    have h := (isSliceOf_prod σ interval 0).comap (f := id) IsOpenEmbedding.id Go fun x => G0 x
    rwa [DiffStructure.comap_id] at h
  have s1 : (σ.comap (K.slice 1).symm (K.slice 1).symm.isOpenEmbedding).IsSliceOf Θ 1 :=
    (isSliceOf_prod σ interval 1).comap (f := (K.slice 1).symm)
      (K.slice 1).symm.isOpenEmbedding Go fun x => G1 x
  refine ⟨⟨Θ, corners, s0, s1⟩, ?_, ?_⟩
  · let V₀ : Opens unitInterval :=
      ⟨{t | (t : ℝ) < 1 / 3}, isOpen_Iio.preimage continuous_subtype_val⟩
    let V₁ : Opens unitInterval :=
      ⟨{t | 2 / 3 < (t : ℝ)}, isOpen_Ioi.preimage continuous_subtype_val⟩
    have piece : ∀ (V : Opens unitInterval) (a : M ≃ₜ M) (c : unitInterval)
        (_ : ∀ t ∈ V, thirds t = c) (_ : K.slice c = a),
        Θ.comap (Prod.map Subtype.val Subtype.val)
          ((⊤ : Opens M).isOpen.isOpenEmbedding_subtypeVal.prodMap
            V.isOpen.isOpenEmbedding_subtypeVal)
          = ((σ.comap a.symm a.symm.isOpenEmbedding).restrict ⊤).prod (interval.restrict V) := by
      intro V a c hV ha
      have v1 : IsOpenEmbedding (Subtype.val : (⊤ : Opens M) → M) :=
        (⊤ : Opens M).isOpen.isOpenEmbedding_subtypeVal
      have v2 : IsOpenEmbedding (Subtype.val : V → unitInterval) :=
        V.isOpen.isOpenEmbedding_subtypeVal
      have r : ((σ.comap a.symm a.symm.isOpenEmbedding).restrict ⊤).prod (interval.restrict V)
          = (σ.prod interval).comap (Prod.map (a.symm ∘ Subtype.val) Subtype.val)
            ((a.symm.isOpenEmbedding.comp v1).prodMap v2) := by
        rw [comap_prod σ interval (a.symm.isOpenEmbedding.comp v1) v2]
        simp only [DiffStructure.restrict, comap_comp]
      rw [r, hΘ, comap_comp]
      congr 1
      funext w
      change ((K.slice (thirds (w.2 : unitInterval))).symm (w.1 : M), (w.2 : unitInterval))
        = (a.symm (w.1 : M), (w.2 : unitInterval))
      rw [hV _ w.2.2, ha]
    intro z hz
    rcases hz.2 with h | h
    · have m : (0 : unitInterval) ∈ V₀ := show ((0 : unitInterval) : ℝ) < 1 / 3 by norm_num
      exact ⟨⊤, V₀, _, mem_univ _, h ▸ m,
        piece V₀ (Homeomorph.refl M) 0 (fun t ht => thirds_of_le (le_of_lt ht)) h0⟩
    · rw [mem_singleton_iff] at h
      have m : (1 : unitInterval) ∈ V₁ := show 2 / 3 < ((1 : unitInterval) : ℝ) by norm_num
      exact ⟨⊤, V₁, _, mem_univ _, h ▸ m,
        piece V₁ (K.slice 1) 1 (fun t ht => thirds_of_ge (le_of_lt ht)) rfl⟩
  · rintro S ⟨O, hO, hSO, hfix⟩
    let P : Opens (M × unitInterval) := ⟨O ×ˢ univ, hO.prod isOpen_univ⟩
    refine ⟨P, prod_mono hSO subset_rfl, ?_⟩
    have pv : IsOpenEmbedding (Subtype.val : P → M × unitInterval) :=
      P.isOpen.isOpenEmbedding_subtypeVal
    change Θ.comap _ pv = (σ.prod interval).comap _ pv
    rw [hΘ, comap_comp]
    congr 1
    funext w
    have e : K.slice (thirds (w : M × unitInterval).2) (w : M × unitInterval).1
        = (w : M × unitInterval).1 := by
      rw [hfix _ w.2.1, h0]
      rfl
    have e' : (K.slice (thirds (w : M × unitInterval).2)).symm (w : M × unitInterval).1
        = (w : M × unitInterval).1 := by
      conv_lhs => rw [← e]
      exact (K.slice _).symm_apply_apply _
    exact Prod.ext e' rfl

universe u in
theorem exists_sigmaCompact_partition (X : Type u) [TopologicalSpace X] [MetrizableSpace X]
    [LocallyCompactSpace X] :
    ∃ (Q : Type u) (P : Q → Opens X) (q : X → Q), (∀ x, x ∈ P (q x)) ∧
      (∀ a x, x ∈ P a → q x = a) ∧ ∀ a, IsSigmaCompact (P a : Set X) := by
  let := TopologicalSpace.metrizableSpaceMetric X
  have nb : ∀ x : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ IsCompact (closure O) := by
    intro x
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
    obtain ⟨O, OK, hO, hxO⟩ := _root_.mem_nhds_iff.1 hxK
    exact ⟨O, hO, hxO, hK.closure_of_subset OK⟩
  choose O hO hxO hOc using nb
  obtain ⟨V, hV, Vc, Vf, VO⟩ := precise_refinement O hO
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hxO x⟩)
  have comp : ∀ i, IsCompact (closure (V i)) := fun i =>
    (hOc i).of_isClosed_subset isClosed_closure (closure_mono (VO i))
  let r : X → X → Prop := fun i j => (V i ∩ V j).Nonempty
  have fin : ∀ i, {j | r i j}.Finite := by
    intro i
    refine (Vf.finite_nonempty_inter_compact (comp i)).subset fun j hj => ?_
    obtain ⟨z, h1, h2⟩ := hj
    exact ⟨z, h2, subset_closure h1⟩
  have pick : ∀ x, ∃ i, x ∈ V i := fun x => mem_iUnion.1 (Vc ▸ mem_univ x)
  choose ix hix using pick
  let s : Setoid X := Relation.EqvGen.setoid r
  let P : Quotient s → Opens X := fun a =>
    ⟨⋃ i ∈ {i | Quotient.mk s i = a}, V i, isOpen_biUnion fun i _ => hV i⟩
  have mem : ∀ a x, x ∈ P a ↔ ∃ i, Quotient.mk s i = a ∧ x ∈ V i := by
    intro a x
    change x ∈ ⋃ i ∈ {i | Quotient.mk s i = a}, V i ↔ _
    simp
  have same : ∀ i j x, x ∈ V i → x ∈ V j → Quotient.mk s i = Quotient.mk s j := by
    intro i j x hi hj
    exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨x, hi, hj⟩)
  refine ⟨Quotient s, P, fun x => Quotient.mk s (ix x), ?_, fun a x hx => ?_, fun a => ?_⟩
  · intro x
    exact (mem (Quotient.mk s (ix x)) x).2 ⟨ix x, rfl, hix x⟩
  · obtain ⟨i, hi, hxi⟩ := (mem a x).1 hx
    exact (same _ _ x (hix x) hxi).trans hi
  · obtain ⟨i₀, rfl⟩ := Quotient.exists_rep a
    let step : Set X → Set X := fun A => A ∪ ⋃ i ∈ A, {j | r i j ∨ r j i}
    have stepc : ∀ A : Set X, A.Countable → (step A).Countable := by
      intro A hA
      refine hA.union (hA.biUnion fun i _ => ?_)
      refine Set.Finite.countable ((fin i).union ((fin i).subset fun j hj => ?_))
      obtain ⟨z, h1, h2⟩ := hj
      exact ⟨z, h2, h1⟩
    let A : Set X := ⋃ n : ℕ, step^[n] {i₀}
    have Ac : A.Countable := by
      refine countable_iUnion fun n => ?_
      induction n with
      | zero => exact countable_singleton _
      | succ n ih =>
        rw [iterate_succ_apply']
        exact stepc _ ih
    have closedA : ∀ i j, r i j ∨ r j i → i ∈ A → j ∈ A := by
      intro i j h hi
      obtain ⟨n, hn⟩ := mem_iUnion.1 hi
      refine mem_iUnion.2 ⟨n + 1, ?_⟩
      rw [iterate_succ_apply']
      exact Or.inr (mem_biUnion hn h)
    have sub : ∀ i, Quotient.mk s i = Quotient.mk s i₀ → i ∈ A := by
      intro i hi
      have key : ∀ a b, Relation.EqvGen r a b → (a ∈ A ↔ b ∈ A) := by
        intro a b h
        induction h with
        | rel a b h => exact ⟨closedA a b (Or.inl h), closedA b a (Or.inr h)⟩
        | refl => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      exact (key _ _ (Quotient.exact hi)).2 (mem_iUnion.2 ⟨0, rfl⟩)
    have cl : ∀ i, Quotient.mk s i = Quotient.mk s i₀ →
        closure (V i) ⊆ P (Quotient.mk s i₀) := by
      intro i hi z hz
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hz (V (ix z)) (hV _) (hix z)
      exact (mem _ z).2 ⟨ix z, (same _ _ y hy1 hy2).trans hi, hix z⟩
    have e : (P (Quotient.mk s i₀) : Set X)
        = ⋃ i ∈ A ∩ {i | Quotient.mk s i = Quotient.mk s i₀}, closure (V i) := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun i hi => cl i hi.2)
      obtain ⟨i, hi, hxi⟩ := (mem _ x).1 hx
      exact mem_biUnion ⟨sub i hi, hi⟩ (subset_closure hxi)
    rw [e]
    exact isSigmaCompact_biUnion (Ac.mono inter_subset_left) fun i _ => (comp i).isSigmaCompact

theorem exists_smooth_forall_mem_convex [FiniteDimensional ℝ E] [MetrizableSpace M]
    (σ : DiffStructure I M) {t : M → Set ℝ} (ht : ∀ x, Convex ℝ (t x))
    (hloc : ∀ x, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ t y) :
    ∃ g : M → ℝ, σ.Smooth Windowblind.lineStructure g ∧ ∀ x, g x ∈ t x := by
  let _ := σ.chartedSpace
  have := σ.isManifold
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨Q, P, q, hq, huniq, hσc⟩ := exists_sigmaCompact_partition M
  have piece : ∀ a, ∃ g : M → ℝ, σ.SmoothOn Windowblind.lineStructure g (P a) ∧
      ∀ x ∈ P a, g x ∈ t x := by
    intro a
    have : SigmaCompactSpace (P a) := isSigmaCompact_iff_sigmaCompactSpace.1 (hσc a)
    set α := σ.restrict (P a) with hα
    let _ := α.chartedSpace
    have := α.isManifold
    have loc : ∀ x : P a, ∃ c : ℝ, ∀ᶠ y : P a in 𝓝 x, c ∈ t (y : M) := by
      intro x
      obtain ⟨c, hc⟩ := hloc x
      exact ⟨c, continuous_subtype_val.continuousAt.eventually hc⟩
    obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (I := I) (n := ⊤)
      (M := P a) (t := fun x : P a => t x) (fun x => ht x) loc
    classical
    refine ⟨fun x => if h : x ∈ P a then g ⟨x, h⟩ else 0, ?_, fun x hx => ?_⟩
    · rw [smoothOn_iff_restrict]
      have e : (fun x => if h : x ∈ P a then g ⟨x, h⟩ else 0) ∘ (Subtype.val : P a → M)
          = fun x => g x := funext fun x => dite_eq_left x.2
      rw [e]
      have s : α.Smooth (ofChartedSpace 𝓘(ℝ, ℝ) ℝ) fun x => g x := by
        refine smooth_of_charts fun x => ?_
        have mc : chartAt H x ∈ IsManifold.maximalAtlas I ∞ (P a) :=
          IsManifold.chart_mem_maximalAtlas x
        have r : OpenPartialHomeomorph.refl ℝ ∈ (ofChartedSpace 𝓘(ℝ, ℝ) ℝ).atlas :=
          IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℝ)) (n := ∞) (0 : ℝ)
        have mem : chartAt H x ∈ α.atlas := (α.cover x).choose_spec.1
        have hx' : x ∈ (chartAt H x).source := (α.cover x).choose_spec.2
        refine ⟨chartAt H x, mem, _, r, fun y => g ((chartAt H x).symm y), hx', ?_,
          mem_univ _, ?_⟩
        · have gm : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => g x := g.contMDiff
          refine (ContMDiffAt.comp (I' := I) _ (gm _)
            (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
              (show chartAt H x ∈ ChartedSpace.atlas (H := H) (M := P a) from mem))
              ((chartAt H x).map_source hx')))
        · filter_upwards [(chartAt H x).open_source.mem_nhds hx'] with y hy
          change g y = g ((chartAt H x).symm (chartAt H x y))
          rw [(chartAt H x).left_inv hy]
      exact s
    · change (if h : x ∈ P a then g ⟨x, h⟩ else 0) ∈ t x
      rw [dite_eq_left hx]
      exact hg ⟨x, hx⟩
  choose g gs gt using piece
  refine ⟨fun x => g (q x) x, ?_, fun x => gt _ x (hq x)⟩
  have glue : ∀ x, σ.SmoothOn Windowblind.lineStructure (fun x => g (q x) x) (P (q x)) := by
    intro x
    let _ := (Windowblind.lineStructure).chartedSpace
    have h : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (g (q x)) (P (q x)) := gs (q x)
    exact h.congr fun y hy => by rw [huniq _ y hy]
  let _ := (Windowblind.lineStructure).chartedSpace
  intro x
  have h : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => g (q x) x) (P (q x)) := glue x
  exact h.contMDiffAt ((P (q x)).isOpen.mem_nhds (hq x))

end Novikov.DiffStructure
