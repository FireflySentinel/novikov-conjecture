module

public import Novikov.TransverseAdFaces
public import Novikov.GoodZeroSet

@[expose] public section

noncomputable section

open Set Function Filter CategoryTheory OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
  OAI.Analysis
open scoped ContDiff Topology Manifold Simplicial

namespace Novikov

variable {q k m r n p : ℕ} {Y : Type} [TopologicalSpace Y]

theorem simplexFace_facetMorphism (i : Fin (m+2)) : simplexFace (facetMorphism i) = facet i :=
  rfl

theorem coordinatesSimplex_of_mem {c : Fin r → ℝ} (hc : c ∈ openCoordinates r) :
    coordinatesSimplex c = coordinatePoint ⟨c, openCoordinates_subset hc⟩ :=
  dite_eq_left (openCoordinates_subset hc)

theorem coordinateProjection_eq (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    {c : Fin r → ℝ} (hc : c ∈ openCoordinates r) :
    coordinateProjection τ F c = sectionProjection (τ.comp (simplexFace F)) c := by
  unfold coordinateProjection sectionProjection
  rw [simplexCoordinateMap_of_mem _ (openCoordinates_subset hc), coordinatesSimplex_of_mem hc]
  rfl

theorem coordinateVector_eq (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    {c : Fin r → ℝ} (hc : c ∈ openCoordinates r) :
    coordinateVector τ F c = sectionVector (τ.comp (simplexFace F)) c := by
  unfold coordinateVector sectionVector
  rw [simplexCoordinateMap_of_mem _ (openCoordinates_subset hc), coordinatesSimplex_of_mem hc]
  rfl

theorem IsGoodSimplex.comp_simplexFace {τ : C(Simplex m, ThomSpace q k Y)} (h : IsGoodSimplex τ)
    (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) : IsGoodSimplex (τ.comp (simplexFace F)) := by
  have hle : r ≤ m := by
    have := Fintype.card_le_of_injective _ (SemiSimplexCategory.homEquiv F).injective
    simpa using this
  have key (j : ℕ) (hj : m = r + j) : IsGoodSimplex (τ.comp (simplexFace F)) := by
    subst hj
    exact IsGoodSimplex.comp_faceMap j τ h (SemiSimplexCategory.homEquiv F)
      (SemiSimplexCategory.homEquiv F).strictMono
  exact key (m - r) (by omega)

theorem IsGoodSimplex.isTransverseSimplex {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsGoodSimplex τ) : IsTransverseSimplex τ where
  product := by
    obtain ⟨δ, hδ, -, hc⟩ := h.1
    exact ⟨δ, hδ, fun i x y hx hy hxy => hc i x y hx.le hy fun j hj => by
      rw [mul_comm]
      exact (hxy j hj).symm⟩
  transverse {r} F c hc h0 := by
    obtain ⟨-, ρ, hρ0, hρ1, ht⟩ := h.comp_simplexFace F
    have hsub : transverseDomain (τ.comp (simplexFace F)) ρ ⊆ openCoordinates r :=
      fun y hy => hy.1
    have hval : simplexCoordinateMap (τ.comp (simplexFace F)) c =
        τ (simplexFace F (coordinatesSimplex c)) := by
      rw [simplexCoordinateMap_of_mem _ (openCoordinates_subset hc), coordinatesSimplex_of_mem hc]
      rfl
    have hcU : c ∈ transverseDomain (τ.comp (simplexFace F)) ρ :=
      ⟨hc, show ThomSpace.height (simplexCoordinateMap (τ.comp (simplexFace F)) c) < ρ by
        rw [hval, h0]
        exact hρ0⟩
    have hopen := isOpen_transverseDomain (τ.comp (simplexFace F)) ρ
    refine ⟨_, hopen, hcU, ht.contDiffOn_projection.congr fun y hy =>
      coordinateProjection_eq τ F (hsub hy), ht.contDiffOn_vector.congr fun y hy =>
      coordinateVector_eq τ F (hsub hy), fun w hw => ?_⟩
    have h1 : ThomSpace.height (simplexCoordinateMap (τ.comp (simplexFace F)) c) < 1 := by
      rw [hval, h0]
      exact one_pos
    have hzero : sectionValue (τ.comp (simplexFace F)) c = 0 := by
      have hd := ThomSpace.data_of_height_lt h1
      have h₂ : sectionValue (τ.comp (simplexFace F)) c =
          ThomSpace.vector (simplexCoordinateMap (τ.comp (simplexFace F)) c) := hd.2.2.2.1
      rw [h₂, ← norm_eq_zero, hd.2.2.2.2, hval, h0]
    rw [coordinateProjection_eq τ F hc] at hw
    obtain ⟨u, hu⟩ := ht.regular c hcU hzero w hw
    have hev : (fun z => coordinateProjection τ F z (coordinateVector τ F z)) =ᶠ[𝓝 c]
        sectionValue (τ.comp (simplexFace F)) := by
      filter_upwards [hopen.mem_nhds hcU] with z hz
      rw [coordinateProjection_eq τ F (hsub hz), coordinateVector_eq τ F (hsub hz)]
      rfl
    exact ⟨u, by rw [hev.fderiv_eq]; exact hu⟩

theorem IsTransverseSimplex.exists_isCollared {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsTransverseSimplex τ) : ∃ δ, 0 < δ ∧ δ < 1 ∧ IsCollared τ δ := by
  obtain ⟨ε, hε, hp⟩ := h.product
  have hδ : min (ε / 2) (1 / 2) < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  refine ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun i x z hx hz hxz => ?_⟩
  exact hp i x z (lt_of_le_of_lt hx hδ) hz fun j hj => by
    rw [mul_comm]
    exact (hxz j hj).symm

theorem IsTransverseSimplex.isGoodSimplex_of_near {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsTransverseSimplex τ) {δ ε r₁ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hc : IsCollared τ δ)
    (hε : 0 < ε) (hr₁ : 0 < r₁)
    (hnear : IsTransverseOn τ (transverseDomain τ r₁ ∩ {y | ∃ i, barycentric y i < ε})) :
    IsGoodSimplex τ := by
  classical
  have hid : τ.comp (simplexFace (𝟙 ⦋m⦌ₛ)) = τ :=
    ContinuousMap.ext fun x => congrArg τ (simplexFace_id x)
  let U (c : Fin m → ℝ) : Set (Fin m → ℝ) :=
    if hc : c ∈ openCoordinates m ∧
        ThomSpace.height (τ (simplexFace (𝟙 ⦋m⦌ₛ) (coordinatesSimplex c))) = 0
    then (h.transverse (𝟙 ⦋m⦌ₛ) c hc.1 hc.2).choose else ∅
  have hU (c) (hc : c ∈ openCoordinates m ∧
      ThomSpace.height (τ (simplexFace (𝟙 ⦋m⦌ₛ) (coordinatesSimplex c))) = 0) :
      IsOpen (U c) ∧ c ∈ U c ∧
        ContDiffOn ℝ ∞ (coordinateProjection τ (𝟙 ⦋m⦌ₛ)) (U c) ∧
        ContDiffOn ℝ ∞ (coordinateVector τ (𝟙 ⦋m⦌ₛ)) (U c) := by
    have hs := (h.transverse (𝟙 ⦋m⦌ₛ) c hc.1 hc.2).choose_spec
    have he : U c = (h.transverse (𝟙 ⦋m⦌ₛ) c hc.1 hc.2).choose := dite_eq_left hc
    rw [he]
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  have hUo (c) : IsOpen (U c) := by
    by_cases hc : c ∈ openCoordinates m ∧
        ThomSpace.height (τ (simplexFace (𝟙 ⦋m⦌ₛ) (coordinatesSimplex c))) = 0
    · exact (hU c hc).1
    · rw [show U c = ∅ from dite_eq_right hc]
      exact isOpen_empty
  set W : Set (Fin m → ℝ) := ⋃ c, U c ∩ openCoordinates m with hW
  have hWo : IsOpen W := isOpen_iUnion fun c => (hUo c).inter isOpen_openCoordinates
  set C : Set (Simplex m) := {x | ∀ i, ε ≤ x.1 i} with hC
  have hCc : IsClosed C := by
    rw [hC, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      ((continuous_apply i).comp continuous_subtype_val)
  set K : Set (Simplex m) := C ∩ (simplexTail ⁻¹' W)ᶜ with hK
  have hKc : IsCompact K :=
    (hCc.inter (hWo.preimage continuous_simplexTail).isClosed_compl).isCompact
  have hheight : Continuous fun x => ThomSpace.height (τ x) :=
    ThomSpace.continuous_height.comp τ.continuous
  have hpos (x) (hx : x ∈ K) : 0 < ThomSpace.height (τ x) := by
    refine lt_of_le_of_ne ?_ fun h0 => hx.2 ?_
    · obtain ⟨a, ha⟩ := Quotient.exists_rep (τ x)
      rw [← ha]
      rcases a with a | u
      · exact norm_nonneg _
      · exact zero_le_one
    have ho : simplexTail x ∈ openCoordinates m := by
      refine mem_openCoordinates_iff.mpr fun i => ?_
      rw [barycentric_simplexTail]
      exact lt_of_lt_of_le hε (hx.1 i)
    have hz : ThomSpace.height (τ (simplexFace (𝟙 ⦋m⦌ₛ)
        (coordinatesSimplex (simplexTail x)))) = 0 := by
      rw [simplexFace_id, coordinatesSimplex_of_mem ho]
      rw [coordinatePoint_simplexTail, ← h0]
    exact mem_iUnion.mpr ⟨simplexTail x, (hU _ ⟨ho, hz⟩).2.1, ho⟩
  obtain ⟨r₂, hr₂, hr₂K⟩ : ∃ r₂ > (0 : ℝ), ∀ x ∈ K, r₂ ≤ ThomSpace.height (τ x) := by
    rcases K.eq_empty_or_nonempty with he | he
    · exact ⟨1, one_pos, fun x hx => by
        rw [he] at hx
        exact hx.elim⟩
    · obtain ⟨x, hx, hmin⟩ := hKc.exists_isMinOn he hheight.continuousOn
      exact ⟨_, hpos x hx, fun y hy => hmin hy⟩
  set ρ := min r₁ (min r₂ 1) with hρ
  have hρ0 : 0 < ρ := lt_min hr₁ (lt_min hr₂ one_pos)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hcases (y) (hy : y ∈ transverseDomain τ ρ) :
      (y ∈ transverseDomain τ r₁ ∩ {y | ∃ i, barycentric y i < ε}) ∨
        ∃ c, (c ∈ openCoordinates m ∧
          ThomSpace.height (τ (simplexFace (𝟙 ⦋m⦌ₛ) (coordinatesSimplex c))) = 0) ∧ y ∈ U c := by
    by_cases hn : ∃ i, barycentric y i < ε
    · exact .inl ⟨⟨hy.1, show ThomSpace.height (simplexCoordinateMap τ y) < r₁ from
        lt_of_lt_of_le (show _ < ρ from hy.2) (min_le_left _ _)⟩, hn⟩
    push Not at hn
    have hyc := openCoordinates_subset hy.1
    set x := coordinatePoint ⟨y, hyc⟩ with hx
    have hxC : x ∈ C := fun i => by
      rw [hx, coordinatePoint_apply]
      exact hn i
    have hxW : simplexTail x ∈ W := by
      by_contra hc
      have h₁ := hr₂K x ⟨hxC, hc⟩
      have h₂ : ThomSpace.height (simplexCoordinateMap τ y) < ρ := hy.2
      rw [simplexCoordinateMap_of_mem τ hyc] at h₂
      exact absurd (lt_of_le_of_lt h₁ (lt_of_lt_of_le h₂
        ((min_le_right _ _).trans (min_le_left _ _)))) (lt_irrefl _)
    obtain ⟨c, hcU, -⟩ := mem_iUnion.mp hxW
    have hcc : c ∈ openCoordinates m ∧
        ThomSpace.height (τ (simplexFace (𝟙 ⦋m⦌ₛ) (coordinatesSimplex c))) = 0 := by
      by_contra hc'
      rw [show U c = ∅ from dite_eq_right hc'] at hcU
      exact hcU
    exact .inr ⟨c, hcc, hcU⟩
  have hsmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : (Fin m → ℝ) → E)
      (hfg : ∀ y ∈ openCoordinates m, f y = g y) (c : Fin m → ℝ) (hco : IsOpen (U c))
      (hg : ContDiffOn ℝ ∞ g (U c)) (y) (hy : y ∈ openCoordinates m) (hyU : y ∈ U c) :
      ContDiffAt ℝ ∞ f y :=
    (hg.contDiffAt (hco.mem_nhds hyU)).congr_of_eventuallyEq
      (by
        filter_upwards [isOpen_openCoordinates.mem_nhds hy] with z hz
        exact hfg z hz)
  have hP (y) (hy : y ∈ openCoordinates m) :
      sectionProjection τ y = coordinateProjection τ (𝟙 ⦋m⦌ₛ) y := by
    rw [coordinateProjection_eq τ _ hy, hid]
  have hv (y) (hy : y ∈ openCoordinates m) :
      sectionVector τ y = coordinateVector τ (𝟙 ⦋m⦌ₛ) y := by
    rw [coordinateVector_eq τ _ hy, hid]
  have hnearo : IsOpen (transverseDomain τ r₁ ∩ {y | ∃ i, barycentric y i < ε}) := by
    refine (isOpen_transverseDomain τ r₁).inter ?_
    rw [ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_lt (contDiff_barycentric i).continuous continuous_const
  refine ⟨⟨δ, hδ, hδ1, hc⟩, ρ, hρ0, hρ1, fun y hy => ?_, fun y hy => ?_,
    fun y hy h0 w hw => ?_⟩
  · rcases hcases y hy with hn | ⟨c, hcc, hyU⟩
    · exact (hnear.contDiffOn_projection.contDiffAt (hnearo.mem_nhds hn)).contDiffWithinAt
    · exact (hsmooth _ _ hP c (hU c hcc).1 (hU c hcc).2.2.1 y hy.1 hyU).contDiffWithinAt
  · rcases hcases y hy with hn | ⟨c, hcc, hyU⟩
    · exact (hnear.contDiffOn_vector.contDiffAt (hnearo.mem_nhds hn)).contDiffWithinAt
    · exact (hsmooth _ _ hv c (hU c hcc).1 (hU c hcc).2.2.2 y hy.1 hyU).contDiffWithinAt
  · have h1 : ThomSpace.height (simplexCoordinateMap τ y) < 1 :=
      lt_of_lt_of_le (show _ < ρ from hy.2) hρ1
    have hd := ThomSpace.data_of_height_lt h1
    have h₂ : sectionValue τ y = ThomSpace.vector (simplexCoordinateMap τ y) := hd.2.2.2.1
    have hz : ThomSpace.height (τ (simplexFace (𝟙 ⦋m⦌ₛ) (coordinatesSimplex y))) = 0 := by
      rw [simplexFace_id, coordinatesSimplex_of_mem hy.1]
      rw [← simplexCoordinateMap_of_mem τ (openCoordinates_subset hy.1), ← hd.2.2.2.2, ← h₂, h0,
        norm_zero]
    obtain ⟨V, hVo, hyV, -, -, hreg⟩ := h.transverse (𝟙 ⦋m⦌ₛ) y hy.1 hz
    obtain ⟨u, hu⟩ := hreg w (by rw [← hP y hy.1]; exact hw)
    have hev : (fun z => coordinateProjection τ (𝟙 ⦋m⦌ₛ) z
        (coordinateVector τ (𝟙 ⦋m⦌ₛ) z)) =ᶠ[𝓝 y] sectionValue τ := by
      filter_upwards [isOpen_openCoordinates.mem_nhds hy.1] with z hzo
      rw [← hP z hzo, ← hv z hzo]
      rfl
    exact ⟨u, by rw [← hev.fderiv_eq]; exact hu⟩

theorem IsTransverseSimplex.isGoodSimplex {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsTransverseSimplex τ) : IsGoodSimplex τ := by
  induction m with
  | zero =>
    obtain ⟨δ, hδ, hδ1, hc⟩ := h.exists_isCollared
    have he (y : Fin 0 → ℝ) (hy : ∃ i, barycentric y i < 1 / 2) : False := by
      obtain ⟨i, hi⟩ := hy
      have h₁ := sum_barycentric y
      rw [Fin.sum_univ_one] at h₁
      rw [Fin.fin_one_eq_zero i, h₁] at hi
      norm_num at hi
    exact h.isGoodSimplex_of_near hδ hδ1 hc (ε := 1 / 2) (r₁ := 1) (by norm_num) one_pos
      ⟨fun y hy => (he y hy.2).elim, fun y hy => (he y hy.2).elim,
        fun y hy => (he y hy.2).elim⟩
  | succ m ih =>
    obtain ⟨δ, hδ, hδ1, hc⟩ := h.exists_isCollared
    have hf (i : Fin (m+2)) : IsGoodSimplex (τ.comp (facet i)) :=
      ih (h.comp (facetMorphism i))
    choose ρ hρ hρ1 ht using fun i => (hf i).2
    obtain ⟨i₁, -, hi₁⟩ := Finset.exists_min_image Finset.univ ρ Finset.univ_nonempty
    refine h.isGoodSimplex_of_near hδ hδ1 hc hδ (hρ i₁) ?_
    refine isTransverseOn_of_retract (τ := fun i => τ.comp (facet i)) hδ1
      (fun i => (ht i).mono fun y hy => ⟨hy.1, show ThomSpace.height
        (simplexCoordinateMap (τ.comp (facet i)) y) < ρ i from
          lt_of_lt_of_le (show _ < ρ i₁ from hy.2) (hi₁ i (Finset.mem_univ i))⟩)
      fun i x z hx hxz => ?_
    refine hc i x (facet i z) hx (facet_apply_self i z) fun l hl => ?_
    obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
    rw [facet_apply_succAbove]
    exact hxz l'

theorem exists_isTransverseSimplex_point (τ : C(Simplex 0, ThomSpace q k Y)) :
    ∃ σ : C(Simplex 0, ThomSpace q k Y), IsTransverseSimplex σ ∧ τ.Homotopic σ := by
  obtain ⟨σ, hσ, H⟩ := exists_isGoodSimplex_point τ
  exact ⟨σ, hσ.isTransverseSimplex, H⟩

theorem exists_isTransverseSimplex_rel_boundary (τ : C(Simplex (m+1), ThomSpace q k Y))
    (h : ∀ i, IsTransverseSimplex (τ.comp (simplexFace (facetMorphism i)))) :
    ∃ σ : C(Simplex (m+1), ThomSpace q k Y), IsTransverseSimplex σ ∧
      τ.HomotopicRel σ (SimplexBoundary.boundary (m+1)) := by
  obtain ⟨σ, hσ, H⟩ := exists_isGoodSimplex_rel_boundary τ fun i => (h i).isGoodSimplex
  exact ⟨σ, hσ.isTransverseSimplex, H⟩

def zeroEdge (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) :
    Set (TopCat.of (zeroSet τ F)) :=
  zeroBoundary (τ.comp (simplexFace F))

instance (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) : CompactSpace (zeroSet τ F) :=
  inferInstanceAs (CompactSpace (zeroLocus (τ.comp (simplexFace F))))

theorem isClosed_zeroEdge (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) :
    IsClosed (zeroEdge τ F) :=
  isClosed_zeroBoundary (τ.comp (simplexFace F))

theorem IsTransverseSimplex.exists_manifoldCollar {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsTransverseSimplex τ) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) :
    Nonempty (ManifoldCollar (TopCat.of (zeroSet τ F)) (zeroEdge τ F)) := by
  obtain ⟨δ, hδ, hδ1, hc⟩ := (h.comp F).exists_isCollared
  exact Novikov.exists_manifoldCollar (τ.comp (simplexFace F)) hδ hδ1 hc

theorem IsTransverseSimplex.exists_edge_chartedSpace {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsTransverseSimplex τ) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (hr : r = n+1+k) :
    Nonempty (ChartedSpace (Fin n → ℝ) (zeroEdge τ F)) :=
  exists_boundary_chartedSpace (h.comp F).isGoodSimplex hr

theorem mem_zeroEdge_iff (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r+1⦌ₛ ⟶ ⦋m⦌ₛ)
    (x : zeroSet τ F) : x ∈ zeroEdge τ F ↔
      ∃ (i : Fin (r+2)) (y : zeroSet τ (facetMorphism i ≫ F)),
        zeroInclusion τ F (facetMorphism i) y = x := by
  constructor
  · rintro ⟨i, hi⟩
    change x.1.1 i = 0 at hi
    let b : Simplex r := ⟨fun l => x.1.1 (i.succAbove l), fun l => x.1.2.1 _, by
      have h := x.1.2.2
      rw [Fin.sum_univ_succAbove _ i, hi, zero_add] at h
      exact h⟩
    have hb : simplexFace (facetMorphism i) b = x.1 := by
      change facet i b = x.1
      refine Subtype.ext (funext fun l => ?_)
      rcases eq_or_ne l i with rfl | hl
      · rw [facet_apply_self, hi]
      · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
        rw [facet_apply_succAbove]
    refine ⟨i, ⟨b, ?_⟩, Subtype.ext hb⟩
    change ThomSpace.height (τ (simplexFace (facetMorphism i ≫ F) b)) = 0
    rw [simplexFace_comp, hb]
    exact x.2
  · rintro ⟨i, y, rfl⟩
    exact ⟨i, facet_apply_self i y.1⟩

theorem isOpen_compl_zeroEdge (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) :
    Topology.IsOpenEmbedding (Subtype.val : ((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F))) →
      zeroSet τ F) :=
  (isClosed_zeroEdge τ F).isOpen_compl.isOpenEmbedding_subtypeVal

theorem IsTransverseSimplex.exists_interior_chartedSpace {τ : C(Simplex m, ThomSpace q k Y)}
    (h : IsTransverseSimplex τ) (F : ⦋p+k⦌ₛ ⟶ ⦋m⦌ₛ) :
    ∃ cs : ChartedSpace (Fin p → ℝ) ((zeroEdge τ F)ᶜ : Set (TopCat.of (zeroSet τ F))),
      (∀ e ∈ cs.atlas, ∀ e' ∈ cs.atlas, ∀ u ∈ (e.symm.trans e').source,
        0 < (fderiv ℝ (e.symm.trans e') u).det) ∧
      (0 < p → ∀ e ∈ cs.atlas, ∀ x ∈ e.source,
        IsPositiveParametrization τ F x.1 (e.lift_openEmbedding (isOpen_compl_zeroEdge τ F))) := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · obtain ⟨cs, hcs⟩ := Novikov.exists_interior_chartedSpace (h.comp F).isGoodSimplex
      (d := p) rfl
    exact ⟨cs, hcs, fun h0 => absurd hp h0.ne'⟩
  set σ := τ.comp (simplexFace F) with hσ
  obtain ⟨-, ρ, hρ0, hρ1, ht⟩ := (h.comp F).isGoodSimplex
  set S := goodSection σ (d := p) rfl hρ1 ht with hS
  have hsmall (z : S.ZeroSet) : ThomSpace.height (simplexCoordinateMap σ z.1) < 1 :=
    lt_of_lt_of_le (show _ < ρ from z.2.1.2) hρ1
  let γ : C(S.ZeroSet, OrientedPlane q k) :=
    ⟨fun z => ThomSpace.plane ⟨_, hsmall z⟩, by
      refine ThomSpace.continuous_plane.comp (Continuous.subtype_mk ?_ _)
      exact (continuousOn_simplexCoordinateMap σ).comp_continuous continuous_subtype_val
        fun z => openCoordinates_subset z.2.1.1⟩
  have hγ (z : S.ZeroSet) : ‖S.projection z.1 - (γ z).projection‖ < 1 := by
    have h₁ : (γ z).projection = S.projection z.1 := ThomSpace.projection_plane _
    rw [h₁, sub_self, norm_zero]
    exact one_pos
  set L := ContinuousLinearEquiv.refl ℝ (Fin (p+k) → ℝ) with hL
  obtain ⟨cs, hcs, hor⟩ := S.exists_positive_chartedSpace L hp γ hγ 1 one_ne_zero
  let φ := interiorHomeomorph σ (d := p) rfl hρ0 hρ1 ht
  refine ⟨@pulledChartedSpace _ _ _ _ _ _ cs φ, ?_, fun _ => ?_⟩
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ u hu
    have hf : ⇑((φ.toOpenPartialHomeomorph.trans c).symm.trans
        (φ.toOpenPartialHomeomorph.trans c')) = ⇑(c.symm.trans c') := by
      funext v
      change c' (φ (φ.symm (c.symm v))) = c' (c.symm v)
      rw [φ.apply_symm_apply]
    have hu' : u ∈ (c.symm.trans c').source := by
      refine ⟨hu.1.1, ?_⟩
      have h₁ : φ (φ.symm (c.symm u)) ∈ c'.source := hu.2.2
      rwa [φ.apply_symm_apply] at h₁
    exact (congrArg (fun g : (Fin p → ℝ) → (Fin p → ℝ) => 0 < (fderiv ℝ g u).det) hf).mpr
      (hcs c hc c' hc' u hu')
  rintro _ ⟨c, hc, rfl⟩ x hx
  set e := φ.toOpenPartialHomeomorph.trans c with he
  set e' := e.lift_openEmbedding (isOpen_compl_zeroEdge τ F) with he'
  obtain ⟨hmax, hdet⟩ := hor c hc
  have hz : φ x ∈ c.source := hx.2
  have hex : e' x.1 = c (φ x) := e.lift_openEmbedding_apply (isOpen_compl_zeroEdge τ F)
  have hsm : ContDiffOn ℝ ∞ (fun u => simplexCoordinates (e'.symm u).1) e'.target :=
    (S.contDiffOn_val_chart hmax).mono fun u hu => hu.1
  refine ⟨⟨x, hx, rfl⟩, hsm, fun A => ?_⟩
  rintro ⟨y, hy⟩
  set z := φ x with hzdef
  have hzx : simplexCoordinates x.1.1 = z.1 := rfl
  have hpoint : simplexCoordinateMap σ z.1 = τ (simplexFace F x.1.1) := by
    change simplexCoordinateMap σ (simplexTail x.1.1) = σ x.1.1
    exact simplexCoordinateMap_simplexTail σ x.1.1
  have hγz : γ z = Quotient.mk _ A := by
    have hb : ¬ThomRep.IsBase (.inl (⟨(A.1, 0), A.2, by simp⟩, y) : ThomRep q k Y) := by
      refine ThomSpace.not_isBase_of_height_lt ?_
      rw [← hy]
      have h₁ : ThomSpace.height (τ (simplexFace F x.1.1)) = 0 := x.1.2
      rw [h₁]
      exact one_pos
    refine ThomSpace.plane_eq_of_eq_some ?_
    change ThomSpace.plane? (simplexCoordinateMap σ z.1) = _
    rw [hpoint, hy, ThomSpace.plane?_mk_of_not_isBase hb]
    rfl
  have h₁ := hdet z hz A hγz
  rw [one_mul] at h₁
  have hval : S.value =ᶠ[𝓝 z.1] coordinateVector τ F := by
    filter_upwards [S.isOpen_domain.mem_nhds z.2.1] with w hw
    have hw' : w ∈ transverseDomain σ ρ := hw
    have hd := ThomSpace.data_of_height_lt
      (lt_of_lt_of_le (show _ < ρ from hw'.2) hρ1)
    rw [coordinateVector_eq τ F hw'.1]
    exact hd.2.2.2.1
  have hd : fderiv ℝ (fun u => simplexCoordinates (e'.symm u).1) (e' x.1) =
      S.chartTangent L c z :=
    congrArg (fderiv ℝ (Subtype.val ∘ c.symm)) hex
  have hfd : fderiv ℝ (coordinateVector τ F) (simplexCoordinates x.1.1) = fderiv ℝ S.value z.1 :=
    hval.fderiv_eq.symm
  change 0 < (normalMatrix (rfl : p+k = p+k)
    (fderiv ℝ (fun u => simplexCoordinates (e'.symm u).1) (e' x.1))
    (LinearMap.toMatrix' (frameCoordinates A.1
      (fderiv ℝ (coordinateVector τ F) (simplexCoordinates x.1.1))).toLinearMap).transpose).det
  rw [hd, hfd]
  exact h₁

end Novikov
