module

public import Novikov.SimplexCoordinates
public import Novikov.ThomSpace
public import OAI.Topology.SingularHomology.Chains
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section

open Set Function Filter OAI.Topology.SingularHomology
open scoped ContDiff Topology

namespace Novikov

variable {m q k : ℕ} {Y : Type} [TopologicalSpace Y]

namespace ThomSpace

variable {Z : Type} [TopologicalSpace Z]

def mapRep (f : C(Y, Z)) : ThomRep q k Y → ThomRep q k Z := Sum.map (Prod.map id f) id

def map (f : C(Y, Z)) : C(ThomSpace q k Y, ThomSpace q k Z) :=
  ⟨Quotient.map (mapRep f) fun a b h => by
    rcases h with h | h
    · refine Or.inl ⟨?_, ?_⟩
      · rcases a with p | u <;> exact h.1
      · rcases b with p | u <;> exact h.2
    · refine Or.inr ?_
      rcases a with p | u <;> rcases b with p' | u'
      · exact ⟨h.1, h.2.1, congrArg f h.2.2⟩
      · exact h.elim
      · exact h.elim
      · trivial,
    Continuous.quotient_map' (Continuous.sumMap (continuous_id.prodMap f.continuous)
      continuous_id) _⟩

theorem height_map (f : C(Y, Z)) (t : ThomSpace q k Y) : height (map f t) = height t := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  rcases a with p | u <;> rfl

theorem projection_map (f : C(Y, Z)) (t : ThomSpace q k Y) :
    projection (map f t) = projection t := by
  classical
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  rcases a with p | u <;> rfl

theorem vector_map (f : C(Y, Z)) (t : ThomSpace q k Y) : vector (map f t) = vector t := by
  classical
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  rcases a with p | u <;> rfl

end ThomSpace

def barycentric (y : Fin m → ℝ) : Fin (m + 1) → ℝ := Fin.cons (1 - ∑ i, y i) y

theorem sum_barycentric (y : Fin m → ℝ) : ∑ i, barycentric y i = 1 := by
  rw [barycentric, Fin.sum_cons, sub_add_cancel]

theorem contDiff_barycentric (i : Fin (m + 1)) :
    ContDiff ℝ ∞ fun y : Fin m → ℝ => barycentric y i := by
  cases i using Fin.cases with
  | zero =>
    exact contDiff_const.sub (ContDiff.sum fun j _ => contDiff_apply ℝ (fun _ : Fin m => ℝ) j)
  | succ j => exact contDiff_apply ℝ (fun _ : Fin m => ℝ) j

theorem coordinatePoint_apply (y : closedCoordinates m) (i : Fin (m + 1)) :
    (coordinatePoint y).1 i = barycentric y.1 i := rfl

theorem mem_openCoordinates_iff {y : Fin m → ℝ} :
    y ∈ openCoordinates m ↔ ∀ i, 0 < barycentric y i := by
  constructor
  · intro h i
    cases i using Fin.cases with
    | zero => exact sub_pos.mpr h.2
    | succ j => exact h.1 j
  · intro h
    exact ⟨fun j => h j.succ, sub_pos.mp (h 0)⟩

def IsCollared (τ : C(Simplex m, ThomSpace q k Y)) (δ : ℝ) : Prop :=
  ∀ (i : Fin (m + 1)) (x z : Simplex m), x.1 i ≤ δ → z.1 i = 0 →
    (∀ j, j ≠ i → x.1 j = (1 - x.1 i) * z.1 j) → τ x = τ z

open Classical in
def simplexCoordinateMap (τ : C(Simplex m, ThomSpace q k Y)) (y : Fin m → ℝ) :
    ThomSpace q k Y :=
  if h : y ∈ closedCoordinates m then τ (coordinatePoint ⟨y, h⟩) else ThomSpace.base

theorem simplexCoordinateMap_of_mem (τ : C(Simplex m, ThomSpace q k Y)) {y : Fin m → ℝ}
    (h : y ∈ closedCoordinates m) : simplexCoordinateMap τ y = τ (coordinatePoint ⟨y, h⟩) := by
  classical
  exact dite_eq_left h

theorem continuousOn_simplexCoordinateMap (τ : C(Simplex m, ThomSpace q k Y)) :
    ContinuousOn (simplexCoordinateMap τ) (closedCoordinates m) := by
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  exact (τ.continuous.comp continuous_coordinatePoint).congr fun y =>
    (simplexCoordinateMap_of_mem τ y.2).symm

def transverseDomain (τ : C(Simplex m, ThomSpace q k Y)) (r : ℝ) : Set (Fin m → ℝ) :=
  openCoordinates m ∩ simplexCoordinateMap τ ⁻¹' {t | ThomSpace.height t < r}

theorem isOpen_transverseDomain (τ : C(Simplex m, ThomSpace q k Y)) (r : ℝ) :
    IsOpen (transverseDomain τ r) :=
  ((continuousOn_simplexCoordinateMap τ).mono openCoordinates_subset).isOpen_inter_preimage
    isOpen_openCoordinates (isOpen_lt ThomSpace.continuous_height continuous_const)

def sectionProjection (τ : C(Simplex m, ThomSpace q k Y)) (y : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  ThomSpace.projection (simplexCoordinateMap τ y)

def sectionVector (τ : C(Simplex m, ThomSpace q k Y)) (y : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin q) :=
  ThomSpace.vector (simplexCoordinateMap τ y)

def sectionValue (τ : C(Simplex m, ThomSpace q k Y)) (y : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin q) :=
  sectionProjection τ y (sectionVector τ y)

structure IsTransverseOn (τ : C(Simplex m, ThomSpace q k Y)) (U : Set (Fin m → ℝ)) : Prop where
  contDiffOn_projection : ContDiffOn ℝ ∞ (sectionProjection τ) U
  contDiffOn_vector : ContDiffOn ℝ ∞ (sectionVector τ) U
  regular : ∀ y ∈ U, sectionValue τ y = 0 → ∀ w, sectionProjection τ y w = w →
    ∃ u, fderiv ℝ (sectionValue τ) y u = w

def IsGoodSimplex (τ : C(Simplex m, ThomSpace q k Y)) : Prop :=
  (∃ δ, 0 < δ ∧ δ < 1 ∧ IsCollared τ δ) ∧
    ∃ r, 0 < r ∧ r ≤ 1 ∧ IsTransverseOn τ (transverseDomain τ r)

theorem IsTransverseOn.differentiableAt_value {τ : C(Simplex m, ThomSpace q k Y)}
    {U : Set (Fin m → ℝ)} (h : IsTransverseOn τ U) (hU : IsOpen U) {y : Fin m → ℝ} (hy : y ∈ U) :
    DifferentiableAt ℝ (sectionValue τ) y :=
  ((h.contDiffOn_projection.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).clm_apply
    ((h.contDiffOn_vector.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))

theorem facet_apply_self (i : Fin (m + 2)) (z : Simplex m) : (facet i z).1 i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove z.1 i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun l hl => absurd (Finset.mem_filter.mp hl).2 (Fin.succAbove_ne i l)

theorem facet_apply_succAbove (i : Fin (m + 2)) (z : Simplex m) (l : Fin (m + 1)) :
    (facet i z).1 (i.succAbove l) = z.1 l := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove z.1 (i.succAbove l) = z.1 l
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single l]
  · exact fun l' hl' hne =>
      absurd (Fin.succAbove_right_injective (Finset.mem_filter.mp hl').2) hne
  · exact fun h => (h (Finset.mem_filter.mpr ⟨Finset.mem_univ l, rfl⟩)).elim

theorem IsCollared.comp_facet {τ : C(Simplex (m + 1), ThomSpace q k Y)} {δ : ℝ}
    (h : IsCollared τ δ) (i : Fin (m + 2)) : IsCollared (τ.comp (facet i)) δ := by
  intro j x z hx hz hxz
  refine h (i.succAbove j) _ _ (by rwa [facet_apply_succAbove])
    (by rwa [facet_apply_succAbove]) fun l hl => ?_
  rw [facet_apply_succAbove]
  rcases eq_or_ne l i with rfl | hli
  · rw [facet_apply_self, facet_apply_self, mul_zero]
  · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hli
    rw [facet_apply_succAbove, facet_apply_succAbove]
    exact hxz l' fun hc => hl (congrArg i.succAbove hc)

def facetCoordinates (i : Fin (m + 2)) (t : ℝ) (y : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  fun j => (1 - t) * Fin.insertNth (α := fun _ => ℝ) i 0 (barycentric y) j.succ +
    t * Pi.single (M := fun _ => ℝ) i 1 j.succ

def retractionCoordinates (i : Fin (m + 2)) (y : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  fun j => barycentric y (i.succAbove j.succ) / (1 - barycentric y i)

theorem barycentric_facetCoordinates (i : Fin (m + 2)) (t : ℝ) (y : Fin m → ℝ)
    (l : Fin (m + 2)) : barycentric (facetCoordinates i t y) l =
      (1 - t) * Fin.insertNth (α := fun _ => ℝ) i 0 (barycentric y) l +
        t * Pi.single (M := fun _ => ℝ) i 1 l := by
  cases l using Fin.cases with
  | succ j => rfl
  | zero =>
    have h₁ : ∑ l, Fin.insertNth (α := fun _ => ℝ) i 0 (barycentric y) l = 1 := by
      rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, zero_add]
      simp only [Fin.insertNth_apply_succAbove]
      exact sum_barycentric y
    have h₂ : ∑ l, Pi.single (M := fun _ => ℝ) i 1 l = 1 := by
      rw [Finset.sum_pi_single']
      exact ite_eq_left (Finset.mem_univ i)
    rw [Fin.sum_univ_succ] at h₁ h₂
    change 1 - ∑ j : Fin (m + 1), ((1 - t) *
      Fin.insertNth (α := fun _ => ℝ) i 0 (barycentric y) j.succ +
        t * Pi.single (M := fun _ => ℝ) i 1 j.succ) = _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination (-(1 - t)) * h₁ - t * h₂

theorem barycentric_retractionCoordinates (i : Fin (m + 2)) {y : Fin (m + 1) → ℝ}
    (hy : barycentric y i ≠ 1) (l : Fin (m + 1)) :
    barycentric (retractionCoordinates i y) l =
      barycentric y (i.succAbove l) / (1 - barycentric y i) := by
  cases l using Fin.cases with
  | succ j => rfl
  | zero =>
    have h : ∑ l, barycentric y (i.succAbove l) = 1 - barycentric y i := by
      have h := sum_barycentric y
      rw [Fin.sum_univ_succAbove _ i] at h
      linarith
    rw [Fin.sum_univ_succ] at h
    have h0 : 1 - barycentric y i ≠ 0 := sub_ne_zero.mpr hy.symm
    change 1 - ∑ j : Fin m, barycentric y (i.succAbove j.succ) / (1 - barycentric y i) = _
    rw [← Finset.sum_div, eq_div_iff h0, sub_mul, one_mul, div_mul_cancel₀ _ h0]
    linarith

theorem IsGoodSimplex.comp_facet {τ : C(Simplex (m + 1), ThomSpace q k Y)} (h : IsGoodSimplex τ)
    (i : Fin (m + 2)) : IsGoodSimplex (τ.comp (facet i)) := by
  obtain ⟨⟨δ, hδ, hδ1, hc⟩, r, hr, hr1, ht⟩ := h
  refine ⟨⟨δ, hδ, hδ1, hc.comp_facet i⟩, r, hr, hr1, ?_⟩
  set σ := τ.comp (facet i) with hσ
  set t := δ / 2 with htdef
  have ht0 : 0 < t := half_pos hδ
  have htδ : t < δ := half_lt_self hδ
  have ht1 : t < 1 := htδ.trans hδ1
  have hopen (y) (hy : y ∈ openCoordinates m) :
      facetCoordinates i t y ∈ openCoordinates (m + 1) := by
    refine mem_openCoordinates_iff.mpr fun l => ?_
    rw [barycentric_facetCoordinates]
    rcases eq_or_ne l i with rfl | hl
    · rw [Fin.insertNth_apply_same, Pi.single_eq_same, mul_zero, zero_add, mul_one]
      exact ht0
    · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
      rw [Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne hl, mul_zero, add_zero]
      exact mul_pos (sub_pos.mpr ht1) (mem_openCoordinates_iff.mp hy l')
  have hself (y : Fin m → ℝ) : barycentric (facetCoordinates i t y) i = t := by
    rw [barycentric_facetCoordinates, Fin.insertNth_apply_same, Pi.single_eq_same, mul_zero,
      zero_add, mul_one]
  have hcollar (y : Fin (m + 1) → ℝ) (hy : y ∈ openCoordinates (m + 1))
      (hyi : barycentric y i ≤ δ) :
      retractionCoordinates i y ∈ openCoordinates m ∧
        simplexCoordinateMap τ y = simplexCoordinateMap σ (retractionCoordinates i y) := by
    have hpos := mem_openCoordinates_iff.mp hy
    have hi1 : barycentric y i ≠ 1 := (hyi.trans_lt hδ1).ne
    have h1 : 0 < 1 - barycentric y i := sub_pos.mpr (hyi.trans_lt hδ1)
    have hz : retractionCoordinates i y ∈ openCoordinates m := by
      refine mem_openCoordinates_iff.mpr fun l => ?_
      rw [barycentric_retractionCoordinates i hi1]
      exact div_pos (hpos _) h1
    refine ⟨hz, ?_⟩
    rw [simplexCoordinateMap_of_mem τ (openCoordinates_subset hy),
      simplexCoordinateMap_of_mem σ (openCoordinates_subset hz)]
    refine hc i _ _ hyi (facet_apply_self i _) fun l hl => ?_
    obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
    rw [facet_apply_succAbove, coordinatePoint_apply, coordinatePoint_apply,
      coordinatePoint_apply, barycentric_retractionCoordinates i hi1]
    exact (mul_div_cancel₀ _ h1.ne').symm
  have hret (y : Fin m → ℝ) (hy : y ∈ openCoordinates m) :
      retractionCoordinates i (facetCoordinates i t y) = y := by
    funext j
    unfold retractionCoordinates
    rw [hself, barycentric_facetCoordinates, Fin.insertNth_apply_succAbove,
      Pi.single_eq_of_ne (Fin.succAbove_ne i j.succ), mul_zero, add_zero]
    exact mul_div_cancel_left₀ _ (sub_pos.mpr ht1).ne'
  have hmap (y : Fin m → ℝ) (hy : y ∈ openCoordinates m) :
      simplexCoordinateMap σ y = simplexCoordinateMap τ (facetCoordinates i t y) := by
    have h := hcollar _ (hopen y hy) ((hself y).trans_le htδ.le)
    rw [h.2, hret y hy]
  have hdom : MapsTo (facetCoordinates i t) (transverseDomain σ r)
      (transverseDomain τ r) := by
    intro y hy
    refine ⟨hopen y hy.1, ?_⟩
    change ThomSpace.height (simplexCoordinateMap τ (facetCoordinates i t y)) < r
    rw [← hmap y hy.1]
    exact hy.2
  have hsm : ContDiff ℝ ∞ (facetCoordinates i t) := by
    refine contDiff_pi.mpr fun j => ?_
    refine (contDiff_const.mul ?_).add contDiff_const
    rcases eq_or_ne j.succ i with hj | hj
    · rw [hj]
      simp only [Fin.insertNth_apply_same]
      exact contDiff_const
    · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hj
      rw [← hl]
      simp only [Fin.insertNth_apply_succAbove]
      exact contDiff_barycentric l
  refine ⟨?_, ?_, fun y hy h0 w hw => ?_⟩
  · exact (ht.contDiffOn_projection.comp hsm.contDiffOn hdom).congr fun y hy =>
      congrArg ThomSpace.projection (hmap y hy.1)
  · exact (ht.contDiffOn_vector.comp hsm.contDiffOn hdom).congr fun y hy =>
      congrArg ThomSpace.vector (hmap y hy.1)
  · set x := facetCoordinates i t y with hx
    have hxU : x ∈ transverseDomain τ r := hdom hy
    have hvalx : sectionValue τ x = sectionValue σ y :=
      congrArg (fun p => ThomSpace.projection p (ThomSpace.vector p)) (hmap y hy.1).symm
    have hprx : sectionProjection τ x = sectionProjection σ y :=
      congrArg ThomSpace.projection (hmap y hy.1).symm
    obtain ⟨u, hu⟩ := ht.regular x hxU (hvalx.trans h0) w (by rw [hprx]; exact hw)
    have hxi : barycentric x i = t := hself y
    have hev : sectionValue τ =ᶠ[𝓝 x] sectionValue σ ∘ retractionCoordinates i := by
      have hnear : ∀ᶠ z in 𝓝 x, barycentric z i < δ :=
        (contDiff_barycentric i).continuous.continuousAt.eventually
          (isOpen_Iio.mem_nhds (show barycentric x i < δ from hxi ▸ htδ))
      filter_upwards [hnear, isOpen_openCoordinates.mem_nhds hxU.1] with z hz hzo
      exact congrArg (fun p => ThomSpace.projection p (ThomSpace.vector p))
        (hcollar z hzo hz.le).2
    have hrx : retractionCoordinates i x = y := hret y hy.1
    have hrd : DifferentiableAt ℝ (retractionCoordinates i) x := by
      refine differentiableAt_pi.mpr fun j => ?_
      have h₁ : ContDiffAt ℝ ∞ (fun y : Fin (m + 1) → ℝ =>
          barycentric y (i.succAbove j.succ) / (1 - barycentric y i)) x :=
        (contDiff_barycentric _).contDiffAt.div
          (contDiffAt_const.sub (contDiff_barycentric i).contDiffAt)
          (sub_ne_zero.mpr (by rw [hxi]; exact ht1.ne'))
      exact h₁.differentiableAt (by simp)
    have hvd : DifferentiableAt ℝ (sectionValue σ) (retractionCoordinates i x) := by
      rw [hrx]
      have hsm' : DifferentiableAt ℝ (sectionValue τ ∘ facetCoordinates i t) y :=
        (ht.differentiableAt_value (isOpen_transverseDomain τ r) hxU).comp y
          (hsm.differentiable (by simp) y)
      refine hsm'.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_transverseDomain σ r).mem_nhds hy] with z hz
      exact congrArg (fun p => ThomSpace.projection p (ThomSpace.vector p)) (hmap z hz.1)
    refine ⟨fderiv ℝ (retractionCoordinates i) x u, ?_⟩
    rw [hev.fderiv_eq, fderiv_comp x hvd hrd, hrx] at hu
    exact hu

theorem simplexCoordinateMap_map {Z : Type} [TopologicalSpace Z] (f : C(Y, Z))
    (τ : C(Simplex m, ThomSpace q k Y)) (y : Fin m → ℝ) :
    simplexCoordinateMap ((ThomSpace.map f).comp τ) y =
      ThomSpace.map f (simplexCoordinateMap τ y) := by
  unfold simplexCoordinateMap
  split
  · rfl
  · rfl

theorem IsGoodSimplex.map {Z : Type} [TopologicalSpace Z] (f : C(Y, Z))
    {τ : C(Simplex m, ThomSpace q k Y)} (h : IsGoodSimplex τ) :
    IsGoodSimplex ((ThomSpace.map f).comp τ) := by
  obtain ⟨⟨δ, hδ, hδ1, hc⟩, r, hr, hr1, ht⟩ := h
  have hP : sectionProjection ((ThomSpace.map f).comp τ) = sectionProjection τ := by
    funext y
    unfold sectionProjection
    rw [simplexCoordinateMap_map, ThomSpace.projection_map]
  have hv : sectionVector ((ThomSpace.map f).comp τ) = sectionVector τ := by
    funext y
    unfold sectionVector
    rw [simplexCoordinateMap_map, ThomSpace.vector_map]
  have hval : sectionValue ((ThomSpace.map f).comp τ) = sectionValue τ := by
    funext y
    unfold sectionValue
    rw [hP, hv]
  have hdom : transverseDomain ((ThomSpace.map f).comp τ) r = transverseDomain τ r := by
    ext y
    unfold transverseDomain
    rw [mem_inter_iff, mem_inter_iff, mem_preimage, mem_preimage, mem_ofPred_eq, mem_ofPred_eq,
      simplexCoordinateMap_map, ThomSpace.height_map]
  refine ⟨⟨δ, hδ, hδ1, fun i x z hx hz hxz => congrArg (ThomSpace.map f) (hc i x z hx hz hxz)⟩,
    r, hr, hr1, ?_⟩
  rw [hdom]
  exact ⟨hP.symm ▸ ht.contDiffOn_projection, hv.symm ▸ ht.contDiffOn_vector,
    hP.symm ▸ hval.symm ▸ ht.regular⟩

end Novikov
