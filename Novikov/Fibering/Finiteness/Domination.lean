module

public import Novikov.TopologicalBordism.NormalBundle
public import Novikov.Fibering.Statements
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

noncomputable section

open Set Function Metric Topology
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.Fibering.Finiteness

universe u

theorem isEuclideanNeighborhoodRetract_of_retract_of_isOpen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : IsEuclideanNeighborhoodRetract Y) {U : Set Y} (hU : IsOpen U)
    (s : C(X, U)) (r : C(U, X)) (hs : ∀ x, r (s x) = x) : IsEuclideanNeighborhoodRetract X := by
  obtain ⟨N, V, hV, i, q, hq⟩ := h
  let q' : C(V, Y) := q
  have hW : IsOpen (Subtype.val '' (q' ⁻¹' U)) :=
    hV.isOpenMap_subtype_val _ (hU.preimage q'.continuous)
  have hm (x : X) : (i (s x).1).1 ∈ Subtype.val '' (q' ⁻¹' U) :=
    ⟨i (s x).1, show q (i (s x).1) ∈ U by rw [hq]; exact (s x).2, rfl⟩
  have hsub : Subtype.val '' (q' ⁻¹' U) ⊆ V := by
    rintro _ ⟨v, -, rfl⟩
    exact v.2
  have hmem (w : Subtype.val '' (q' ⁻¹' U)) : q ⟨w.1, hsub w.2⟩ ∈ U := by
    obtain ⟨v, hv, e⟩ := w.2
    have : (⟨w.1, hsub w.2⟩ : V) = v := Subtype.ext e.symm
    rw [this]
    exact hv
  refine ⟨N, _, hW, ⟨fun x => ⟨(i (s x).1).1, hm x⟩, ?_⟩,
    ⟨fun w => r ⟨q ⟨w.1, hsub w.2⟩, hmem w⟩, ?_⟩, fun x => ?_⟩
  · exact (continuous_subtype_val.comp
      (i.continuous.comp (continuous_subtype_val.comp s.continuous))).subtype_mk _
  · exact r.continuous.comp ((q.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)
  · change r ⟨q (i (s x).1), _⟩ = x
    refine Eq.trans (congrArg r (Subtype.ext ?_)) (hs x)
    exact hq _

theorem isEuclideanNeighborhoodRetract_prod_real {X : Type*} [TopologicalSpace X]
    (h : IsEuclideanNeighborhoodRetract X) : IsEuclideanNeighborhoodRetract (X × ℝ) := by
  obtain ⟨N, V, hV, i, r, hr⟩ := h
  let a : (Fin (N + 1) → ℝ) → Fin N → ℝ := fun v j => v j.castSucc
  have ha : Continuous a := continuous_pi fun j => continuous_apply _
  have hs (w : Fin N → ℝ) (t : ℝ) : a (Fin.snoc (α := fun _ => ℝ) w t) = w :=
    funext fun j => Fin.snoc_castSucc (α := fun _ => ℝ) ..
  refine ⟨N + 1, a ⁻¹' V, hV.preimage ha,
    ⟨fun z => ⟨Fin.snoc (α := fun _ => ℝ) (i z.1).1 z.2,
      show a _ ∈ V by rw [hs]; exact (i z.1).2⟩, ?_⟩,
    ⟨fun v => (r ⟨a v.1, v.2⟩, v.1 (Fin.last N)), ?_⟩, fun z => ?_⟩
  · refine Continuous.subtype_mk ?_ _
    exact Continuous.finSnoc
      (continuous_subtype_val.comp (i.continuous.comp continuous_fst)) continuous_snd
  · exact (r.continuous.comp ((ha.comp continuous_subtype_val).subtype_mk _)).prodMk
      ((continuous_apply _).comp continuous_subtype_val)
  · refine Prod.ext ?_ (Fin.snoc_last (α := fun _ => ℝ) ..)
    change r ⟨a _, _⟩ = z.1
    exact Eq.trans (congrArg r (Subtype.ext (hs _ _))) (hr z.1)

section Double

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  {k : ℕ} (S : Set M)

def boundaryDist : M → ℝ :=
  letI := TopologicalSpace.metrizableSpaceMetric M
  fun x => (min (Metric.infEDist x S) 1).toReal

theorem boundaryDist_nonneg (x : M) : 0 ≤ boundaryDist S x := ENNReal.toReal_nonneg

theorem continuous_boundaryDist : Continuous (boundaryDist S) := by
  let := TopologicalSpace.metrizableSpaceMetric M
  refine ENNReal.continuousOn_toReal.comp_continuous
    (Metric.continuous_infEDist.min continuous_const) fun x => ?_
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)

theorem boundaryDist_eq_zero_iff (hc : IsClosed S) (x : M) :
    boundaryDist S x = 0 ↔ x ∈ S := by
  let := TopologicalSpace.metrizableSpaceMetric M
  have htop : min (Metric.infEDist x S) 1 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  rw [boundaryDist, ENNReal.toReal_eq_zero_iff, or_iff_left htop, ← nonpos_iff_eq_zero,
    min_le_iff, or_iff_left (by simp), nonpos_iff_eq_zero,
    ← Metric.mem_closure_iff_infEDist_zero, hc.closure_eq]

def Double : Type := {z : M × ℝ // |z.2| = boundaryDist S z.1}

instance : TopologicalSpace (Double S) :=
  inferInstanceAs (TopologicalSpace {z : M × ℝ // |z.2| = boundaryDist S z.1})

instance : T2Space (Double S) :=
  inferInstanceAs (T2Space {z : M × ℝ // |z.2| = boundaryDist S z.1})

instance : CompactSpace (Double S) := by
  have h : IsCompact {z : M × ℝ | |z.2| = boundaryDist S z.1} := by
    obtain ⟨C, hC⟩ := (isCompact_range (continuous_boundaryDist S)).bddAbove
    refine (isCompact_univ.prod (isCompact_Icc (a := -C) (b := C))).of_isClosed_subset
      (isClosed_eq continuous_snd.abs ((continuous_boundaryDist S).comp continuous_fst))
      fun z hz => ⟨mem_univ _, abs_le.1 ?_⟩
    rw [show |z.2| = boundaryDist S z.1 from hz]
    exact hC (mem_range_self _)
  exact isCompact_iff_compactSpace.1 h

def Double.mk (x : M) (t : ℝ) : Double S :=
  ⟨(x, if 0 ≤ t then boundaryDist S x else -boundaryDist S x), by
    change |ite _ _ _| = _
    split_ifs <;> simp [abs_of_nonneg (boundaryDist_nonneg S _)]⟩

def reflect (b : Prop) [Decidable b] (v : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  update v 0 (if b then v 0 else -v 0)

def fold (v : Fin (k + 1) → ℝ) : ManifoldHalfSpace (k + 1) :=
  ⟨update v 0 |v 0|, fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    rw [update_self]
    exact abs_nonneg _⟩

theorem continuous_fold : Continuous (fold (k := k)) :=
  (continuous_id.update 0 (continuous_apply 0).abs).subtype_mk _

theorem fold_reflect (b : Prop) [Decidable b] (w : ManifoldHalfSpace (k + 1)) :
    fold (reflect b w.1) = w := by
  refine Subtype.ext ?_
  have h : |if b then w.1 0 else -w.1 0| = w.1 0 := by
    split_ifs <;> simp [abs_of_nonneg (w.2 0 rfl)]
  change update (update w.1 0 (if b then w.1 0 else -w.1 0)) 0
    |update w.1 0 (if b then w.1 0 else -w.1 0) 0| = w.1
  rw [update_self, update_idem, h, update_eq_self]

def doubleChart [Nonempty M] (hc : IsClosed S)
    (e : OpenPartialHomeomorph M (ManifoldHalfSpace (k + 1)))
    (he : ∀ x ∈ e.source, x ∈ S ↔ (e x).1 0 = 0) :
    OpenPartialHomeomorph (Double S) (Fin (k + 1) → ℝ) where
  toFun z := reflect (0 ≤ z.1.2) (e z.1.1).1
  invFun v := Double.mk S (e.symm (fold v)) (v 0)
  source := {z | z.1.1 ∈ e.source}
  target := fold ⁻¹' e.target
  map_source' z hz := by
    change fold (reflect _ _) ∈ e.target
    rw [fold_reflect]
    exact e.map_source hz
  map_target' v hv := e.map_target hv
  left_inv' z hz := by
    have hf : fold (reflect (0 ≤ z.1.2) (e z.1.1).1) = e z.1.1 := fold_reflect ..
    have hq : e.symm (fold (reflect (0 ≤ z.1.2) (e z.1.1).1)) = z.1.1 := by
      rw [hf]
      exact e.left_inv hz
    refine Subtype.ext (Prod.ext hq ?_)
    change ite _ (boundaryDist S (e.symm (fold (reflect (0 ≤ z.1.2) (e z.1.1).1))))
      (-boundaryDist S (e.symm (fold (reflect (0 ≤ z.1.2) (e z.1.1).1)))) = z.1.2
    rw [hq]
    have hz2 : |z.1.2| = boundaryDist S z.1.1 := z.2
    have hx : 0 ≤ (e z.1.1).1 0 := (e z.1.1).2 0 rfl
    have h0 : (e z.1.1).1 0 = 0 ↔ z.1.2 = 0 := by
      rw [← he _ hz, ← boundaryDist_eq_zero_iff S hc, ← hz2, abs_eq_zero]
    simp only [reflect, update_self, ← hz2]
    rcases lt_trichotomy z.1.2 0 with h | h | h
    · have : 0 < (e z.1.1).1 0 := lt_of_le_of_ne hx fun c => h.ne (h0.1 c.symm)
      rw [ite_eq_right h.not_ge, ite_eq_right (by linarith), abs_of_neg h, neg_neg]
    · simp [h]
    · rw [ite_eq_left h.le, ite_eq_left hx, abs_of_pos h]
  right_inv' v hv := by
    set q := e.symm (fold v) with hq
    have heq : e q = fold v := e.right_inv hv
    have hq0 : (e q).1 0 = |v 0| := by
      rw [heq]
      exact update_self (0 : Fin (k + 1)) |v 0| v
    have hρ : boundaryDist S q = 0 ↔ v 0 = 0 := by
      rw [boundaryDist_eq_zero_iff S hc, he _ (e.map_target hv), ← hq, hq0, abs_eq_zero]
    change reflect (0 ≤ ite (0 ≤ v 0) (boundaryDist S q) (-boundaryDist S q)) (e q).1 = v
    have key : (if 0 ≤ ite (0 ≤ v 0) (boundaryDist S q) (-boundaryDist S q)
        then |v 0| else -|v 0|) = v 0 := by
      rcases lt_trichotomy (v 0) 0 with h | h | h
      · have : 0 < boundaryDist S q :=
          lt_of_le_of_ne (boundaryDist_nonneg S q) fun c => h.ne (hρ.1 c.symm)
        rw [ite_eq_right h.not_ge, ite_eq_right (by linarith), abs_of_neg h, neg_neg]
      · simp [h]
      · rw [ite_eq_left h.le, ite_eq_left (boundaryDist_nonneg S q), abs_of_pos h]
    rw [reflect, hq0, key, heq]
    change update (update v 0 |v 0|) 0 (v 0) = v
    rw [update_idem, update_eq_self]
  open_source := e.open_source.preimage (continuous_fst.comp continuous_subtype_val)
  open_target := e.open_target.preimage continuous_fold
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    let s : Set (Double S) := {z | z.1.1 ∈ e.source}
    have hx : Continuous fun z : s => (e z.1.1.1).1 :=
      continuous_subtype_val.comp (e.continuousOn.comp_continuous
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) fun z => z.2)
    have ht : Continuous fun z : s => z.1.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    refine hx.update 0 (continuous_if_le continuous_const ht
      ((continuous_apply 0).comp hx).continuousOn
      ((continuous_apply 0).comp hx).neg.continuousOn fun z hz => ?_)
    have hb : z.1.1.1 ∈ S := by
      rw [← boundaryDist_eq_zero_iff S hc, ← show |z.1.1.2| = boundaryDist S z.1.1.1 from z.1.2,
        ← hz, abs_zero]
    rw [(he _ z.2).1 hb, neg_zero]
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    let t : Set (Fin (k + 1) → ℝ) := fold ⁻¹' e.target
    have hq : Continuous fun v : t => e.symm (fold v.1) :=
      e.continuousOn_symm.comp_continuous (continuous_fold.comp continuous_subtype_val)
        fun v => v.2
    have hρ := (continuous_boundaryDist S).comp hq
    have hv : Continuous fun v : t => v.1 0 := (continuous_apply 0).comp continuous_subtype_val
    change Continuous fun v : t => Double.mk S (e.symm (fold v.1)) (v.1 0)
    refine Continuous.subtype_mk (hq.prodMk (continuous_if_le continuous_const hv
      hρ.continuousOn hρ.neg.continuousOn fun v h0 => ?_)) _
    have hb : e.symm (fold v.1) ∈ S := by
      rw [he _ (e.map_target v.2), e.right_inv v.2]
      change update v.1 0 |v.1 0| 0 = 0
      rw [update_self, ← h0, abs_zero]
    change boundaryDist S (e.symm (fold v.1)) = -boundaryDist S (e.symm (fold v.1))
    rw [(boundaryDist_eq_zero_iff S hc _).2 hb, neg_zero]

theorem isEuclideanNeighborhoodRetract_of_boundaryCharts (hc : IsClosed S)
    (ch : M → OpenPartialHomeomorph M (ManifoldHalfSpace (k + 1)))
    (hch : ∀ x, x ∈ (ch x).source) (hS : ∀ y, ∀ x ∈ (ch y).source, x ∈ S ↔ (ch y x).1 0 = 0) :
    IsEuclideanNeighborhoodRetract M := by
  rcases isEmpty_or_nonempty M with h | h
  · exact ⟨0, ∅, isOpen_empty, ⟨fun x => isEmptyElim x, continuous_of_const fun x => isEmptyElim x⟩,
      ⟨fun v => v.2.elim, continuous_of_const fun v => v.2.elim⟩, fun x => isEmptyElim x⟩
  let : ChartedSpace (Fin (k + 1) → ℝ) (Double S) :=
    { atlas := range fun y : M => doubleChart S hc (ch y) (hS y)
      chartAt := fun z => doubleChart S hc (ch z.1.1) (hS z.1.1)
      mem_chart_source := fun z => hch z.1.1
      chart_mem_atlas := fun z => ⟨z.1.1, rfl⟩ }
  have hD := isEuclideanNeighborhoodRetract_of_compactManifold (k + 1) (Double S)
  refine isEuclideanNeighborhoodRetract_of_retract_of_isOpen hD isOpen_univ
    ⟨fun x => ⟨⟨(x, boundaryDist S x), abs_of_nonneg (boundaryDist_nonneg S x)⟩, mem_univ _⟩, ?_⟩
    ⟨fun z => z.1.1.1, ?_⟩ fun x => rfl
  · exact ((continuous_id.prodMk (continuous_boundaryDist S)).subtype_mk _).subtype_mk _
  · exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)

end Double

section Smooth

variable {k : ℕ} (M : CompactManifold.{u} (manifoldModel (k + 1)))

theorem mem_boundary_iff_apply_zero {e : OpenPartialHomeomorph M (ManifoldHalfSpace (k + 1))}
    (he : e ∈ atlas (ManifoldHalfSpace (k + 1)) M) {x : M} (hx : x ∈ e.source) :
    x ∈ (manifoldModel (k + 1)).boundary M ↔ (e x).1 0 = 0 := by
  have hr : range (manifoldModel (k + 1)) = {v | 0 ≤ v 0} := by
    refine Subset.antisymm ?_ fun v hv => ⟨⟨v, fun i hi => ?_⟩, rfl⟩
    · rintro _ ⟨y, rfl⟩
      exact y.2 0 rfl
    · obtain rfl : i = 0 := Fin.ext hi
      exact hv
  have hi : interior (range (manifoldModel (k + 1))) = {v | 0 < v 0} := by
    rw [hr]
    have hp : {v : Fin (k + 1) → ℝ | 0 ≤ v 0} = (fun v => v 0) ⁻¹' Ici 0 := rfl
    rw [hp, ← (isOpenMap_eval (0 : Fin (k + 1))).preimage_interior_eq_interior_preimage
      (continuous_apply _), interior_Ici]
    rfl
  have h := (manifoldModel (k + 1)).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hx
  have hnn : 0 ≤ (e x).1 0 := (e x).2 0 rfl
  have hint : (manifoldModel (k + 1)).IsInteriorPoint x ↔ 0 < (e x).1 0 := by
    rw [h, OpenPartialHomeomorph.extend_target]
    change (e x).1 ∈ interior ((manifoldModel (k + 1)).symm ⁻¹' e.target ∩
      range (manifoldModel (k + 1))) ↔ _
    rw [interior_inter, hi]
    refine ⟨fun hm => hm.2, fun h0 => ⟨?_, h0⟩⟩
    refine interior_maximal Subset.rfl
      (e.open_target.preimage (manifoldModel (k + 1)).continuous_symm) ?_
    change (manifoldModel (k + 1)).symm ((manifoldModel (k + 1)) (e x)) ∈ e.target
    rw [(manifoldModel (k + 1)).left_inv]
    exact e.map_source hx
  rw [← (manifoldModel (k + 1)).compl_interior]
  change ¬(manifoldModel (k + 1)).IsInteriorPoint x ↔ _
  rw [hint]
  exact ⟨fun hn => le_antisymm (not_lt.1 hn) hnn, fun h0 => (h0.le).not_gt⟩

theorem isEuclideanNeighborhoodRetract_compactManifold_halfSpace :
    IsEuclideanNeighborhoodRetract M := by
  obtain ⟨g, hg⟩ := TopologicalSpace.exists_isInducing_l_infty M
  let h : M ≃ₜ range g := (IsEmbedding.mk hg (hg.injective)).toHomeomorph
  have : CompactSpace (range g) := h.compactSpace
  have : T2Space (range g) := h.t2Space
  have : SecondCountableTopology (range g) := h.symm.isInducing.secondCountableTopology
  let ch (y : range g) : OpenPartialHomeomorph (range g) (ManifoldHalfSpace (k + 1)) :=
    h.symm.toOpenPartialHomeomorph.trans (chartAt (ManifoldHalfSpace (k + 1)) (h.symm y))
  obtain ⟨N, V, hV, i, r, hr⟩ := isEuclideanNeighborhoodRetract_of_boundaryCharts (k := k)
    (M := range g) (h.symm ⁻¹' (manifoldModel (k + 1)).boundary M)
    (((manifoldModel (k + 1)).isClosed_boundary (n := ∞) (by simp)).preimage h.symm.continuous)
    ch (fun y => ⟨mem_univ _, mem_chart_source (ManifoldHalfSpace (k + 1)) (h.symm y)⟩)
    fun y _ hx => mem_boundary_iff_apply_zero M
      (chart_mem_atlas (ManifoldHalfSpace (k + 1)) (h.symm y)) hx.2
  refine ⟨N, V, hV, i.comp ⟨h, h.continuous⟩,
    ContinuousMap.comp ⟨h.symm, h.symm.continuous⟩ r, fun x => ?_⟩
  change h.symm (r (i (h x))) = x
  rw [hr, h.symm_apply_apply]

end Smooth

theorem exists_finset_ball_subset {N : ℕ} {C O : Set (Fin N → ℝ)} (hC : IsCompact C)
    (hO : IsOpen O) (h : C ⊆ O) : ∃ (r : ℝ) (s : Finset (Fin N → ℝ)), 0 < r ∧
      C ⊆ ⋃ c ∈ s, ball c r ∧ ⋃ c ∈ s, ball c r ⊆ O := by
  obtain ⟨r, hr, hrO⟩ := hC.exists_thickening_subset_open hO h
  obtain ⟨t, htC, ht⟩ := hC.elim_nhds_subcover (fun c => ball c r) fun c _ => ball_mem_nhds c hr
  refine ⟨r, t, hr, ht, iUnion₂_subset fun c hc => Subset.trans ?_ hrO⟩
  exact ball_subset_thickening (htC c hc) r

def IsBoxDominated (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (N : ℕ) (r : ℝ) (s : Finset (Fin N → ℝ)) (a : C(X, ↥(⋃ c ∈ s, ball c r)))
    (b : C(↥(⋃ c ∈ s, ball c r), X)), (b.comp a).Homotopic (ContinuousMap.id X)

theorem isBoxDominated_of_isCompact {X : Type u} [TopologicalSpace X]
    (hX : IsEuclideanNeighborhoodRetract X) (h : C(X, X)) (hh : h.Homotopic (ContinuousMap.id X))
    {C : Set X} (hC : IsCompact C) (hm : ∀ x, h x ∈ C) : IsBoxDominated X := by
  obtain ⟨N, V, hV, i, q, hq⟩ := hX
  obtain ⟨r, s, -, hs, hsV⟩ := exists_finset_ball_subset
    (hC.image (continuous_subtype_val.comp i.continuous)) hV
    (by rintro _ ⟨x, -, rfl⟩; exact (i x).2)
  refine ⟨N, r, s, ⟨fun x => ⟨(i (h x)).1, hs ⟨h x, hm x, rfl⟩⟩, ?_⟩,
    ⟨fun w => q ⟨w.1, hsV w.2⟩, q.continuous.comp (continuous_subtype_val.subtype_mk _)⟩, ?_⟩
  · exact (continuous_subtype_val.comp (i.continuous.comp h.continuous)).subtype_mk _
  · refine Eq.subst (motive := fun g : C(X, X) => g.Homotopic (ContinuousMap.id X)) ?_ hh
    exact ContinuousMap.ext fun x => (hq (h x)).symm

theorem isBoxDominated_of_compactSpace {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (hX : IsEuclideanNeighborhoodRetract X) : IsBoxDominated X :=
  isBoxDominated_of_isCompact hX (ContinuousMap.id X) (ContinuousMap.Homotopic.refl _)
    isCompact_univ fun _ => mem_univ _

theorem compactSpace_of_finite_cwComplex (Y : Type*) [TopologicalSpace Y] [T2Space Y]
    [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)] : CompactSpace Y := by
  have hfd : RelCWComplex.FiniteDimensional (univ : Set Y) := inferInstance
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hfd.eventually_isEmpty_cell
  have (n : ℕ) : _root_.Finite (RelCWComplex.cell (univ : Set Y) n) :=
    RelCWComplex.FiniteType.finite_cell n
  have h : IsCompact (⋃ n ∈ Finset.range N, ⋃ j : RelCWComplex.cell (univ : Set Y) n,
      RelCWComplex.closedCell n j) :=
    (Finset.range N).isCompact_biUnion fun n _ =>
      isCompact_iUnion fun j => RelCWComplex.isCompact_closedCell
  refine ⟨h.of_isClosed_subset isClosed_univ fun y _ => ?_⟩
  have hy : y ∈ ⋃ n, ⋃ j : RelCWComplex.cell (univ : Set Y) n, RelCWComplex.closedCell n j := by
    rw [CWComplex.union (C := (univ : Set Y))]
    exact mem_univ y
  obtain ⟨n, j, hj⟩ := mem_iUnion₂.1 hy
  refine mem_iUnion₂.2 ⟨n, Finset.mem_range.2 (lt_of_not_ge fun hn => ?_), mem_iUnion.2 ⟨j, hj⟩⟩
  exact (hN n hn).false j

theorem isBoxDominated_of_hasFiniteHomotopyType {X : Type u} [TopologicalSpace X]
    (hX : IsEuclideanNeighborhoodRetract X) (h : HasFiniteHomotopyType X) : IsBoxDominated X := by
  obtain ⟨Y, _, _, _, hY, ⟨e⟩⟩ := h
  have := compactSpace_of_finite_cwComplex Y
  exact isBoxDominated_of_isCompact hX (e.invFun.comp e.toFun) e.left_inv
    (isCompact_range e.invFun.continuous) fun x => mem_range_self _

theorem isEuclideanNeighborhoodRetract_infiniteCyclicCover {M : Type*} [TopologicalSpace M]
    (hM : IsEuclideanNeighborhoodRetract M) (f : C(M, Circle)) :
    IsEuclideanNeighborhoodRetract (InfiniteCyclicCover f) := by
  let w : M × ℝ → Circle := fun z => Circle.exp z.2 * (f z.1)⁻¹
  have hw : Continuous w := (Circle.exp.continuous.comp continuous_snd).mul
    (f.continuous.comp continuous_fst).inv
  let U : Set (M × ℝ) := (fun z => (w z : ℂ)) ⁻¹' Complex.slitPlane
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp hw)
  have hm (x : InfiniteCyclicCover f) : x.1 ∈ U := by
    have h : w x.1 = 1 := by
      change Circle.exp x.1.2 * (f x.1.1)⁻¹ = 1
      rw [x.2, mul_inv_cancel]
    change (w x.1 : ℂ) ∈ Complex.slitPlane
    rw [h, Circle.coe_one]
    exact Complex.one_mem_slitPlane
  have he (z : M × ℝ) : Circle.exp (z.2 - Complex.arg (w z)) = f z.1 := by
    rw [Circle.exp_sub, Circle.exp_arg]
    change Circle.exp z.2 / (Circle.exp z.2 * (f z.1)⁻¹) = f z.1
    rw [div_mul_cancel_left, inv_inv]
  refine isEuclideanNeighborhoodRetract_of_retract_of_isOpen
    (isEuclideanNeighborhoodRetract_prod_real hM) hU
    ⟨fun x => ⟨x.1, hm x⟩, continuous_subtype_val.subtype_mk _⟩
    ⟨fun z => ⟨(z.1.1, z.1.2 - Complex.arg (w z.1)), he z.1⟩, ?_⟩ fun x => ?_
  · refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).sub ?_)) _
    refine continuous_iff_continuousAt.2 fun z => ?_
    exact (Complex.continuousAt_arg z.2).comp (f := fun y : U => (w y.1 : ℂ))
      (continuous_subtype_val.comp (hw.comp continuous_subtype_val)).continuousAt
  · refine Subtype.ext (Prod.ext rfl ?_)
    change x.1.2 - Complex.arg (w x.1) = x.1.2
    have h : w x.1 = 1 := by
      change Circle.exp x.1.2 * (f x.1.1)⁻¹ = 1
      rw [x.2, mul_inv_cancel]
    rw [h, Circle.coe_one, Complex.arg_one, sub_zero]

end Novikov.Fibering.Finiteness
