module

public import Novikov.CollarSign
public import Novikov.SmoothCobordism.Slide.LocalDegree
public import Novikov.SmoothCobordism.Slide.Sphere
public import Novikov.SerreClass.Sphere.SphereHomology
public import OAI.Topology.HomotopyGroup.Hurewicz
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Novikov.WallSurgery.Tori.Normal.Embedding

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Set Function Metric Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup OAI.Topology.HomotopyGroup.Hurewicz
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped unitInterval

section Relative

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {U : Set X} {V : Set Y} {W : Set Z}

def relMap (f : C(X, Y)) (h : MapsTo f U V) (n : ℕ) :
    Relative.Homology ℤ U n →ₗ[ℤ] Relative.Homology ℤ V n :=
  (Relative.inducedMap ℤ U V f h).homologyMap n

def RelCycle (U : Set X) (n : ℕ) (z : Chains ℤ X n) : Prop :=
  (supportedComplex ℤ U).projection.f n z ∈ (Relative.complex ℤ U).cycles n

def relClass (U : Set X) (n : ℕ) (z : Chains ℤ X n) (hz : RelCycle U n z) :
    Relative.Homology ℤ U n :=
  (Relative.complex ℤ U).cycleClass _ hz

theorem exists_relClass (n : ℕ) (b : Relative.Homology ℤ U n) : ∃ z hz, relClass U n z hz = b :=
  exists_relative_chain U n b

theorem relClass_congr {n : ℕ} {z z' : Chains ℤ X n} (h : z = z') (hz : RelCycle U n z)
    (hz' : RelCycle U n z') : relClass U n z hz = relClass U n z' hz' := by
  subst h
  rfl

theorem relCycle_push {f : C(X, Y)} (h : MapsTo f U V) {n : ℕ} {z : Chains ℤ X n}
    (hz : RelCycle U n z) : RelCycle V n (push ℤ f n z) :=
  (Relative.inducedMap ℤ U V f h).maps_cycles hz

theorem relMap_relClass (f : C(X, Y)) (h : MapsTo f U V) (n : ℕ) (z : Chains ℤ X n)
    (hz : RelCycle U n z) :
    relMap f h n (relClass U n z hz) = relClass V n (push ℤ f n z) (relCycle_push h hz) :=
  ChainMap.homologyMap_cycleClass _ _

theorem relMap_comp (f : C(X, Y)) (hf : MapsTo f U V) (g : C(Y, Z)) (hg : MapsTo g V W) (n : ℕ)
    (b : Relative.Homology ℤ U n) :
    relMap g hg n (relMap f hf n b) = relMap (g.comp f) (hg.comp hf) n b := by
  obtain ⟨z, hz, rfl⟩ := exists_relClass n b
  rw [relMap_relClass, relMap_relClass, relMap_relClass]
  exact relClass_congr (push_comp ℤ f g n z) _ _

theorem relMap_id (h : MapsTo (ContinuousMap.id X) U U) (n : ℕ) (b : Relative.Homology ℤ U n) :
    relMap (ContinuousMap.id X) h n b = b := by
  obtain ⟨z, hz, rfl⟩ := exists_relClass n b
  rw [relMap_relClass]
  exact relClass_congr (push_id ℤ n z) _ _

theorem relMap_id_id {V' W' : Set X} (h₁ : MapsTo (ContinuousMap.id X) U V')
    (h₂ : MapsTo (ContinuousMap.id X) V' W') (h : MapsTo (ContinuousMap.id X) U W') (n : ℕ)
    (b : Relative.Homology ℤ U n) :
    relMap (ContinuousMap.id X) h₂ n (relMap (ContinuousMap.id X) h₁ n b) =
      relMap (ContinuousMap.id X) h n b :=
  relMap_comp (ContinuousMap.id X) h₁ (ContinuousMap.id X) h₂ n b

theorem relMap_congr {f g : C(X, Y)} (e : f = g) (hf : MapsTo f U V) (hg : MapsTo g U V) (n : ℕ)
    (b : Relative.Homology ℤ U n) : relMap f hf n b = relMap g hg n b := by
  subst e
  rfl

theorem relCycle_sub {n : ℕ} {z z' : Chains ℤ X n} (hz : RelCycle U n z)
    (hz' : RelCycle U n z') : RelCycle U n (z - z') :=
  (congrArg (· ∈ (Relative.complex ℤ U).cycles n) (map_sub _ _ _)).mpr
    (Submodule.sub_mem _ hz hz')

theorem relCycle_zsmul {n : ℕ} (d : ℤ) {z : Chains ℤ X n} (hz : RelCycle U n z) :
    RelCycle U n (d • z) :=
  (congrArg (· ∈ (Relative.complex ℤ U).cycles n) (map_zsmul _ d z)).mpr
    (Submodule.smul_mem _ d hz)

theorem relClass_sub {n : ℕ} {z z' : Chains ℤ X n} (hz : RelCycle U n z)
    (hz' : RelCycle U n z') :
    relClass U n (z - z') (relCycle_sub hz hz') = relClass U n z hz - relClass U n z' hz' := by
  change (Relative.complex ℤ U).quotientMap n ⟨_, relCycle_sub hz hz'⟩ =
    (Relative.complex ℤ U).quotientMap n ⟨_, hz⟩ - (Relative.complex ℤ U).quotientMap n ⟨_, hz'⟩
  rw [← map_sub]
  exact congrArg _ (Subtype.ext (map_sub ((supportedComplex ℤ U).projection.f n) z z'))

theorem relClass_zsmul {n : ℕ} (d : ℤ) {z : Chains ℤ X n} (hz : RelCycle U n z) :
    relClass U n (d • z) (relCycle_zsmul d hz) = d • relClass U n z hz := by
  change (Relative.complex ℤ U).quotientMap n ⟨_, relCycle_zsmul d hz⟩ =
    d • (Relative.complex ℤ U).quotientMap n ⟨_, hz⟩
  rw [← map_zsmul]
  exact congrArg _ (Subtype.ext (map_zsmul ((supportedComplex ℤ U).projection.f n) d z))

theorem bijective_relMap_of_isOpenEmbedding (f : C(X, Y)) (hf : IsOpenEmbedding f) (hV : IsOpen V)
    (hU : f ⁻¹' V = U) (hc : range f ∪ V = univ) (h : MapsTo f U V) (n : ℕ) :
    Bijective (relMap f h n) := by
  subst hU
  exact Relative.excision ℤ f hV hf hc n

theorem bijective_relMap_id_of_contractible {U V : Set X} [ContractibleSpace U]
    [ContractibleSpace V] (h : MapsTo (ContinuousMap.id X) U V) (n : ℕ) :
    Bijective (relMap (ContinuousMap.id X) h n) :=
  Relative.quasiIso_of_pair ℤ U V (ContinuousMap.id X) h
    (Homology.quasiIso_of_homotopy_inverse ℤ (ContinuousMap.id X) (ContinuousMap.id X)
      (ContinuousMap.Homotopic.refl _) (ContinuousMap.Homotopic.refl _))
    (Homology.quasiIso_of_acyclic ℤ _) n

end Relative

structure PairHomotopy {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (U : Set X)
    (U' : Set X') where
  start : C(X, X')
  finish : C(X, X')
  homotopy : ContinuousMap.Homotopy start finish
  start_mem : ∀ x, start x ∈ U'
  finish_mem : ∀ x, finish x ∈ U'
  mem : ∀ t, ∀ x ∈ U, homotopy (t, x) ∈ U'

namespace PairHomotopy

variable {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace Y'] {U : Set X} {U' : Set X'} {V : Set Y} {V' : Set Y'}
  (T : PairHomotopy U U')

theorem relCycle_prism {n : ℕ} {z : Chains ℤ X n} (hz : RelCycle U n z) :
    RelCycle U' (n + 1) (prismOperator T.homotopy n z) :=
  (supportedComplex ℤ U').projection_mem_cycles.mpr
    (prismOperator_boundary_mem T.homotopy U U' T.start_mem T.finish_mem T.mem n z hz)

def prismClass (n : ℕ) (z : Chains ℤ X n) (hz : RelCycle U n z) :
    Relative.Homology ℤ U' (n + 1) :=
  relClass U' (n + 1) (prismOperator T.homotopy n z) (T.relCycle_prism hz)

theorem prismClass_eq (n : ℕ) (z z' : Chains ℤ X n) (hz : RelCycle U n z)
    (hz' : RelCycle U n z') (h : relClass U n z hz = relClass U n z' hz') :
    T.prismClass n z hz = T.prismClass n z' hz' := by
  have h₁ : (supportedComplex ℤ U).projection.f n (z - z') ∈
      (Relative.complex ℤ U).boundaries n :=
    (congrArg (· ∈ (Relative.complex ℤ U).boundaries n) (map_sub _ _ _)).mpr
      (((Relative.complex ℤ U).cycleClass_eq_iff hz hz').1 h)
  obtain ⟨w, hw⟩ := (supportedComplex ℤ U).projection_mem_boundaries.mp h₁
  set a := z - z' - boundary ℤ n w with ha
  have haU : a ∈ supportedIn ℤ U n := hw
  have hz_eq : z - z' = boundary ℤ n w + a := by
    rw [ha]
    exact (add_sub_cancel _ _).symm
  have hsub : RelCycle U' (n + 1)
      (prismOperator T.homotopy n z - prismOperator T.homotopy n z') :=
    relCycle_sub (T.relCycle_prism hz) (T.relCycle_prism hz')
  refine sub_eq_zero.mp ?_
  rw [prismClass, prismClass, ← relClass_sub (T.relCycle_prism hz) (T.relCycle_prism hz')]
  have hpush (q : C(X, X')) (hq : ∀ x, q x ∈ U') (c : Chains ℤ X (n + 1)) :
      push ℤ q (n + 1) c ∈ supportedIn ℤ U' (n + 1) :=
    push_supportedIn ℤ q (A := univ) (fun x _ => hq x) _ (mem_supportedIn_univ c)
  refine relative_cycleClass_eq_zero_of_decomposition U' (n + 1) _ hsub
    (-prismOperator T.homotopy (n + 1) w)
    (push ℤ T.start (n + 1) w - push ℤ T.finish (n + 1) w + prismOperator T.homotopy n a)
    (Submodule.add_mem _ (Submodule.sub_mem _ (hpush _ T.start_mem w) (hpush _ T.finish_mem w))
      (prismHomotopy_supportedIn T.homotopy U U' T.mem n a haU)) ?_
  rw [← map_sub, hz_eq, map_add, map_neg, ← prismHomotopy_boundary T.homotopy n w]
  abel

def cross (n : ℕ) (b : Relative.Homology ℤ U n) : Relative.Homology ℤ U' (n + 1) :=
  T.prismClass n (exists_relClass n b).choose (exists_relClass n b).choose_spec.choose

theorem cross_relClass (n : ℕ) (z : Chains ℤ X n) (hz : RelCycle U n z) :
    T.cross n (relClass U n z hz) = T.prismClass n z hz :=
  T.prismClass_eq n _ _ _ _ (exists_relClass n (relClass U n z hz)).choose_spec.choose_spec

theorem cross_zsmul (n : ℕ) (d : ℤ) (b : Relative.Homology ℤ U n) :
    T.cross n (d • b) = d • T.cross n b := by
  obtain ⟨z, hz, rfl⟩ := exists_relClass n b
  rw [← relClass_zsmul d hz, T.cross_relClass, T.cross_relClass, prismClass, prismClass,
    ← relClass_zsmul d (T.relCycle_prism hz)]
  exact relClass_congr (map_zsmul _ d z) _ _

theorem relMap_cross (T' : PairHomotopy V V') (α : C(X, Y)) (hα : MapsTo α U V) (β : C(X', Y'))
    (hβ : MapsTo β U' V') (h : ∀ t x, β (T.homotopy (t, x)) = T'.homotopy (t, α x)) (n : ℕ)
    (b : Relative.Homology ℤ U n) :
    relMap β hβ (n + 1) (T.cross n b) = T'.cross n (relMap α hα n b) := by
  obtain ⟨z, hz, rfl⟩ := exists_relClass n b
  rw [T.cross_relClass, relMap_relClass, T'.cross_relClass, prismClass, relMap_relClass]
  exact relClass_congr (prismOperator_natural T.homotopy T'.homotopy α β h n z) _ _

end PairHomotopy

section Hopf

theorem exists_homotopicRel_of_boundary {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    {x : X} {n : ℕ} (hH : ∀ i < n + 1, Subsingleton (Homology ℤ X (i + 1)))
    (f g : BasedSimplex x (n + 2)) (w : Chains ℤ X (n + 3))
    (hw : boundary ℤ (n + 2) w = generator f.simplex - generator g.simplex) :
    f.simplex.HomotopicRel g.simplex (SimplexBoundary.boundary (n + 2)) := by
  have hv : ∀ i ≤ n + 1, Vanishes x i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      match i with
      | 0 => exact LowDegree.vanishes_zero
      | 1 => exact LowDegree.vanishes_one
      | i + 2 =>
        obtain ⟨t⟩ : Nonempty (SimplexHomotopies x (fun j => j ≤ i + 1) (i + 3)) :=
          SimplexHomotopies.exists_of_vanishes (fun j _ hj => ih j (by omega) (by omega))
            (fun j _ hj => by omega)
        refine SimplexHomotopies.vanishes_of_homology t le_rfl (by omega) le_rfl ?_
        exact hH (i + 1) (by omega)
  obtain ⟨t⟩ : Nonempty (SimplexHomotopies x (fun j => j ≤ n + 1) (n + 3)) :=
    SimplexHomotopies.exists_of_vanishes (fun j _ hj => hv j hj) (fun j _ hj => by omega)
  have h' : n + 2 ≤ n + 3 := by omega
  have v : n + 1 ≤ n + 1 := le_rfl
  let := (BasedSimplex.fillingRelation x (n + 2)).addCommGroup (by omega)
  let Z : Chains ℤ X (n + 2) →ₗ[ℤ] BasedSimplex.HomotopyClasses x (n + 2) :=
    linearExtend (fun y => (SimplexHomotopies.basedEndpoint t h' v y).homotopyClass)
  have E : Z.comp (boundary ℤ (n + 2)) = 0 := by
    apply Chains.hom_ext
    intro y
    let F : Fin (n + 4) → BasedSimplex x (n + 2) := fun i =>
      SimplexHomotopies.basedEndpoint t h' v (y.comp (facet i))
    have ht := BasedSimplex.alternating_sum_eq_zero x (n + 2) (by omega) F
      (by
        exact ⟨SimplexHomotopies.endpoint t y, fun i =>
          ContinuousMap.ext (fun s => t.on_facet (n + 2) le_rfl y 1 s i)⟩)
    rw [LinearMap.comp_apply, boundary_generator, map_sum]
    unfold Z
    simp_rw [map_smul, linearExtend_generator]
    exact ht
  have key (f : BasedSimplex x (n + 2)) : f.homotopyClass = Z (generator f.simplex) :=
    (SimplexHomotopies.class_eq_basedEndpoint t h' v f).trans (linearExtend_generator
      (fun q => BasedSimplex.homotopyClass (SimplexHomotopies.basedEndpoint t h' v q)) _).symm
  refine BasedSimplex.homotopyClass_eq_iff.mp ?_
  apply sub_eq_zero.mp
  rw [key f, key g, ← map_sub, ← hw]
  exact DFunLike.congr_fun E w

open scoped Classical in
def openCollapse {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] (j : C(X, Y))
    (hj : IsOpenEmbedding j) : C(Y, OnePoint X) :=
  ⟨fun y => if h : y ∈ range j then (h.choose : OnePoint X) else OnePoint.infty, by
    have hi (x : X) : (if h : j x ∈ range j then (h.choose : OnePoint X) else OnePoint.infty) =
        x := by
      have h : j x ∈ range j := mem_range_self x
      rw [dite_eq_left h, hj.injective h.choose_spec]
    have ho (y : Y) (hy : y ∉ range j) :
        (if h : y ∈ range j then (h.choose : OnePoint X) else OnePoint.infty) =
          OnePoint.infty := dite_eq_right hy
    refine continuous_def.2 fun O hO => ?_
    by_cases hinf : OnePoint.infty ∈ O
    · obtain ⟨-, hC⟩ := (OnePoint.isOpen_iff_of_mem hinf).1 hO
      convert (hC.image j.continuous).isClosed.isOpen_compl using 1
      ext y
      by_cases hy : y ∈ range j
      · obtain ⟨x, rfl⟩ := hy
        simp only [mem_preimage, hi, mem_compl_iff, hj.injective.mem_set_image, not_not]
      · simp only [mem_preimage, ho y hy, hinf, true_iff, mem_compl_iff]
        exact fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩
    · convert hj.isOpenMap _ (hO.preimage OnePoint.continuous_coe) using 1
      ext y
      by_cases hy : y ∈ range j
      · obtain ⟨x, rfl⟩ := hy
        simp only [mem_preimage, hi, hj.injective.mem_set_image]
      · simp only [mem_preimage, ho y hy, hinf, false_iff]
        exact fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩⟩

theorem openCollapse_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (j : C(X, Y)) (hj : IsOpenEmbedding j) (x : X) : openCollapse j hj (j x) = x := by
  have h : j x ∈ range j := mem_range_self x
  exact (dite_eq_left h).trans (by rw [hj.injective h.choose_spec])

theorem openCollapse_of_notMem {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (j : C(X, Y)) (hj : IsOpenEmbedding j) (y : Y) (hy : y ∉ range j) :
    openCollapse j hj y = OnePoint.infty :=
  dite_eq_right hy

def softmax (m : ℕ) : C(Fin m → ℝ, Simplex m) :=
  ⟨fun w => ⟨fun i => (Fin.cons 1 (fun j => Real.exp (w j)) : Fin (m + 1) → ℝ) i /
      (1 + ∑ j, Real.exp (w j)), by
    have hs : 0 < 1 + ∑ j, Real.exp (w j) :=
      add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le)
    refine ⟨fun i => div_nonneg ?_ hs.le, ?_⟩
    · induction i using Fin.cases with
      | zero => exact zero_le_one
      | succ j => exact (Real.exp_pos _).le
    · rw [← Finset.sum_div, Fin.sum_univ_succ]
      exact div_self hs.ne'⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => Continuous.div ?_ ?_ fun w => ?_) _
    · induction i using Fin.cases with
      | zero => exact continuous_const
      | succ j => exact Real.continuous_exp.comp (continuous_apply j)
    · exact continuous_const.add (continuous_finsetSum _ fun j _ =>
        Real.continuous_exp.comp (continuous_apply j))
    · exact (add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le)).ne'⟩

theorem isOpenEmbedding_softmax (m : ℕ) : IsOpenEmbedding (softmax m) ∧
    range (softmax m) = (SimplexBoundary.boundary m)ᶜ := by
  have hs (w : Fin m → ℝ) : 0 < 1 + ∑ j, Real.exp (w j) :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le)
  set S : Set (Simplex m) := {x | ∀ i, 0 < x i} with hS
  have hSo : IsOpen S := by
    rw [hS, ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have hmem (w : Fin m → ℝ) : softmax m w ∈ S := by
    intro i
    refine div_pos ?_ (hs w)
    induction i using Fin.cases with
    | zero => exact one_pos
    | succ j => exact Real.exp_pos _
  have h0 (w : Fin m → ℝ) (j : Fin m) :
      softmax m w j.succ / softmax m w 0 = Real.exp (w j) := by
    change Real.exp (w j) / (1 + ∑ j, Real.exp (w j)) / (1 / (1 + ∑ j, Real.exp (w j))) = _
    field_simp [(hs w).ne']
  let e : (Fin m → ℝ) ≃ₜ S :=
    { toFun := fun w => ⟨softmax m w, hmem w⟩
      invFun := fun x j => Real.log (x.1 j.succ / x.1 0)
      left_inv := fun w => funext fun j => by
        change Real.log (softmax m w j.succ / softmax m w 0) = w j
        rw [h0, Real.log_exp]
      right_inv := fun x => by
        have hx := x.2
        have hsum : ∑ i, x.1 i = 1 := OAI.Analysis.FunctionSimplex.stdSimplex.sum_eq_one x.1
        have he (j : Fin m) : Real.exp (Real.log (x.1 j.succ / x.1 0)) = x.1 j.succ / x.1 0 :=
          Real.exp_log (div_pos (hx _) (hx _))
        have ht : 1 + ∑ j : Fin m, Real.exp (Real.log (x.1 j.succ / x.1 0)) = (x.1 0)⁻¹ := by
          simp_rw [he]
          rw [Fin.sum_univ_succ] at hsum
          refine eq_inv_of_mul_eq_one_left ?_
          rw [← Finset.sum_div, add_mul, div_mul_cancel₀ _ (hx 0).ne', one_mul]
          exact hsum
        refine Subtype.ext (DFunLike.ext _ _ fun i => ?_)
        change (Fin.cons 1 (fun j : Fin m => Real.exp (Real.log (x.1 j.succ / x.1 0))) :
          Fin (m + 1) → ℝ) i / (1 + ∑ j : Fin m, Real.exp (Real.log (x.1 j.succ / x.1 0))) = x.1 i
        rw [ht, div_inv_eq_mul]
        induction i using Fin.cases with
        | zero => exact one_mul _
        | succ j => exact (congrArg (· * x.1 0) (he j)).trans (div_mul_cancel₀ _ (hx 0).ne')
      continuous_toFun := (softmax m).continuous.subtype_mk _
      continuous_invFun := by
        refine continuous_pi fun j => ?_
        have hc (i : Fin (m + 1)) : Continuous fun x : S => x.1 i :=
          (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
        exact ((hc j.succ).div (hc 0) fun x => (x.2 0).ne').log
          fun x => (div_pos (x.2 _) (x.2 _)).ne' }
  refine ⟨hSo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_⟩
  have hr : range (softmax m) = S := by
    refine Subset.antisymm (range_subset_iff.2 hmem) fun x hx => ?_
    exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  rw [hr]
  ext x
  change (∀ i, 0 < x i) ↔ ¬∃ i, x i = 0
  rw [not_exists]
  exact forall_congr' fun i => ⟨fun h => h.ne', fun h =>
    (OAI.Analysis.FunctionSimplex.stdSimplex.zero_le x i).lt_of_ne' h⟩

theorem push_eq_of_supportedIn {X : Type} [TopologicalSpace X] (q : C(X, X)) (A : Set X)
    (hq : ∀ x ∈ A, q x = x) (n : ℕ) (a : Chains ℤ X n) (ha : a ∈ supportedIn ℤ A n) :
    push ℤ q n a = a := by
  have : supportedIn ℤ A n ≤ LinearMap.eqLocus (push ℤ q n) LinearMap.id := by
    change Finsupp.supported ℤ ℤ (simplicesIn A n) ≤ _
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨τ, hτ, rfl⟩
    change push ℤ q n (generator τ) = generator τ
    rw [push_generator]
    exact congrArg _ (ContinuousMap.ext fun t => hq _ (hτ t))
  exact this ha

theorem homotopicRel_of_relMap_eq {K : ℕ} (hK : 2 ≤ K) (f g : C(FibreSphere K, FibreSphere K))
    (hf : MapsTo f {OnePoint.infty} {OnePoint.infty})
    (hg : MapsTo g {OnePoint.infty} {OnePoint.infty})
    (h : ∀ b : Relative.Homology ℤ ({OnePoint.infty} : Set (FibreSphere K)) K,
      relMap f hf K b = relMap g hg K b) :
    f.HomotopicRel g {OnePoint.infty} := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := ⟨K - 2, by omega⟩
  let e : FibreSphere (n + 2) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 2))) 1 :=
    onePointEquivSphereOfFinrankEq (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 2))) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < n + 1 + 2))
      0 zero_le_one)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 2))) 1) :=
    SmoothCobordism.Slide.simplyConnectedSpace_sphere
      (by rw [finrank_euclideanSpace_fin]; omega)
  have : SimplyConnectedSpace (FibreSphere (n + 2)) := e.toHomotopyEquiv.simplyConnectedSpace
  have hH : ∀ i < n + 1, Subsingleton (Homology ℤ (FibreSphere (n + 2)) (i + 1)) := by
    intro i hi
    have := Novikov.Serre.subsingleton_homology_sphere ℤ (n + 1) i (by omega)
    let e₁ : C(FibreSphere (n + 2), sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 2))) 1) :=
      ⟨e, e.continuous⟩
    let e₂ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 2))) 1, FibreSphere (n + 2)) :=
      ⟨e.symm, e.symm.continuous⟩
    have h₁ : e₂.comp e₁ = ContinuousMap.id _ := ContinuousMap.ext e.symm_apply_apply
    have h₂ : e₁.comp e₂ = ContinuousMap.id _ := ContinuousMap.ext e.apply_symm_apply
    exact (Homology.quasiIso_of_homotopy_inverse ℤ e₁ e₂ (by rw [h₁]) (by rw [h₂])
      (i + 1)).injective.subsingleton
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 2) => ℝ)
  let j : C(Fibre (n + 2), Simplex (n + 2)) := (softmax (n + 2)).comp ⟨E, E.continuous⟩
  have hj : IsOpenEmbedding j :=
    (isOpenEmbedding_softmax _).1.comp E.toHomeomorph.isOpenEmbedding
  have hjr : range j = (SimplexBoundary.boundary (n + 2))ᶜ := by
    rw [← (isOpenEmbedding_softmax _).2]
    exact E.surjective.range_comp (softmax (n + 2))
  set κ := openCollapse j hj with hκ
  have hκb (x) (hx : x ∈ SimplexBoundary.boundary (n + 2)) : κ x = OnePoint.infty :=
    openCollapse_of_notMem j hj x (by rw [hjr]; exact not_not_intro hx)
  have hκi (x) (hx : x ∉ SimplexBoundary.boundary (n + 2)) : ∃ w, x = j w ∧ κ x = w := by
    have : x ∈ range j := by
      rw [hjr]
      exact hx
    obtain ⟨w, rfl⟩ := this
    exact ⟨w, rfl, openCollapse_apply j hj w⟩
  have hv : (vertex 0 : Simplex (n + 2)) ∈ SimplexBoundary.boundary (n + 2) :=
    ⟨1, Pi.single_eq_of_ne (show (1 : Fin (n + 2 + 1)) ≠ 0 by simp) (1 : ℝ)⟩
  have hfi : f OnePoint.infty = OnePoint.infty := hf rfl
  have hgi : g OnePoint.infty = OnePoint.infty := hg rfl
  let σf : BasedSimplex (OnePoint.infty : FibreSphere (n + 2)) (n + 2) :=
    ⟨f.comp κ, fun x hx => by rw [ContinuousMap.comp_apply, hκb x hx, hfi]⟩
  let σg : BasedSimplex (OnePoint.infty : FibreSphere (n + 2)) (n + 2) :=
    ⟨g.comp κ, fun x hx => by rw [ContinuousMap.comp_apply, hκb x hx, hgi]⟩
  have hz : RelCycle ({OnePoint.infty} : Set (FibreSphere (n + 2))) (n + 2) (generator κ) := by
    refine (supportedComplex ℤ _).projection_mem_cycles.mpr ?_
    change boundary ℤ (n + 1) (generator κ) ∈ supportedIn ℤ {OnePoint.infty} (n + 1)
    rw [boundary_generator]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (generator_mem_supported fun y => hκb _ (SimplexBoundary.facet_mem_boundary i y))
  have h' := h (relClass _ (n + 2) (generator κ) hz)
  rw [relMap_relClass, relMap_relClass] at h'
  have h₁ : (supportedComplex ℤ ({OnePoint.infty} : Set (FibreSphere (n + 2)))).projection.f
      (n + 2) (push ℤ f (n + 2) (generator κ) - push ℤ g (n + 2) (generator κ)) ∈
      (Relative.complex ℤ ({OnePoint.infty} : Set (FibreSphere (n + 2)))).boundaries (n + 2) :=
    (congrArg (· ∈ (Relative.complex ℤ
      ({OnePoint.infty} : Set (FibreSphere (n + 2)))).boundaries (n + 2)) (map_sub _ _ _)).mpr
      (((Relative.complex ℤ _).cycleClass_eq_iff _ _).1 h')
  obtain ⟨(w : Chains ℤ (FibreSphere (n + 2)) (n + 3)), hw⟩ :=
    (supportedComplex ℤ _).projection_mem_boundaries.mp h₁
  set a := push ℤ f (n + 2) (generator κ) - push ℤ g (n + 2) (generator κ) -
    boundary ℤ (n + 2) w with ha
  let c : C(FibreSphere (n + 2), FibreSphere (n + 2)) := ContinuousMap.const _ OnePoint.infty
  have hac : push ℤ c (n + 2) a = a :=
    push_eq_of_supportedIn c {OnePoint.infty} (fun x hx => (mem_singleton_iff.1 hx).symm) _ a hw
  have hc (q : C(FibreSphere (n + 2), FibreSphere (n + 2))) :
      push ℤ c (n + 2) (push ℤ q (n + 2) (generator κ)) = push ℤ c (n + 2) (generator κ) := by
    rw [push_generator, push_generator, push_generator]
    rfl
  have ha' : a = -boundary ℤ (n + 2) (push ℤ c (n + 3) w) := by
    rw [← hac, ha, map_sub, map_sub, hc, hc, sub_self, zero_sub, push_boundary]
  have hb : boundary ℤ (n + 2) (w - push ℤ c (n + 3) w) =
      generator σf.simplex - generator σg.simplex := by
    have h₂ : push ℤ f (n + 2) (generator κ) - push ℤ g (n + 2) (generator κ) =
        a + boundary ℤ (n + 2) w := by
      rw [ha]
      exact (sub_add_cancel _ _).symm
    change _ = generator (f.comp κ) - generator (g.comp κ)
    rw [← push_generator ℤ f, ← push_generator ℤ g, h₂, ha', map_sub]
    abel
  obtain ⟨H⟩ := exists_homotopicRel_of_boundary hH σf σg _ hb
  have hκs : Surjective κ := by
    intro y
    induction y using OnePoint.rec with
    | infty => exact ⟨vertex 0, hκb _ hv⟩
    | coe w => exact ⟨j w, openCollapse_apply j hj w⟩
  let q : C(I × Simplex (n + 2), I × FibreSphere (n + 2)) :=
    ⟨Prod.map id κ, continuous_id.prodMap κ.continuous⟩
  have hq : IsQuotientMap q :=
    q.continuous.isClosedMap.isQuotientMap q.continuous (surjective_id.prodMap hκs)
  have hfac : FactorsThrough H.toContinuousMap q := by
    intro x y hxy
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxy
    change x.1 = y.1 at h₁
    change κ x.2 = κ y.2 at h₂
    change H (x.1, x.2) = H (y.1, y.2)
    by_cases hx : x.2 ∈ SimplexBoundary.boundary (n + 2)
    · have hy : y.2 ∈ SimplexBoundary.boundary (n + 2) := by
        by_contra hy
        obtain ⟨w, -, hw⟩ := hκi _ hy
        rw [hκb _ hx, hw] at h₂
        exact OnePoint.infty_ne_coe _ h₂
      rw [H.eq_fst x.1 hx, H.eq_fst y.1 hy]
      exact congrArg f h₂
    · have hy : y.2 ∉ SimplexBoundary.boundary (n + 2) := by
        intro hy
        obtain ⟨w, -, hw⟩ := hκi _ hx
        rw [hκb _ hy, hw] at h₂
        exact OnePoint.coe_ne_infty _ h₂
      obtain ⟨v, hv₁, hv₂⟩ := hκi _ hx
      obtain ⟨v', hv'₁, hv'₂⟩ := hκi _ hy
      have : x.2 = y.2 := by
        rw [hv₂, hv'₂] at h₂
        rw [hv₁, hv'₁, OnePoint.coe_injective h₂]
      rw [h₁, this]
  set G := hq.lift H.toContinuousMap hfac with hG
  have hGκ (t : I) (x : Simplex (n + 2)) : G (t, κ x) = H (t, x) :=
    DFunLike.congr_fun (hq.lift_comp H.toContinuousMap hfac) (t, x)
  refine ⟨⟨⟨G, fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hκs y
    exact (hGκ 0 x).trans (H.apply_zero x)
  · obtain ⟨x, rfl⟩ := hκs y
    exact (hGκ 1 x).trans (H.apply_one x)
  · rw [mem_singleton_iff] at hy
    subst hy
    change G (t, OnePoint.infty) = f OnePoint.infty
    rw [← hκb _ hv]
    exact (hGκ t _).trans (H.eq_fst t hv)

end Hopf

section Sphere

variable (K : ℕ)

def toFibre : (Fin K → ℝ) ≃L[ℝ] Fibre K :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K => ℝ)).symm

def coordinateSphere : C(Fin K → ℝ, FibreSphere K) :=
  ⟨fun v => (toFibre K v : FibreSphere K),
    OnePoint.continuous_coe.comp (toFibre K).continuous⟩

theorem isOpenEmbedding_coordinateSphere : IsOpenEmbedding (coordinateSphere K) :=
  OnePoint.isOpenEmbedding_coe.comp (toFibre K).toHomeomorph.isOpenEmbedding

theorem preimage_coordinateSphere :
    coordinateSphere K ⁻¹' {((0 : Fibre K) : FibreSphere K)}ᶜ = {0}ᶜ := by
  ext v
  change ¬(toFibre K v : FibreSphere K) = ((0 : Fibre K) : FibreSphere K) ↔ ¬v = 0
  rw [OnePoint.coe_eq_coe, map_eq_zero_iff _ (toFibre K).injective]

theorem mapsTo_coordinateSphere :
    MapsTo (coordinateSphere K) {0}ᶜ {((0 : Fibre K) : FibreSphere K)}ᶜ :=
  (preimage_coordinateSphere K).symm.subset

theorem mapsTo_infty_zero : MapsTo (ContinuousMap.id (FibreSphere K)) {OnePoint.infty}
    {((0 : Fibre K) : FibreSphere K)}ᶜ := fun _ hx h =>
  OnePoint.coe_ne_infty (0 : Fibre K) (h.symm.trans hx)

theorem contractibleSpace_sphere_compl :
    ContractibleSpace ({((0 : Fibre K) : FibreSphere K)}ᶜ : Set (FibreSphere K)) := by
  let e : FibreSphere K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (K + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  set p := e ((0 : Fibre K) : FibreSphere K) with hp
  have hn : ‖(p : EuclideanSpace ℝ (Fin (K + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have h₁ : (stereographic hn).source = {p}ᶜ := stereographic_source hn
  have h₂ : (stereographic hn).target = univ := stereographic_target hn
  let f : ({((0 : Fibre K) : FibreSphere K)}ᶜ : Set (FibreSphere K)) ≃ₜ ({p}ᶜ : Set _) :=
    e.subtype fun x => e.injective.ne_iff.symm
  exact ((f.trans (Homeomorph.setCongr h₁.symm)).trans
    ((stereographic hn).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr h₂).trans (Homeomorph.Set.univ _)))).contractibleSpace

theorem bijective_sphere_res (n : ℕ) :
    Bijective (relMap (ContinuousMap.id (FibreSphere K)) (mapsTo_infty_zero K) n) := by
  have := contractibleSpace_sphere_compl K
  have : Unique ({OnePoint.infty} : Set (FibreSphere K)) := Set.uniqueSingleton _
  exact bijective_relMap_id_of_contractible _ n

theorem bijective_coordinateSphere (n : ℕ) :
    Bijective (relMap (coordinateSphere K) (mapsTo_coordinateSphere K) n) := by
  refine bijective_relMap_of_isOpenEmbedding _ (isOpenEmbedding_coordinateSphere K)
    isOpen_compl_singleton (preimage_coordinateSphere K) (eq_univ_of_forall fun y => ?_) _ n
  induction y using OnePoint.rec with
  | infty => exact Or.inr (OnePoint.infty_ne_coe _)
  | coe w =>
    exact Or.inl ⟨(toFibre K).symm w,
      congrArg (fun z : Fibre K => (z : FibreSphere K)) ((toFibre K).apply_symm_apply w)⟩

def sphereClass : Relative.Homology ℤ ({OnePoint.infty} : Set (FibreSphere K)) K :=
  (LinearEquiv.ofBijective _ (bijective_sphere_res K K)).symm
    (relMap (coordinateSphere K) (mapsTo_coordinateSphere K) K (localStandardClass K))

theorem res_sphereClass :
    relMap (ContinuousMap.id (FibreSphere K)) (mapsTo_infty_zero K) K (sphereClass K) =
      relMap (coordinateSphere K) (mapsTo_coordinateSphere K) K (localStandardClass K) :=
  (LinearEquiv.ofBijective _ (bijective_sphere_res K K)).apply_symm_apply _

theorem exists_zsmul_sphereClass
    (b : Relative.Homology ℤ ({OnePoint.infty} : Set (FibreSphere K)) K) :
    ∃ d : ℤ, b = d • sphereClass K := by
  obtain ⟨c, hc⟩ := (bijective_coordinateSphere K K).2
    (relMap (ContinuousMap.id (FibreSphere K)) (mapsTo_infty_zero K) K b)
  refine ⟨RealLocalHomology.Cycles.topEquiv K c, (bijective_sphere_res K K).1 ?_⟩
  rw [map_zsmul, res_sphereClass, ← map_zsmul, ← eq_smul_localStandardClass c, hc]

variable {K}

theorem homotopicRel_of_degree (hK : 2 ≤ K) (f g : C(FibreSphere K, FibreSphere K))
    (hf : MapsTo f {OnePoint.infty} {OnePoint.infty})
    (hg : MapsTo g {OnePoint.infty} {OnePoint.infty}) (d : ℤ)
    (h₁ : relMap f hf K (sphereClass K) = d • sphereClass K)
    (h₂ : relMap g hg K (sphereClass K) = d • sphereClass K) :
    f.HomotopicRel g {OnePoint.infty} := by
  refine homotopicRel_of_relMap_eq hK f g hf hg fun b => ?_
  obtain ⟨c, rfl⟩ := exists_zsmul_sphereClass K b
  rw [map_zsmul, map_zsmul, h₁, h₂]

def linearSphere (r : Fibre K ≃L[ℝ] Fibre K) : C(FibreSphere K, FibreSphere K) :=
  ⟨Homeomorph.onePointCongr r.toHomeomorph,
    (Homeomorph.onePointCongr r.toHomeomorph).continuous⟩

theorem mapsTo_linearSphere (r : Fibre K ≃L[ℝ] Fibre K) :
    MapsTo (linearSphere r) {OnePoint.infty} {OnePoint.infty} := fun x hx => by
  rw [mem_singleton_iff.1 hx]
  rfl

theorem exists_linearSphere_degree {m : ℕ} (d : ℤ) (hd : IsUnit d) :
    ∃ r : Fibre (m + 1) ≃L[ℝ] Fibre (m + 1),
      relMap (linearSphere r.symm) (mapsTo_linearSphere r.symm) (m + 1) (sphereClass (m + 1)) =
        d • sphereClass (m + 1) := by
  rcases Int.isUnit_iff.1 hd with rfl | rfl
  · refine ⟨ContinuousLinearEquiv.refl ℝ _, ?_⟩
    have e : linearSphere (ContinuousLinearEquiv.refl ℝ (Fibre (m + 1))).symm =
        ContinuousMap.id (FibreSphere (m + 1)) := ContinuousMap.ext fun x => by
      induction x using OnePoint.rec <;> rfl
    have h : MapsTo (ContinuousMap.id (FibreSphere (m + 1))) {OnePoint.infty}
        {OnePoint.infty} := fun _ hx => hx
    rw [one_smul, relMap_congr e _ h, relMap_id]
  · set ρ := reflectionEquiv m with hρ
    let r : Fibre (m + 1) ≃L[ℝ] Fibre (m + 1) :=
      ((toFibre (m + 1)).symm.trans ρ.symm).trans (toFibre (m + 1))
    refine ⟨r, (bijective_sphere_res (m + 1) (m + 1)).1 ?_⟩
    have hr : MapsTo (linearSphere r.symm) {((0 : Fibre (m + 1)) : FibreSphere (m + 1))}ᶜ
        {((0 : Fibre (m + 1)) : FibreSphere (m + 1))}ᶜ := fun x hx h => by
      refine hx ((Homeomorph.onePointCongr r.symm.toHomeomorph).injective (h.trans ?_))
      exact congrArg _ (map_zero r.symm).symm
    have hρm : PunctureMap (ρ : C(Fin (m + 1) → ℝ, Fin (m + 1) → ℝ)) := fun v hv h =>
      hv ((map_eq_zero_iff ρ ρ.injective).1 h)
    have e : (linearSphere r.symm).comp (coordinateSphere (m + 1)) =
        (coordinateSphere (m + 1)).comp (ρ : C(Fin (m + 1) → ℝ, Fin (m + 1) → ℝ)) := by
      refine ContinuousMap.ext fun v => ?_
      change ((toFibre (m + 1) (ρ ((toFibre (m + 1)).symm (toFibre (m + 1) v))) : Fibre (m + 1)) :
        FibreSphere (m + 1)) = (toFibre (m + 1) (ρ v) : FibreSphere (m + 1))
      rw [ContinuousLinearEquiv.symm_apply_apply]
    have hstd : relMap (ρ : C(Fin (m + 1) → ℝ, Fin (m + 1) → ℝ)) hρm (m + 1)
        (localStandardClass (m + 1)) = (-1 : ℤ) • localStandardClass (m + 1) := by
      rw [← Novikov.SmoothCobordism.Slide.localDegree_reflection m hρm]
      exact punctureHomologyMap_eq_localDegree_smul _ hρm _
    have hc : relMap (ContinuousMap.id (FibreSphere (m + 1))) (mapsTo_infty_zero (m + 1)) (m + 1)
          (relMap (linearSphere r.symm) (mapsTo_linearSphere r.symm) (m + 1)
            (sphereClass (m + 1))) =
        relMap (linearSphere r.symm) hr (m + 1)
          (relMap (ContinuousMap.id (FibreSphere (m + 1))) (mapsTo_infty_zero (m + 1)) (m + 1)
            (sphereClass (m + 1))) := by
      rw [relMap_comp, relMap_comp]
      rfl
    rw [hc, map_zsmul, res_sphereClass, relMap_comp, relMap_congr e _
      ((mapsTo_coordinateSphere _).comp hρm), ← relMap_comp _ hρm _ (mapsTo_coordinateSphere _), hstd,
      map_zsmul]

end Sphere

end Novikov.WallSurgery.Tori
