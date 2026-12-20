module

public import Novikov.RealizationHomology
public import Novikov.ClassifyingSupport
public import Novikov.SingularHomotopy
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity Topology
open scoped Classical Simplicial BigOperators unitInterval

namespace Novikov

universe u

def tupleSimplicial (A : Type u) : SSet.{u} where
  obj n := Fin (n.unop.len+1) → A
  map f := TypeCat.ofHom (fun x => x ∘ ⇑f.unop)
  map_id n := by ext x i; rfl
  map_comp f g := by ext x i; rfl

@[simp] lemma tupleSimplicial_map {A : Type u} {n m : SimplexCategory} (f : n ⟶ m)
    (x : (tupleSimplicial A).obj (op m)) :
    (tupleSimplicial A).map f.op x = x ∘ ⇑f := rfl

def tupleSimplicialMap {A B : Type u} (f : A → B) : tupleSimplicial A ⟶ tupleSimplicial B where
  app n := TypeCat.ofHom (fun x => f ∘ x)
  naturality n m g := by ext x; rfl

def tuplePrependMap {n m : SimplexCategory} (f : n ⟶ m) : ⦋n.len+1⦌ ⟶ ⦋m.len+1⦌ :=
  SimplexCategory.Hom.mk (OrderHom.mk (Fin.cons 0 (fun i => (f i).succ))
    (by
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · intro h; simp
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro h; change i.val+1 ≤ 0 at h; omega
        · intro h
          change (f i).succ ≤ (f j).succ
          exact Fin.succ_le_succ_iff.mpr (f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h))))

@[simp] lemma tuplePrependMap_zero {n m : SimplexCategory} (f : n ⟶ m) :
    tuplePrependMap f 0 = 0 := rfl

@[simp] lemma tuplePrependMap_succ {n m : SimplexCategory} (f : n ⟶ m) (i : Fin (n.len+1)) :
    tuplePrependMap f i.succ = (f i).succ := rfl

def prependSimplexWeight {n : SimplexCategory} (r : unitInterval) (t : SimplexWeight n) :
    SimplexWeight ⦋n.len+1⦌ where
  weights := Finsupp.single 0 r.val + (1-r.val) • t.weights.mapDomain Fin.succ
  nonneg := add_nonneg (by simp [r.property.1]) (smul_nonneg (sub_nonneg.mpr r.property.2) ((StdSimplex.map Fin.succ t).nonneg))
  total := by
    rw [Finsupp.sum_add_index (by simp) (by simp)]
    simp [Finsupp.sum_smul_index]
    rw [Finsupp.sum_mapDomain_index (by simp) (by intro i a b; ring)]
    unfold Finsupp.sum
    rw [←Finset.mul_sum]
    change r.val + (1-r.val) * t.weights.sum (fun _ a => a) = 1
    rw [t.total]
    ring

@[simp] lemma prependSimplexWeight_zero {n : SimplexCategory} (r : unitInterval) (t : SimplexWeight n) :
    (prependSimplexWeight r t).weights 0 = r.val := by
  change (Finsupp.single (0 : Fin (n.len+2)) r.val + (1-r.val) • t.weights.mapDomain Fin.succ) 0 = r.val
  rw [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.single_eq_same,Finsupp.mapDomain_of_notMem_range]
  · simp
  · rintro ⟨i,hi⟩; exact Fin.succ_ne_zero i hi

@[simp] lemma prependSimplexWeight_succ {n : SimplexCategory} (r : unitInterval) (t : SimplexWeight n) (i : Fin (n.len+1)) :
    (prependSimplexWeight r t).weights i.succ = (1-r.val) * t.weights i := by
  change (Finsupp.single (0 : Fin (n.len+2)) r.val + (1-r.val) • t.weights.mapDomain Fin.succ) i.succ = _
  rw [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne (Fin.succ_ne_zero i),Finsupp.mapDomain_apply_of_injective (Fin.succ_injective _)]
  simp

lemma prependSimplexWeight_continuous (n : SimplexCategory) :
    Continuous (fun p : SimplexWeight n × unitInterval => prependSimplexWeight p.2 p.1) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Continuous fun p : SimplexWeight n × unitInterval => (prependSimplexWeight p.2 p.1).weights 0
    simp only [prependSimplexWeight_zero]
    fun_prop
  · change Continuous fun p : SimplexWeight n × unitInterval => (prependSimplexWeight p.2 p.1).weights j.succ
    simp only [prependSimplexWeight_succ]
    fun_prop

lemma prependSimplexWeight_map {n m : SimplexCategory} (f : n ⟶ m) (r : unitInterval) (t : SimplexWeight n) :
    StdSimplex.map (tuplePrependMap f) (prependSimplexWeight r t) = prependSimplexWeight r (StdSimplex.map f t) := by
  apply StdSimplex.ext
  simp only [StdSimplex.weights_map,prependSimplexWeight,Finsupp.mapDomain_add,Finsupp.mapDomain_single,
    tuplePrependMap_zero,Finsupp.mapDomain_smul]
  rw [←Finsupp.mapDomain_comp,←Finsupp.mapDomain_comp]
  rfl

def tupleConeRaw {A : Type u} (a : A) (r : unitInterval) (x : RealizationRaw (tupleSimplicial A)) :
    RealizationModel (tupleSimplicial A) :=
  realizationModelMk (tupleSimplicial A) ⦋x.1.len+1⦌ (Fin.cons a x.2.1) (prependSimplexWeight r x.2.2)

lemma tupleConeRaw_relation {A : Type u} (a : A) (r : unitInterval) {x y : RealizationRaw (tupleSimplicial A)}
    (h : RealizationRelation (tupleSimplicial A) x y) : tupleConeRaw a r x = tupleConeRaw a r y := by
  cases h with
  | step f x t =>
    have hx : (tupleSimplicial A).map (tuplePrependMap f).op (Fin.cons a x) =
        Fin.cons a ((tupleSimplicial A).map f.op x) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    change realizationModelMk (tupleSimplicial A) _ (Fin.cons a ((tupleSimplicial A).map f.op x)) (prependSimplexWeight r t) =
      realizationModelMk (tupleSimplicial A) _ (Fin.cons a x) (prependSimplexWeight r (StdSimplex.map f t))
    rw [←hx,←prependSimplexWeight_map]
    exact Quot.sound (RealizationRelation.step (X := tupleSimplicial A) (tuplePrependMap f) (Fin.cons a x) _)

def tupleCone {A : Type u} (a : A) (r : unitInterval) :
    RealizationModel (tupleSimplicial A) → RealizationModel (tupleSimplicial A) :=
  Quot.lift (tupleConeRaw a r) (fun _ _ => tupleConeRaw_relation a r)

lemma tupleCone_continuous {A : Type u} (a : A) :
    Continuous (fun p : RealizationModel (tupleSimplicial A) × unitInterval => tupleCone a p.2 p.1) := by
  apply isQuotientMap_quot_mk.continuous_lift_prod_left
  change Continuous (fun p : (Σ n : SimplexCategory, Σ _ : (tupleSimplicial A).obj (op n), SimplexWeight n) × unitInterval =>
    tupleConeRaw a p.2 p.1)
  apply (Homeomorph.sigmaProdDistrib (Y := unitInterval)).symm.comp_continuous_iff'.mp
  rw [continuous_sigma_iff]
  intro n
  apply (Homeomorph.sigmaProdDistrib (Y := unitInterval)).symm.comp_continuous_iff'.mp
  rw [continuous_sigma_iff]
  intro x
  exact (realizationModelSimplex (tupleSimplicial A) ⦋n.len+1⦌ (Fin.cons a x)).continuous.comp (prependSimplexWeight_continuous n)

def tuplePoint {A : Type u} (a : A) : RealizationModel (tupleSimplicial A) :=
  realizationModelMk (tupleSimplicial A) ⦋0⦌ (fun _ => a) (StdSimplex.single 0)

def tupleShift (n : SimplexCategory) : n ⟶ ⦋n.len+1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.mpr h⟩

lemma tupleCone_zero {A : Type u} (a : A) (z : RealizationModel (tupleSimplicial A)) :
    tupleCone a 0 z = z := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  have ht : prependSimplexWeight 0 t = StdSimplex.map (tupleShift n) t := by
    apply StdSimplex.ext
    change Finsupp.single (0 : Fin (n.len+2)) (0:ℝ) + (1-0 : ℝ) • t.weights.mapDomain Fin.succ =
      t.weights.mapDomain Fin.succ
    simp
  change realizationModelMk (tupleSimplicial A) _ (Fin.cons a x) (prependSimplexWeight 0 t) = realizationModelMk _ n x t
  rw [ht]
  exact (Quot.sound (RealizationRelation.step (X := tupleSimplicial A) (tupleShift n) (Fin.cons a x) t)).symm

lemma tupleCone_one {A : Type u} (a : A) (z : RealizationModel (tupleSimplicial A)) :
    tupleCone a 1 z = tuplePoint a := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  have ht : prependSimplexWeight 1 t = StdSimplex.single 0 := by
    apply StdSimplex.ext
    change Finsupp.single (0 : Fin (n.len+2)) (1:ℝ) + (1-1 : ℝ) • t.weights.mapDomain Fin.succ =
      Finsupp.single 0 1
    simp
  let f : ⦋0⦌ ⟶ ⦋n.len+1⦌ := SimplexCategory.const _ _ 0
  have hw : StdSimplex.map f (StdSimplex.single 0 : SimplexWeight ⦋0⦌) = (StdSimplex.single 0 : SimplexWeight ⦋n.len+1⦌) := by
    rw [StdSimplex.map_single]
    rfl
  change realizationModelMk (tupleSimplicial A) _ (Fin.cons a x) (prependSimplexWeight 1 t) = tuplePoint a
  rw [ht,←hw]
  exact (Quot.sound (RealizationRelation.step (X := tupleSimplicial A) f (Fin.cons a x) (StdSimplex.single 0))).symm

def tupleContraction {A : Type u} (a : A) :
    ContinuousMap.Homotopy (ContinuousMap.id (RealizationModel (tupleSimplicial A))) (ContinuousMap.const _ (tuplePoint a)) where
  toFun p := tupleCone a p.1 p.2
  continuous_toFun := (tupleCone_continuous a).comp continuous_swap
  map_zero_left := tupleCone_zero a
  map_one_left := tupleCone_one a

section GroupBundle

variable {G : Type u} [Group G]

def tupleToNerveSimplex {n : SimplexCategory} (x : (tupleSimplicial G).obj (op n)) : (groupNerve G).obj (op n) where
  obj _ := SingleObj.star G
  map {i j} _ := x j * (x i)⁻¹
  map_id i := mul_inv_cancel (x i)
  map_comp {i j k} f g := by
    change x k * (x i)⁻¹ = (x k * (x j)⁻¹) * (x j * (x i)⁻¹)
    group

def tupleToGroupNerve (G : Type u) [Group G] : tupleSimplicial G ⟶ groupNerve G where
  app n := TypeCat.ofHom (fun x => tupleToNerveSimplex x)
  naturality {n m} f := by
    ext x
    apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
    intro i hi
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    rfl

lemma tupleToNerveSimplex_prefix {n : SimplexCategory} (x : (tupleSimplicial G).obj (op n)) (i : Fin (n.len+1)) :
    nervePrefix (tupleToNerveSimplex x) i = x i * (x 0)⁻¹ := rfl

lemma tupleToNerveSimplex_nervePrefix {n : SimplexCategory} (x : (groupNerve G).obj (op n)) :
    tupleToNerveSimplex (nervePrefix x) = x := by
  apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
  intro i hi
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  exact nerveRatio_eq_arrow x _

abbrev UniversalGroupSpace (G : Type u) := RealizationModel (tupleSimplicial G)

def universalGroupProjection (G : Type u) [Group G] : UniversalGroupSpace G → RealizationModel (groupNerve G) :=
  realizationModelMap (tupleToGroupNerve G)

def tupleTranslate (g : G) : tupleSimplicial G ⟶ tupleSimplicial G :=
  tupleSimplicialMap (fun x => x * g⁻¹)

def universalGroupTranslate (g : G) : UniversalGroupSpace G → UniversalGroupSpace G :=
  realizationModelMap (tupleTranslate g)

instance universalGroupMulAction : MulAction G (UniversalGroupSpace G) where
  smul g := universalGroupTranslate g
  one_smul z := by
    obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
    change realizationModelMk (tupleSimplicial G) n (fun i => x i * (1:G)⁻¹) t = realizationModelMk _ n x t
    simp
  mul_smul g h z := by
    obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
    change realizationModelMk (tupleSimplicial G) n (fun i => x i * (g*h)⁻¹) t =
      realizationModelMk _ n (fun i => x i * h⁻¹ * g⁻¹) t
    simp [mul_assoc]

instance : ContinuousConstSMul G (UniversalGroupSpace G) where
  continuous_const_smul g := realizationModelMap_continuous (tupleTranslate g)

lemma universalGroupProjection_smul (g : G) (z : UniversalGroupSpace G) :
    universalGroupProjection G (g • z) = universalGroupProjection G z := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  change realizationModelMk (groupNerve G) n (tupleToNerveSimplex (fun i => x i * g⁻¹)) t =
    realizationModelMk _ n (tupleToNerveSimplex x) t
  congr 1
  apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
  intro i hi
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  change (x _ * g⁻¹) * (x _ * g⁻¹)⁻¹ = x _ * (x _)⁻¹
  group

set_option backward.isDefEq.respectTransparency false in
theorem universalGroupProjection_quotientMap (G : Type u) [Group G] :
    IsQuotientMap (universalGroupProjection G) where
  surjective z := by
    obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
    refine ⟨realizationModelMk (tupleSimplicial G) n (nervePrefix x) t,?_⟩
    change realizationModelMk (groupNerve G) n (tupleToNerveSimplex (nervePrefix x)) t = _
    rw [tupleToNerveSimplex_nervePrefix]
    rfl
  isCoinducing := by
    constructor
    ext U
    change IsOpen U ↔ IsOpen ((universalGroupProjection G) ⁻¹' U)
    constructor
    · exact fun h => h.preimage (realizationModelMap_continuous (tupleToGroupNerve G))
    · intro h
      have hq : IsQuotientMap (fun r : RealizationRaw (groupNerve G) => (Quot.mk (RealizationRelation (groupNerve G)) r : RealizationModel (groupNerve G))) := isQuotientMap_quot_mk
      apply hq.isOpen_preimage.mp
      change IsOpen ((fun r : Σ n : SimplexCategory, Σ _ : (groupNerve G).obj (op n), SimplexWeight n => (Quot.mk (RealizationRelation _) r : RealizationModel (groupNerve G))) ⁻¹' U)
      rw [isOpen_sigma_iff]
      intro n
      rw [isOpen_sigma_iff]
      intro x
      have h' := h.preimage (realizationModelSimplex (tupleSimplicial G) n (nervePrefix x)).continuous
      have he : ((realizationModelSimplex (tupleSimplicial G) n (nervePrefix x))) ⁻¹' ((universalGroupProjection G) ⁻¹' U) =
          realizationModelMk (groupNerve G) n x ⁻¹' U := by
        ext t
        change realizationModelMk (groupNerve G) n (tupleToNerveSimplex (nervePrefix x)) t ∈ U ↔ _
        rw [tupleToNerveSimplex_nervePrefix]
        rfl
      rw [he] at h'
      exact h'

def universalGroupOrbitSectionRaw (G : Type u) [Group G] (r : RealizationRaw (groupNerve G)) :
    MulAction.orbitRel.Quotient G (UniversalGroupSpace G) :=
  Quotient.mk _ (realizationModelMk (tupleSimplicial G) r.1 (nervePrefix r.2.1) r.2.2)

lemma universalGroupOrbitSectionRaw_relation (G : Type u) [Group G] {a b : RealizationRaw (groupNerve G)}
    (h : RealizationRelation (groupNerve G) a b) :
    universalGroupOrbitSectionRaw G a = universalGroupOrbitSectionRaw G b := by
  cases h with
  | step f x t =>
    apply Quotient.sound
    change realizationModelMk (tupleSimplicial G) _ (nervePrefix ((groupNerve G).map f.op x)) t ∈
      MulAction.orbit G (realizationModelMk (tupleSimplicial G) _ (nervePrefix x) (StdSimplex.map f t))
    refine ⟨nervePrefix x (f 0),?_⟩
    rw [←show realizationModelMk (tupleSimplicial G) _ ((tupleSimplicial G).map f.op (nervePrefix x)) t =
      realizationModelMk (tupleSimplicial G) _ (nervePrefix x) (StdSimplex.map f t) from
      Quot.sound (RealizationRelation.step (X := tupleSimplicial G) f (nervePrefix x) t)]
    change realizationModelMk (tupleSimplicial G) _ (fun i => nervePrefix x (f i) * (nervePrefix x (f 0))⁻¹) t =
      realizationModelMk (tupleSimplicial G) _ (nervePrefix ((groupNerve G).map f.op x)) t
    congr 1
    funext i
    exact (nervePrefix_map f x i).symm

def universalGroupOrbitSection (G : Type u) [Group G] :
    RealizationModel (groupNerve G) → MulAction.orbitRel.Quotient G (UniversalGroupSpace G) :=
  Quot.lift (universalGroupOrbitSectionRaw G) (fun _ _ => universalGroupOrbitSectionRaw_relation G)

lemma universalGroupOrbitSection_projection (z : UniversalGroupSpace G) :
    universalGroupOrbitSection G (universalGroupProjection G z) = Quotient.mk _ z := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  apply Quotient.sound
  change realizationModelMk (tupleSimplicial G) n (nervePrefix (tupleToNerveSimplex x)) t ∈
    MulAction.orbit G (realizationModelMk (tupleSimplicial G) n x t)
  refine ⟨x 0,?_⟩
  rfl

theorem universalGroupProjection_fiber (x y : UniversalGroupSpace G) :
    universalGroupProjection G x = universalGroupProjection G y ↔ x ∈ MulAction.orbit G y := by
  constructor
  · intro h
    have h' := congrArg (universalGroupOrbitSection G) h
    rw [universalGroupOrbitSection_projection,universalGroupOrbitSection_projection] at h'
    exact Quotient.exact h'
  · rintro ⟨g,rfl⟩
    exact universalGroupProjection_smul g y

end GroupBundle

end Novikov
