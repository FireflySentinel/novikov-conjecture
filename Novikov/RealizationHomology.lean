module

public import Novikov.RealizationSubcomplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity Topology
open scoped Simplicial Classical

namespace Novikov

universe u

variable {X : SSet.{u}}

structure SimplexDecomposition (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n)) where
  dim : ℕ
  epi : n ⟶ ⦋dim⦌
  isEpi : Epi epi
  simplex : X.nonDegenerate dim
  eq_map : x = X.map epi.op simplex

def simplexDecomposition (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n)) : SimplexDecomposition X n x := by
  classical
  have h : ∃ (m : ℕ) (f : n ⟶ ⦋m⦌) (_ : Epi f) (y : X.nonDegenerate m), x = X.map f.op y := X.exists_nonDegenerate x
  exact ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1,h.choose_spec.choose_spec.2.choose,h.choose_spec.choose_spec.2.choose_spec⟩

lemma simplexDecomposition_unique (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n))
    (d e : SimplexDecomposition X n x) : d = e := by
  cases d with
  | mk m f hf y h =>
    cases e with
    | mk m' f' hf' y' h' =>
      let := hf
      let := hf'
      have hdim : m=m' := X.unique_nonDegenerate_dim x f y h f' y' h'
      subst m'
      have hs : y=y' := X.unique_nonDegenerate_simplex x f y h f' y' h'
      have hm : f=f' := X.unique_nonDegenerate_map x f y h f' y' h'
      subst f'
      subst y'
      rfl

def realizationSupportDecomposition (X : SSet.{u}) (r : RealizationRaw X) :
    SimplexDecomposition X (simplexSupportObj r.2.2) (X.map (simplexSupportIncl r.2.2).op r.2.1) :=
  simplexDecomposition X _ _

def realizationNormalRaw (X : SSet.{u}) (r : RealizationRaw X) : RealizationRaw X :=
  let d := realizationSupportDecomposition X r
  realizationRawMk X ⦋d.dim⦌ d.simplex (StdSimplex.map d.epi (simplexSupportWeights r.2.2))

lemma realizationNormalRaw_eq_of_decomposition (X : SSet.{u}) (r : RealizationRaw X)
    (d : SimplexDecomposition X (simplexSupportObj r.2.2) (X.map (simplexSupportIncl r.2.2).op r.2.1)) :
    realizationNormalRaw X r = realizationRawMk X ⦋d.dim⦌ d.simplex (StdSimplex.map d.epi (simplexSupportWeights r.2.2)) := by
  unfold realizationNormalRaw
  rw [simplexDecomposition_unique X _ _ (realizationSupportDecomposition X r) d]

set_option backward.isDefEq.respectTransparency false in
lemma realizationNormalRaw_relation_step {n m : SimplexCategory} (f : n ⟶ m) (x : X.obj (op m)) (t : SimplexWeight n) :
    realizationNormalRaw X (realizationRawMk X n (X.map f.op x) t) =
      realizationNormalRaw X (realizationRawMk X m x (StdSimplex.map f t)) := by
  let d : SimplexDecomposition X (simplexSupportObj (StdSimplex.map f t)) (X.map (simplexSupportIncl (StdSimplex.map f t)).op x) :=
    realizationSupportDecomposition X (realizationRawMk X m x (StdSimplex.map f t))
  let g := simplexSupportMap f t
  let : Epi g := SimplexCategory.epi_iff_surjective.mpr (simplexSupportMap_surjective f t)
  let : Epi d.epi := d.isEpi
  have h : X.map (simplexSupportIncl t).op (X.map f.op x) = X.map (g ≫ d.epi).op d.simplex := by
    rw [realizationCarrierStep_eq]
    have hd := d.eq_map
    change X.map (simplexSupportIncl (StdSimplex.map f t)).op x = X.map d.epi.op d.simplex at hd
    change X.map g.op (X.map (simplexSupportIncl (StdSimplex.map f t)).op x) = _
    calc
      _ = X.map g.op (X.map d.epi.op d.simplex) := congrArg (fun a => X.map g.op a) hd
      _ = _ := by rw [←CategoryTheory.comp_apply,←Functor.map_comp,←op_comp]
  let e : SimplexDecomposition X (simplexSupportObj t) (X.map (simplexSupportIncl t).op (X.map f.op x)) :=
    ⟨d.dim,g ≫ d.epi,inferInstance,d.simplex,h⟩
  rw [realizationNormalRaw_eq_of_decomposition X _ e,realizationNormalRaw_eq_of_decomposition X _ d]
  change realizationRawMk X ⦋d.dim⦌ d.simplex (StdSimplex.map (g ≫ d.epi) (simplexSupportWeights t)) =
    realizationRawMk X ⦋d.dim⦌ d.simplex (StdSimplex.map d.epi (simplexSupportWeights (StdSimplex.map f t)))
  congr 1
  have he : (⇑(g ≫ d.epi)) = (⇑d.epi) ∘ (⇑g) := rfl
  rw [he,StdSimplex.map_comp]
  congr 1
  exact simplexSupportMap_weights f t

lemma realizationNormalRaw_relation {a b : RealizationRaw X} (h : RealizationRelation X a b) :
    realizationNormalRaw X a = realizationNormalRaw X b := by
  cases h with
  | step f x t => exact realizationNormalRaw_relation_step f x t

def realizationNormalForm (X : SSet.{u}) : RealizationModel X → RealizationRaw X :=
  Quot.lift (realizationNormalRaw X) (fun _a _b h => realizationNormalRaw_relation h)

lemma realizationNormalForm_mk (X : SSet.{u}) (r : RealizationRaw X) :
    realizationNormalForm X (Quot.mk _ r) = realizationNormalRaw X r := rfl

set_option backward.isDefEq.respectTransparency false in
lemma realizationNormalRaw_represents (X : SSet.{u}) (r : RealizationRaw X) :
    Quot.mk (RealizationRelation X) (realizationNormalRaw X r) = Quot.mk _ r := by
  rcases r with ⟨n,x,t⟩
  let d : SimplexDecomposition X (simplexSupportObj t) (X.map (simplexSupportIncl t).op x) :=
    realizationSupportDecomposition X (realizationRawMk X n x t)
  have hd := d.eq_map
  change X.map (simplexSupportIncl t).op x = X.map d.epi.op d.simplex at hd
  change realizationModelMk X ⦋d.dim⦌ d.simplex (StdSimplex.map d.epi (simplexSupportWeights t)) = realizationModelMk X n x t
  calc
    _ = realizationModelMk X (simplexSupportObj t) (X.map d.epi.op d.simplex) (simplexSupportWeights t) :=
      (Quot.sound (RealizationRelation.step (X := X) d.epi d.simplex.1 (simplexSupportWeights t))).symm
    _ = realizationModelMk X n x (StdSimplex.map (simplexSupportIncl t) (simplexSupportWeights t)) := by
      rw [←hd]
      exact Quot.sound (RealizationRelation.step (simplexSupportIncl t) x (simplexSupportWeights t))
    _ = _ := by rw [simplexSupportWeights_map]

theorem realizationNormalForm_represents (X : SSet.{u}) (z : RealizationModel X) :
    Quot.mk (RealizationRelation X) (realizationNormalForm X z) = z := by
  obtain ⟨r,rfl⟩ := Quot.mk_surjective z
  exact realizationNormalRaw_represents X r

theorem realizationNormalForm_injective (X : SSet.{u}) : Function.Injective (realizationNormalForm X) := by
  intro a b h
  have he := congrArg (fun r => (Quot.mk (RealizationRelation X) r : RealizationModel X)) h
  exact (realizationNormalForm_represents X a).symm.trans (he.trans (realizationNormalForm_represents X b))

abbrev BoundedSimplex (n : SimplexCategory) := {m : SimplexCategory // m.len ≤ n.len}

instance (n : SimplexCategory) : Finite (BoundedSimplex n) :=
  Finite.of_injective (fun m : BoundedSimplex n => (⟨m.1.len,Nat.lt_succ_of_le m.2⟩ : Fin (n.len+1))) (by
    intro a b h
    apply Subtype.ext
    have h' := congrArg Fin.val h
    cases a with
    | mk a ha =>
      cases b with
      | mk b hb =>
        cases a
        cases b
        simp_all)

lemma simplexSupportObj_le (n : SimplexCategory) (t : SimplexWeight n) : (simplexSupportObj t).len ≤ n.len := by
  have h₁ := simplexSupport_card t
  have h₂ : t.weights.support.card ≤ n.len+1 := by simpa using Finset.card_le_univ t.weights.support
  omega

def realizationFaceTarget (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n)) (y : RealizationRaw X) :=
  Σ m : BoundedSimplex n, Σ j : m.1 ⟶ n, {e : m.1 ⟶ y.1 // X.map j.op x = X.map e.op y.2.1}

instance (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n)) (y : RealizationRaw X) :
    Finite (realizationFaceTarget X n x y) := inferInstanceAs (Finite (Σ m : BoundedSimplex n, Σ j : m.1 ⟶ n,
      {e : m.1 ⟶ y.1 // X.map j.op x = X.map e.op y.2.1}))

lemma realizationNormalRaw_witness (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n)) (t : SimplexWeight n)
    (y : RealizationRaw X) (h : realizationNormalRaw X (realizationRawMk X n x t) = y) :
    ∃ (i : realizationFaceTarget X n x y) (s : SimplexWeight i.1.1),
      StdSimplex.map i.2.1 s = t ∧ StdSimplex.map i.2.2.1 s = y.2.2 := by
  subst y
  let d : SimplexDecomposition X (simplexSupportObj t) (X.map (simplexSupportIncl t).op x) :=
    realizationSupportDecomposition X (realizationRawMk X n x t)
  refine ⟨⟨⟨simplexSupportObj t,simplexSupportObj_le n t⟩,simplexSupportIncl t,⟨d.epi,d.eq_map⟩⟩,
    simplexSupportWeights t,simplexSupportWeights_map t,rfl⟩

set_option backward.isDefEq.respectTransparency false in
lemma realizationFaceTargetRepresents (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n))
    (y : RealizationRaw X) (i : realizationFaceTarget X n x y) (s : SimplexWeight i.1.1) :
    realizationModelMk X n x (StdSimplex.map i.2.1 s) = realizationModelMk X y.1 y.2.1 (StdSimplex.map i.2.2.1 s) := by
  calc
    _ = realizationModelMk X i.1.1 (X.map i.2.1.op x) s :=
      (Quot.sound (RealizationRelation.step i.2.1 x s)).symm
    _ = realizationModelMk X i.1.1 (X.map i.2.2.1.op y.2.1) s := congrArg (fun a => realizationModelMk X i.1.1 a s) i.2.2.2
    _ = _ := Quot.sound (RealizationRelation.step i.2.2.1 y.2.1 s)

theorem realizationModelSimplex_closedFibers (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n))
    (z : RealizationModel X) : IsClosed ((realizationModelMk X n x) ⁻¹' {z}) := by
  let y := realizationNormalForm X z
  let T : realizationFaceTarget X n x y → Set (SimplexWeight n) := fun i =>
    StdSimplex.map i.2.1 '' ((StdSimplex.map i.2.2.1) ⁻¹' {y.2.2})
  let : T2Space (SimplexWeight n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  have hT (i : realizationFaceTarget X n x y) : IsClosed (T i) := by
    let : T2Space (SimplexWeight y.1) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
    exact ((isClosed_singleton.preimage (by fun_prop : Continuous (StdSimplex.map i.2.2.1))).isCompact.image
      (by fun_prop)).isClosed
  have hEq : (realizationModelMk X n x) ⁻¹' {z} = ⋃ i, T i := by
    ext t
    constructor
    · intro ht
      have h : realizationNormalRaw X (realizationRawMk X n x t) = y := by
        change realizationModelMk X n x t = z at ht
        exact congrArg (realizationNormalForm X) ht
      obtain ⟨i,s,h₁,h₂⟩ := realizationNormalRaw_witness X n x t y h
      exact Set.mem_iUnion.mpr ⟨i,s,h₂,h₁⟩
    · intro ht
      obtain ⟨i,s,hs,rfl⟩ := Set.mem_iUnion.mp ht
      change StdSimplex.map i.2.2.1 s = y.2.2 at hs
      change realizationModelMk X n x (StdSimplex.map i.2.1 s) = z
      rw [realizationFaceTargetRepresents X n x y i s,hs]
      exact realizationNormalForm_represents X z
  rw [hEq]
  exact isClosed_iUnion_of_finite hT

theorem realizationModel_t1Space (X : SSet.{u}) : T1Space (RealizationModel X) where
  t1 z := by
    change @IsClosed (Quot (RealizationRelation X)) (inferInstanceAs (TopologicalSpace (Quot (RealizationRelation X)))) {z}
    rw [←isQuotientMap_quot_mk.isClosed_preimage]
    change IsClosed ((fun r : Σ n : SimplexCategory, Σ _ : X.obj (op n), SimplexWeight n => (Quot.mk (RealizationRelation X) r : RealizationModel X)) ⁻¹' {z})
    rw [isClosed_sigma_iff]
    intro n
    rw [isClosed_sigma_iff]
    intro x
    exact realizationModelSimplex_closedFibers X n x z

abbrev SimplexLabel (X : SSet.{u}) := Σ n : SimplexCategory, X.obj (op n)

def realizationNormalLabel (X : SSet.{u}) (z : RealizationModel X) : SimplexLabel X :=
  ⟨(realizationNormalForm X z).1,(realizationNormalForm X z).2.1⟩

lemma realizationModelSimplex_normalLabels_finite (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op n)) :
    (Set.range (fun t => realizationNormalLabel X (realizationModelMk X n x t))).Finite := by
  let I := Σ m : BoundedSimplex n, m.1 ⟶ n
  let l : I → SimplexLabel X := fun i =>
    let d := simplexDecomposition X i.1.1 (X.map i.2.op x)
    ⟨⦋d.dim⦌,d.simplex⟩
  apply (Set.finite_range l).subset
  rintro _ ⟨t,rfl⟩
  refine ⟨⟨⟨simplexSupportObj t,simplexSupportObj_le n t⟩,simplexSupportIncl t⟩,rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem realizationModel_compact_normalLabels_finite (X : SSet.{u}) {K : Set (RealizationModel X)} (hK : IsCompact K) :
    (realizationNormalLabel X '' K).Finite := by
  let : T1Space (RealizationModel X) := realizationModel_t1Space X
  by_contra h
  let L := realizationNormalLabel X '' K
  have hL : L.Infinite := h
  have hx (l : L) : ∃ z ∈ K, realizationNormalLabel X z = l := l.2
  choose p hpK hp using hx
  have hpinj : Function.Injective p := by
    intro l l' he
    apply Subtype.ext
    rw [←hp l,he,hp l']
  have hclosed (D : Set (RealizationModel X)) (hD : D ⊆ Set.range p) : IsClosed D := by
    change @IsClosed (Quot (RealizationRelation X)) (inferInstanceAs (TopologicalSpace (Quot (RealizationRelation X)))) D
    have hq : IsQuotientMap (fun r : RealizationRaw X => (Quot.mk (RealizationRelation X) r : RealizationModel X)) := isQuotientMap_quot_mk
    rw [←hq.isClosed_preimage]
    change IsClosed ((fun r : Σ n : SimplexCategory, Σ _ : X.obj (op n), SimplexWeight n => (Quot.mk (RealizationRelation X) r : RealizationModel X)) ⁻¹' D)
    rw [isClosed_sigma_iff]
    intro n
    rw [isClosed_sigma_iff]
    intro x
    let E := D ∩ Set.range (realizationModelMk X n x)
    have hE : E.Finite := by
      have hinj : Set.InjOn (realizationNormalLabel X) E := by
        intro a ha b hb hab
        obtain ⟨l,rfl⟩ := hD ha.1
        obtain ⟨m,rfl⟩ := hD hb.1
        rw [hp l,hp m] at hab
        exact congrArg p (Subtype.ext hab)
      apply Set.Finite.of_finite_image ?_ hinj
      apply (realizationModelSimplex_normalLabels_finite X n x).subset
      rintro _ ⟨a,ha,rfl⟩
      obtain ⟨t,rfl⟩ := ha.2
      exact ⟨t,rfl⟩
    have he : (realizationModelMk X n x) ⁻¹' D = ⋃ z ∈ E, (realizationModelMk X n x) ⁻¹' {z} := by
      ext t
      constructor
      · intro ht
        exact Set.mem_iUnion₂.mpr ⟨realizationModelMk X n x t,⟨ht,⟨t,rfl⟩⟩,rfl⟩
      · intro ht
        obtain ⟨z,hz,he⟩ := Set.mem_iUnion₂.mp ht
        change realizationModelMk X n x t = z at he
        change realizationModelMk X n x t ∈ D
        rw [he]
        exact hz.1
    change IsClosed ((realizationModelMk X n x) ⁻¹' D)
    rw [he]
    exact hE.isClosed_biUnion (fun z _ => realizationModelSimplex_closedFibers X n x z)
  have hdisc : IsDiscrete (Set.range p) := by
    apply isDiscrete_iff_forall_mem_exists_isClosed.mpr
    intro D hD
    exact ⟨D,hclosed D hD,Set.inter_eq_left.mpr hD⟩
  have hfin : (Set.range p).Finite :=
    (hK.of_isClosed_subset (hclosed _ (Set.Subset.rfl)) (by rintro _ ⟨l,rfl⟩; exact hpK l)).finite hdisc
  exact hL (Set.finite_coe_iff.mp ((Set.finite_range_iff hpinj).mp hfin))

theorem realizationModel_compact_finite_subcomplex (X : SSet.{u}) {K : Set (RealizationModel X)}
    (hK : IsCompact K) :
    ∃ A : X.Subcomplex, SSet.Finite A ∧ K ⊆ Set.range (realizationModelMap A.ι) := by
  let L := realizationNormalLabel X '' K
  have hL : L.Finite := realizationModel_compact_normalLabels_finite X hK
  let : Finite L := hL.to_subtype
  let simplexSubcomplex (l : SimplexLabel X) : X.Subcomplex := by
    rcases l with ⟨n,x⟩
    cases n using SimplexCategory.rec with
    | _ n => exact SSet.Subcomplex.ofSimplex x
  let A := ⨆ l : L, simplexSubcomplex l.1
  have hfinite (l : SimplexLabel X) : SSet.Finite (simplexSubcomplex l) := by
    rcases l with ⟨n,x⟩
    cases n using SimplexCategory.rec with
    | _ n => exact inferInstanceAs (SSet.Finite (SSet.Subcomplex.ofSimplex x))
  refine ⟨A,(SSet.finite_iSup_iff (fun l : L => simplexSubcomplex l.1)).mpr (fun l => hfinite l.1),?_⟩
  intro z hz
  let r := realizationNormalForm X z
  have hl : realizationNormalLabel X z ∈ L := ⟨z,hz,rfl⟩
  have hle : simplexSubcomplex (realizationNormalLabel X z) ≤ A :=
    le_iSup (fun l : L => simplexSubcomplex l.1) ⟨_,hl⟩
  have hmem (l : SimplexLabel X) : l.2 ∈ (simplexSubcomplex l).obj (op l.1) := by
    rcases l with ⟨n,x⟩
    cases n using SimplexCategory.rec with
    | _ n => exact SSet.Subcomplex.mem_ofSimplex_obj x
  have hm : r.2.1 ∈ A.obj (op r.1) := hle _ (hmem ⟨r.1,r.2.1⟩)
  refine ⟨realizationModelMk A r.1 ⟨r.2.1,hm⟩ r.2.2,?_⟩
  rw [realizationModelMap_mk]
  exact realizationNormalForm_represents X z

end Novikov
