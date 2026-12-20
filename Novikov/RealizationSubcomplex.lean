module

public import Novikov.RealizationModel
public import Novikov.SimplexSupport
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity Topology
open scoped Classical

namespace Novikov

universe u

variable {X Y : SSet.{u}}

def realizationRawMap (f : X ⟶ Y) : RealizationRaw X → RealizationRaw Y :=
  fun r => realizationRawMk Y r.1 (f.app (op r.1) r.2.1) r.2.2

lemma realizationRawMap_relation (f : X ⟶ Y) {a b : RealizationRaw X} (h : RealizationRelation X a b) :
    RealizationRelation Y (realizationRawMap f a) (realizationRawMap f b) := by
  cases h with
  | step g x t =>
    have he := ConcreteCategory.congr_hom (f.naturality g.op) x
    change f.app _ (X.map g.op x) = Y.map g.op (f.app _ x) at he
    change RealizationRelation Y (realizationRawMk _ _ (f.app _ (X.map g.op x)) _) _
    rw [he]
    exact RealizationRelation.step g _ t

def realizationModelMap (f : X ⟶ Y) : RealizationModel X → RealizationModel Y :=
  Quot.map (realizationRawMap f) (fun {_a _b} h => realizationRawMap_relation f h)

lemma realizationModelMap_mk (f : X ⟶ Y) (n : SimplexCategory)
    (x : X.obj (op n)) (t : SimplexWeight n) :
    realizationModelMap f (realizationModelMk X n x t) = realizationModelMk Y n (f.app _ x) t := rfl

lemma realizationModelMap_continuous (f : X ⟶ Y) : Continuous (realizationModelMap f) := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  change Continuous (fun r : Σ n : SimplexCategory, Σ _ : X.obj (op n), SimplexWeight n => realizationModelMap f (Quot.mk _ r))
  rw [continuous_sigma_iff]
  intro n
  rw [continuous_sigma_iff]
  intro x
  exact (realizationModelSimplex Y n (f.app _ x)).continuous

lemma realizationActualSimplex_map (f : X ⟶ Y) (n : SimplexCategory)
    (x : X.obj (op n)) (t : SimplexWeight n) :
    SSet.toTop.map f (realizationActualSimplex X n x t) = realizationActualSimplex Y n (f.app _ x) t := by
  have h := NatTrans.congr_app (sSetTopAdj.unit.naturality f) (op n)
  have h' := ConcreteCategory.congr_hom h x
  simp only [NatTrans.comp_app,CategoryTheory.comp_apply,Functor.comp_map] at h'
  calc
    _ = (SSet.toTop.obj Y).toSSetObjEquiv (op n)
      ((TopCat.toSSet.map (SSet.toTop.map f)).app (op n) ((sSetTopAdj.unit.app X).app (op n) x)) t := rfl
    _ = _ := by rw [←h']; rfl

lemma realizationModel_naturality (f : X ⟶ Y) (z : RealizationModel X) :
    realizationFromModel Y (realizationModelMap f z) =
      SSet.toTop.map f (realizationFromModel X z) := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  exact (realizationActualSimplex_map f n x t).symm

def realizationCarrierRaw (A : X.Subcomplex) (r : RealizationRaw X) : Prop :=
  X.map (simplexSupportIncl r.2.2).op r.2.1 ∈ A.obj (op (simplexSupportObj r.2.2))

lemma realizationCarrierStep_eq {n m : SimplexCategory} (f : n ⟶ m) (x : X.obj (op m)) (t : SimplexWeight n) :
    X.map (simplexSupportIncl t).op (X.map f.op x) =
      X.map (simplexSupportMap f t).op (X.map (simplexSupportIncl (StdSimplex.map f t)).op x) := by
  rw [←CategoryTheory.comp_apply,←CategoryTheory.comp_apply,←Functor.map_comp,←Functor.map_comp,←op_comp,←op_comp,simplexSupportMap_comp]

lemma realizationCarrierStep_iff (A : X.Subcomplex) {n m : SimplexCategory}
    (f : n ⟶ m) (x : X.obj (op m)) (t : SimplexWeight n) :
    realizationCarrierRaw A (realizationRawMk X n (X.map f.op x) t) ↔
      realizationCarrierRaw A (realizationRawMk X m x (StdSimplex.map f t)) := by
  change X.map (simplexSupportIncl t).op (X.map f.op x) ∈ A.obj _ ↔
    X.map (simplexSupportIncl (StdSimplex.map f t)).op x ∈ A.obj _
  rw [realizationCarrierStep_eq]
  let g := simplexSupportMap f t
  let : Epi g := SimplexCategory.epi_iff_surjective.mpr (simplexSupportMap_surjective f t)
  let : IsSplitEpi g := isSplitEpi_of_epi g
  let s := section_ g
  have hsg : s ≫ g = 𝟙 _ := IsSplitEpi.id g
  constructor
  · intro h
    have h' := A.map s.op h
    change X.map s.op (X.map g.op (X.map (simplexSupportIncl (StdSimplex.map f t)).op x)) ∈ A.obj _ at h'
    rw [←CategoryTheory.comp_apply,←Functor.map_comp,←op_comp,hsg,op_id] at h'
    have hid : X.map (𝟙 (op (simplexSupportObj (StdSimplex.map f t)))) = 𝟙 _ := X.map_id _
    rw [hid,CategoryTheory.id_apply] at h'
    exact h'
  · intro hy
    exact A.map g.op hy

def realizationCarrierLiftRaw (A : X.Subcomplex) (r : RealizationRaw X) (h : realizationCarrierRaw A r) :
    RealizationModel (A : SSet.{u}) :=
  realizationModelMk A (simplexSupportObj r.2.2) ⟨X.map (simplexSupportIncl r.2.2).op r.2.1,h⟩
    (simplexSupportWeights r.2.2)

lemma realizationCarrierLiftStep (A : X.Subcomplex) {n m : SimplexCategory}
    (f : n ⟶ m) (x : X.obj (op m)) (t : SimplexWeight n)
    (h₁ : realizationCarrierRaw A (realizationRawMk X n (X.map f.op x) t))
    (h₂ : realizationCarrierRaw A (realizationRawMk X m x (StdSimplex.map f t))) :
    realizationCarrierLiftRaw A (realizationRawMk X n (X.map f.op x) t) h₁ =
      realizationCarrierLiftRaw A (realizationRawMk X m x (StdSimplex.map f t)) h₂ := by
  change realizationModelMk A (simplexSupportObj t) ⟨X.map (simplexSupportIncl t).op (X.map f.op x),h₁⟩ (simplexSupportWeights t) =
    realizationModelMk A (simplexSupportObj (StdSimplex.map f t)) ⟨X.map (simplexSupportIncl (StdSimplex.map f t)).op x,h₂⟩ (simplexSupportWeights (StdSimplex.map f t))
  let y : A.obj (op (simplexSupportObj (StdSimplex.map f t))) := ⟨X.map (simplexSupportIncl (StdSimplex.map f t)).op x,h₂⟩
  have hy : (A : SSet.{u}).map (simplexSupportMap f t).op y = ⟨X.map (simplexSupportIncl t).op (X.map f.op x),h₁⟩ := by
    apply Subtype.ext
    exact (realizationCarrierStep_eq f x t).symm
  rw [←hy]
  calc
    _ = realizationModelMk A (simplexSupportObj (StdSimplex.map f t)) y (StdSimplex.map (simplexSupportMap f t) (simplexSupportWeights t)) :=
      Quot.sound (RealizationRelation.step (X := (A : SSet.{u})) (simplexSupportMap f t) y (simplexSupportWeights t))
    _ = _ := by rw [simplexSupportMap_weights]

def realizationCarrierOptionRaw (A : X.Subcomplex) (r : RealizationRaw X) : Option (RealizationModel (A : SSet.{u})) :=
  if h : realizationCarrierRaw A r then some (realizationCarrierLiftRaw A r h) else none

lemma realizationCarrierOptionRaw_relation (A : X.Subcomplex) {a b : RealizationRaw X} (h : RealizationRelation X a b) :
    realizationCarrierOptionRaw A a = realizationCarrierOptionRaw A b := by
  cases h with
  | step f x t =>
    have h := realizationCarrierStep_iff A f x t
    by_cases ha : realizationCarrierRaw A (realizationRawMk X _ (X.map f.op x) t)
    · rw [realizationCarrierOptionRaw,realizationCarrierOptionRaw,dite_eq_left ha,dite_eq_left (h.mp ha),realizationCarrierLiftStep]
    · rw [realizationCarrierOptionRaw,realizationCarrierOptionRaw,dite_eq_right ha,dite_eq_right (mt h.mpr ha)]

def realizationCarrierOption (A : X.Subcomplex) : RealizationModel X → Option (RealizationModel (A : SSet.{u})) :=
  Quot.lift (realizationCarrierOptionRaw A) (fun _a _b h => realizationCarrierOptionRaw_relation A h)

lemma realizationCarrierLiftRaw_map (A : X.Subcomplex) (r : RealizationRaw X) (h : realizationCarrierRaw A r) :
    realizationModelMap A.ι (realizationCarrierLiftRaw A r h) = Quot.mk _ r := by
  rcases r with ⟨n,x,t⟩
  change realizationModelMk X (simplexSupportObj t) (X.map (simplexSupportIncl t).op x) (simplexSupportWeights t) = realizationModelMk X n x t
  calc
    _ = realizationModelMk X n x (StdSimplex.map (simplexSupportIncl t) (simplexSupportWeights t)) :=
      Quot.sound (RealizationRelation.step (simplexSupportIncl t) x (simplexSupportWeights t))
    _ = _ := by rw [simplexSupportWeights_map]

lemma realizationCarrierOption_map (A : X.Subcomplex) (z : RealizationModel (A : SSet.{u})) :
    realizationCarrierOption A (realizationModelMap A.ι z) = some z := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  have h : realizationCarrierRaw A (realizationRawMk X n x.1 t) := A.map (simplexSupportIncl t).op x.2
  change realizationCarrierOptionRaw A (realizationRawMk X n x.1 t) = some (realizationModelMk A n x t)
  rw [realizationCarrierOptionRaw,dite_eq_left h]
  congr 1
  change realizationModelMk A (simplexSupportObj t) ((A : SSet.{u}).map (simplexSupportIncl t).op x) (simplexSupportWeights t) = _
  calc
    _ = realizationModelMk A n x (StdSimplex.map (simplexSupportIncl t) (simplexSupportWeights t)) :=
      Quot.sound (RealizationRelation.step (simplexSupportIncl t) x (simplexSupportWeights t))
    _ = _ := by rw [simplexSupportWeights_map]

lemma realizationModel_subcomplex_injective (A : X.Subcomplex) : Function.Injective (realizationModelMap A.ι) := by
  intro x y h
  have he := congrArg (realizationCarrierOption A) h
  rw [realizationCarrierOption_map,realizationCarrierOption_map] at he
  exact Option.some.inj he

lemma realizationCarrierRaw_of_inRange (A : X.Subcomplex) {r : RealizationRaw X}
    {z : RealizationModel (A : SSet.{u})} (h : realizationModelMap A.ι z = Quot.mk _ r) :
    ∃ hr : realizationCarrierRaw A r, realizationCarrierLiftRaw A r hr = z := by
  have ho := congrArg (realizationCarrierOption A) h
  rw [realizationCarrierOption_map] at ho
  change some z = realizationCarrierOptionRaw A r at ho
  by_cases hr : realizationCarrierRaw A r
  · rw [realizationCarrierOptionRaw,dite_eq_left hr] at ho
    exact ⟨hr,(Option.some.inj ho).symm⟩
  · rw [realizationCarrierOptionRaw,dite_eq_right hr] at ho
    contradiction

lemma realizationModel_subcomplex_isClosedMap (A : X.Subcomplex) : IsClosedMap (realizationModelMap A.ι) := by
  intro S hS
  have hq : IsQuotientMap (fun r : RealizationRaw X => (Quot.mk (RealizationRelation X) r : RealizationModel X)) := isQuotientMap_quot_mk
  change @IsClosed (Quot (RealizationRelation X)) (inferInstanceAs (TopologicalSpace (Quot (RealizationRelation X)))) (realizationModelMap A.ι '' S)
  rw [←hq.isClosed_preimage]
  change IsClosed ((fun r : Σ n : SimplexCategory, Σ _ : X.obj (op n), SimplexWeight n => (Quot.mk (RealizationRelation X) r : RealizationModel X)) ⁻¹' (realizationModelMap A.ι '' S))
  rw [isClosed_sigma_iff]
  intro n
  rw [isClosed_sigma_iff]
  intro x
  let J := {m : SimplexCategory // m.len ≤ n.len}
  let : Finite J := Finite.of_injective (fun m : J => (⟨m.1.len,Nat.lt_succ_of_le m.2⟩ : Fin (n.len+1))) (by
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
  let I := Σ m : J, {f : m.1 ⟶ n // X.map f.op x ∈ A.obj (op m.1)}
  let T : I → Set (SimplexWeight n) := fun i => StdSimplex.map i.2.1 '' (
    realizationModelSimplex A i.1.1 ⟨X.map i.2.1.op x,i.2.2⟩ ⁻¹' S)
  let : T2Space (SimplexWeight n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  have hT : ∀ i, IsClosed (T i) := by
    intro i
    exact ((hS.preimage (realizationModelSimplex A i.1.1 ⟨X.map i.2.1.op x,i.2.2⟩).continuous).isCompact.image (by fun_prop)).isClosed
  have hEq : (fun t : SimplexWeight n => realizationModelMk X n x t) ⁻¹' (realizationModelMap A.ι '' S) = ⋃ i, T i := by
    ext t
    constructor
    · rintro ⟨z,hz,h⟩
      have he : realizationModelMap A.ι z = Quot.mk _ (realizationRawMk X n x t) := h
      obtain ⟨hr,hl⟩ := realizationCarrierRaw_of_inRange A he
      have hdim : (simplexSupportObj t).len ≤ n.len := by
        have h₁ := simplexSupport_card t
        have h₂ : t.weights.support.card ≤ n.len+1 := by simpa using Finset.card_le_univ t.weights.support
        omega
      let i : I := ⟨⟨simplexSupportObj t,hdim⟩,⟨simplexSupportIncl t,hr⟩⟩
      apply Set.mem_iUnion.mpr
      refine ⟨i,simplexSupportWeights t,?_,simplexSupportWeights_map t⟩
      change realizationCarrierLiftRaw A (realizationRawMk X n x t) hr ∈ S
      rwa [hl]
    · intro ht
      obtain ⟨i,s,hs,rfl⟩ := Set.mem_iUnion.mp ht
      let y : A.obj (op i.1.1) := ⟨X.map i.2.1.op x,i.2.2⟩
      refine ⟨realizationModelMk A i.1.1 y s,hs,?_⟩
      change realizationModelMk X i.1.1 (X.map i.2.1.op x) s = realizationModelMk X n x (StdSimplex.map i.2.1 s)
      exact Quot.sound (RealizationRelation.step i.2.1 x s)
  change IsClosed ((fun t : SimplexWeight n => realizationModelMk X n x t) ⁻¹' (realizationModelMap A.ι '' S))
  rw [hEq]
  exact isClosed_iUnion_of_finite hT

theorem realizationModel_subcomplex_closedEmbedding (A : X.Subcomplex) :
    IsClosedEmbedding (realizationModelMap A.ι) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap (realizationModelMap_continuous A.ι)
    (realizationModel_subcomplex_injective A) (realizationModel_subcomplex_isClosedMap A)

theorem realization_subcomplex_closedEmbedding (A : X.Subcomplex) : IsClosedEmbedding (SSet.toTop.map A.ι) := by
  let e₁ := TopCat.homeoOfIso (realizationModelIso (A : SSet.{u}))
  let e₂ := TopCat.homeoOfIso (realizationModelIso X).symm
  have hEq : (fun x => SSet.toTop.map A.ι x) = e₂ ∘ realizationModelMap A.ι ∘ e₁ := by
    funext x
    change SSet.toTop.map A.ι x = realizationFromModel X (realizationModelMap A.ι (realizationToModel (A : SSet.{u}) x))
    rw [realizationModel_naturality]
    have h := ConcreteCategory.congr_hom (realizationFromModel_toModel (A : SSet.{u})) x
    change realizationFromModel (A : SSet.{u}) (realizationToModel (A : SSet.{u}) x) = x at h
    rw [h]
  change IsClosedEmbedding (fun x => SSet.toTop.map A.ι x)
  rw [hEq]
  exact e₂.isClosedEmbedding.comp ((realizationModel_subcomplex_closedEmbedding A).comp e₁.isClosedEmbedding)

theorem realization_mono_closedEmbedding (f : X ⟶ Y) [Mono f] : IsClosedEmbedding (SSet.toTop.map f) := by
  let e := TopCat.homeoOfIso (SSet.toTop.mapIso (asIso (SSet.Subcomplex.toRange f)))
  have h : (fun x => SSet.toTop.map f x) = (fun x => SSet.toTop.map (SSet.Subcomplex.range f).ι x) ∘ e := by
    funext x
    change SSet.toTop.map f x = SSet.toTop.map (SSet.Subcomplex.range f).ι (SSet.toTop.map (SSet.Subcomplex.toRange f) x)
    rw [←CategoryTheory.comp_apply,←Functor.map_comp,SSet.Subcomplex.toRange_ι]
  change IsClosedEmbedding (fun x => SSet.toTop.map f x)
  rw [h]
  exact (realization_subcomplex_closedEmbedding _).comp e.isClosedEmbedding

end Novikov
