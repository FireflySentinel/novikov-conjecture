module

public import Novikov.CircleAtlasMaps
public import Novikov.SimplicialEvenCohomology

@[expose] public section

noncomputable section

namespace Novikov.CircleAtlas

open CategoryTheory Opposite Set HomologicalComplex
open scoped Simplicial

variable {X Y I J : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : CircleAtlas X I) (B : CircleAtlas Y J)

def product : CircleAtlas (X × Y) (I × J) where
  base i := A.base i.1 ×ˢ B.base i.2
  open_base i := (A.open_base i.1).prod (B.open_base i.2)
  cover x hx := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (A.cover (Set.mem_univ x.1))
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (B.cover (Set.mem_univ x.2))
    exact Set.mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  transition i j := (A.transition i.1 j.1).comp
    ⟨fun x => ⟨x.val.1,x.property.1.1,x.property.2.1⟩,(continuous_fst.comp continuous_subtype_val).subtype_mk _⟩ +
    (B.transition i.2 j.2).comp
    ⟨fun x => ⟨x.val.2,x.property.1.2,x.property.2.2⟩,(continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  transition_self i x := by
    change A.transition i.1 i.1 ⟨x.val.1,x.property.1,x.property.1⟩ +
      B.transition i.2 i.2 ⟨x.val.2,x.property.2,x.property.2⟩=0
    rw [A.transition_self i.1 ⟨x.val.1,x.property.1⟩,B.transition_self i.2 ⟨x.val.2,x.property.2⟩,add_zero]
  transition_trans i j k x hi hj hk := by
    change A.transition i.1 k.1 ⟨x.1,hi.1,hk.1⟩ + B.transition i.2 k.2 ⟨x.2,hi.2,hk.2⟩ =
      (A.transition j.1 k.1 ⟨x.1,hj.1,hk.1⟩ + B.transition j.2 k.2 ⟨x.2,hj.2,hk.2⟩) +
        (A.transition i.1 j.1 ⟨x.1,hi.1,hj.1⟩ + B.transition i.2 j.2 ⟨x.2,hi.2,hj.2⟩)
    rw [A.transition_trans i.1 j.1 k.1 x.1 hi.1 hj.1 hk.1,B.transition_trans i.2 j.2 k.2 x.2 hi.2 hj.2 hk.2]
    abel

abbrev productFstMap : (product A B).chartNerve ⟶ A.chartNerve :=
  chartNerveMap (product A B) A (TopCat.ofHom ContinuousMap.fst) Prod.fst (fun _ _ h => h.1)

abbrev productSndMap : (product A B).chartNerve ⟶ B.chartNerve :=
  chartNerveMap (product A B) B (TopCat.ofHom ContinuousMap.snd) Prod.snd (fun _ _ h => h.2)

lemma product_classify_add (n : SimplexCategoryᵒᵖ) (x : (product A B).chartNerve.obj n) :
    ((product A B).chartNerve_classify.app n x) =
      AdditiveBarSimplex.add
        (A.chartNerve_classify.app n ((productFstMap A B).app n x))
        (B.chartNerve_classify.app n ((productSndMap A B).app n x)) := by
  rfl

namespace OpenCover

variable {A B} {κ κ' : Type}

def product (C : A.OpenCover κ) (D : B.OpenCover κ') :
    (CircleAtlas.product A B).OpenCover (κ × κ') where
  sets i := C.sets i.1 ×ˢ D.sets i.2
  open_sets i := (C.open_sets i.1).prod (D.open_sets i.2)
  cover x hx := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (C.cover (Set.mem_univ x.1))
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (D.cover (Set.mem_univ x.2))
    exact Set.mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  chart x := (C.chart x.1,D.chart x.2)
  chart_mem i x hx z hz := ⟨C.chart_mem i.1 x.1 hx.1 hz.1,D.chart_mem i.2 x.2 hx.2 hz.2⟩

lemma product_map_fst (C : A.OpenCover κ) (D : B.OpenCover κ') :
    ∀ i, ∃ j, (TopCat.ofHom (ContinuousMap.fst : C(X × Y,X))) '' (C.product D).sets i ⊆ C.sets j := by
  intro i
  exact ⟨i.1,fun y ⟨x,hx,hxy⟩ => hxy ▸ hx.1⟩

lemma product_map_snd (C : A.OpenCover κ) (D : B.OpenCover κ') :
    ∀ i, ∃ j, (TopCat.ofHom (ContinuousMap.snd : C(X × Y,Y))) '' (C.product D).sets i ⊆ D.sets j := by
  intro i
  exact ⟨i.2,fun y ⟨x,hx,hxy⟩ => hxy ▸ hx.2⟩

set_option backward.isDefEq.respectTransparency false in
theorem firstChern_eval_small (C : A.OpenCover κ)
    (z : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex C.small) 2).g.hom) :
    C.firstChern ((C.homologyIso 2).hom (chainClass _ 2 z)) =
      simplicialFreeEval firstChernCochain (freeSimplicialMap C.classifying 2 z.1) := by
  unfold firstChern classifyingHomology
  change firstChernSimplicialClass (homologyMap (simpChainFreeComplexIso (additiveBarSimplicialSet RealCircle)).inv 2
    (homologyMap (freeSimplicialComplexMap C.classifying) 2 ((C.homologyIso 2).inv ((C.homologyIso 2).hom (chainClass _ 2 z))))) = _
  rw [show (C.homologyIso 2).inv ((C.homologyIso 2).hom (chainClass _ 2 z))=chainClass _ 2 z from
    ConcreteCategory.congr_hom (C.homologyIso 2).hom_inv_id _,
    chainClass_natural,firstChernSimplicialClass_eval_free]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem firstChern_product (C : A.OpenCover κ) (D : B.OpenCover κ') :
    (C.product D).firstChern =
      rationalCohomologyMap (TopCat.ofHom ContinuousMap.fst : TopCat.of (X × Y) ⟶ TopCat.of X) 2 C.firstChern +
      rationalCohomologyMap (TopCat.ofHom ContinuousMap.snd : TopCat.of (X × Y) ⟶ TopCat.of Y) 2 D.firstChern := by
  let R := C.product D
  let F := productFstMap A B
  let G := productSndMap A B
  let u := (TopCat.ofHom ContinuousMap.fst : TopCat.of (X × Y) ⟶ TopCat.of X)
  let v := (TopCat.ofHom ContinuousMap.snd : TopCat.of (X × Y) ⟶ TopCat.of Y)
  let f := R.chartSection ≫ F ≫ A.chartNerve_classify
  let g := R.chartSection ≫ G ≫ B.chartNerve_classify
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (R.homologyIso 2).toLinearEquiv.surjective x
  obtain ⟨z,rfl⟩ := chainClass_surjective (freeSimplicialComplex R.small) 2 x
  change R.firstChern ((R.homologyIso 2).hom (chainClass _ 2 z)) =
    C.firstChern (rationalHomologyMap u 2 ((R.homologyIso 2).hom (chainClass _ 2 z))) +
      D.firstChern (rationalHomologyMap v 2 ((R.homologyIso 2).hom (chainClass _ 2 z)))
  rw [firstChern_eval_small,firstChern_map_eval R C u F (chartNerveMap_forget _ _ _ _ _) (C.product_map_fst D),
    firstChern_map_eval R D v G (chartNerveMap_forget _ _ _ _ _) (C.product_map_snd D)]
  rw [simplicialFreeEval_pullback,simplicialFreeEval_pullback,simplicialFreeEval_pullback]
  let a : simplicialCochains R.small 2 := fun p => firstChernCochain (R.classifying.app _ p)
  let b : simplicialCochains R.small 2 := fun p => firstChernCochain (f.app _ p)
  let c : simplicialCochains R.small 2 := fun p => firstChernCochain (g.app _ p)
  let d : simplicialCochains R.small 1 := fun p => circleBarEdgeChoice_addCorrection (f.app _ p) (g.app _ p)
  have hd : a-b-c = simplicialCoboundary d := by
    funext p
    change firstChernCochain (AdditiveBarSimplex.add (f.app _ p) (g.app _ p)) -
      firstChernCochain (f.app _ p) - firstChernCochain (g.app _ p) = _
    rw [firstChernCochain_add]
    apply Finset.sum_congr rfl
    intro i _
    change _ = (-1:ℚ)^i.val * (circleBarEdgeChoice_addCorrection (f.app _ (R.small.toSSet.δ i p)) (g.app _ (R.small.toSSet.δ i p)):ℚ)
    rw [SSet.δ_naturality_apply,SSet.δ_naturality_apply]
  have hz := LinearMap.mem_ker.mp z.2
  change (freeSimplicialComplex R.small).d 2 1 z.1=0 at hz
  rw [freeSimplicialComplex_d] at hz
  change freeSimplicialBoundary R.small 1 z.1=0 at hz
  have he := congrArg (fun e : simplicialCochains R.small 2 => simplicialFreeEval e z.1) hd
  rw [simplicialFreeEval_sub,simplicialFreeEval_sub,LinearMap.sub_apply,LinearMap.sub_apply,simplicialFreeEval_coboundary,hz,map_zero] at he
  change simplicialFreeEval a z.1 = simplicialFreeEval b z.1 + simplicialFreeEval c z.1
  linear_combination he

end OpenCover

end Novikov.CircleAtlas
