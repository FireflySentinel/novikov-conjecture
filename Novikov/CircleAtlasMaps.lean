module

public import Novikov.CircleAtlasEvaluation

@[expose] public section

noncomputable section

namespace Novikov.CircleAtlas

open CategoryTheory Opposite Set HomologicalComplex
open scoped Simplicial

variable {X Y I J : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : CircleAtlas X I) (B : CircleAtlas Y J)
    (f : TopCat.of X ⟶ TopCat.of Y) (g : I → J)
    (hg : ∀ i x, x ∈ A.base i → f x ∈ B.base (g i))

def chartNerveMap : A.chartNerve ⟶ B.chartNerve where
  app n := TypeCat.ofHom fun p => {
    baseMap := f.hom.comp p.baseMap
    charts := g ∘ p.charts
    image_mem i z := hg (p.charts i) (p.baseMap z) (p.image_mem i z) }
  naturality n m a := by
    apply ConcreteCategory.hom_ext
    intro p
    apply ChartSimplex.extensionality
    · exact (ContinuousMap.comp_assoc f.hom p.baseMap (simplexWeightsMap a.unop)).symm
    · rfl

theorem chartNerveMap_forget :
    chartNerveMap A B f g hg ≫ B.chartNerve_forget = A.chartNerve_forget ≫ TopCat.toSSet.map f := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro p
  rfl

theorem chartNerveMap_classify
    (ht : ∀ i j (x : X) (hi : x∈A.base i) (hj : x∈A.base j),
      B.transition (g i) (g j) ⟨f x,hg i x hi,hg j x hj⟩=A.transition i j ⟨x,hi,hj⟩) :
    chartNerveMap A B f g hg ≫ B.chartNerve_classify = A.chartNerve_classify := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro p
  apply AdditiveBarSimplex.extensionality
  funext i
  apply ContinuousMap.ext
  intro x
  exact ht (p.charts 0) (p.charts i) (p.baseMap x) (p.image_mem 0 x) (p.image_mem i x)

namespace OpenCover

variable {A B} {κ κ₂ : Type}

def pullbackRefinement (C : A.OpenCover κ) (D : B.OpenCover κ₂) (f : TopCat.of X ⟶ TopCat.of Y) :
    A.OpenCover (κ × κ₂) where
  sets p := C.sets p.1 ∩ f ⁻¹' D.sets p.2
  open_sets p := (C.open_sets p.1).inter ((D.open_sets p.2).preimage f.hom.continuous)
  cover x hx := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (C.cover hx)
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (D.cover (Set.mem_univ (f x)))
    exact Set.mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  chart := C.chart
  chart_mem p x hx z hz := C.chart_mem p.1 x hx.1 hz.1

lemma pullbackRefinement_map (C : A.OpenCover κ) (D : B.OpenCover κ₂) (f : TopCat.of X ⟶ TopCat.of Y) :
    ∀ i, ∃ j, f '' (C.pullbackRefinement D f).sets i ⊆ D.sets j := by
  intro i
  exact ⟨i.2,fun y ⟨x,hx,hxy⟩ => hxy ▸ hx.2⟩

set_option backward.isDefEq.respectTransparency false in
theorem classifyingHomology_map_formula (C : A.OpenCover κ) (D : B.OpenCover κ₂)
    (f : TopCat.of X ⟶ TopCat.of Y) (F : A.chartNerve ⟶ B.chartNerve)
    (hF : F ≫ B.chartNerve_forget = A.chartNerve_forget ≫ TopCat.toSSet.map f)
    (hmap : ∀ i, ∃ j, f '' C.sets i ⊆ D.sets j) (n : ℕ)
    (x : (freeSimplicialComplex C.small).homology n) :
    D.classifyingHomology n (rationalHomologyMap f n ((C.homologyIso n).hom x)) =
      homologyMap (simpChainFreeComplexIso (additiveBarSimplicialSet RealCircle)).inv n
        (homologyMap (freeSimplicialComplexMap (C.chartSection ≫ F ≫ B.chartNerve_classify)) n x) := by
  let m := smallSingularSubcomplex_map f C.sets D.sets hmap
  have hm : homologyMap (freeSimplicialComplexMap m) n ≫ (D.homologyIso n).hom =
      (C.homologyIso n).hom ≫ ModuleCat.ofHom (rationalHomologyMap f n) :=
    smallSingularSubcomplexHomologyIso_map f C.sets D.sets C.open_sets C.cover D.open_sets D.cover hmap n
  have hx := ConcreteCategory.congr_hom hm x
  change (D.homologyIso n).hom (homologyMap (freeSimplicialComplexMap m) n x) =
    rationalHomologyMap f n ((C.homologyIso n).hom x) at hx
  have hf : (C.chartSection ≫ F) ≫ B.chartNerve_forget = (m ≫ D.chartSection) ≫ B.chartNerve_forget := by
    rw [Category.assoc,hF,←Category.assoc,C.chartSection_forget,Category.assoc,D.chartSection_forget]
    exact (smallSingularSubcomplex_map_comp_ι f C.sets D.sets hmap).symm
  have hh := freeSimplicialHomologyMap_homotopy (B.chartNerve_homotopy (C.chartSection ≫ F) (m ≫ D.chartSection) hf) n
  unfold classifyingHomology
  rw [←hx]
  change homologyMap (simpChainFreeComplexIso (additiveBarSimplicialSet RealCircle)).inv n
      (homologyMap (freeSimplicialComplexMap D.classifying) n ((D.homologyIso n).inv ((D.homologyIso n).hom (homologyMap (freeSimplicialComplexMap m) n x)))) = _
  rw [show (D.homologyIso n).inv ((D.homologyIso n).hom (homologyMap (freeSimplicialComplexMap m) n x)) =
      homologyMap (freeSimplicialComplexMap m) n x from ConcreteCategory.congr_hom (D.homologyIso n).hom_inv_id _]
  have he : homologyMap (freeSimplicialComplexMap m) n ≫ homologyMap (freeSimplicialComplexMap D.classifying) n =
      homologyMap (freeSimplicialComplexMap (C.chartSection ≫ F ≫ B.chartNerve_classify)) n := by
    calc
      _ = homologyMap (freeSimplicialComplexMap (m ≫ D.chartSection)) n ≫
          homologyMap (freeSimplicialComplexMap B.chartNerve_classify) n := by
        unfold classifying
        rw [freeSimplicialComplexMap_comp_exact D.chartSection B.chartNerve_classify,
          homologyMap_comp,←Category.assoc,←homologyMap_comp,←freeSimplicialComplexMap_comp_exact]
      _ = _ := by
        rw [←hh,←homologyMap_comp,←freeSimplicialComplexMap_comp_exact,Category.assoc]

  exact congrArg (homologyMap (simpChainFreeComplexIso (additiveBarSimplicialSet RealCircle)).inv n) (ConcreteCategory.congr_hom he x)

set_option backward.isDefEq.respectTransparency false in
theorem firstChern_map_eval (C : A.OpenCover κ) (D : B.OpenCover κ₂)
    (f : TopCat.of X ⟶ TopCat.of Y) (F : A.chartNerve ⟶ B.chartNerve)
    (hF : F ≫ B.chartNerve_forget = A.chartNerve_forget ≫ TopCat.toSSet.map f)
    (hmap : ∀ i, ∃ j, f '' C.sets i ⊆ D.sets j)
    (z : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex C.small) 2).g.hom) :
    D.firstChern (rationalHomologyMap f 2 ((C.homologyIso 2).hom (chainClass _ 2 z))) =
      simplicialFreeEval firstChernCochain (freeSimplicialMap (C.chartSection ≫ F ≫ B.chartNerve_classify) 2 z.1) := by
  unfold firstChern
  change firstChernSimplicialClass (D.classifyingHomology 2 (rationalHomologyMap f 2 ((C.homologyIso 2).hom (chainClass _ 2 z)))) = _
  rw [classifyingHomology_map_formula C D f F hF hmap,chainClass_natural,firstChernSimplicialClass_eval_free]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem firstChern_natural (C : A.OpenCover κ) (D : B.OpenCover κ₂)
    (f : TopCat.of X ⟶ TopCat.of Y) (F : A.chartNerve ⟶ B.chartNerve)
    (hF : F ≫ B.chartNerve_forget = A.chartNerve_forget ≫ TopCat.toSSet.map f)
    (ht : F ≫ B.chartNerve_classify = A.chartNerve_classify) :
    rationalCohomologyMap f 2 D.firstChern = C.firstChern := by
  let R := C.pullbackRefinement D f
  rw [←R.firstChern_independent C]
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (R.homologyIso 2).toLinearEquiv.surjective x
  change D.firstChern (rationalHomologyMap f 2 ((R.homologyIso 2).hom x)) = R.firstChern ((R.homologyIso 2).hom x)
  unfold firstChern
  change firstChernSimplicialClass (D.classifyingHomology 2 (rationalHomologyMap f 2 ((R.homologyIso 2).hom x))) =
    firstChernSimplicialClass (R.classifyingHomology 2 ((R.homologyIso 2).hom x))
  rw [classifyingHomology_map_formula R D f F hF (C.pullbackRefinement_map D f),ht]
  have hx : (R.homologyIso 2).inv ((R.homologyIso 2).hom x) = x := ConcreteCategory.congr_hom (R.homologyIso 2).hom_inv_id x
  unfold classifyingHomology classifying
  change _ = firstChernSimplicialClass (homologyMap (simpChainFreeComplexIso (additiveBarSimplicialSet RealCircle)).inv 2
    (homologyMap (freeSimplicialComplexMap (R.chartSection ≫ A.chartNerve_classify)) 2 ((R.homologyIso 2).inv ((R.homologyIso 2).hom x))))
  rw [hx]

end OpenCover

end Novikov.CircleAtlas
