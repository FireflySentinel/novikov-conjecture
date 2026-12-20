module

public import Novikov.ProjectiveFactorTopClassLocalGenerator
public import Novikov.RationalEvenPower
public import Novikov.TorusChernRing
public import Novikov.EuclideanLocalHomology

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped Simplicial

namespace Novikov

def rationalCohomologyDual (X : TopCat.{0}) (n : ℕ) :
    rationalCohomology X n →ₗ[ℚ] simplicialFreeCohomology (TopCat.toSSet.obj X) n :=
  (freeSingularHomologyIso X n).toLinearEquiv.dualMap.toLinearMap

theorem rationalCohomologyDual_cup (X : TopCat.{0}) (p q r : ℕ) (h : p+q=r) (a : rationalCohomology X p)
    (b : rationalCohomology X q) :
    rationalCohomologyDual X r (rationalCupProduct X p q r h a b) =
      simplicialClassCupAt h (rationalCohomologyDual X p a) (rationalCohomologyDual X q b) := by
  obtain ⟨φ,rfl⟩ := rationalCohomologyClass_surjective X p a
  obtain ⟨ψ,rfl⟩ := rationalCohomologyClass_surjective X q b
  let S := TopCat.toSSet.obj X
  let α := simplicialCochainValues S p φ.1
  let β := simplicialCochainValues S q ψ.1
  change _ = simplicialClassCupAt h ((freeSingularHomologyIso X p).toLinearEquiv.dualMap
    (rationalCohomologyClass X p φ)) ((freeSingularHomologyIso X q).toLinearEquiv.dualMap
    (rationalCohomologyClass X q ψ))
  change (freeSingularHomologyIso X r).toLinearEquiv.dualMap _ = _
  rw [rationalCupProduct_classes]
  simp only [←simplicialFreeCohomologyClass_of_rationalCocycle]
  change simplicialFreeCohomologyClass (simplicialCochainValues S r (rationalCupCocyclesAt X p q r h φ ψ).1) =
    simplicialClassCupAt h (simplicialFreeCohomologyClass α) (simplicialFreeCohomologyClass β)
  rw [simplicialClassCupAt_classes _ _ _ (rationalCocycle_values_closed X _ φ) (rationalCocycle_values_closed X _ ψ)]
  congr 1
  change simplicialCochainValues S r (simplicialCochainOfValues S r _) = _
  rw [simplicialCochainValues_ofValues]
  rfl

theorem rationalCohomologyDual_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (a : rationalCohomology Y n) :
    rationalCohomologyDual X n (rationalCohomologyMap f n a) =
      simplicialClassPullback (TopCat.toSSet.map f) n (rationalCohomologyDual Y n a) := by
  refine LinearMap.ext fun z => ?_
  rw [PontryaginDef.simplicialClassPullback_apply_homology]
  change a (rationalHomologyMap f n ((freeSingularHomologyIso X n).hom z)) =
    a ((freeSingularHomologyIso Y n).hom (homologyMap (freeSimplicialComplexMap (TopCat.toSSet.map f)) n z))
  exact congrArg a (ConcreteCategory.congr_hom (freeSingularHomologyIso_natural f n) z).symm

def IsIntegerClass (X : TopCat.{0}) (n : ℕ) (α : rationalCohomology X n) : Prop :=
  ∃ (κ : Type) (U : κ → Set X), (∀ i, IsOpen (U i)) ∧ (univ : Set X)⊆⋃ i,U i ∧
    ∃ φ : simplicialCochains (smallSingularSubcomplex X U : SSet.{0}) n, simplicialCoboundary φ=0 ∧
      (∀ s, ∃ a : ℤ, (a:ℚ)=φ s) ∧
      simplicialClassPullback (smallSingularSubcomplex X U).ι n (rationalCohomologyDual X n α) =
        simplicialFreeCohomologyClass φ

theorem IsIntegerClass.pullback {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} {α : rationalCohomology Y n}
    (h : IsIntegerClass Y n α) : IsIntegerClass X n (rationalCohomologyMap f n α) := by
  obtain ⟨κ,U,hU,hc,φ,hφ,hi,he⟩ := h
  let V := fun i => f ⁻¹' U i
  let g := smallSingularSubcomplex_map f V U fun i => ⟨i,Set.image_preimage_subset _ _⟩
  refine ⟨κ,V,fun i => (hU i).preimage f.hom.continuous,fun x _ => ?_,cochainPullback g φ,
    cochainPullback_cocycle g φ hφ,fun s => hi _,?_⟩
  · obtain ⟨i,hx⟩ := Set.mem_iUnion.mp (hc (mem_univ (f x)))
    exact Set.mem_iUnion.mpr ⟨i,hx⟩
  · rw [rationalCohomologyDual_pullback,simplicialClassPullback_comp,
      ←smallSingularSubcomplex_map_comp_ι f V U,←simplicialClassPullback_comp,he,
      simplicialClassPullback_classes _ _ hφ]

theorem IsIntegerClass.cup {X : TopCat.{0}} {p q r : ℕ} (h : p+q=r) {α : rationalCohomology X p}
    {β : rationalCohomology X q} (ha : IsIntegerClass X p α) (hb : IsIntegerClass X q β) :
    IsIntegerClass X r (rationalCupProduct X p q r h α β) := by
  obtain ⟨κ,U,hU,hc,φ,hφ,hi,he⟩ := ha
  obtain ⟨κ',V,hV,hc',ψ,hψ,hj,he'⟩ := hb
  let W := fun i : κ×κ' => U i.1∩V i.2
  let g := smallSingularSubcomplex_map (𝟙 X) W U fun i => ⟨i.1,by
    rintro x ⟨y,hy,rfl⟩
    exact hy.1⟩
  let g' := smallSingularSubcomplex_map (𝟙 X) W V fun i => ⟨i.2,by
    rintro x ⟨y,hy,rfl⟩
    exact hy.2⟩
  have hg : g≫(smallSingularSubcomplex X U).ι=(smallSingularSubcomplex X W).ι := by
    refine (smallSingularSubcomplex_map_comp_ι _ _ _ _).trans ?_
    rw [CategoryTheory.Functor.map_id,Category.comp_id]
  have hg' : g'≫(smallSingularSubcomplex X V).ι=(smallSingularSubcomplex X W).ι := by
    refine (smallSingularSubcomplex_map_comp_ι _ _ _ _).trans ?_
    rw [CategoryTheory.Functor.map_id,Category.comp_id]
  have hφ' := cochainPullback_cocycle g φ hφ
  have hψ' := cochainPullback_cocycle g' ψ hψ
  refine ⟨κ×κ',W,fun i => (hU i.1).inter (hV i.2),fun x _ => ?_,
    simplicialCupAt h (cochainPullback g φ) (cochainPullback g' ψ),
    simplicialCupAt_cocycle h _ _ hφ' hψ',fun s => ?_,?_⟩
  · obtain ⟨i,hx⟩ := Set.mem_iUnion.mp (hc (mem_univ x))
    obtain ⟨j,hx'⟩ := Set.mem_iUnion.mp (hc' (mem_univ x))
    exact Set.mem_iUnion.mpr ⟨(i,j),hx,hx'⟩
  · obtain ⟨a,ha⟩ := hi (g.app _ (simplexRestriction _ 0 p r (by omega) s))
    obtain ⟨b,hb⟩ := hj (g'.app _ (simplexRestriction _ p q r (by omega) s))
    exact ⟨a*b,(Int.cast_mul a b).trans (congrArg₂ (·*·) ha hb)⟩
  · have h₁ : simplicialClassPullback (smallSingularSubcomplex X W).ι p (rationalCohomologyDual X p α) =
        simplicialFreeCohomologyClass (cochainPullback g φ) := by
      rw [←hg,←simplicialClassPullback_comp,he,simplicialClassPullback_classes _ _ hφ]
    have h₂ : simplicialClassPullback (smallSingularSubcomplex X W).ι q (rationalCohomologyDual X q β) =
        simplicialFreeCohomologyClass (cochainPullback g' ψ) := by
      rw [←hg',←simplicialClassPullback_comp,he',simplicialClassPullback_classes _ _ hψ]
    rw [rationalCohomologyDual_cup,simplicialClassPullback_cup,h₁,h₂,simplicialClassCupAt_classes _ _ _ hφ' hψ']

theorem isIntegerClass_unit (X : TopCat.{0}) : IsIntegerClass X 0 (rationalCohomologyUnit X) := by
  let U := fun _ : PUnit.{1} => (univ : Set X)
  refine ⟨PUnit,U,fun _ => isOpen_univ,fun x _ => Set.mem_iUnion.mpr ⟨⟨⟩,mem_univ x⟩,
    simplicialUnitCochain _,simplicialUnitCochain_closed _,fun _ => ⟨1,Int.cast_one⟩,?_⟩
  have h : rationalCohomologyDual X 0 (rationalCohomologyUnit X) =
      simplicialFreeCohomologyClass (simplicialUnitCochain (TopCat.toSSet.obj X)) := by
    change (freeSingularHomologyIso X 0).toLinearEquiv.dualMap (rationalCohomologyUnit X) = _
    unfold rationalCohomologyUnit
    rw [←simplicialFreeCohomologyClass_of_rationalCocycle]
    change simplicialFreeCohomologyClass (simplicialCochainValues (TopCat.toSSet.obj X) 0
      (simplicialCochainOfValues _ 0 (fun _ => 1))) = _
    rw [simplicialCochainValues_ofValues]
    rfl
  rw [h,simplicialClassPullback_classes _ _ (simplicialUnitCochain_closed _)]
  rfl

theorem IsIntegerClass.integral {X : TopCat.{0}} {n : ℕ} {α : rationalCohomology X (n+1)}
    (h : IsIntegerClass X (n+1) α) (a : integralHomology X (n+1)) :
    ∃ m : ℤ, (m:ℚ)=α (integralToRationalHomology X (n+1) a) := by
  obtain ⟨κ,U,hU,hc,φ,hφ,hi,he⟩ := h
  let A : CircleAtlas X PUnit.{1} :=
    { base := fun _ => univ
      open_base := fun _ => isOpen_univ
      cover := fun x _ => Set.mem_iUnion.mpr ⟨⟨⟩,mem_univ x⟩
      transition := fun _ _ => ContinuousMap.const _ 0
      transition_self := fun _ _ => rfl
      transition_trans := fun _ _ _ _ _ _ _ => (add_zero 0).symm }
  let C : A.OpenCover κ :=
    { sets := U
      open_sets := hU
      cover := hc
      chart := fun _ => ⟨⟩
      chart_mem := fun _ _ _ => subset_univ _ }
  obtain ⟨z,hz,hz'⟩ := C.integralFreeCycleLift n a
  let w := integerFreeCycleToRational n z hz
  have hv := congrArg (fun c : simplicialFreeCohomology (C.small : SSet.{0}) (n+1) => c (chainClass _ (n+1) w)) he
  obtain ⟨m,hm⟩ := simplicialFreeEval_integer φ hi z
  exact ⟨m,hm.trans (((congrArg α hz').trans
    ((PontryaginDef.simplicialClassPullback_apply_homology (smallSingularSubcomplex X U).ι (n+1)
      (rationalCohomologyDual X (n+1) α) (chainClass _ (n+1) w)).symm.trans
      (hv.trans (simplicialFreeCohomologyClass_eval φ hφ w)))).symm)⟩

end Novikov
