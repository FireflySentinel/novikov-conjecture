module

public import Novikov.LFormationSplitKernel
public import Novikov.LFormationMatrixEquivalence
public import Novikov.LFormationMatrixProductClass
public import Novikov.ReducedWittContinuity
public import Novikov.BanachPeriodicityAll
public import Novikov.SplitKernelWitt

@[expose] public section

noncomputable section

namespace Novikov

open LTheory ProjectiveLFunctor

section Algebra

variable {A D : Type}
  [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]

set_option backward.isDefEq.respectTransparency false in
theorem formationReducedMap_val (f : A →⋆ₙₐ[ℂ] D) (n : ℤ) (x : ReducedProjectiveRationalL A n) :
    (reducedProjectiveRationalLMap f n x).val=rationalRingLMap (unitizationStarMap f) n x.val := by
  change rationalProjectiveRingLMap (Unitization.starMap f).toRingHom (map_star (Unitization.starMap f)) n x.val=_
  exact (DFunLike.congr_fun (rationalRingLMap_of_unital (Unitization.starMap f).toRingHom (map_star (Unitization.starMap f)) n) x.val).symm

theorem formationUnitization_split (f : A →⋆ₙₐ[ℂ] D) (s : D →⋆ₙₐ[ℂ] A)
    (hs : f.comp s=NonUnitalStarAlgHom.id ℂ D) :
    (Unitization.starMap f).comp (Unitization.starMap s)=StarAlgHom.id ℂ (Unitization ℂ D) := by
  rw [← Unitization.starMap_comp,hs,Unitization.starMap_id]

end Algebra

section FormationExactness

variable {A D : Type}
  [NonUnitalNormedRing A] [StarRing A] [NormedSpace ℂ A] [CompleteSpace A] [ContinuousStar A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]

set_option backward.isDefEq.respectTransparency false in
theorem unitizationMatrixFormation_mul {κ : Type} [Fintype κ]
    (a b : MatrixHyperbolicUnitary (Unitization ℂ A) κ) :
    freeMatrixFormation (a.mul b)=freeMatrixFormation a+freeMatrixFormation b :=
  freeMatrixFormation_mul_of_starEquiv ((banachUnitizationEquiv (A:=A)).symm) freeMatrixFormation_mul a b

set_option backward.isDefEq.respectTransparency false in
theorem reducedFormation_kernel_exact_one (f : A →⋆ₙₐ[ℂ] D) (s : D →⋆ₙₐ[ℂ] A)
    (hs : f.comp s=NonUnitalStarAlgHom.id ℂ D) (x : ReducedProjectiveRationalL A 1) :
    reducedProjectiveRationalLMap f 1 x=0 ↔
      ∃ y : ReducedProjectiveRationalL (nonUnitalKernel f) 1,
        reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) 1 y=x := by
  constructor
  · intro hx
    have hx' : rationalRingLMap (unitizationStarMap f) 1 x.val=0 :=
      (formationReducedMap_val f 1 x).symm.trans (congrArg Subtype.val hx)
    obtain ⟨y,hy⟩ := (formationRationalKernel_exact_one (Unitization.starMap f) (Unitization.starMap s)
      (formationUnitization_split f s hs) (fun _ _ a b => unitizationMatrixFormation_mul a b) x.val).mp hx'
    refine ⟨reducedProjectiveRationalLMap (dropKernelScalar f) 1 y,?_⟩
    apply Subtype.ext
    rw [formationReducedMap_val,formationReducedMap_val,← LinearMap.comp_apply,← rationalRingLMap_comp,
      ← unitizationStarMap_comp,unitizationKernel_factor]
    exact hy
  · rintro ⟨y,rfl⟩
    apply Subtype.ext
    have h : f.comp (nonUnitalKernelInclusion f)=0 := by ext a; exact a.property
    rw [formationReducedMap_val,formationReducedMap_val,← LinearMap.comp_apply,← rationalRingLMap_comp,
      ← unitizationStarMap_comp,h]
    have hm : unitizationStarMap (0 : nonUnitalKernel f →⋆ₙₐ[ℂ] D)=
        (scalarSection D).comp (augmentation (nonUnitalKernel f)) := by
      apply NonUnitalStarRingHom.ext
      intro u
      apply Unitization.ext
      · exact SplitWitt.unitizationMap_fst _ u
      · exact SplitWitt.unitizationMap_snd _ u
    have haug : rationalRingLMap (augmentation (nonUnitalKernel f)) 1=projectiveAugmentationMap (nonUnitalKernel f) 1 :=
      rationalRingLMap_of_unital (Unitization.fstHom ℂ (nonUnitalKernel f)).toRingHom Unitization.fst_star 1
    have hz : rationalRingLMap (augmentation (nonUnitalKernel f)) 1 y.val=0 :=
      (DFunLike.congr_fun haug y.val).trans y.property
    rw [hm,rationalRingLMap_comp,LinearMap.comp_apply,hz,map_zero]
    rfl

theorem reducedFormation_kernel_exact_odd (f : A →⋆ₙₐ[ℂ] D) (s : D →⋆ₙₐ[ℂ] A)
    (hs : f.comp s=NonUnitalStarAlgHom.id ℂ D) (k : ℤ)
    (x : ReducedProjectiveRationalL A (1+2*k)) :
    reducedProjectiveRationalLMap f (1+2*k) x=0 ↔
      ∃ y : ReducedProjectiveRationalL (nonUnitalKernel f) (1+2*k),
        reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) (1+2*k) y=x := by
  obtain ⟨a,rfl⟩ := (Banach.reducedComplexProjectiveLOddEquiv A k).surjective x
  rw [Banach.reducedComplexProjectiveLOddEquiv_natural,
    ← (Banach.reducedComplexProjectiveLOddEquiv D k).map_zero,
    (Banach.reducedComplexProjectiveLOddEquiv D k).injective.eq_iff,reducedFormation_kernel_exact_one f s hs]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨Banach.reducedComplexProjectiveLOddEquiv (nonUnitalKernel f) k b,by
      rw [Banach.reducedComplexProjectiveLOddEquiv_natural,hb]⟩
  · rintro ⟨b,hb⟩
    obtain ⟨z,rfl⟩ := (Banach.reducedComplexProjectiveLOddEquiv (nonUnitalKernel f) k).surjective b
    rw [Banach.reducedComplexProjectiveLOddEquiv_natural] at hb
    exact ⟨z,(Banach.reducedComplexProjectiveLOddEquiv A k).injective hb⟩

end FormationExactness

section FullExactness

variable {A D : Type} [NonUnitalNormedRing A] [StarRing A] [NormedSpace ℂ A] [CompleteSpace A] [ContinuousStar A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]

theorem reducedProjectiveL_split_kernel_exact
    (f : A →⋆ₙₐ[ℂ] D) (s : D →⋆ₙₐ[ℂ] A)
    (hs : f.comp s=NonUnitalStarAlgHom.id ℂ D) (n : ℤ)
    (x : ReducedProjectiveRationalL A n) :
    reducedProjectiveRationalLMap f n x=0 ↔
      ∃ y : ReducedProjectiveRationalL (nonUnitalKernel f) n,
        reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) n y=x := by
  have hh : Function.Surjective f := fun z => ⟨s z,DFunLike.congr_fun hs z⟩
  by_cases h : n%2=0
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, n=2*k := ⟨n/2,by omega⟩
    exact Banach.reducedProjectiveRationalL_even_kernel_exact f hh k x
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, n=1+2*k := ⟨n/2,by omega⟩
    exact reducedFormation_kernel_exact_odd f s hs k x

end FullExactness

end Novikov
