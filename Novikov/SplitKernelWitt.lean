module

public import Novikov.KKSplitWitt
public import Novikov.LTheoryAlgebra

@[expose] public section

noncomputable section

namespace Novikov.LTheory

open SplitWitt

section NonUnital

variable {A D : Type*}
  [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]
  (f : A →⋆ₙₐ[ℂ] D) (s : D →⋆ₙₐ[ℂ] A)

def reducedSplitKernelMap : ReducedRationalWitt (nonUnitalKernel f) →+
    (reducedRationalWittMap f).ker where
  toFun x := ⟨reducedRationalWittMap (nonUnitalKernelInclusion f) x,
    nonUnital_kernel_image_zero f x⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def reducedSplitKernelEquiv (hs : f.comp s = NonUnitalStarAlgHom.id ℂ D) :
    ReducedRationalWitt (nonUnitalKernel f) ≃+ (reducedRationalWittMap f).ker :=
  AddEquiv.ofBijective (reducedSplitKernelMap f) (by
    constructor
    · intro x y h
      exact reduced_split_kernel_injective f s hs (congrArg Subtype.val h)
    · have hf (d : D) : f (s d) = d := DFunLike.congr_fun hs d
      intro x
      obtain ⟨y, hy⟩ := (nonUnital_rational_kernel_exact f (fun d => ⟨s d,hf d⟩) x.val).mp x.property
      exact ⟨y, Subtype.ext hy⟩)

@[simp] theorem reducedSplitKernelEquiv_apply_val (hs : f.comp s = NonUnitalStarAlgHom.id ℂ D)
    (x : ReducedRationalWitt (nonUnitalKernel f)) :
    (reducedSplitKernelEquiv f s hs x).val = reducedRationalWittMap (nonUnitalKernelInclusion f) x := rfl

end NonUnital

section Unital

variable {R S : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
  [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S]

def unitizationEval (R : Type*) [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] :
    Unitization ℂ R →⋆ₐ[ℂ] R := Unitization.starLift (NonUnitalStarAlgHom.id ℂ R)

theorem unitizationReducedEquiv_apply (x : ReducedRationalWitt R) :
    unitizationReducedEquiv R x = RationalWitt.map (NonUnitalStarRingHom.ofClass (unitizationEval R)) x.val := by
  change RationalWitt.map (firstStar R ℂ)
    (RationalWitt.map (unitizationProductEquiv R).toNonUnitalStarRingHom x.val) = _
  rw [← LinearMap.comp_apply, ← RationalWitt.map_comp]
  rfl

theorem unitizationReducedEquiv_natural (f : R →⋆ₐ[ℂ] S) (x : ReducedRationalWitt R) :
    unitizationReducedEquiv S (reducedRationalWittMap f.toNonUnitalStarAlgHom x) =
      RationalWitt.map (NonUnitalStarRingHom.ofClass f) (unitizationReducedEquiv R x) := by
  simp only [unitizationReducedEquiv_apply]
  change RationalWitt.map (NonUnitalStarRingHom.ofClass (unitizationEval S))
    (RationalWitt.map (unitizationStarMap f.toNonUnitalStarAlgHom) x.val) = _
  rw [← LinearMap.comp_apply, ← RationalWitt.map_comp, ← LinearMap.comp_apply, ← RationalWitt.map_comp]
  congr 2
  apply NonUnitalStarRingHom.ext
  intro a
  change algebraMap ℂ S (unitizationStarMap f.toNonUnitalStarAlgHom a).fst +
    (unitizationStarMap f.toNonUnitalStarAlgHom a).snd = f (algebraMap ℂ R a.fst + a.snd)
  rw [map_add, AlgHomClass.commutes, unitizationMap_fst, unitizationMap_snd]
  rfl

variable (f : R →⋆ₐ[ℂ] S) (s : S →⋆ₐ[ℂ] R)

def kernelUnitalToNonUnitalEquiv : kernelAlgebra f ≃⋆ₐ[ℂ] nonUnitalKernel f.toNonUnitalStarAlgHom :=
  { Equiv.refl _ with
    map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl,
    map_smul' := fun _ _ => rfl, map_star' := fun _ => rfl }

def splitKernelWittMap : ReducedRationalWitt (kernelAlgebra f) →+
    (RationalWitt.map (NonUnitalStarRingHom.ofClass f)).ker where
  toFun x := ⟨RationalWitt.map (kernelUnitizationMap f) x.val, kernel_image_zero f x⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem splitKernelWittMap_value (x : ReducedRationalWitt (kernelAlgebra f)) :
    (splitKernelWittMap f x).val = unitizationReducedEquiv R
      (reducedRationalWittMap (nonUnitalKernelInclusion f.toNonUnitalStarAlgHom)
        (reducedRationalWittEquiv (kernelUnitalToNonUnitalEquiv f) x)) := by
  rw [unitizationReducedEquiv_apply, reducedRationalWittEquiv_apply, ← AddMonoidHom.comp_apply,
    ← reducedRationalWittMap_comp]
  change RationalWitt.map (kernelUnitizationMap f) x.val =
    RationalWitt.map (NonUnitalStarRingHom.ofClass (unitizationEval R))
      (RationalWitt.map (unitizationStarMap
        ((nonUnitalKernelInclusion f.toNonUnitalStarAlgHom).comp
          (NonUnitalStarAlgHom.ofClass (kernelUnitalToNonUnitalEquiv f)))) x.val)
  rw [← LinearMap.comp_apply, ← RationalWitt.map_comp]
  congr 2
  apply NonUnitalStarRingHom.ext
  intro a
  let g := (nonUnitalKernelInclusion f.toNonUnitalStarAlgHom).comp
    (NonUnitalStarAlgHom.ofClass (kernelUnitalToNonUnitalEquiv f))
  change kernelUnitizationMap f a = algebraMap ℂ R (unitizationStarMap g a).fst + (unitizationStarMap g a).snd
  rw [kernelUnitization_apply, unitizationMap_fst, unitizationMap_snd]
  rfl

def splitKernelWittEquiv (hs : f.comp s = StarAlgHom.id ℂ S) :
    ReducedRationalWitt (kernelAlgebra f) ≃+ (RationalWitt.map (NonUnitalStarRingHom.ofClass f)).ker :=
  AddEquiv.ofBijective (splitKernelWittMap f) (by
    have hs' : f.toNonUnitalStarAlgHom.comp s.toNonUnitalStarAlgHom = NonUnitalStarAlgHom.id ℂ S := by
      apply NonUnitalStarAlgHom.ext
      intro x
      exact DFunLike.congr_fun hs x
    let e := reducedRationalWittEquiv (kernelUnitalToNonUnitalEquiv f)
    constructor
    · intro x y h
      have he : (splitKernelWittMap f x).val = (splitKernelWittMap f y).val := congrArg Subtype.val h
      rw [splitKernelWittMap_value, splitKernelWittMap_value] at he
      exact e.injective (reduced_split_kernel_injective _ _ hs' ((unitizationReducedEquiv R).injective he))
    · intro x
      let y := (unitizationReducedEquiv R).symm x.val
      have hy : unitizationReducedEquiv R y = x.val := (unitizationReducedEquiv R).apply_symm_apply x.val
      have hz : reducedRationalWittMap f.toNonUnitalStarAlgHom y = 0 := by
        apply (unitizationReducedEquiv S).injective
        rw [unitizationReducedEquiv_natural, hy, LinearMap.mem_ker.mp x.property, map_zero]
      obtain ⟨z, hz'⟩ := (reducedSplitKernelEquiv _ _ hs').surjective ⟨y,hz⟩
      have he : reducedRationalWittMap (nonUnitalKernelInclusion f.toNonUnitalStarAlgHom) z = y :=
        congrArg Subtype.val hz'
      refine ⟨e.symm z, Subtype.ext ?_⟩
      rw [splitKernelWittMap_value]
      change unitizationReducedEquiv R (reducedRationalWittMap (nonUnitalKernelInclusion
        f.toNonUnitalStarAlgHom) (e (e.symm z))) = x.val
      rw [e.apply_symm_apply, he, hy])

@[simp] theorem splitKernelWittEquiv_apply_val (hs : f.comp s = StarAlgHom.id ℂ S)
    (x : ReducedRationalWitt (kernelAlgebra f)) :
    (splitKernelWittEquiv f s hs x).val = RationalWitt.map (kernelUnitizationMap f) x.val := rfl

omit [StarModule ℂ S] in
theorem kernelWittMap_natural {R' S' : Type*} [Ring R'] [StarRing R'] [Algebra ℂ R'] [StarModule ℂ R']
    [Ring S'] [StarRing S'] [Algebra ℂ S'] [StarModule ℂ S']
    (f' : R' →⋆ₐ[ℂ] S') (g : R →⋆ₐ[ℂ] R') (k : kernelAlgebra f →⋆ₙₐ[ℂ] kernelAlgebra f')
    (h : ∀ a : kernelAlgebra f, (k a).val = g a.val) (x : ReducedRationalWitt (kernelAlgebra f)) :
    RationalWitt.map (kernelUnitizationMap f') (reducedRationalWittMap k x).val =
      RationalWitt.map (NonUnitalStarRingHom.ofClass g) (RationalWitt.map (kernelUnitizationMap f) x.val) := by
  have hc : (kernelUnitizationMap f').comp (unitizationStarMap k) =
      (NonUnitalStarRingHom.ofClass g).comp (kernelUnitizationMap f) := by
    apply NonUnitalStarRingHom.ext
    intro a
    change kernelUnitizationMap f' (unitizationStarMap k a) = g (kernelUnitizationMap f a)
    rw [kernelUnitization_apply, kernelUnitization_apply, unitizationMap_fst, unitizationMap_snd,
      h, map_add, AlgHomClass.commutes]
  change RationalWitt.map (kernelUnitizationMap f') (RationalWitt.map (unitizationStarMap k) x.val) = _
  simpa only [RationalWitt.map_comp, LinearMap.comp_apply] using congrArg (fun t => RationalWitt.map t x.val) hc

end Unital

end Novikov.LTheory
