module

public import Novikov.KKFunctor
public import Novikov.KKSplitWitt
public import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.KK

namespace Novikov.KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  {I E Q : StarObj.{u} ℂ G} (i : I⟶E) (p : E⟶Q)

theorem crossedMap_range_eq_kernel
    (hi : Function.Injective (EquivHom.toHom i))
    (he : ∀ a, EquivHom.toHom p a=0 ↔ ∃ b, EquivHom.toHom i b=a) :
    Set.range (crossedMap i) = (LTheory.nonUnitalKernel (crossedMap p) : Set (representative E)) := by
  let : NonUnitalCStarAlgebra I.alg.carrier := coefficientCStar (I : Obj.{u} ℂ G)
  let : NonUnitalCStarAlgebra E.alg.carrier := coefficientCStar (E : Obj.{u} ℂ G)
  exact CrossedProduct.mapCoefficients_range_eq_ker (EquivHom.toHom p).toNonUnitalAlgHom
    (EquivHom.norm_le p) (EquivHom.equivariant p) (EquivHom.toHom i).toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_map (EquivHom.toHom i) hi) (EquivHom.equivariant i) he

theorem crossedMap_injective (hi : Function.Injective (EquivHom.toHom i)) :
    Function.Injective (crossedMap i) := by
  let : NonUnitalCStarAlgebra I.alg.carrier := coefficientCStar (I : Obj.{u} ℂ G)
  let : NonUnitalCStarAlgebra E.alg.carrier := coefficientCStar (E : Obj.{u} ℂ G)
  exact CrossedProduct.mapCoefficients_injective (EquivHom.toHom i).toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_map (EquivHom.toHom i) hi) (EquivHom.equivariant i)

def crossedKernelMap
    (hi : Function.Injective (EquivHom.toHom i))
    (he : ∀ a, EquivHom.toHom p a=0 ↔ ∃ b, EquivHom.toHom i b=a) :
    representative I →⋆ₙₐ[ℂ] LTheory.nonUnitalKernel (crossedMap p) where
  toFun a :=
    ⟨crossedMap i a, by
      change crossedMap i a ∈ (LTheory.nonUnitalKernel (crossedMap p) : Set _)
      rw [← crossedMap_range_eq_kernel i p hi he]
      exact Set.mem_range_self a⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  map_star' _ := Subtype.ext (map_star _ _)

def crossedKernelEquiv
    (hi : Function.Injective (EquivHom.toHom i))
    (he : ∀ a, EquivHom.toHom p a=0 ↔ ∃ b, EquivHom.toHom i b=a) :
    representative I ≃⋆ₐ[ℂ] LTheory.nonUnitalKernel (crossedMap p) :=
  StarAlgEquiv.ofBijective (crossedKernelMap i p hi he)
    ⟨fun a b h=>crossedMap_injective i hi (congrArg Subtype.val h),
      fun a=>by
        have h : a.val∈Set.range (crossedMap i) := (crossedMap_range_eq_kernel i p hi he).symm ▸ a.property
        obtain ⟨b,hb⟩ := h
        exact ⟨b,Subtype.ext hb⟩⟩

theorem F0_exact_middle
    (hi : Function.Injective (EquivHom.toHom i))
    (he : ∀ a, EquivHom.toHom p a=0 ↔ ∃ b, EquivHom.toHom i b=a)
    (hp : Function.Surjective (EquivHom.toHom p)) (x : ReducedRationalWitt (representative E)) :
    reducedRationalWittMap (crossedMap p) x=0 ↔ ∃ y,
      reducedRationalWittMap (crossedMap i) y=x := by
  let e := crossedKernelEquiv i p hi he
  have hcomp : (LTheory.nonUnitalKernelInclusion (crossedMap p)).comp e.toNonUnitalStarAlgHom = crossedMap i := rfl
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := (LTheory.nonUnital_rational_kernel_exact (crossedMap p)
      (crossedMap_surjective p hp) x).mp hx
    obtain ⟨y,rfl⟩ := (reducedRationalWittEquiv e).surjective z
    refine ⟨y,?_⟩
    change reducedRationalWittMap (LTheory.nonUnitalKernelInclusion (crossedMap p))
      (reducedRationalWittMap e.toNonUnitalStarAlgHom y)=x at hz
    rw [← AddMonoidHom.comp_apply,← reducedRationalWittMap_comp,hcomp] at hz
    exact hz
  · rintro ⟨y,rfl⟩
    have h : (crossedMap p).comp (crossedMap i) = 0 := by
      apply NonUnitalStarAlgHom.ext
      intro a
      apply CrossedProduct.ext
      intro g
      exact (he _).mpr ⟨a g,rfl⟩
    rw [← AddMonoidHom.comp_apply,← reducedRationalWittMap_comp,h,reducedRationalWittMap_zero]
    rfl

theorem crossedMap_split (s : Q⟶E) (hs : ∀ a, EquivHom.toHom p (EquivHom.toHom s a)=a) :
    (crossedMap p).comp (crossedMap s) = NonUnitalStarAlgHom.id ℂ (representative Q) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply CrossedProduct.ext
  intro g
  exact hs (a g)

theorem F0_split_map (s : Q⟶E) (hs : ∀ a, EquivHom.toHom p (EquivHom.toHom s a)=a) :
    (reducedRationalWittMap (crossedMap p)).comp (reducedRationalWittMap (crossedMap s)) =
      AddMonoidHom.id (ReducedRationalWitt (representative Q)) := by
  rw [← reducedRationalWittMap_comp,crossedMap_split p s hs,reducedRationalWittMap_id]

theorem F0_split_injective (s : Q⟶E)
    (hi : Function.Injective (EquivHom.toHom i))
    (he : ∀ a, EquivHom.toHom p a=0 ↔ ∃ b, EquivHom.toHom i b=a)
    (hs : ∀ a, EquivHom.toHom p (EquivHom.toHom s a)=a) :
    Function.Injective (reducedRationalWittMap (crossedMap i)) := by
  let e := crossedKernelEquiv i p hi he
  have hcomp : (LTheory.nonUnitalKernelInclusion (crossedMap p)).comp e.toNonUnitalStarAlgHom = crossedMap i := rfl
  rw [← hcomp,reducedRationalWittMap_comp]
  exact (LTheory.SplitWitt.reduced_split_kernel_injective (crossedMap p) (crossedMap s)
    (crossedMap_split p s hs)).comp (reducedRationalWittEquiv e).injective

section Retract

variable {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  (a : U→+V) (b : V→+W) (c : W→+V) (ha : Function.Injective a)
  (he : ∀ x, b x=0 ↔ ∃ y,a y=x) (hs : ∀ w,b (c w)=w)

def splitRetractAux (x : V) : U :=
  Classical.choose ((he (x-c (b x))).mp (by rw [map_sub,hs,sub_self]))

theorem splitRetractAux_spec (x : V) :
    a (splitRetractAux a b c he hs x)=x-c (b x) :=
  Classical.choose_spec ((he (x-c (b x))).mp (by rw [map_sub,hs,sub_self]))

def splitRetract : V→+U where
  toFun := splitRetractAux a b c he hs
  map_zero' := ha (by rw [splitRetractAux_spec,map_zero,map_zero,sub_zero,map_zero])
  map_add' x y := ha (by
    simp only [map_add,splitRetractAux_spec]
    abel)

theorem splitRetract_incl (x : U) :
    splitRetract a b c ha he hs (a x)=x := by
  apply ha
  change a (splitRetractAux a b c he hs (a x))=a x
  rw [splitRetractAux_spec,(he _).mpr ⟨x,rfl⟩,map_zero,sub_zero]

theorem splitRetract_section (w : W) :
    splitRetract a b c ha he hs (c w)=0 := by
  apply ha
  change a (splitRetractAux a b c he hs (c w))=a 0
  rw [splitRetractAux_spec,hs,sub_self,map_zero]

theorem splitRetract_decomposition (x : V) :
    a (splitRetract a b c ha he hs x)+c (b x)=x := by
  change a (splitRetractAux a b c he hs x)+c (b x)=x
  rw [splitRetractAux_spec,sub_add_cancel]

end Retract

theorem F0_splitExact : Bost.Criterion.SplitExact (F0 (G:=G)) := by
  intro I E Q i p s hi he hs
  let a := reducedRationalWittMap (crossedMap i)
  let b := reducedRationalWittMap (crossedMap p)
  let c := reducedRationalWittMap (crossedMap s)
  have ha := F0_split_injective i p s hi he hs
  have hp : Function.Surjective (EquivHom.toHom p) := fun x=>⟨EquivHom.toHom s x,hs x⟩
  have hE := F0_exact_middle i p hi he hp
  have hS (w : ReducedRationalWitt (representative Q)) : b (c w)=w := by
    exact DFunLike.congr_fun (F0_split_map p s hs) w
  let r := splitRetract a b c ha hE hS
  refine ⟨AddCommGrpCat.ofHom r,?_,?_,?_,?_⟩
  · ext x
    exact splitRetract_incl a b c ha hE hS x
  · ext x
    exact splitRetract_section a b c ha hE hS x
  · ext x
    exact (hE _).mpr ⟨x,rfl⟩
  · ext x
    exact splitRetract_decomposition a b c ha hE hS x

end Novikov.KK
