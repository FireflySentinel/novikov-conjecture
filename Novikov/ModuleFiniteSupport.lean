module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Classical

namespace Novikov

universe u

variable {R : Type u} [Ring R]

def moduleFreeSplit (P : ModuleCat.{u} R) [Projective P] : P →ₗ[R] P →₀ R :=
  (Module.projective_def.mp (inferInstance : Module.Projective R P)).choose

theorem moduleFreeSplit_retract (P : ModuleCat.{u} R) [Projective P] (x : P) :
    Finsupp.linearCombination R id (moduleFreeSplit P x)=x :=
  (Module.projective_def.mp (inferInstance : Module.Projective R P)).choose_spec x

abbrev moduleProjectiveComplement (P : ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R (LinearMap.ker (Finsupp.linearCombination R (id : P→P)))

def moduleProjectiveComplementRetract (P : ModuleCat.{u} R) [Projective P] :
    Retract (moduleProjectiveComplement P) (ModuleCat.of R (P→₀R)) where
  i := ModuleCat.ofHom (LinearMap.ker _).subtype
  r := ModuleCat.ofHom ((LinearMap.id - (moduleFreeSplit P).comp (Finsupp.linearCombination R id)).codRestrict _ (by
    intro x
    change Finsupp.linearCombination R id (x-moduleFreeSplit P (Finsupp.linearCombination R id x))=0
    rw [map_sub,moduleFreeSplit_retract,sub_self]))
  retract := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change x.val-moduleFreeSplit P (Finsupp.linearCombination R id x.val)=x.val
    rw [show Finsupp.linearCombination R id x.val=0 from x.property,map_zero,sub_zero]

theorem moduleProjectiveComplement_projective (P : ModuleCat.{u} R) [Projective P] :
    Projective (moduleProjectiveComplement P) := by
  let _ : Projective (ModuleCat.of R (P→₀R)) := ModuleCat.projective_of_free (M:=ModuleCat.of R (P→₀R)) (Finsupp.basisSingleOne (ι:=P) (R:=R))
  exact (moduleProjectiveComplementRetract P).projective

def moduleFreeSplitEquiv (P : ModuleCat.{u} R) [Projective P] :
    (P × moduleProjectiveComplement P) ≃ₗ[R] (P →₀ R) where
  toLinearMap := (moduleFreeSplit P).coprod (LinearMap.ker (Finsupp.linearCombination R (id:P→P))).subtype
  invFun x := ⟨Finsupp.linearCombination R id x,(moduleProjectiveComplementRetract P).r x⟩
  left_inv x := by
    obtain ⟨x,y⟩ := x
    apply Prod.ext
    · change Finsupp.linearCombination R id (moduleFreeSplit P x + y.val)=x
      rw [map_add,moduleFreeSplit_retract,show Finsupp.linearCombination R id y.val=0 from y.property,add_zero]
    · apply Subtype.ext
      change (moduleFreeSplit P x + y.val) -
        moduleFreeSplit P (Finsupp.linearCombination R id (moduleFreeSplit P x + y.val)) = y.val
      rw [map_add,moduleFreeSplit_retract,show Finsupp.linearCombination R id y.val=0 from y.property,add_zero]
      abel
  right_inv x := by
    change moduleFreeSplit P (Finsupp.linearCombination R id x) +
      (x-moduleFreeSplit P (Finsupp.linearCombination R id x))=x
    abel

def moduleFreeSplitIso (P : ModuleCat.{u} R) [Projective P] :
    P ⊞ moduleProjectiveComplement P ≅ ModuleCat.of R (P→₀R) :=
  ModuleCat.biprodIsoProd _ _ ≪≫ (moduleFreeSplitEquiv P).toModuleIso

variable {I : Type u} (D : Finset I)

abbrev moduleFiniteCoordinates := ModuleCat.of R (Finsupp.supported R R (D:Set I))
abbrev moduleOtherCoordinates := ModuleCat.of R (Finsupp.supported R R (D:Set I)ᶜ)

def moduleFiniteCoordinateInclusion : moduleFiniteCoordinates (R:=R) D ⟶ ModuleCat.of R (I→₀R) :=
  ModuleCat.ofHom (Finsupp.supported R R (D:Set I)).subtype

def moduleOtherCoordinateInclusion : moduleOtherCoordinates (R:=R) D ⟶ ModuleCat.of R (I→₀R) :=
  ModuleCat.ofHom (Finsupp.supported R R (D:Set I)ᶜ).subtype

def moduleFiniteCoordinateProj : ModuleCat.of R (I→₀R) ⟶ moduleFiniteCoordinates (R:=R) D :=
  ModuleCat.ofHom (Finsupp.restrictDom R R (D:Set I))

def moduleOtherCoordinateProj : ModuleCat.of R (I→₀R) ⟶ moduleOtherCoordinates (R:=R) D :=
  ModuleCat.ofHom (Finsupp.restrictDom R R (D:Set I)ᶜ)

theorem moduleFiniteCoordinateIncl_other :
    moduleFiniteCoordinateInclusion (R:=R) D ≫ moduleOtherCoordinateProj D=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  ext i
  change Finsupp.filter (·∈(D:Set I)ᶜ) x.val i=0
  by_cases hi : i∈(D:Set I)
  · exact Finsupp.filter_apply_neg _ _ (by simpa using hi)
  · rw [Finsupp.filter_apply_pos _ _ (by simpa using hi)]
    exact (Finsupp.mem_supported' R x.val).mp x.property i hi

theorem moduleOtherCoordinateIncl_proj :
    moduleOtherCoordinateInclusion (R:=R) D ≫ moduleOtherCoordinateProj D=𝟙 _ :=
  ModuleCat.hom_ext (Finsupp.restrictDom_comp_subtype _)

theorem moduleCoordinate_total :
    moduleFiniteCoordinateProj (R:=R) D ≫ moduleFiniteCoordinateInclusion D +
      moduleOtherCoordinateProj D ≫ moduleOtherCoordinateInclusion D=𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  ext i
  change (Finsupp.filter (·∈(D:Set I)) x+Finsupp.filter (·∈(D:Set I)ᶜ) x) i=x i
  simp

theorem moduleFiniteCoordinate_finite : Module.Finite R (moduleFiniteCoordinates (R:=R) D) :=
  Module.Finite.of_surjective (Finsupp.supportedEquivFinsupp (R:=R) (D:Set I)).symm.toLinearMap
    (Finsupp.supportedEquivFinsupp (R:=R) (D:Set I)).symm.surjective

theorem finiteModuleMap_supported (P : ModuleCat.{u} R) [Module.Finite R P]
    (a : P ⟶ ModuleCat.of R (I→₀R)) : ∃ D : Finset I, a ≫ moduleOtherCoordinateProj D=0 := by
  obtain ⟨n,x,hx⟩ := Module.Finite.exists_fin (R:=R) (M:=P)
  let D := Finset.univ.biUnion (fun j : Fin n => (a (x j)).support)
  refine ⟨D,?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  have hy : y∈Submodule.span R (Set.range x) := by rw [hx]; trivial
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    apply Subtype.ext
    ext k
    change Finsupp.filter (·∈(D:Set I)ᶜ) (a (x j)) k=0
    by_cases hk : k∈D
    · exact Finsupp.filter_apply_neg _ _ (by simpa using hk)
    · rw [Finsupp.filter_apply_pos _ _ (by simpa using hk)]
      apply Finsupp.notMem_support_iff.mp
      intro h
      exact hk (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,h⟩)
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add,hy,hz]
    simp
  | smul r y _ hy =>
    rw [map_smul,hy]
    simp

theorem moduleBiprod_finite (P Q : ModuleCat.{u} R) [Module.Finite R P] [Module.Finite R Q] :
    Module.Finite R (P ⊞ Q : ModuleCat.{u} R) := by
  let _ : Module.Finite R (ModuleCat.of R (P×Q)) := by change Module.Finite R (P×Q); infer_instance
  exact Module.Finite.equiv (ModuleCat.biprodIsoProd P Q).symm.toLinearEquiv

theorem moduleFinite_retract {P Q : ModuleCat.{u} R} (r : Retract P Q) [Module.Finite R Q] :
    Module.Finite R P :=
  Module.Finite.of_surjective r.r.hom (fun x=>⟨r.i x,ConcreteCategory.congr_hom r.retract x⟩)

theorem finiteModuleMaps_supported (P Q : ModuleCat.{u} R) [Module.Finite R P] [Module.Finite R Q]
    (a : P ⟶ ModuleCat.of R (I→₀R)) (b : Q ⟶ ModuleCat.of R (I→₀R)) :
    ∃ D : Finset I, a ≫ moduleOtherCoordinateProj D=0 ∧ b ≫ moduleOtherCoordinateProj D=0 := by
  let _ := moduleBiprod_finite P Q
  obtain ⟨D,hD⟩ := finiteModuleMap_supported (P ⊞ Q) (biprod.desc a b)
  refine ⟨D,?_,?_⟩
  · simpa only [← Category.assoc,biprod.inl_desc,comp_zero] using congrArg (fun z=> (biprod.inl : P ⟶ P ⊞ Q) ≫ z) hD
  · simpa only [← Category.assoc,biprod.inr_desc,comp_zero] using congrArg (fun z=> (biprod.inr : Q ⟶ P ⊞ Q) ≫ z) hD

end Novikov
