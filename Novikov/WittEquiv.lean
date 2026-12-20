module

public import Novikov.Witt
public import Mathlib.Algebra.Algebra.Unitization

@[expose] public section

noncomputable section

namespace Novikov

section Unital

variable {R S : Type*} [Ring R] [StarRing R] [Ring S] [StarRing S]

theorem RationalWitt.map_inverse (e : R ≃⋆+* S) (x : RationalWitt R) :
    RationalWitt.map e.symm.toNonUnitalStarRingHom
      (RationalWitt.map e.toNonUnitalStarRingHom x) = x := by
  have h : e.symm.toNonUnitalStarRingHom.comp e.toNonUnitalStarRingHom =
      NonUnitalStarRingHom.id R := by
    apply NonUnitalStarRingHom.ext
    exact e.symm_apply_apply
  rw [← LinearMap.comp_apply, ← RationalWitt.map_comp, h, RationalWitt.map_id, LinearMap.id_apply]

def rationalWittEquiv (e : R ≃⋆+* S) : RationalWitt R ≃+ RationalWitt S :=
  AddEquiv.ofBijective (RationalWitt.map e.toNonUnitalStarRingHom).toAddMonoidHom
    ⟨Function.LeftInverse.injective (RationalWitt.map_inverse e),
      fun b => ⟨RationalWitt.map e.symm.toNonUnitalStarRingHom b,
        RationalWitt.map_inverse e.symm b⟩⟩

end Unital

variable {A B : Type*}
  [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarModule ℂ A]
  [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarModule ℂ B]

def unitizationStarMap (f : A →⋆ₙₐ[ℂ] B) : Unitization ℂ A →⋆ₙ+* Unitization ℂ B :=
  NonUnitalStarRingHom.ofClass (Unitization.starMap f)

omit [StarModule ℂ A] in
theorem augmentation_unitizationStarMap (f : A →⋆ₙₐ[ℂ] B) :
    (augmentation B).comp (unitizationStarMap f) = augmentation A := by
  apply NonUnitalStarRingHom.ext
  intro x
  induction x using Unitization.ind with
  | inl_add_inr r a =>
    change (augmentation B) (Unitization.starMap f (Unitization.inl r + Unitization.inr a)) = _
    rw [map_add, Unitization.starMap_inl, Unitization.starMap_inr, Unitization.algebraMap_eq_inl]
    rfl

theorem unitizationStarMap_inverse (e : A ≃⋆ₐ[ℂ] B) :
    (unitizationStarMap (NonUnitalStarAlgHom.ofClass e.symm)).comp
      (unitizationStarMap (NonUnitalStarAlgHom.ofClass e)) =
        NonUnitalStarRingHom.id (Unitization ℂ A) := by
  apply NonUnitalStarRingHom.ext
  intro x
  induction x using Unitization.ind with
  | inl_add_inr r a =>
    change (Unitization.starMap (NonUnitalStarAlgHom.ofClass e.symm))
      (Unitization.starMap (NonUnitalStarAlgHom.ofClass e) (Unitization.inl r + Unitization.inr a)) =
        Unitization.inl r + Unitization.inr a
    simp [Unitization.algebraMap_eq_inl]

def reducedRationalWittMap (f : A →⋆ₙₐ[ℂ] B) :
    ReducedRationalWitt A →+ ReducedRationalWitt B where
  toFun x := ⟨RationalWitt.map (unitizationStarMap f) x.val, by
    apply LinearMap.mem_ker.mpr
    rw [← LinearMap.comp_apply, ← RationalWitt.map_comp, augmentation_unitizationStarMap]
    exact LinearMap.mem_ker.mp x.property⟩
  map_zero' := Subtype.ext (map_zero (RationalWitt.map (unitizationStarMap f)))
  map_add' a b := Subtype.ext (map_add (RationalWitt.map (unitizationStarMap f)) a.val b.val)

theorem reducedRationalWittMap_inverse (e : A ≃⋆ₐ[ℂ] B) (a : ReducedRationalWitt A) :
    reducedRationalWittMap (NonUnitalStarAlgHom.ofClass e.symm)
      (reducedRationalWittMap (NonUnitalStarAlgHom.ofClass e) a) = a := by
  apply Subtype.ext
  change RationalWitt.map (unitizationStarMap (NonUnitalStarAlgHom.ofClass e.symm))
    (RationalWitt.map (unitizationStarMap (NonUnitalStarAlgHom.ofClass e)) a.val) = a.val
  rw [← LinearMap.comp_apply, ← RationalWitt.map_comp, unitizationStarMap_inverse,
    RationalWitt.map_id, LinearMap.id_apply]

def reducedRationalWittEquiv (e : A ≃⋆ₐ[ℂ] B) :
    ReducedRationalWitt A ≃+ ReducedRationalWitt B :=
  AddEquiv.ofBijective (reducedRationalWittMap (NonUnitalStarAlgHom.ofClass e))
    ⟨Function.LeftInverse.injective (reducedRationalWittMap_inverse e),
      fun b => ⟨reducedRationalWittMap (NonUnitalStarAlgHom.ofClass e.symm) b,
        reducedRationalWittMap_inverse e.symm b⟩⟩

variable {D : Type*}
  [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]

omit [StarModule ℂ A] in
theorem unitizationStarMap_comp (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] D) :
    unitizationStarMap (g.comp f) = (unitizationStarMap g).comp (unitizationStarMap f) := by
  apply NonUnitalStarRingHom.ext
  intro x
  exact congrArg (fun h : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ D => h x)
    (Unitization.starMap_comp (φ := f) (ψ := g))

theorem reducedRationalWittMap_comp (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] D) :
    reducedRationalWittMap (g.comp f) = (reducedRationalWittMap g).comp (reducedRationalWittMap f) := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change RationalWitt.map (unitizationStarMap (g.comp f)) x.val =
    RationalWitt.map (unitizationStarMap g) (RationalWitt.map (unitizationStarMap f) x.val)
  rw [unitizationStarMap_comp, RationalWitt.map_comp, LinearMap.comp_apply]

@[simp] theorem reducedRationalWittEquiv_apply (e : A ≃⋆ₐ[ℂ] B) (x : ReducedRationalWitt A) :
    reducedRationalWittEquiv e x = reducedRationalWittMap (NonUnitalStarAlgHom.ofClass e) x := rfl

theorem reducedWittMap_val_eq {f g : A →⋆ₙₐ[ℂ] B}
    (h : reducedRationalWittMap f=reducedRationalWittMap g) (x : ReducedRationalWitt A) :
    RationalWitt.map (unitizationStarMap f) x.val=RationalWitt.map (unitizationStarMap g) x.val :=
  congrArg (fun t : ReducedRationalWitt A →+ ReducedRationalWitt B => (t x).val) h

theorem reducedWittMap_eq_of_unitization_map_eq {f g : A →⋆ₙₐ[ℂ] B}
    (h : RationalWitt.map (unitizationStarMap f)=RationalWitt.map (unitizationStarMap g)) :
    reducedRationalWittMap f=reducedRationalWittMap g := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun h x.val

end Novikov
