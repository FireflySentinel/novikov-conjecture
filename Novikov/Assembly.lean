module

public import NovikovDefinitions.ReducedProjectiveL

public import Novikov.TransportCategory
public import Novikov.InducedSpectrum
public import Novikov.SymmetricResolution
public import Novikov.SymmetricStrictification
public import Novikov.WittLComparison
public import Novikov.WittEquiv
public import Novikov.OrbitHomotopyColimit
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Category.Grp.Preadditive

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

universe v

section Rings

variable {R S : Type v} [Ring R] [StarRing R] [Ring S] [StarRing S]

def ringHomAsStar (f : R →+* S) (h : ∀ r : R, f (star r) = star (f r)) : R →⋆ₙ+* S :=
  { f.toNonUnitalRingHom with map_star' := h }

set_option backward.isDefEq.respectTransparency false in
theorem ringFunctor_hermitianProjective (f : R →+* S) (h : ∀ r : R, f (star r) = star (f r))
    {ι : Type} [Fintype ι] (a : HermitianFormData R ι) :
    (completedProjectiveFunctor (ringFunctor f)).obj (hermitianProjective a) =
      hermitianProjective (a.map (ringHomAsStar f h)) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem ringFunctor_hermitianPoincareComplex (f : R →+* S) (h : ∀ r : R, f (star r) = star (f r))
    {ι : Type} [Fintype ι] (a : HermitianFormData R ι) :
    (mapSymmetricPoincareComplex (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
      (fun g => h g) (hermitianPoincareComplex a)).equivalent (singleObjAdjointData S).matrixAdjointData
      (hermitianPoincareComplex (a.map (ringHomAsStar f h))) := by
  refine mapDegreeZeroPoincareComplex_equivalent (ringFunctor f) (singleObjAdjointData R)
    (singleObjAdjointData S) (fun g => h g) (eqToIso (ringFunctor_hermitianProjective f h a)) _ _ _ _ ?_
  have hh : ringFunctor_hermitianProjective f h a = rfl := Subsingleton.elim _ _
  rw [hh]
  change (singleObjAdjointData S).matrixAdjointData.projectiveAdjoint (𝟙 _) ≫
      mapProjectivePairing (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
        (fun g => h g) (hermitianDegreeZeroIso a).hom ≫ 𝟙 _ =
      (hermitianDegreeZeroIso (a.map (ringHomAsStar f h))).hom
  rw [AdditiveAdjoint.projectiveAdjoint_id,Category.id_comp,Category.comp_id]
  apply Karoubi.hom_ext
  rw [mapProjectivePairing_f]
  rfl

theorem wittToSymmetricL_natural (f : R →+* S) (h : ∀ r : R, f (star r) = star (f r)) :
    (projectiveRingLMap f h 0).comp (wittToSymmetricL (R := R)) =
      (wittToSymmetricL (R := S)).comp (Witt.map (ringHomAsStar f h)) := by
  apply Witt.hom_ext
  intro b
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Witt.map_of,wittToSymmetricL_of,wittToSymmetricL_of]
  change projectiveSymmetricLMap (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
    (fun g => h g) 0 (AdditiveAdjoint.symmetricLClass _ (hermitianPoincareComplex b.data)) =
      AdditiveAdjoint.symmetricLClass _ (hermitianPoincareComplex (b.data.map (ringHomAsStar f h)))
  exact (projectiveSymmetricLMap_class (ringFunctor f) (singleObjAdjointData R)
    (singleObjAdjointData S) (fun g => h g) (hermitianPoincareComplex b.data)).trans
      (AdditiveAdjoint.symmetricLClass_equivalent _ _ _ (ringFunctor_hermitianPoincareComplex f h b.data))

def rationalWittToSymmetricL (R : Type v) [Ring R] [StarRing R] :
    RationalWitt R →ₗ[ℤ] rationalProjectiveRingL R 0 :=
  TensorProduct.map LinearMap.id (wittToSymmetricL (R := R)).toIntLinearMap

theorem rationalWittToSymmetricL_natural (f : R →+* S) (h : ∀ r : R, f (star r) = star (f r)) :
    (rationalProjectiveRingLMap f h 0).comp (rationalWittToSymmetricL R) =
      (rationalWittToSymmetricL S).comp (RationalWitt.map (ringHomAsStar f h)) := by
  apply TensorProduct.ext'
  intro q x
  change q ⊗ₜ[ℤ] projectiveRingLMap f h 0 (wittToSymmetricL x) =
    q ⊗ₜ[ℤ] wittToSymmetricL (Witt.map (ringHomAsStar f h) x)
  exact congrArg (fun t => q ⊗ₜ[ℤ] t) (DFunLike.congr_fun (wittToSymmetricL_natural f h) x)

variable {T : Type v} [Ring T] [StarRing T]

theorem projectiveRingLMap_comp (f : R →+* S) (g : S →+* T)
    (hf : ∀ r : R, f (star r) = star (f r)) (hg : ∀ s : S, g (star s) = star (g s)) (n : ℤ) :
    projectiveRingLMap (g.comp f) (fun r => by change g (f (star r)) = star (g (f r)); rw [hf, hg]) n =
      (projectiveRingLMap g hg n).comp (projectiveRingLMap f hf n) := by
  exact projectiveSymmetricLMap_comp (singleObjAdjointData R) (ringFunctor f) (ringFunctor g)
    (singleObjAdjointData S) (singleObjAdjointData T) (fun r => hf r) (fun s => hg s) n

theorem rationalProjectiveRingLMap_comp (f : R →+* S) (g : S →+* T)
    (hf : ∀ r : R, f (star r) = star (f r)) (hg : ∀ s : S, g (star s) = star (g s)) (n : ℤ) :
    rationalProjectiveRingLMap (g.comp f) (fun r => by change g (f (star r)) = star (g (f r)); rw [hf, hg]) n =
      (rationalProjectiveRingLMap g hg n).comp (rationalProjectiveRingLMap f hf n) := by
  apply TensorProduct.ext'
  intro q x
  simp only [rationalProjectiveRingLMap]
  rw [projectiveRingLMap_comp f g hf hg n]
  rfl

theorem rationalProjectiveRingLMap_congr {f g : R →+* S} (e : f=g)
    (hf : ∀ r : R, f (star r) = star (f r)) (hg : ∀ r : R, g (star r) = star (g r)) (n : ℤ) :
    rationalProjectiveRingLMap f hf n = rationalProjectiveRingLMap g hg n := by
  subst g
  rfl

end Rings

section GroupCompletion

variable (G : Type*) [Group G]

def groupCompletionProjectiveLMap (n : ℤ) :
    rationalProjectiveRingL (MonoidAlgebra ℂ G) n →ₗ[ℤ] rationalProjectiveRingL (L1GroupAlgebra G) n :=
  rationalProjectiveRingLMap (groupRingCompletion G) (groupRingCompletion_involution G) n

end GroupCompletion

section Transport

variable {G S T A : Type*} [Group G] [MulAction G S] [MulAction G T] [NormedRing A] [NormedAlgebra ℂ A]
  [CompleteSpace A] [StarRing A] [CStarRing A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

abbrev TransportProjectiveL (n : ℤ) :=
  (transportAdjointData (S := S) α).matrixAdjointData.ProjectiveSymmetricL n

def transportLMap (f : S →[G] T) (n : ℤ) :
    TransportProjectiveL (S := S) α n →+ TransportProjectiveL (S := T) α n := by
  let F := TransportCategory.mapObjects (α := α) f
  letI : F.Additive := ⟨by intro X Y a b; exact Subtype.ext rfl⟩
  exact projectiveSymmetricLMap F (transportAdjointData (S := S) α)
    (transportAdjointData (S := T) α) (fun _ => Subtype.ext rfl) n

def isotropyLMap (s : TransportCategory.Obj α S) (n : ℤ) :
    RingProjectiveL (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype)) n →+
      TransportProjectiveL (S := S) α n := by
  let F := TransportCategory.isotropyFunctor s
  letI : F.Additive := ⟨by
    intro X Y f g
    exact congrArg End.asHom (map_add (TransportCategory.isotropyEndEquiv s) f g)⟩
  exact projectiveSymmetricLMap F (singleObjAdjointData _) (transportAdjointData (S := S) α)
    (fun f => congrArg End.asHom (map_star (TransportCategory.isotropyEndStarEquiv s) f)) n

theorem transportLMap_id (n : ℤ) :
    transportLMap α (MulActionHom.id G : S →[G] S) n =
      AddMonoidHom.id (TransportProjectiveL (S := S) α n) :=
  projectiveSymmetricLMap_id (transportAdjointData (S := S) α) n

variable {U : Type*} [MulAction G U]

theorem transportLMap_comp (f : S →[G] T) (g : T →[G] U) (n : ℤ) :
    transportLMap α (g.comp f) n = (transportLMap α g n).comp (transportLMap α f n) :=
  projectiveSymmetricLMap_comp (transportAdjointData (S := S) α)
    (TransportCategory.mapObjects (α := α) f) (TransportCategory.mapObjects (α := α) g)
    (transportAdjointData (S := T) α) (transportAdjointData (S := U) α)
    (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl) n

section Isotropy

variable [MulAction.IsPretransitive G S] (s : TransportCategory.Obj α S)

def isotropyRepresentativeIso (t : TransportCategory.Obj α S) : s ≅ t :=
  if he : t=s then eqToIso he.symm else
    let g := Classical.choose (MulAction.exists_smul_eq G s.point t.point)
    TransportCategory.groupArrowIso α g (Classical.choose_spec (MulAction.exists_smul_eq G s.point t.point))

theorem isotropyRepresentativeIso_self : isotropyRepresentativeIso α s s = Iso.refl s := by
  unfold isotropyRepresentativeIso
  rw [dite_eq_left rfl]
  rfl

theorem isotropyRepresentativeIso_unitary (t : TransportCategory.Obj α S) :
    TransportCategory.adjoint (isotropyRepresentativeIso α s t).hom =
      (isotropyRepresentativeIso α s t).inv := by
  unfold isotropyRepresentativeIso
  split_ifs with h
  · subst t
    exact TransportCategory.adjoint_id s
  · rfl

set_option backward.isDefEq.respectTransparency false in
def isotropyInverse :
    TransportCategory.Obj α S ⥤ SingleObj (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype)) where
  obj _ := SingleObj.star _
  map {t u} f := (TransportCategory.isotropyFunctor s).preimage
    ((isotropyRepresentativeIso α s t).hom ≫ f ≫ (isotropyRepresentativeIso α s u).inv)
  map_id t := by
    apply (TransportCategory.isotropyFunctor s).map_injective
    rw [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_id]
    change (isotropyRepresentativeIso α s t).hom ≫ 𝟙 t ≫ (isotropyRepresentativeIso α s t).inv = 𝟙 s
    simp
  map_comp {t u v} f g := by
    apply (TransportCategory.isotropyFunctor s).map_injective
    rw [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_preimage]
    change (isotropyRepresentativeIso α s t).hom ≫ (f ≫ g) ≫ (isotropyRepresentativeIso α s v).inv =
      ((isotropyRepresentativeIso α s t).hom ≫ f ≫ (isotropyRepresentativeIso α s u).inv) ≫
        ((isotropyRepresentativeIso α s u).hom ≫ g ≫ (isotropyRepresentativeIso α s v).inv)
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem isotropyInverse_map {t u : TransportCategory.Obj α S} (f : t ⟶ u) :
    (TransportCategory.isotropyFunctor s).map ((isotropyInverse α s).map f) =
      (isotropyRepresentativeIso α s t).hom ≫ f ≫ (isotropyRepresentativeIso α s u).inv :=
  (TransportCategory.isotropyFunctor s).map_preimage _

instance isotropyFunctor_additive : (TransportCategory.isotropyFunctor s).Additive :=
  ⟨by intro X Y f g; exact congrArg End.asHom (map_add (TransportCategory.isotropyEndEquiv s) f g)⟩

instance isotropyInverse_additive : (isotropyInverse α s).Additive where
  map_add {_ _} f g := by
    apply (TransportCategory.isotropyFunctor s).map_injective
    rw [isotropyInverse_map, Functor.map_add, isotropyInverse_map, isotropyInverse_map,
      CategoryTheory.Preadditive.add_comp, CategoryTheory.Preadditive.comp_add]
    rfl

omit [MulAction.IsPretransitive G S] in
theorem isotropyFunctor_adjoint {X Y : SingleObj (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype))}
    (f : X ⟶ Y) :
    (TransportCategory.isotropyFunctor s).map ((singleObjAdjointData
      (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype))).adj X Y f) =
      TransportCategory.adjoint ((TransportCategory.isotropyFunctor s).map f) :=
  congrArg End.asHom (map_star (TransportCategory.isotropyEndStarEquiv s) f)

theorem isotropyInverse_adjoint {t u : TransportCategory.Obj α S} (f : t ⟶ u) :
    (isotropyInverse α s).map (TransportCategory.adjoint f) =
      (singleObjAdjointData (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype))).adj
        ((isotropyInverse α s).obj t) ((isotropyInverse α s).obj u) ((isotropyInverse α s).map f) := by
  apply (TransportCategory.isotropyFunctor s).map_injective
  rw [isotropyInverse_map, isotropyFunctor_adjoint, isotropyInverse_map]
  change (isotropyRepresentativeIso α s u).hom ≫ TransportCategory.adjoint f ≫ (isotropyRepresentativeIso α s t).inv =
    TransportCategory.adjoint ((isotropyRepresentativeIso α s t).hom ≫ f ≫ (isotropyRepresentativeIso α s u).inv)
  rw [TransportCategory.adjoint_comp, TransportCategory.adjoint_comp, isotropyRepresentativeIso_unitary]
  rw [← isotropyRepresentativeIso_unitary α s u, TransportCategory.adjoint_adjoint]
  simp only [Category.assoc]

theorem isotropyInverse_comp :
    TransportCategory.isotropyFunctor s ⋙ isotropyInverse α s =
      𝟭 (SingleObj (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype))) := by
  fapply CategoryTheory.Functor.ext
  · intro X
    exact Subsingleton.elim _ _
  · intro X Y f
    cases X
    cases Y
    change (isotropyInverse α s).map ((TransportCategory.isotropyFunctor s).map f) =
      eqToHom (rfl : SingleObj.star _ = SingleObj.star _) ≫ f ≫ eqToHom (rfl : SingleObj.star _ = SingleObj.star _)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply (TransportCategory.isotropyFunctor s).map_injective
    rw [isotropyInverse_map]
    change (isotropyRepresentativeIso α s s).hom ≫ (TransportCategory.isotropyFunctor s).map f ≫
      (isotropyRepresentativeIso α s s).inv = (TransportCategory.isotropyFunctor s).map f
    rw [isotropyRepresentativeIso_self]
    simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp]
    exact Category.comp_id _

def isotropyCompInverseIso :
    isotropyInverse α s ⋙ TransportCategory.isotropyFunctor s ≅ 𝟭 (TransportCategory.Obj α S) :=
  NatIso.ofComponents (isotropyRepresentativeIso α s) (by
    intro t u f
    change (TransportCategory.isotropyFunctor s).map ((isotropyInverse α s).map f) ≫
      (isotropyRepresentativeIso α s u).hom = (isotropyRepresentativeIso α s t).hom ≫ f
    rw [isotropyInverse_map]
    change ((isotropyRepresentativeIso α s t).hom ≫ f ≫ (isotropyRepresentativeIso α s u).inv) ≫
      (isotropyRepresentativeIso α s u).hom = (isotropyRepresentativeIso α s t).hom ≫ f
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

def isotropyInverseLMap (n : ℤ) :
    TransportProjectiveL (S := S) α n →+
      RingProjectiveL (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype)) n :=
  projectiveSymmetricLMap (isotropyInverse α s) (transportAdjointData (S := S) α)
    (singleObjAdjointData _) (fun f => isotropyInverse_adjoint α s f) n

theorem isotropyLMap_leftInv (n : ℤ) :
    (isotropyInverseLMap α s n).comp (isotropyLMap α s n) =
      AddMonoidHom.id (RingProjectiveL (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype)) n) := by
  let F := TransportCategory.isotropyFunctor s
  let K := isotropyInverse α s
  let d := singleObjAdjointData (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype))
  let d' := transportAdjointData (S := S) α
  have hF : ∀ {X Y : SingleObj (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype))}
    (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f) :=
    fun f => isotropyFunctor_adjoint α s f
  have hK : ∀ {X Y : TransportCategory.Obj α S} (f : X ⟶ Y),
    K.map (d'.adj X Y f) = d.adj (K.obj X) (K.obj Y) (K.map f) :=
    fun f => isotropyInverse_adjoint α s f
  let : F.Additive := inferInstanceAs (TransportCategory.isotropyFunctor s).Additive
  let : K.Additive := inferInstanceAs (isotropyInverse α s).Additive
  have hc := projectiveSymmetricLMap_comp d F K d' d hF hK n
  have he := projectiveSymmetricLMap_congr d (isotropyInverse_comp α s) d
    (compAdjointCompatible d F K d' d hF hK) (idAdjointCompatible d) n
  exact hc.symm.trans (he.trans (projectiveSymmetricLMap_id d n))

theorem isotropyLMap_rightInv (n : ℤ) :
    (isotropyLMap α s n).comp (isotropyInverseLMap α s n) =
      AddMonoidHom.id (TransportProjectiveL (S := S) α n) := by
  let F := TransportCategory.isotropyFunctor s
  let K := isotropyInverse α s
  let d := singleObjAdjointData (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype))
  let d' := transportAdjointData (S := S) α
  have hF : ∀ {X Y : SingleObj (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype))}
    (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f) :=
    fun f => isotropyFunctor_adjoint α s f
  have hK : ∀ {X Y : TransportCategory.Obj α S} (f : X ⟶ Y),
    K.map (d'.adj X Y f) = d.adj (K.obj X) (K.obj Y) (K.map f) :=
    fun f => isotropyInverse_adjoint α s f
  let : F.Additive := inferInstanceAs (TransportCategory.isotropyFunctor s).Additive
  let : K.Additive := inferInstanceAs (isotropyInverse α s).Additive
  have hc := projectiveSymmetricLMap_comp d' K F d d' hK hF n
  have he := projectiveSymmetricLMap_unitaryNatIso (K⋙F) (𝟭 (TransportCategory.Obj α S))
    (isotropyCompInverseIso α s) d' d' (compAdjointCompatible d' K F d d' hK hF)
    (idAdjointCompatible d') (isotropyRepresentativeIso_unitary α s) n
  exact hc.symm.trans (he.trans (projectiveSymmetricLMap_id d' n))

def isotropyLGroupEquiv (n : ℤ) :
    RingProjectiveL (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype)) n ≃+
      TransportProjectiveL (S := S) α n where
  toFun := isotropyLMap α s n
  invFun := isotropyInverseLMap α s n
  map_add' := map_add _
  left_inv x := DFunLike.congr_fun (isotropyLMap_leftInv α s n) x
  right_inv x := DFunLike.congr_fun (isotropyLMap_rightInv α s n) x

def isotropyRationalLGroupEquiv (n : ℤ) :
    (ℚ ⊗[ℤ] RingProjectiveL (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype)) n) ≃ₗ[ℤ]
      (ℚ ⊗[ℤ] TransportProjectiveL (S := S) α n) :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (isotropyLGroupEquiv α s n).toIntLinearEquiv

end Isotropy

end Transport

section AlgebraicTransport

variable (G S : Type*) [Group G] [MulAction G S]

abbrev AlgebraicTransportProjectiveL (n : ℤ) :=
  (algebraicAdjointData G S).matrixAdjointData.ProjectiveSymmetricL n

def transportCompletionLMap (n : ℤ) :
    AlgebraicTransportProjectiveL G S n →+
      TransportProjectiveL (S := S) (AlgebraicTransport.trivialAction (G := G)) n := by
  let F := AlgebraicTransport.completion (G := G) (S := S)
  letI : F.Additive := ⟨by intro X Y f g; exact Subtype.ext (map_add (groupRingCompletion G) f.val g.val)⟩
  exact projectiveSymmetricLMap F (algebraicAdjointData G S)
    (transportAdjointData (S := S) (AlgebraicTransport.trivialAction (G := G)))
    (fun f => AlgebraicTransport.completion_adjoint f) n

def algebraicCompletionInverse (h : ∀ s : S, Finite (MulAction.stabilizer G s)) :
    TransportCategory.Obj (AlgebraicTransport.trivialAction (G := G)) S ⥤ AlgebraicTransport.Obj G S := by
  let F := AlgebraicTransport.completion (G := G) (S := S)
  letI : F.Full := AlgebraicTransport.completionFull h
  refine {
    obj := fun s => ⟨s.point⟩
    map := fun {s t} f => F.preimage (show F.obj (⟨s.point⟩ : AlgebraicTransport.Obj G S) ⟶
      F.obj (⟨t.point⟩ : AlgebraicTransport.Obj G S) from f)
    map_id := ?_
    map_comp := ?_ }
  · intro s
    apply F.map_injective
    rw [F.map_preimage,F.map_id]
    rfl
  · intro s t u f g
    apply F.map_injective
    rw [F.map_preimage,F.map_comp,F.map_preimage,F.map_preimage]
    rfl

theorem algebraicCompletionInverse_map (h : ∀ s : S, Finite (MulAction.stabilizer G s))
    {s t : TransportCategory.Obj (AlgebraicTransport.trivialAction (G := G)) S} (f : s ⟶ t) :
    (AlgebraicTransport.completion (G := G) (S := S)).map ((algebraicCompletionInverse G S h).map f) = f := by
  let F := AlgebraicTransport.completion (G := G) (S := S)
  let : F.Full := AlgebraicTransport.completionFull h
  exact F.map_preimage (show F.obj (⟨s.point⟩ : AlgebraicTransport.Obj G S) ⟶
    F.obj (⟨t.point⟩ : AlgebraicTransport.Obj G S) from f)

instance algebraicCompletionInverse_additive (h : ∀ s : S, Finite (MulAction.stabilizer G s)) :
    (algebraicCompletionInverse G S h).Additive where
  map_add {_ _} f g := by
    apply (AlgebraicTransport.completion (G := G) (S := S)).map_injective
    rw [algebraicCompletionInverse_map, Functor.map_add, algebraicCompletionInverse_map,
      algebraicCompletionInverse_map]
    rfl

theorem algebraicCompletionInverse_adjoint (h : ∀ s : S, Finite (MulAction.stabilizer G s))
    {s t : TransportCategory.Obj (AlgebraicTransport.trivialAction (G := G)) S} (f : s ⟶ t) :
    (algebraicCompletionInverse G S h).map (TransportCategory.adjoint f) =
      AlgebraicTransport.adjoint ((algebraicCompletionInverse G S h).map f) := by
  apply (AlgebraicTransport.completion (G := G) (S := S)).map_injective
  rw [algebraicCompletionInverse_map, AlgebraicTransport.completion_adjoint, algebraicCompletionInverse_map]
  rfl

theorem algebraicCompletion_inverse_comp (h : ∀ s : S, Finite (MulAction.stabilizer G s)) :
    AlgebraicTransport.completion (G := G) (S := S) ⋙ algebraicCompletionInverse G S h =
      𝟭 (AlgebraicTransport.Obj G S) := by
  fapply CategoryTheory.Functor.ext
  · intro X
    rfl
  intro X Y f
  change (algebraicCompletionInverse G S h).map (AlgebraicTransport.completion.map f) =
    eqToHom (rfl : X=X) ≫ f ≫ eqToHom (rfl : Y=Y)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply (AlgebraicTransport.completion (G := G) (S := S)).map_injective
  change (AlgebraicTransport.completion (G := G) (S := S)).map
    ((algebraicCompletionInverse G S h).map (AlgebraicTransport.completion.map f)) =
    AlgebraicTransport.completion.map f
  exact algebraicCompletionInverse_map G S h _

theorem algebraicCompletion_comp_inverse (h : ∀ s : S, Finite (MulAction.stabilizer G s)) :
    algebraicCompletionInverse G S h ⋙ AlgebraicTransport.completion (G := G) (S := S) =
      𝟭 (TransportCategory.Obj (AlgebraicTransport.trivialAction (G := G)) S) := by
  fapply CategoryTheory.Functor.ext
  · intro X
    rfl
  intro X Y f
  change (AlgebraicTransport.completion (G := G) (S := S)).map
    ((algebraicCompletionInverse G S h).map f) = eqToHom (rfl : X=X) ≫ f ≫ eqToHom (rfl : Y=Y)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact algebraicCompletionInverse_map G S h f

def transportCompletionInverseLMap (h : ∀ s : S, Finite (MulAction.stabilizer G s)) (n : ℤ) :
    TransportProjectiveL (S := S) (AlgebraicTransport.trivialAction (G := G)) n →+
      AlgebraicTransportProjectiveL G S n :=
  projectiveSymmetricLMap (algebraicCompletionInverse G S h)
    (transportAdjointData (S := S) (AlgebraicTransport.trivialAction (G := G)))
    (algebraicAdjointData G S) (fun f => algebraicCompletionInverse_adjoint G S h f) n

theorem transportCompletion_leftInv (h : ∀ s : S, Finite (MulAction.stabilizer G s)) (n : ℤ) :
    (transportCompletionInverseLMap G S h n).comp (transportCompletionLMap G S n) =
      AddMonoidHom.id (AlgebraicTransportProjectiveL G S n) := by
  let F := AlgebraicTransport.completion (G := G) (S := S)
  let K := algebraicCompletionInverse G S h
  let d := algebraicAdjointData G S
  let d' := transportAdjointData (S := S) (AlgebraicTransport.trivialAction (G := G))
  have hF : ∀ {X Y : AlgebraicTransport.Obj G S} (f : X ⟶ Y),
      F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f) :=
    fun f => AlgebraicTransport.completion_adjoint f
  have hK : ∀ {X Y : TransportCategory.Obj (AlgebraicTransport.trivialAction (G := G)) S} (f : X ⟶ Y),
      K.map (d'.adj X Y f) = d.adj (K.obj X) (K.obj Y) (K.map f) :=
    fun f => algebraicCompletionInverse_adjoint G S h f
  let : F.Additive := inferInstanceAs (AlgebraicTransport.completion (G := G) (S := S)).Additive
  let : K.Additive := inferInstanceAs (algebraicCompletionInverse G S h).Additive
  have hc := projectiveSymmetricLMap_comp d F K d' d hF hK n
  have he := projectiveSymmetricLMap_congr d (algebraicCompletion_inverse_comp G S h) d
    (compAdjointCompatible d F K d' d hF hK) (idAdjointCompatible d) n
  exact hc.symm.trans (he.trans (projectiveSymmetricLMap_id d n))

theorem transportCompletion_rightInv (h : ∀ s : S, Finite (MulAction.stabilizer G s)) (n : ℤ) :
    (transportCompletionLMap G S n).comp (transportCompletionInverseLMap G S h n) =
      AddMonoidHom.id (TransportProjectiveL (S := S) (AlgebraicTransport.trivialAction (G := G)) n) := by
  let F := AlgebraicTransport.completion (G := G) (S := S)
  let K := algebraicCompletionInverse G S h
  let d := algebraicAdjointData G S
  let d' := transportAdjointData (S := S) (AlgebraicTransport.trivialAction (G := G))
  have hF : ∀ {X Y : AlgebraicTransport.Obj G S} (f : X ⟶ Y),
      F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f) :=
    fun f => AlgebraicTransport.completion_adjoint f
  have hK : ∀ {X Y : TransportCategory.Obj (AlgebraicTransport.trivialAction (G := G)) S} (f : X ⟶ Y),
      K.map (d'.adj X Y f) = d.adj (K.obj X) (K.obj Y) (K.map f) :=
    fun f => algebraicCompletionInverse_adjoint G S h f
  let : F.Additive := inferInstanceAs (AlgebraicTransport.completion (G := G) (S := S)).Additive
  let : K.Additive := inferInstanceAs (algebraicCompletionInverse G S h).Additive
  have hc := projectiveSymmetricLMap_comp d' K F d d' hK hF n
  have he := projectiveSymmetricLMap_congr d' (algebraicCompletion_comp_inverse G S h) d'
    (compAdjointCompatible d' K F d d' hK hF) (idAdjointCompatible d') n
  exact hc.symm.trans (he.trans (projectiveSymmetricLMap_id d' n))

def finiteStabilizerLCompletionEquiv (h : ∀ s : S, Finite (MulAction.stabilizer G s)) (n : ℤ) :
    AlgebraicTransportProjectiveL G S n ≃+
      TransportProjectiveL (S := S) (AlgebraicTransport.trivialAction (G := G)) n where
  toFun := transportCompletionLMap G S n
  invFun := transportCompletionInverseLMap G S h n
  map_add' := map_add _
  left_inv x := DFunLike.congr_fun (transportCompletion_leftInv G S h n) x
  right_inv x := DFunLike.congr_fun (transportCompletion_rightInv G S h n) x

def algebraicTransportLMap {T : Type*} [MulAction G T] (f : S →[G] T) (n : ℤ) :
    AlgebraicTransportProjectiveL G S n →+ AlgebraicTransportProjectiveL G T n := by
  let F := AlgebraicTransport.mapObjects f
  letI : F.Additive := ⟨by intro X Y a b; exact Subtype.ext rfl⟩
  exact projectiveSymmetricLMap F (algebraicAdjointData G S) (algebraicAdjointData G T)
    (fun _ => Subtype.ext rfl) n

theorem algebraicTransportLMap_id (n : ℤ) :
    algebraicTransportLMap G S (MulActionHom.id G : S →[G] S) n =
      AddMonoidHom.id (AlgebraicTransportProjectiveL G S n) :=
  projectiveSymmetricLMap_id (algebraicAdjointData G S) n

theorem algebraicTransportLMap_comp {T U : Type*} [MulAction G T] [MulAction G U]
    (f : S →[G] T) (g : T →[G] U) (n : ℤ) :
    algebraicTransportLMap G S (g.comp f) n =
      (algebraicTransportLMap G T g n).comp (algebraicTransportLMap G S f n) :=
  projectiveSymmetricLMap_comp (algebraicAdjointData G S)
    (AlgebraicTransport.mapObjects f) (AlgebraicTransport.mapObjects g)
    (algebraicAdjointData G T) (algebraicAdjointData G U)
    (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl) n

theorem transportCompletionLMap_natural {T : Type*} [MulAction G T] (f : S →[G] T) (n : ℤ) :
    (transportCompletionLMap G T n).comp (algebraicTransportLMap G S f n) =
      (transportLMap (AlgebraicTransport.trivialAction (G := G)) f n).comp (transportCompletionLMap G S n) := by
  have h₁ := projectiveSymmetricLMap_comp (algebraicAdjointData G S)
    (AlgebraicTransport.mapObjects f) (AlgebraicTransport.completion (G := G) (S := T))
    (algebraicAdjointData G T) (transportAdjointData (S := T) (AlgebraicTransport.trivialAction (G := G)))
    (fun _ => Subtype.ext rfl) (fun a => AlgebraicTransport.completion_adjoint a) n
  have h₂ := projectiveSymmetricLMap_comp (algebraicAdjointData G S)
    (AlgebraicTransport.completion (G := G) (S := S))
    (TransportCategory.mapObjects (α := AlgebraicTransport.trivialAction (G := G)) f)
    (transportAdjointData (S := S) (AlgebraicTransport.trivialAction (G := G)))
    (transportAdjointData (S := T) (AlgebraicTransport.trivialAction (G := G)))
    (fun a => AlgebraicTransport.completion_adjoint a) (fun _ => Subtype.ext rfl) n
  exact h₁.symm.trans h₂

def finiteStabilizerRationalLCompletionEquiv (h : ∀ s : S, Finite (MulAction.stabilizer G s)) (n : ℤ) :
    (ℚ ⊗[ℤ] AlgebraicTransportProjectiveL G S n) ≃ₗ[ℤ]
      (ℚ ⊗[ℤ] TransportProjectiveL (S := S) (AlgebraicTransport.trivialAction (G := G)) n) :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (finiteStabilizerLCompletionEquiv G S h n).toIntLinearEquiv

end AlgebraicTransport

section OrbitDiagram

variable (G : Type*) [Group G]

def algebraicProjectiveLDiagram (n : ℤ) : Orbit G ⥤ AddCommGrpCat where
  obj K := AddCommGrpCat.of (AlgebraicTransportProjectiveL G (G ⧸ K.subgroup) n)
  map {K L} f := AddCommGrpCat.ofHom (algebraicTransportLMap G (G ⧸ K.subgroup) f n)
  map_id K := by
    change AddCommGrpCat.ofHom (algebraicTransportLMap G (G ⧸ K.subgroup) (MulActionHom.id G) n) = _
    rw [algebraicTransportLMap_id]
    rfl
  map_comp {K L M} f g := by
    change AddCommGrpCat.ofHom (algebraicTransportLMap G (G ⧸ K.subgroup) (g.comp f) n) = _
    rw [algebraicTransportLMap_comp]
    rfl

def completedProjectiveLDiagram (n : ℤ) : Orbit G ⥤ AddCommGrpCat where
  obj K := AddCommGrpCat.of (TransportProjectiveL (S := G ⧸ K.subgroup) (AlgebraicTransport.trivialAction (G := G)) n)
  map f := AddCommGrpCat.ofHom (transportLMap (AlgebraicTransport.trivialAction (G := G)) f n)
  map_id K := by
    change AddCommGrpCat.ofHom (transportLMap (AlgebraicTransport.trivialAction (G := G))
      (MulActionHom.id G : (G ⧸ K.subgroup) →[G] (G ⧸ K.subgroup)) n) = _
    rw [transportLMap_id]
    rfl
  map_comp {K L M} f g := by
    change AddCommGrpCat.ofHom (transportLMap (AlgebraicTransport.trivialAction (G := G)) (g.comp f) n) = _
    rw [transportLMap_comp]
    rfl

def transportCompletionNaturalL (n : ℤ) :
    algebraicProjectiveLDiagram G n ⟶ completedProjectiveLDiagram G n where
  app K := AddCommGrpCat.ofHom (transportCompletionLMap G (G ⧸ K.subgroup) n)
  naturality {K L} f := by
    change AddCommGrpCat.ofHom ((transportCompletionLMap G (G ⧸ L.subgroup) n).comp
      (algebraicTransportLMap G (G ⧸ K.subgroup) f n)) =
      AddCommGrpCat.ofHom ((transportLMap (AlgebraicTransport.trivialAction (G := G)) f n).comp
        (transportCompletionLMap G (G ⧸ K.subgroup) n))
    rw [transportCompletionLMap_natural]

theorem finiteOrbitStabilizer (K : Subgroup G) [Finite K] (x : G ⧸ K) :
    Finite (MulAction.stabilizer G x) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have he : (g : G ⧸ K) = g • ((1 : G) : G ⧸ K) := by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  have h₀ : Finite (MulAction.stabilizer G ((1 : G) : G ⧸ K)) := by
    rw [MulAction.stabilizer_quotient]
    infer_instance
  let : Finite (MulAction.stabilizer G ((1 : G) : G ⧸ K)) := h₀
  exact Finite.of_equiv _ (MulAction.stabilizerEquivStabilizer he).toEquiv

def finiteOrbitCompletionNaturalIso (n : ℤ) :
    (Orbit.FiniteOrbits G).ι ⋙ algebraicProjectiveLDiagram G n ≅
      (Orbit.FiniteOrbits G).ι ⋙ completedProjectiveLDiagram G n :=
  NatIso.ofComponents (fun K => by
    letI : Finite K.obj.subgroup := K.property
    exact (finiteStabilizerLCompletionEquiv G (G ⧸ K.obj.subgroup)
      (finiteOrbitStabilizer G K.obj.subgroup) n).toAddCommGrpIso) (fun {_ _} f =>
        (transportCompletionNaturalL G n).naturality f.hom)

end OrbitDiagram

section Coefficients

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
  (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]

def inductionUnitizationLMap (n : ℤ) :
    rationalProjectiveRingL (Unitization ℂ (CrossedProduct β)) n →ₗ[ℤ]
      rationalProjectiveRingL (Unitization ℂ (CrossedProduct (inducedAction H β))) n :=
  let f := Unitization.starMap (cornerCrossedStarAlgMap H β)
  rationalProjectiveRingLMap f.toRingHom (map_star f) n

section Reduced

variable {X Y : Type}
  [NonUnitalRing X] [StarRing X] [Module ℂ X] [IsScalarTower ℂ X X] [SMulCommClass ℂ X X] [StarModule ℂ X]
  [NonUnitalRing Y] [StarRing Y] [Module ℂ Y] [IsScalarTower ℂ Y Y] [SMulCommClass ℂ Y Y] [StarModule ℂ Y]

def reducedWittToSymmetricL (X : Type) [NonUnitalRing X] [StarRing X] [Module ℂ X]
    [IsScalarTower ℂ X X] [SMulCommClass ℂ X X] [StarModule ℂ X] :
    ReducedRationalWitt X →ₗ[ℤ] ReducedProjectiveRationalL X 0 :=
  LinearMap.codRestrict (LinearMap.ker (projectiveAugmentationMap X 0))
    ((rationalWittToSymmetricL (Unitization ℂ X)).comp (ReducedRationalWitt X).subtype) (fun x => by
      apply LinearMap.mem_ker.mpr
      change ((rationalProjectiveRingLMap (Unitization.fstHom ℂ X).toRingHom Unitization.fst_star 0).comp
        (rationalWittToSymmetricL (Unitization ℂ X))) x.val = 0
      have hx : RationalWitt.map (augmentation X) x.val = 0 := x.property
      have hh := DFunLike.congr_fun (rationalWittToSymmetricL_natural
        (Unitization.fstHom ℂ X).toRingHom Unitization.fst_star) x.val
      exact hh.trans ((congrArg (rationalWittToSymmetricL ℂ) hx).trans (map_zero _)))

theorem projectiveUnitization_square (f : X →⋆ₙₐ[ℂ] Y) (n : ℤ) :
    (projectiveAugmentationMap Y n).comp
      (rationalProjectiveRingLMap (Unitization.starMap f).toRingHom (map_star (Unitization.starMap f)) n) =
        projectiveAugmentationMap X n := by
  let u : Unitization ℂ X →+* Unitization ℂ Y := (Unitization.starMap f).toRingHom
  let a : Unitization ℂ Y →+* ℂ := (Unitization.fstHom ℂ Y).toRingHom
  let b : Unitization ℂ X →+* ℂ := (Unitization.fstHom ℂ X).toRingHom
  have hu : ∀ x, u (star x) = star (u x) := map_star (Unitization.starMap f)
  have ha : ∀ x, a (star x) = star (a x) := Unitization.fst_star
  have hb : ∀ x, b (star x) = star (b x) := Unitization.fst_star
  have e : a.comp u = b := by
    apply RingHom.ext
    intro z
    exact (congrArg (fun f : Unitization ℂ X →⋆ₙ+* ℂ => f z) (augmentation_unitizationStarMap f))
  exact (rationalProjectiveRingLMap_comp u a hu ha n).symm.trans
    (rationalProjectiveRingLMap_congr e (fun z => by change a (u (star z)) = star (a (u z)); rw [hu, ha]) hb n)

def reducedProjectiveRationalLMap (f : X →⋆ₙₐ[ℂ] Y) (n : ℤ) :
    ReducedProjectiveRationalL X n →ₗ[ℤ] ReducedProjectiveRationalL Y n :=
  LinearMap.codRestrict (LinearMap.ker (projectiveAugmentationMap Y n))
    ((rationalProjectiveRingLMap (Unitization.starMap f).toRingHom (map_star (Unitization.starMap f)) n).comp
      (LinearMap.ker (projectiveAugmentationMap X n)).subtype) (fun x => by
        apply LinearMap.mem_ker.mpr
        change ((projectiveAugmentationMap Y n).comp
          (rationalProjectiveRingLMap (Unitization.starMap f).toRingHom (map_star (Unitization.starMap f)) n)) x.val = 0
        rw [projectiveUnitization_square]
        exact x.property)

end Reduced

section InductionReduced

variable {Γ B : Type} [Group Γ] [NonUnitalCStarAlgebra B]
  (K : Subgroup Γ) (γ : IsometricAction ℂ K B) [γ.PreservesStar]

def inductionReducedProjectiveLMap (n : ℤ) :
    ReducedProjectiveRationalL (CrossedProduct γ) n →ₗ[ℤ]
      ReducedProjectiveRationalL (CrossedProduct (inducedAction K γ)) n :=
  reducedProjectiveRationalLMap (cornerCrossedStarAlgMap K γ) n

end InductionReduced

end Coefficients

end Novikov
