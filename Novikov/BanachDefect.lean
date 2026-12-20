module

public import Novikov.BanachTate
public import Novikov.BanachEuler

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.AdditiveAdjoint
open scoped BigOperators TensorProduct

namespace Novikov.Banach

section PeriodicCoordinates

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def signedInvolution (d : A →+ A) (n : ℤ) : A →+ A := orientationSign n • d

theorem signedInvolution_sq (d : A →+ A) (hd : Function.LeftInverse d d) (n : ℤ) :
    Function.LeftInverse (signedInvolution d n) (signedInvolution d n) := by
  intro a
  change orientationSign n • d (orientationSign n • d a)=a
  rw [map_zsmul,hd,smul_smul,orientationSign_sq,one_smul]

def involutionFixed (d : A →+ A) : AddSubgroup A where
  carrier := {x | d x=x}
  zero_mem' := map_zero d
  add_mem' := fun ha hb => by change d (_+_)=_; rw [map_add,ha,hb]
  neg_mem' := fun ha => by change d (-_) = _; rw [map_neg,ha]

def involutionNorm (d : A →+ A) (hd : Function.LeftInverse d d) : A →+ involutionFixed d where
  toFun a := ⟨a+d a,by change d (a+d a)=_; rw [map_add,hd,add_comm]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by change (a+b)+d (a+b)=(a+d a)+(b+d b); rw [map_add]; abel)

abbrev PeriodicTate (d : A →+ A) (hd : Function.LeftInverse d d) :=
  involutionFixed d ⧸ (involutionNorm d hd).range

def periodicTateClass (d : A →+ A) (hd : Function.LeftInverse d d) :
    involutionFixed d →+ PeriodicTate d hd := QuotientAddGroup.mk' _

theorem periodicTateClass_norm_zero (d : A →+ A) (hd : Function.LeftInverse d d) (x : A) :
    periodicTateClass d hd (involutionNorm d hd x)=0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩

theorem periodicTate_two_torsion (d : A →+ A) (hd : Function.LeftInverse d d) (x : PeriodicTate d hd) :
    (2:ℤ) • x=0 := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (involutionNorm d hd).range x
  change (2:ℤ) • periodicTateClass d hd a=0
  rw [← map_zsmul]
  have h : (2:ℤ) • a=involutionNorm d hd a.val := Subtype.ext (by
    change (2:ℤ) • a.val=a.val+d a.val
    rw [two_zsmul,a.property])
  rw [h,periodicTateClass_norm_zero]

def involutionFixedMap {d : A →+ A} {e : B →+ B} (f : A →+ B) (hf : f.comp d=e.comp f) :
    involutionFixed d →+ involutionFixed e where
  toFun x := ⟨f x.val,by change e (f x.val)=_; rw [← AddMonoidHom.comp_apply,← hf,
    AddMonoidHom.comp_apply,x.property]⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' _ _ := Subtype.ext (map_add f _ _)

theorem involutionFixedMap_norm {d : A →+ A} {e : B →+ B} (f : A →+ B) (hf : f.comp d=e.comp f)
    (hd : Function.LeftInverse d d) (he : Function.LeftInverse e e) (x : A) :
    involutionFixedMap f hf (involutionNorm d hd x)=involutionNorm e he (f x) := by
  apply Subtype.ext
  change f (x+d x)=f x+e (f x)
  rw [map_add,← AddMonoidHom.comp_apply f, hf,AddMonoidHom.comp_apply]

def periodicTateMap {d : A →+ A} {e : B →+ B} (f : A →+ B) (hf : f.comp d=e.comp f)
    (hd : Function.LeftInverse d d) (he : Function.LeftInverse e e) :
    PeriodicTate d hd →+ PeriodicTate e he :=
  QuotientAddGroup.map _ _ (involutionFixedMap f hf) (by
    rintro _ ⟨a,rfl⟩
    change involutionFixedMap f hf (involutionNorm d hd a) ∈ (involutionNorm e he).range
    exact ⟨f a,(involutionFixedMap_norm f hf hd he a).symm⟩)

end PeriodicCoordinates

section ProjectiveEuler

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]

theorem projectiveEulerClass_map (F : Karoubi C ⥤ Karoubi D) [F.Additive]
    {X : ProjectiveChain (C:=C)} (hX : boundedProjectiveChain X) :
    splitKZeroMap F (projectiveEulerClass X)=
      projectiveEulerClass ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj X) := by
  unfold projectiveEulerClass
  rw [(splitKZeroMap F).map_finsum (projectiveEulerSummand_finite hX)]
  apply congrArg finsum
  funext i
  change splitKZeroMap F (orientationSign i • kZeroClass (X.X i))=
    orientationSign i • kZeroClass (F.obj (X.X i))
  rw [map_zsmul,splitKZeroMap_class]

variable (d : AdditiveAdjoint C)

theorem splitKZeroDual_involutive : Function.LeftInverse (splitKZeroDual d) (splitKZeroDual d) :=
  fun a => DFunLike.congr_fun (splitKZeroDual_sq d) a

variable [HasFiniteBiproducts C]

def poincareEulerFixed {n : ℤ} (p : d.SymmetricPoincareComplex n) :
    involutionFixed (signedInvolution (splitKZeroDual d) n) :=
  ⟨projectiveEulerClass p.chain,projectiveEulerClass_poincare d p⟩

abbrev ProjectiveKZeroTate (n : ℤ) :=
  PeriodicTate (signedInvolution (splitKZeroDual d) n) (signedInvolution_sq _ (splitKZeroDual_involutive d) n)

def poincareEulerTate {n : ℤ} (p : d.SymmetricPoincareComplex n) : ProjectiveKZeroTate d n :=
  periodicTateClass (signedInvolution (splitKZeroDual d) n) (signedInvolution_sq _ (splitKZeroDual_involutive d) n)
    (poincareEulerFixed d p)

theorem poincareEulerTate_equiv {n : ℤ} {p q : d.SymmetricPoincareComplex n} (h : p.equivalent d q) :
    poincareEulerTate d p=poincareEulerTate d q := by
  obtain ⟨e,_⟩ := h
  have hχ : poincareEulerFixed d p=poincareEulerFixed d q :=
    Subtype.ext (projectiveEulerClass_homotopyEquiv p.bounded q.bounded e)
  unfold poincareEulerTate
  rw [hχ]

theorem poincareEulerTate_sum {n : ℤ} {p q r : d.SymmetricPoincareComplex n} (h : p.orthogonalSum d q r) :
    poincareEulerTate d r=poincareEulerTate d p+poincareEulerTate d q := by
  obtain ⟨i,j,π,ρ,hi,hj,hiq,hjp,ht,_⟩ := h
  have hs : ∀ k, Nonempty (SplitSum (p.chain.X k) (q.chain.X k) (r.chain.X k)) := fun k =>
    ⟨⟨i.f k,j.f k,π.f k,ρ.f k,
      congrArg (fun f : p.chain ⟶ p.chain => f.f k) hi,
      congrArg (fun f : q.chain ⟶ q.chain => f.f k) hj,
      congrArg (fun f : p.chain ⟶ q.chain => f.f k) hiq,
      congrArg (fun f : q.chain ⟶ p.chain => f.f k) hjp,
      congrArg (fun f : r.chain ⟶ r.chain => f.f k) ht⟩⟩
  have hχ : poincareEulerFixed d r=poincareEulerFixed d p+poincareEulerFixed d q :=
    Subtype.ext (projectiveEulerClass_split p.bounded q.bounded hs)
  unfold poincareEulerTate
  rw [hχ,map_add]

theorem poincareEulerTate_boundary {n : ℤ} (p : d.SymmetricPoincarePair n) : poincareEulerTate d (p.boundary d)=0 := by
  unfold poincareEulerTate
  have h : poincareEulerFixed d (p.boundary d)=involutionNorm (signedInvolution (splitKZeroDual d) (n-1))
      (signedInvolution_sq _ (splitKZeroDual_involutive d) (n-1)) (projectiveEulerClass p.chain) :=
    Subtype.ext (projectiveEulerClass_poincareBoundary d p)
  rw [h,periodicTateClass_norm_zero]

omit [HasFiniteBiproducts C] in
theorem poincareChain_cast {n m : ℤ} (p : d.SymmetricPoincareComplex n) (h : n=m) :
    (cast (congrArg (d.SymmetricPoincareComplex) h) p).chain=p.chain := by cases h; rfl

theorem poincareEulerTate_null {n : ℤ} (p : d.SymmetricPoincareComplex n)
    (h : nullCobordant d (cast (congrArg d.SymmetricPoincareComplex (by omega : n=n+1-1)) p)) :
    poincareEulerTate d p=0 := by
  obtain ⟨q,hq⟩ := h
  have he : poincareEulerFixed d p=involutionNorm (signedInvolution (splitKZeroDual d) n)
      (signedInvolution_sq _ (splitKZeroDual_involutive d) n) (projectiveEulerClass q.chain) := by
    apply Subtype.ext
    have hχ := projectiveEulerClass_poincareBoundary d q
    rw [hq] at hχ
    have hc := poincareChain_cast d p (by omega : n=n+1-1)
    rw [hc] at hχ
    change projectiveEulerClass p.chain=projectiveEulerClass q.chain+
      orientationSign n • splitKZeroDual d (projectiveEulerClass q.chain)
    simpa only [Int.add_sub_cancel] using hχ
  unfold poincareEulerTate
  rw [he,periodicTateClass_norm_zero]

def projectiveEulerTateMap (n : ℤ) : d.ProjectiveSymmetricL n →+ ProjectiveKZeroTate d n :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (poincareEulerTate d)) (by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    cases hx with
    | equivalence p q h =>
      change FreeAbelianGroup.lift _ _=0
      rw [map_sub,FreeAbelianGroup.lift_apply_of,FreeAbelianGroup.lift_apply_of,poincareEulerTate_equiv d h,sub_self]
    | sum p q r h =>
      change FreeAbelianGroup.lift _ _=0
      simp only [map_sub,FreeAbelianGroup.lift_apply_of,poincareEulerTate_sum d h]
      abel
    | boundary p h =>
      change FreeAbelianGroup.lift _ _=0
      rw [FreeAbelianGroup.lift_apply_of,poincareEulerTate_null d p h])

theorem projectiveEulerTateMap_class {n : ℤ} (p : d.SymmetricPoincareComplex n) :
    projectiveEulerTateMap d n (symmetricLClass d p)=poincareEulerTate d p :=
  FreeAbelianGroup.lift_apply_of _ _

end ProjectiveEuler

section Milnor

open ProjectiveLFunctor Rep

universe u

variable {R S T : Type u} [Ring R] [StarRing R] [Ring S] [StarRing S] [Ring T] [StarRing T]

def milnorKZeroDefectRepresentation (f : R →⋆ₙ+* T) (g : S →⋆ₙ+* T) :=
  involutionRepresentation (milnorKZeroDefectDual f g) (milnorKZeroDefectDual_sq f g)

theorem milnorKZeroDefectTate_rational_zero (f : R →⋆ₙ+* T) (g : S →⋆ₙ+* T) (n : ℤ) :
    Subsingleton (ℚ ⊗[ℤ] tateCohomology (milnorKZeroDefectRepresentation f g) n) :=
  rationalInvolutionTateCohomology_subsingleton (milnorKZeroDefectDual f g) (milnorKZeroDefectDual_sq f g) n

end Milnor

end Novikov.Banach
