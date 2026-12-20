module

public import Novikov.ProjectiveLComplexPeriodicity
public import Novikov.Assembly

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

namespace Novikov

open AdditiveAdjoint

universe v

variable {R S : Type v} [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
    [Ring S] [Algebra ℂ S] [StarRing S] [StarModule ℂ S]

local instance complexRingSingleObjLinear (T : Type v) [Ring T] [Algebra ℂ T] :
    CategoryTheory.Linear ℂ (SingleObj T) where
  homModule _ _ := inferInstanceAs (Module ℂ T)
  smul_comp _ _ _ c f g := mul_smul_comm c (g : T) (f : T)
  comp_smul _ _ _ f c g := smul_mul_assoc c (g : T) (f : T)

def complexRingProjectiveImaginary (T : Type v) [Ring T] [Algebra ℂ T] [StarRing T] [StarModule ℂ T] :
    (singleObjAdjointData T).matrixAdjointData.ProjectiveImaginary := by
  apply AdditiveAdjoint.projectiveImaginaryOfLinear
  intro P Q f
  apply Mat_.hom_ext
  intro i j
  change star (Complex.I • (f j i : T)) = -(Complex.I • star (f j i : T))
  rw [star_smul,Complex.star_def,Complex.conj_I,neg_smul]

def complexRingLPeriodicity (T : Type v) [Ring T] [Algebra ℂ T] [StarRing T] [StarModule ℂ T] (n : ℤ) :
    RingProjectiveL T n ≃+ RingProjectiveL T (n+2) :=
  (singleObjAdjointData T).matrixAdjointData.projectiveLPeriodicityTwo (complexRingProjectiveImaginary T) n

def complexRationalRingLPeriodicity (T : Type v) [Ring T] [Algebra ℂ T] [StarRing T] [StarModule ℂ T]
    (n : ℤ) : rationalProjectiveRingL T n ≃ₗ[ℤ] rationalProjectiveRingL T (n+2) :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (complexRingLPeriodicity T n).toIntLinearEquiv

set_option backward.isDefEq.respectTransparency false in
theorem complexRingImaginary_mapPairing (f : R →⋆ₐ[ℂ] S)
    {X Y : Karoubi (Mat_ (SingleObj R))} (p : (singleObjAdjointData R).matrixAdjointData.projectiveDualObj X ⟶ Y) :
    mapProjectivePairing (ringFunctor f.toRingHom) (singleObjAdjointData R) (singleObjAdjointData S)
        (fun g => map_star f g) ((complexRingProjectiveImaginary R).mulI _ _ p) =
      (complexRingProjectiveImaginary S).mulI _ _
        (mapProjectivePairing (ringFunctor f.toRingHom) (singleObjAdjointData R) (singleObjAdjointData S)
          (fun g => map_star f g) p) := by
  apply Karoubi.hom_ext
  rw [mapProjectivePairing_f]
  have hp := mapProjectivePairing_f (ringFunctor f.toRingHom) (singleObjAdjointData R)
    (singleObjAdjointData S) (fun g => map_star f g) p
  change (ringFunctor f.toRingHom).mapMat_.map (Complex.I • p.f) =
    Complex.I • (mapProjectivePairing (ringFunctor f.toRingHom) (singleObjAdjointData R)
      (singleObjAdjointData S) (fun g => map_star f g) p).f
  rw [hp]
  apply Mat_.hom_ext
  intro i j
  exact map_smul f Complex.I (p.f i j)

set_option backward.isDefEq.respectTransparency false in
theorem mapOddShiftPoincare_equivalent (f : R →⋆ₐ[ℂ] S) {n : ℤ}
    (p : (singleObjAdjointData R).matrixAdjointData.SymmetricPoincareComplex n) (k : ℤ) (hk : Odd k) :
    (mapSymmetricPoincareComplex (ringFunctor f.toRingHom) (singleObjAdjointData R) (singleObjAdjointData S)
      (fun g => map_star f g) ((singleObjAdjointData R).matrixAdjointData.oddShiftPoincare
        (complexRingProjectiveImaginary R) p k hk)).equivalent (singleObjAdjointData S).matrixAdjointData
      ((singleObjAdjointData S).matrixAdjointData.oddShiftPoincare (complexRingProjectiveImaginary S)
        (mapSymmetricPoincareComplex (ringFunctor f.toRingHom) (singleObjAdjointData R) (singleObjAdjointData S)
          (fun g => map_star f g) p) k hk) := by
  let d := singleObjAdjointData R
  let d' := singleObjAdjointData S
  let F := ringFunctor f.toRingHom
  let h {P Q : SingleObj R} (g : P ⟶ Q) : F.map (d.adj P Q g) =
      d'.adj (F.obj P) (F.obj Q) (F.map g) := map_star f g
  let a := mapSymmetricPoincareComplex F d d' h (d.matrixAdjointData.oddShiftPoincare
    (complexRingProjectiveImaginary R) p k hk)
  let b := d'.matrixAdjointData.oddShiftPoincare (complexRingProjectiveImaginary S)
    (mapSymmetricPoincareComplex F d d' h p) k hk
  change a.equivalent d'.matrixAdjointData b
  have he : a.chain=b.chain := rfl
  refine ⟨HomotopyEquiv.ofIso (eqToIso he),?_⟩
  have hpair {r : ℤ} (q : d.matrixAdjointData.GradedPairing p.chain r)
      {i j : ℤ} (hij : i+j=r) :
      let P := p.chain.X i
      let Q := p.chain.X j
      let M := mapProjectivePairingHom F d d' h P Q
      M (orientationSign j • (complexRingProjectiveImaginary R).mulI _ _ (q ⟨(i,j),hij⟩)) =
        orientationSign j • (complexRingProjectiveImaginary S).mulI _ _ (M (q ⟨(i,j),hij⟩)) := by
    intro P Q M
    rw [map_zsmul]
    exact congrArg (orientationSign j • ·) (complexRingImaginary_mapPairing f (q ⟨(i,j),hij⟩))
  have hs : a.structureData = he.symm ▸ b.structureData := by
    apply AdditiveAdjoint.symmetricStructure_ext'
    · funext t
      exact hpair p.structureData.leading (i := t.val.1-k) (j := t.val.2-k) (by have ht:=t.property; omega)
    · funext s t
      exact hpair (p.structureData.higher s) (i := t.val.1-k) (j := t.val.2-k) (by have ht:=t.property; omega)
  change d'.matrixAdjointData.structureHomotopic
    (d'.matrixAdjointData.pushSymmetricStructure (eqToHom he) a.structureData) b.structureData
  cases he
  rw [eqToHom_refl,pushSymmetricStructure_id,hs]
  exact AdditiveAdjoint.structureHomotopic_refl _ _

set_option backward.isDefEq.respectTransparency false in
theorem complexRingLPeriodicity_natural (f : R →⋆ₐ[ℂ] S) (n : ℤ) :
    (projectiveRingLMap f.toRingHom (map_star f) (n+2)).comp (complexRingLPeriodicity R n).toAddMonoidHom =
      (complexRingLPeriodicity S n).toAddMonoidHom.comp (projectiveRingLMap f.toRingHom (map_star f) n) := by
  apply AdditiveAdjoint.symmetricLClass_hom_ext
  intro p
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
  change projectiveRingLMap f.toRingHom (map_star f) (n+2)
    (((singleObjAdjointData R).matrixAdjointData.oddShiftLMapTo (complexRingProjectiveImaginary R) n (n+2) 1
      (by decide) (by omega)) _) =
      ((singleObjAdjointData S).matrixAdjointData.oddShiftLMapTo (complexRingProjectiveImaginary S) n (n+2) 1
        (by decide) (by omega)) (projectiveRingLMap f.toRingHom (map_star f) n _)
  unfold projectiveRingLMap
  rw [AdditiveAdjoint.oddShiftLMapTo_class,projectiveSymmetricLMap_class,
    projectiveSymmetricLMap_class,AdditiveAdjoint.oddShiftLMapTo_class]
  exact AdditiveAdjoint.symmetricLClass_equivalent _ _ _ (mapOddShiftPoincare_equivalent f p 1 (by decide))

theorem complexRationalRingLPeriodicity_natural (f : R →⋆ₐ[ℂ] S) (n : ℤ) :
    (rationalProjectiveRingLMap f.toRingHom (map_star f) (n+2)).comp (complexRationalRingLPeriodicity R n).toLinearMap =
      (complexRationalRingLPeriodicity S n).toLinearMap.comp (rationalProjectiveRingLMap f.toRingHom (map_star f) n) := by
  apply TensorProduct.ext'
  intro q x
  change q ⊗ₜ[ℤ] projectiveRingLMap f.toRingHom (map_star f) (n+2) (complexRingLPeriodicity R n x) =
    q ⊗ₜ[ℤ] complexRingLPeriodicity S n (projectiveRingLMap f.toRingHom (map_star f) n x)
  exact congrArg (fun y => q ⊗ₜ[ℤ] y) (DFunLike.congr_fun (complexRingLPeriodicity_natural f n) x)

section Reduced

variable (X : Type) [NonUnitalRing X] [StarRing X] [Module ℂ X]
    [IsScalarTower ℂ X X] [SMulCommClass ℂ X X] [StarModule ℂ X]

def projectiveComplexAugmentation : Unitization ℂ X →⋆ₐ[ℂ] ℂ :=
  { Unitization.fstHom ℂ X with map_star' := Unitization.fst_star }

theorem complexRationalRingLPeriodicity_aug (n : ℤ) (x : rationalProjectiveRingL (Unitization ℂ X) n) :
    projectiveAugmentationMap X (n+2) (complexRationalRingLPeriodicity (Unitization ℂ X) n x) =
      complexRationalRingLPeriodicity ℂ n (projectiveAugmentationMap X n x) :=
  DFunLike.congr_fun (complexRationalRingLPeriodicity_natural (projectiveComplexAugmentation X) n) x

def reducedComplexProjectiveLPeriodicity (n : ℤ) :
    ReducedProjectiveRationalL X n ≃ₗ[ℤ] ReducedProjectiveRationalL X (n+2) where
  toFun x := ⟨complexRationalRingLPeriodicity (Unitization ℂ X) n x.val, by
    rw [LinearMap.mem_ker,complexRationalRingLPeriodicity_aug,LinearMap.mem_ker.mp x.property,map_zero]⟩
  invFun x := ⟨(complexRationalRingLPeriodicity (Unitization ℂ X) n).symm x.val, by
    apply LinearMap.mem_ker.mpr
    apply (complexRationalRingLPeriodicity ℂ n).injective
    rw [← complexRationalRingLPeriodicity_aug,LinearEquiv.apply_symm_apply,
      LinearMap.mem_ker.mp x.property,map_zero]⟩
  left_inv x := Subtype.ext ((complexRationalRingLPeriodicity (Unitization ℂ X) n).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((complexRationalRingLPeriodicity (Unitization ℂ X) n).apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add (complexRationalRingLPeriodicity (Unitization ℂ X) n) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (complexRationalRingLPeriodicity (Unitization ℂ X) n) r x.val)

variable {Y : Type} [NonUnitalRing Y] [StarRing Y] [Module ℂ Y]
    [IsScalarTower ℂ Y Y] [SMulCommClass ℂ Y Y] [StarModule ℂ Y]

theorem reducedComplexProjectiveLPeriodicity_natural (f : X →⋆ₙₐ[ℂ] Y) (n : ℤ) :
    (reducedProjectiveRationalLMap f (n+2)).comp (reducedComplexProjectiveLPeriodicity X n).toLinearMap =
      (reducedComplexProjectiveLPeriodicity Y n).toLinearMap.comp (reducedProjectiveRationalLMap f n) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun (complexRationalRingLPeriodicity_natural (Unitization.starMap f) n) x.val

end Reduced

section Iterate

variable (W : ℤ → Type*) [∀ n, AddCommGroup (W n)] [∀ n, Module ℤ (W n)]

def linearPeriodicityTransport {i j : ℤ} (h : i=j) : W i ≃ₗ[ℤ] W j := by
  subst j
  exact LinearEquiv.refl ℤ (W i)

def linearPeriodicityIterateNat (T : ∀ n, W n ≃ₗ[ℤ] W (n+2)) (n : ℤ) :
    ∀ k : ℕ, W n ≃ₗ[ℤ] W (n+2*k)
  | 0 => linearPeriodicityTransport W (by omega)
  | k+1 => (linearPeriodicityIterateNat T n k).trans
      ((T (n+2*k)).trans (linearPeriodicityTransport W (by omega)))

def linearPeriodicityIterate (T : ∀ n, W n ≃ₗ[ℤ] W (n+2)) (n : ℤ) (k : ℤ) : W n ≃ₗ[ℤ] W (n+2*k) :=
  if h : 0 ≤ k then
    (linearPeriodicityIterateNat W T n k.toNat).trans (linearPeriodicityTransport W (by omega))
  else ((linearPeriodicityIterateNat W T (n+2*k) (-k).toNat).trans
    (linearPeriodicityTransport W (by omega))).symm

end Iterate

section AllEven

variable (X : Type) [NonUnitalRing X] [StarRing X] [Module ℂ X]
    [IsScalarTower ℂ X X] [SMulCommClass ℂ X X] [StarModule ℂ X]

def reducedComplexProjectiveLEvenEquiv (k : ℤ) :
    ReducedProjectiveRationalL X 0 ≃ₗ[ℤ] ReducedProjectiveRationalL X (2*k) :=
  let W (n : ℤ) := ↥(ReducedProjectiveRationalL X n)
  (linearPeriodicityIterate W (reducedComplexProjectiveLPeriodicity X) 0 k).trans
    (linearPeriodicityTransport W (zero_add _))

end AllEven

end Novikov
