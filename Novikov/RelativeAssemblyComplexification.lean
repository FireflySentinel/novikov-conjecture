module

public import Novikov.RelativeAssemblyTensorBar
public import Novikov.RelativeAssemblyGlobalConj

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicTopology HomologicalComplex
open scoped Classical Simplicial TensorProduct DirectSum

namespace Novikov

universe u

abbrev relativeComplexScalar : ModuleCat.{max u 1} ℚ :=
  ModuleCat.of ℚ (ULift.{max u 1} ℂ)

def rationalizationComplexTensorEquiv (M : Type (max u 1)) [AddCommGroup M] :
    (ℚ ⊗[ℤ] M) ⊗[ℚ] (relativeComplexScalar.{u} : Type (max u 1)) ≃ₗ[ℚ] ℂ ⊗[ℤ] M :=
  let V := (relativeComplexScalar.{u} : Type (max u 1))
  (TensorProduct.comm ℚ (ℚ ⊗[ℤ] M) V).trans
    (((TensorProduct.AlgebraTensorModule.assoc ℤ ℚ ℚ V ℚ M).symm).trans
      (TensorProduct.AlgebraTensorModule.congr
        ((TensorProduct.rid ℚ V).trans (ULift.moduleEquiv : V ≃ₗ[ℚ] ℂ))
        (LinearEquiv.refl ℤ M)))

theorem rationalizationComplexTensorEquiv_tmul {M : Type (max u 1)} [AddCommGroup M]
    (r : ℚ) (x : M) (z : relativeComplexScalar.{u}) :
    rationalizationComplexTensorEquiv.{u} M ((r ⊗ₜ[ℤ] x) ⊗ₜ[ℚ] z) =
      (r • z.down) ⊗ₜ[ℤ] x := by
  simp [rationalizationComplexTensorEquiv]

section OrbitComplexCoeff

variable {G : Type u} [Group G] (H : Subgroup G) [Fintype H] (k : ℤ)

def relativeComplexCharacter :
    ((ℚ ⊗[ℤ] AlgebraicTransportProjectiveL G (G ⧸ H) (2*k)) ⊗[ℚ] relativeComplexScalar.{u})
      ≃ₗ[ℚ] (ConjClasses H →₀ (relativeComplexScalar.{u} : Type (max u 1))) :=
  (rationalizationComplexTensorEquiv.{u} (AlgebraicTransportProjectiveL G (G ⧸ H) (2*k))).trans
    (((complexAlgebraicOrbitCharacter H k).restrictScalars ℚ).trans
      (Finsupp.mapRange.linearEquiv ULift.moduleEquiv.symm))

variable {H} {K : Subgroup G} [Fintype K] (f : (G ⧸ H) →[G] (G ⧸ K))

theorem relativeComplexCharacter_natural :
    (relativeComplexCharacter K k).toLinearMap.comp
      (TensorProduct.map
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id (R:=ℚ))
          (algebraicTransportLMap G (G ⧸ H) f (2*k)).toIntLinearMap)
        (LinearMap.id (R:=ℚ))) =
    (Finsupp.lmapDomain _ ℚ (ConjClasses.map (algebraicOrbitMapSubgroupHom f))).comp
      (relativeComplexCharacter H k).toLinearMap := by
  apply TensorProduct.ext'
  intro a z
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.add_tmul,map_add] at ha hb ⊢; rw [ha,hb]
  | tmul r x =>
    simp only [LinearMap.comp_apply,TensorProduct.map_tmul,TensorProduct.AlgebraTensorModule.map_tmul,
      LinearMap.id_apply]
    change Finsupp.mapRange.linearEquiv ULift.moduleEquiv.symm
      (complexAlgebraicOrbitCharacter K k (rationalizationComplexTensorEquiv.{u} _
        ((r ⊗ₜ[ℤ] algebraicTransportLMap G (G ⧸ H) f (2*k) x) ⊗ₜ[ℚ] z))) =
      Finsupp.lmapDomain _ ℚ (ConjClasses.map (algebraicOrbitMapSubgroupHom f))
        (Finsupp.mapRange.linearEquiv ULift.moduleEquiv.symm
          (complexAlgebraicOrbitCharacter H k (rationalizationComplexTensorEquiv.{u} _
            ((r ⊗ₜ[ℤ] x) ⊗ₜ[ℚ] z))))
    rw [rationalizationComplexTensorEquiv_tmul,rationalizationComplexTensorEquiv_tmul]
    have hc := DFunLike.congr_fun (complexAlgebraicOrbitCharacter_natural f k) ((r • z.down) ⊗ₜ[ℤ] x)
    simp only [LinearMap.comp_apply,TensorProduct.AlgebraTensorModule.map_tmul,LinearMap.id_apply] at hc
    change complexAlgebraicOrbitCharacter K k
      ((r • z.down) ⊗ₜ[ℤ] algebraicTransportLMap G (G ⧸ H) f (2*k) x) =
      Finsupp.lmapDomain ℂ ℂ (ConjClasses.map (algebraicOrbitMapSubgroupHom f))
        (complexAlgebraicOrbitCharacter H k ((r • z.down) ⊗ₜ[ℤ] x)) at hc
    refine (congrArg (Finsupp.mapRange.linearEquiv (ULift.moduleEquiv.symm : ℂ ≃ₗ[ℚ] ULift.{max u 1} ℂ)) hc).trans ?_
    exact (Finsupp.mapDomain_mapRange (ConjClasses.map (algebraicOrbitMapSubgroupHom f))
      (complexAlgebraicOrbitCharacter H k ((r • z.down) ⊗ₜ[ℤ] x))
      (ULift.moduleEquiv.symm : ℂ ≃ₗ[ℚ] ULift.{max u 1} ℂ)
      (map_zero _) (fun a b => map_add _ a b)).symm

end OrbitComplexCoeff

section GlobalComplexBasis

variable {G : Type u} [Group G] (P : ObjectProperty (Orbit G))
    (K : P.FullSubcategory) [Finite K.obj.subgroup]

def globalComplexBasisEquiv :
    ((globalConjugacyOrbitCoeff P).obj K ⊗[ℚ] relativeComplexScalar.{u}) ≃ₗ[ℚ]
      (ConjClasses K.obj.subgroup →₀ (relativeComplexScalar.{u} : Type (max u 1))) :=
  (TensorProduct.congr (globalConjugacyCoeffLinearEquiv P K) (LinearEquiv.refl ℚ _)).trans
    (TensorProduct.equivFinsuppOfBasisLeft Finsupp.basisSingleOne)

theorem globalComplexBasisEquiv_tmul (a : (globalConjugacyOrbitCoeff P).obj K)
    (z : relativeComplexScalar.{u}) :
    globalComplexBasisEquiv P K (a ⊗ₜ[ℚ] z) =
      (globalConjugacyCoeffLinearEquiv P K a).mapRange (· • z) (zero_smul _ _) := by
  simp [globalComplexBasisEquiv]

variable {K} {L : P.FullSubcategory} [Finite L.obj.subgroup]
    (f : K ⟶ L)

theorem globalComplexBasisEquiv_natural :
    (globalComplexBasisEquiv P L).toLinearMap.comp
      (TensorProduct.map ((globalConjugacyOrbitCoeff P).map f).hom LinearMap.id) =
    (Finsupp.lmapDomain _ ℚ (ConjClasses.map (algebraicOrbitMapSubgroupHom (globalOrbitMap P f)))).comp
      (globalComplexBasisEquiv P K).toLinearMap := by
  apply TensorProduct.ext'
  intro a z
  simp only [LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,
    LinearEquiv.coe_coe]
  change globalComplexBasisEquiv P L (((globalConjugacyOrbitCoeff P).map f).hom a ⊗ₜ[ℚ] z) = _
  rw [globalComplexBasisEquiv_tmul,globalComplexBasisEquiv_tmul]
  have h := DFunLike.congr_fun (globalConjugacyCoeffLinearEquiv_natural P f) a
  change globalConjugacyCoeffLinearEquiv P L (((globalConjugacyOrbitCoeff P).map f).hom a) =
    Finsupp.mapDomain (ConjClasses.map (algebraicOrbitMapSubgroupHom (globalOrbitMap P f)))
      (globalConjugacyCoeffLinearEquiv P K a) at h
  rw [h]
  change _ = Finsupp.mapDomain _ ((globalConjugacyCoeffLinearEquiv P K a).mapRange (· • z) (zero_smul _ _))
  exact (Finsupp.mapDomain_mapRange _ _ _ _ (fun a b => add_smul a b z)).symm

end GlobalComplexBasis

section ActualComplexCoefficient

variable {G : Type u} [Group G]
    (P : ObjectProperty (Orbit G)) (hf : ∀ K, P K → Finite K.subgroup) (k : ℤ)

abbrev actualEvenComplexCoeff : P.FullSubcategory ⥤ ModuleCat.{max u 1} ℚ :=
  tensorCoefficient.{u,1,1} (P.ι ⋙ rationalProjectiveLDiagram G (2*k)) relativeComplexScalar.{u}

abbrev globalEvenComplexCoeff : P.FullSubcategory ⥤ ModuleCat.{max u 1} ℚ :=
  tensorCoefficient.{u,u,1} (globalConjugacyOrbitCoeff P) relativeComplexScalar.{u}

def actualComplexCoeffLinearEquiv (K : P.FullSubcategory) :
    (actualEvenComplexCoeff P k).obj K ≃ₗ[ℚ] (globalEvenComplexCoeff P).obj K := by
  letI : Finite K.obj.subgroup := hf K.obj K.property
  letI : Fintype K.obj.subgroup := Fintype.ofFinite _
  exact (relativeComplexCharacter K.obj.subgroup k).trans (globalComplexBasisEquiv P K).symm

theorem linearEquiv_trans_symm_natural
    {A B C A' B' C' : Type*}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup C] [Module ℚ C] [AddCommGroup A'] [Module ℚ A']
    [AddCommGroup B'] [Module ℚ B'] [AddCommGroup C'] [Module ℚ C']
    (a : A →ₗ[ℚ] A') (b : B →ₗ[ℚ] B') (c : C →ₗ[ℚ] C')
    (e : A ≃ₗ[ℚ] C) (e' : A' ≃ₗ[ℚ] C') (d : B ≃ₗ[ℚ] C) (d' : B' ≃ₗ[ℚ] C')
    (he : e'.toLinearMap.comp a = c.comp e.toLinearMap)
    (hd : d'.toLinearMap.comp b = c.comp d.toLinearMap) :
    (e'.trans d'.symm).toLinearMap.comp a = b.comp (e.trans d.symm).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply d'.injective
  change d' (d'.symm (e' (a x))) = d' (b (d.symm (e x)))
  rw [LinearEquiv.apply_symm_apply]
  have h1 := DFunLike.congr_fun he x
  have h2 := DFunLike.congr_fun hd (d.symm (e x))
  change e' (a x) = c (e x) at h1
  change d' (b (d.symm (e x))) = c (d (d.symm (e x))) at h2
  rw [LinearEquiv.apply_symm_apply] at h2
  exact h1.trans h2.symm

set_option backward.isDefEq.respectTransparency false in
theorem actualComplexCoeffLinearEquiv_natural {K L : P.FullSubcategory} (f : K ⟶ L) :
    (actualEvenComplexCoeff P k).map f ≫ ModuleCat.ofHom (actualComplexCoeffLinearEquiv P hf k L).toLinearMap =
      ModuleCat.ofHom (actualComplexCoeffLinearEquiv P hf k K).toLinearMap ≫
        (globalEvenComplexCoeff P).map f := by
  let _ : Finite K.obj.subgroup := hf K.obj K.property
  let _ : Finite L.obj.subgroup := hf L.obj L.property
  let _ : Fintype K.obj.subgroup := Fintype.ofFinite _
  let _ : Fintype L.obj.subgroup := Fintype.ofFinite _
  let a := ((actualEvenComplexCoeff P k).map f).hom
  let b := ((globalEvenComplexCoeff P).map f).hom
  let c := Finsupp.lmapDomain (relativeComplexScalar.{u} : Type (max u 1)) ℚ
    (ConjClasses.map (algebraicOrbitMapSubgroupHom (globalOrbitMap P f)))
  have ha : (relativeComplexCharacter L.obj.subgroup k).toLinearMap.comp a =
      c.comp (relativeComplexCharacter K.obj.subgroup k).toLinearMap := by
    apply TensorProduct.ext'
    intro x z
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.add_tmul,map_add] at hx hy ⊢; rw [hx,hy]
    | tmul r y =>
      have h := DFunLike.congr_fun (relativeComplexCharacter_natural k (globalOrbitMap P f))
        ((r ⊗ₜ[ℤ] y) ⊗ₜ[ℚ] z)
      exact h
  apply ModuleCat.hom_ext
  exact linearEquiv_trans_symm_natural a b c
    (relativeComplexCharacter K.obj.subgroup k) (relativeComplexCharacter L.obj.subgroup k)
    (globalComplexBasisEquiv P K) (globalComplexBasisEquiv P L)
    ha (globalComplexBasisEquiv_natural P f)

def actualComplexCoeffIso :
    actualEvenComplexCoeff P k ≅ globalEvenComplexCoeff P :=
  NatIso.ofComponents (fun K => (actualComplexCoeffLinearEquiv P hf k K).toModuleIso)
    (actualComplexCoeffLinearEquiv_natural P hf k)

end ActualComplexCoefficient

section TensorReflection

variable {V : ModuleCat.{u} ℚ} (z : V) (r : V →ₗ[ℚ] ℚ) (hr : r z = 1)

def tensorInsertNatural : 𝟭 (ModuleCat.{u} ℚ) ⟶ relativeTensorFunctor.{u,u} V where
  app X := ModuleCat.ofHom ((TensorProduct.mk ℚ X V).flip z)
  naturality _ _ f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

def tensorProjectNatural : relativeTensorFunctor.{u,u} V ⟶ 𝟭 (ModuleCat.{u} ℚ) where
  app X := ModuleCat.ofHom ((TensorProduct.rid ℚ X).toLinearMap.comp (TensorProduct.map LinearMap.id r))
  naturality X Y f := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change r y • f x = f (r y • x)
    rw [map_smul]

include hr in
theorem tensorInsertProjectNatural (X : ModuleCat.{u} ℚ) :
    (tensorInsertNatural z).app X ≫ (tensorProjectNatural r).app X = 𝟙 X := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change r z • x = x
  rw [hr,one_smul]

variable {X Y : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : X ⟶ Y)

def tensorInsertChainMap (X : ChainComplex (ModuleCat.{u} ℚ) ℕ) :
    X ⟶ ((relativeTensorFunctor.{u,u} V).mapHomologicalComplex _).obj X :=
  ((tensorInsertNatural z).mapHomologicalComplex _).app X

def tensorProjectChainMap (X : ChainComplex (ModuleCat.{u} ℚ) ℕ) :
    ((relativeTensorFunctor.{u,u} V).mapHomologicalComplex _).obj X ⟶ X :=
  ((tensorProjectNatural r).mapHomologicalComplex _).app X

theorem tensorInsertChainMap_natural :
    f ≫ tensorInsertChainMap z Y =
      tensorInsertChainMap z X ≫ ((relativeTensorFunctor.{u,u} V).mapHomologicalComplex _).map f :=
  ((tensorInsertNatural z).mapHomologicalComplex _).naturality f

theorem tensorProjectChainMap_natural :
    ((relativeTensorFunctor.{u,u} V).mapHomologicalComplex _).map f ≫ tensorProjectChainMap r Y =
      tensorProjectChainMap r X ≫ f :=
  ((tensorProjectNatural r).mapHomologicalComplex _).naturality f

include hr in
theorem tensorInsertProjectChainMap (X : ChainComplex (ModuleCat.{u} ℚ) ℕ) :
    tensorInsertChainMap z X ≫ tensorProjectChainMap r X = 𝟙 X := by
  ext1 n
  exact tensorInsertProjectNatural z r hr (X.X n)

include hr in
theorem tensorReflectQuasiIso
    (h : QuasiIso (((relativeTensorFunctor.{u,u} V).mapHomologicalComplex _).map f)) : QuasiIso f := by
  rw [quasiIso_iff]
  intro p
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let F := homologyMap (((relativeTensorFunctor.{u,u} V).mapHomologicalComplex _).map f) p
  have hF : IsIso F := inferInstanceAs (IsIso (homologyMap
    (((relativeTensorFunctor.{u,u} V).mapHomologicalComplex _).map f) p))
  let iX := homologyMap (tensorInsertChainMap z X) p
  let iY := homologyMap (tensorInsertChainMap z Y) p
  let pX := homologyMap (tensorProjectChainMap r X) p
  let pY := homologyMap (tensorProjectChainMap r Y) p
  have hX : iX ≫ pX = 𝟙 _ := by
    change homologyMap (tensorInsertChainMap z X) p ≫ homologyMap (tensorProjectChainMap r X) p = _
    rw [←homologyMap_comp,tensorInsertProjectChainMap z r hr,homologyMap_id]
  have hY : iY ≫ pY = 𝟙 _ := by
    change homologyMap (tensorInsertChainMap z Y) p ≫ homologyMap (tensorProjectChainMap r Y) p = _
    rw [←homologyMap_comp,tensorInsertProjectChainMap z r hr,homologyMap_id]
  have hi : homologyMap f p ≫ iY = iX ≫ F := by
    change homologyMap f p ≫ homologyMap (tensorInsertChainMap z Y) p =
      homologyMap (tensorInsertChainMap z X) p ≫ homologyMap _ p
    rw [←homologyMap_comp,←homologyMap_comp,tensorInsertChainMap_natural]
  have hp : F ≫ pY = pX ≫ homologyMap f p := by
    change homologyMap _ p ≫ homologyMap (tensorProjectChainMap r Y) p =
      homologyMap (tensorProjectChainMap r X) p ≫ homologyMap f p
    rw [←homologyMap_comp,←homologyMap_comp,tensorProjectChainMap_natural]
  exact ⟨⟨iY ≫ inv F ≫ pX,by rw [←Category.assoc,hi,Category.assoc,IsIso.hom_inv_id_assoc,hX],
    by rw [Category.assoc,Category.assoc,←hp,IsIso.inv_hom_id_assoc,hY]⟩⟩

end TensorReflection

section ActualRelativeEven

variable {G : Type u} [Group G] {P Q : ObjectProperty (Orbit G)} (h : P ≤ Q)
    (hf : ∀ K, P K → Finite K.subgroup) (hf' : ∀ K, Q K → Finite K.subgroup) (k : ℤ)

def actualEvenComplexCoeffMap :
    actualEvenComplexCoeff P k ⟶ ObjectProperty.ιOfLE h ⋙ actualEvenComplexCoeff Q k :=
  tensorCoefficientTransform.{u,1,1} (P.ι ⋙ rationalProjectiveLDiagram G (2*k))
    relativeComplexScalar.{u} (Q.ι ⋙ rationalProjectiveLDiagram G (2*k)) (ObjectProperty.ιOfLE h) (𝟙 _)

def globalEvenComplexCoeffMap :
    globalEvenComplexCoeff P ⟶ ObjectProperty.ιOfLE h ⋙ globalEvenComplexCoeff Q :=
  tensorCoefficientTransform.{u,u,1} (globalConjugacyOrbitCoeff P)
    relativeComplexScalar.{u} (globalConjugacyOrbitCoeff Q) (ObjectProperty.ιOfLE h) (globalConjugacyOrbitCoeffMap h)

set_option backward.isDefEq.respectTransparency false in
theorem globalConjugacyOrbitCoeffMap_app_id (K : P.FullSubcategory) :
    (globalConjugacyOrbitCoeffMap h).app K = 𝟙 _ := by
  change sumModuleMap (fun c => (finiteConjugacyOrbitDiagramTransform h c).app K) = 𝟙 _
  have h' : (fun c => (finiteConjugacyOrbitDiagramTransform h c).app K) =
      (fun c => 𝟙 ((finiteConjugacyOrbitDiagram P c).obj K)) := by
    funext c
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change Finsupp.mapDomain (orbitPointTransform (G:=elementCentralizer (finiteConjRepresentative c))
        (fixedOrbitPoints (finiteConjRepresentative c) P)
        (fixedOrbitPoints (finiteConjRepresentative c) Q) (ObjectProperty.ιOfLE h)
        (fixedOrbitPointsInclusion (finiteConjRepresentative c) h)
        (fixedOrbitPointsInclusion_equivariant (finiteConjRepresentative c) h) K) a = a
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [Finsupp.mapDomain_add,ha,hb]
    | single x r =>
      refine Quotient.inductionOn x ?_
      intro y
      rw [Finsupp.mapDomain_single]
      rfl
  rw [h']
  exact sumModuleMap_id _

theorem globalEvenComplexCoeffMap_app_id (K : P.FullSubcategory) :
    (globalEvenComplexCoeffMap h).app K = 𝟙 _ := by
  change (relativeTensorFunctor.{u,1} relativeComplexScalar.{u}).map
    ((globalConjugacyOrbitCoeffMap h).app K) = _
  exact (congrArg (relativeTensorFunctor.{u,1} relativeComplexScalar.{u}).map
    (globalConjugacyOrbitCoeffMap_app_id h K)).trans
      ((relativeTensorFunctor.{u,1} relativeComplexScalar.{u}).map_id _)

set_option backward.isDefEq.respectTransparency false in
theorem actualComplexCoeffIso_inclusion (K : P.FullSubcategory) :
    (actualEvenComplexCoeffMap h k).app K ≫
      (actualComplexCoeffIso Q hf' k).hom.app ((ObjectProperty.ιOfLE h).obj K) =
    (actualComplexCoeffIso P hf k).hom.app K ≫ (globalEvenComplexCoeffMap h).app K := by
  rw [globalEvenComplexCoeffMap_app_id]
  change (relativeTensorFunctor.{max u 1,1} relativeComplexScalar.{u}).map (𝟙 _) ≫ _ = _ ≫
    𝟙 ((globalEvenComplexCoeff P).obj K)
  rw [CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
  rfl

def actualEvenComplexBarMap :
    moduleBarComplex.{u,1} (actualEvenComplexCoeff P k) ⟶
      moduleBarComplex.{u,1} (actualEvenComplexCoeff Q k) :=
  (alternatingFaceMapComplex _).map (moduleBarTransform.{u,1} _ _ (ObjectProperty.ιOfLE h)
    (actualEvenComplexCoeffMap h k))

def globalEvenComplexBarMap :
    moduleBarComplex.{u,1} (globalEvenComplexCoeff P) ⟶
      moduleBarComplex.{u,1} (globalEvenComplexCoeff Q) :=
  (alternatingFaceMapComplex _).map (moduleBarTransform.{u,1} _ _ (ObjectProperty.ιOfLE h)
    (globalEvenComplexCoeffMap h))

set_option backward.isDefEq.respectTransparency false in
theorem actualEvenComplexBarMap_compatible_simplicial :
    moduleBarTransform.{u,1} (actualEvenComplexCoeff P k) (actualEvenComplexCoeff Q k)
      (ObjectProperty.ιOfLE h) (actualEvenComplexCoeffMap h k) ≫
      (moduleBarCoefficientIso.{u,1} (actualComplexCoeffIso Q hf' k)).hom =
    (moduleBarCoefficientIso.{u,1} (actualComplexCoeffIso P hf k)).hom ≫
      moduleBarTransform.{u,1} (globalEvenComplexCoeff P) (globalEvenComplexCoeff Q)
        (ObjectProperty.ιOfLE h) (globalEvenComplexCoeffMap h) := by
  change _ ≫ moduleBarTransform.{u,1} (actualEvenComplexCoeff Q k) (globalEvenComplexCoeff Q)
    (𝟭 Q.FullSubcategory) (actualComplexCoeffIso Q hf' k).hom =
      moduleBarTransform.{u,1} (actualEvenComplexCoeff P k) (globalEvenComplexCoeff P)
        (𝟭 P.FullSubcategory) (actualComplexCoeffIso P hf k).hom ≫ _
  rw [moduleBarTransform_comp,moduleBarTransform_comp]
  congr 1
  apply NatTrans.ext
  funext K
  exact actualComplexCoeffIso_inclusion h hf hf' k K

theorem actualEvenComplexBarMap_compatible :
    actualEvenComplexBarMap h k ≫ (moduleBarComplexCoefficientIso.{u,1} (actualComplexCoeffIso Q hf' k)).hom =
    (moduleBarComplexCoefficientIso.{u,1} (actualComplexCoeffIso P hf k)).hom ≫ globalEvenComplexBarMap h :=
  (CategoryTheory.Functor.map_comp _ _ _).symm.trans
    ((congrArg ((alternatingFaceMapComplex (ModuleCat.{max u 1} ℚ)).map)
      (actualEvenComplexBarMap_compatible_simplicial h hf hf' k)).trans (CategoryTheory.Functor.map_comp _ _ _))

include hf hf' in
theorem globalEvenComplexBarMap_quasiIso
    (hP : Orbit.FiniteCyclicOrbits G ≤ P) (hQ : Orbit.FiniteCyclicOrbits G ≤ Q) :
    QuasiIso (globalEvenComplexBarMap h) := by
  let E := (relativeTensorFunctor.{u,1} relativeComplexScalar.{u}).mapHomotopyEquiv
    (globalConjugacyOrbitBarHomotopyEquiv h hf hf' hP hQ)
  have he : E.hom = ((relativeTensorFunctor.{u,1} relativeComplexScalar.{u}).mapHomologicalComplex _).map
      (globalConjugacyOrbitBarMap h) := by
    rw [←globalConjugacyOrbitBarHomotopyEquiv_hom h hf hf' hP hQ]
    rfl
  have hp : QuasiIso E.hom := inferInstance
  rw [he] at hp
  have h2 : QuasiIso (((relativeTensorFunctor.{u,1} relativeComplexScalar.{u}).mapHomologicalComplex _).map
      (globalConjugacyOrbitBarMap h) ≫
      (tensorBarChainIso.{u,u,1} (globalConjugacyOrbitCoeff Q) relativeComplexScalar.{u}).hom) := inferInstance
  have hcomp : ((relativeTensorFunctor.{u,1} relativeComplexScalar.{u}).mapHomologicalComplex _).map
      (globalConjugacyOrbitBarMap h) ≫
      (tensorBarChainIso.{u,u,1} (globalConjugacyOrbitCoeff Q) relativeComplexScalar.{u}).hom =
    (tensorBarChainIso.{u,u,1} (globalConjugacyOrbitCoeff P) relativeComplexScalar.{u}).hom ≫
      globalEvenComplexBarMap h := tensorBarChainIso_natural.{u,u,1} _ _ _ _ _
  rw [hcomp] at h2
  have hi : IsIso (tensorBarChainIso.{u,u,1} (globalConjugacyOrbitCoeff P) relativeComplexScalar.{u}).hom :=
    Iso.isIso_hom _
  have hqi : QuasiIso (tensorBarChainIso.{u,u,1} (globalConjugacyOrbitCoeff P) relativeComplexScalar.{u}).hom := inferInstance
  exact quasiIso_of_comp_left _ _ (hφ := hqi) (hφφ' := h2)

include hf hf' in
theorem actualEvenComplexBarMap_quasiIso
    (hP : Orbit.FiniteCyclicOrbits G ≤ P) (hQ : Orbit.FiniteCyclicOrbits G ≤ Q) :
    QuasiIso (actualEvenComplexBarMap h k) := by
  have := globalEvenComplexBarMap_quasiIso h hf hf' hP hQ
  have hq : QuasiIso ((moduleBarComplexCoefficientIso.{u,1} (actualComplexCoeffIso P hf k)).hom ≫
      globalEvenComplexBarMap h) := inferInstance
  rw [←actualEvenComplexBarMap_compatible h hf hf' k] at hq
  exact quasiIso_of_comp_right _ _ (hφφ' := hq)

end ActualRelativeEven

section RelativeAssemblyActual

theorem relativeComplexScalar_existsFunctional :
    ∃ r : (relativeComplexScalar.{u} : Type (max u 1)) →ₗ[ℚ] ℚ,
      r (ULift.up 1) = 1 := by
  let V := (relativeComplexScalar.{u} : Type (max u 1))
  let i := LinearMap.toSpanSingleton ℚ V (ULift.up (1:ℂ))
  have hi : Function.Injective i := by
    intro a b h
    have he := congrArg ULift.down h
    change a • (1:ℂ) = b • (1:ℂ) at he
    simpa [Algebra.smul_def] using he
  obtain ⟨r,hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨r,?_⟩
  have h := DFunLike.congr_fun hr (1:ℚ)
  change r ((1:ℚ) • (ULift.up (1:ℂ))) = 1 at h
  rwa [one_smul] at h

variable {G : Type u} [Group G] {P Q : ObjectProperty (Orbit G)} (h : P ≤ Q)
    (hf : ∀ K, P K → Finite K.subgroup) (hf' : ∀ K, Q K → Finite K.subgroup)

include hf hf' in
theorem relativeAssemblyBarMap_even_quasiIso
    (hP : Orbit.FiniteCyclicOrbits G ≤ P) (hQ : Orbit.FiniteCyclicOrbits G ≤ Q) (k : ℤ) :
    QuasiIso (familyBarComparison P Q h (2*k)) := by
  have := actualEvenComplexBarMap_quasiIso h hf hf' k hP hQ
  have h2 : QuasiIso ((tensorBarChainIso.{u,1,1} (P.ι ⋙ rationalProjectiveLDiagram G (2*k))
      relativeComplexScalar.{u}).hom ≫ actualEvenComplexBarMap h k) := inferInstance
  have hc : ((relativeTensorFunctor.{max u 1,1} relativeComplexScalar.{u}).mapHomologicalComplex _).map
      (familyBarComparison P Q h (2*k)) ≫
      (tensorBarChainIso.{u,1,1} (Q.ι ⋙ rationalProjectiveLDiagram G (2*k)) relativeComplexScalar.{u}).hom =
    (tensorBarChainIso.{u,1,1} (P.ι ⋙ rationalProjectiveLDiagram G (2*k)) relativeComplexScalar.{u}).hom ≫
      actualEvenComplexBarMap h k := tensorBarChainIso_natural.{u,1,1} _ _ _ _ _
  rw [←hc] at h2
  have hi : QuasiIso (((relativeTensorFunctor.{max u 1,1} relativeComplexScalar.{u}).mapHomologicalComplex _).map
      (familyBarComparison P Q h (2*k))) := by
    have hi : IsIso (tensorBarChainIso.{u,1,1} (Q.ι ⋙ rationalProjectiveLDiagram G (2*k))
      relativeComplexScalar.{u}).hom := Iso.isIso_hom _
    have hqi : QuasiIso (tensorBarChainIso.{u,1,1} (Q.ι ⋙ rationalProjectiveLDiagram G (2*k))
      relativeComplexScalar.{u}).hom := inferInstance
    exact quasiIso_of_comp_right _ _ (hφ := hqi) (hφφ' := h2)
  obtain ⟨r,hr⟩ := relativeComplexScalar_existsFunctional.{u}
  exact tensorReflectQuasiIso (ULift.up 1) r hr (familyBarComparison P Q h (2*k)) hi

include hf in
theorem oddFamilyBarSubsingleton (n : ℤ) (hn : Odd n) (p : ℕ) :
    Subsingleton ((familyBarComplex P n).X p) := by
  let _ (K : P.FullSubcategory) : Finite K.obj.subgroup := hf K.obj K.property
  let _ (K : P.FullSubcategory) : Subsingleton ((P.ι ⋙ rationalProjectiveLDiagram G n).obj K) :=
    rationalAlgebraicOrbit_odd_subsingleton K.obj.subgroup n hn
  change Subsingleton (ModuleBarSpace.{u,1} (P.ι ⋙ rationalProjectiveLDiagram G n) (op ⦋p⦌))
  exact ⟨fun a b => DFinsupp.ext fun x => Subsingleton.elim _ _⟩

include hf hf' in
theorem relativeAssemblyBarMap_odd_isIso (n : ℤ) (hn : Odd n) :
    IsIso (familyBarComparison P Q h n) := by
  let _ (p : ℕ) : IsIso ((familyBarComparison P Q h n).f p) := by
    let _ := oddFamilyBarSubsingleton (P:=P) hf n hn p
    let _ := oddFamilyBarSubsingleton (P:=Q) hf' n hn p
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun y => ⟨0,Subsingleton.elim _ _⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

theorem relativeCyclicFinite_quasiIso (G : Type u) [Group G] (q : ℤ) :
    QuasiIso (familyBarComparison (Orbit.FiniteCyclicOrbits G) (Orbit.FiniteOrbits G)
      (Orbit.finiteCyclic_le_finite G) q) := by
  rcases Int.even_or_odd q with he | ho
  · obtain ⟨k,hk⟩ := he
    have hq : q = 2*k := by omega
    rw [hq]
    exact relativeAssemblyBarMap_even_quasiIso (Orbit.finiteCyclic_le_finite G)
      (fun _ h => h.1) (fun _ h => h) le_rfl (Orbit.finiteCyclic_le_finite G) k
  · have := relativeAssemblyBarMap_odd_isIso (Orbit.finiteCyclic_le_finite G)
      (fun _ h => h.1) (fun _ h => h) q ho
    infer_instance

theorem relativeCyclicFinite_bijective (G : Type u) [Group G] (q : ℤ) (p : ℕ) :
    Function.Bijective (relativeCyclicFiniteMap G q p) := by
  have h := relativeCyclicFinite_quasiIso G q
  have hi : IsIso (relativeCyclicFiniteMap G q p) := inferInstanceAs (IsIso (homologyMap
    (familyBarComparison (Orbit.FiniteCyclicOrbits G) (Orbit.FiniteOrbits G)
      (Orbit.finiteCyclic_le_finite G) q) p))
  exact (ConcreteCategory.isIso_iff_bijective _).mp hi

end RelativeAssemblyActual

end Novikov
