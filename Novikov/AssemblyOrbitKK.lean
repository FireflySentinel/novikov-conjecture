module

public import Novikov.AssemblyReducedSource
public import Novikov.AssemblyTarget
public import Novikov.KKTheorem
public import Novikov.AssemblyFunctorLift
public import Novikov.AssemblyProjectiveStability
public import Novikov.AssemblyTransportNaturality
public import Novikov.VanishingDirected
public import Novikov.OrbitSpectrumHomology
public import Novikov.RationalBarCofiber
public import Bost.KK.Coproduct.Pullback
public import Bost.KK.Descent.Factorization.SplitExact
public import Bost.KK.Gluing.Paste

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Bost Bost.KK Bost.MeyerNest Bost.Criterion
open scoped Classical unitInterval TensorProduct

namespace Novikov.KK

variable {G : Type} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]

abbrev orbitSpectrumPointwiseChain (valid : StrictProjectiveAdTransport) (K : Orbit G) :
    StarObj.{0} ℂ G ⥤ AssemblyChainComplex :=
  orbitReducedSpectrumFunctor valid ⋙ (evaluation _ _).obj K

def orbitSpectrumPointwiseHomology (valid : StrictProjectiveAdTransport) (K : Orbit G) (j : ℤ) :
    StarObj.{0} ℂ G ⥤ AddCommGrpCat.{1} :=
  orbitSpectrumPointwiseChain valid K ⋙ homologyFunctor _ _ j ⋙ forget₂ _ _

abbrev orbitRestrictedProjectiveLift (K : Orbit G) (j : ℤ) : StarObj.{0} ℂ G ⥤ AddCommGrpCat.{1} :=
  toKK ⋙ Bost.KK.res K.subgroup ⋙ projectiveLift j

abbrev OrbitSpectrumKKIdentification (valid : StrictProjectiveAdTransport) :=
  ∀ (K : Orbit G) (j : ℤ), orbitSpectrumPointwiseHomology valid K j ≅ orbitRestrictedProjectiveLift K j

def orbitTransportProjectiveMap (K : Orbit G) (j : ℤ) {X Y : Obj.{0} ℂ G} (f : EquivHom X Y) :
    ReducedTransportRationalL (S:=G ⧸ K.subgroup) X.alg.action j →ₗ[ℤ]
      ReducedTransportRationalL (S:=G ⧸ K.subgroup) Y.alg.action j :=
  reducedTransportCoefficientLMap (S:=G ⧸ K.subgroup) X.alg.action Y.alg.action f.toHom f.equivariant j

omit [Countable G] [DiscreteTopology G] in
theorem orbitTransportProjectiveMap_id (K : Orbit G) (j : ℤ) (X : Obj.{0} ℂ G) :
    orbitTransportProjectiveMap K j (EquivHom.id X) = LinearMap.id :=
  reducedTransportCoefficientLMap_id (S:=G ⧸ K.subgroup) X.alg.action j

omit [Countable G] [DiscreteTopology G] in
theorem orbitTransportProjectiveMap_comp (K : Orbit G) (j : ℤ) {X Y Z : Obj.{0} ℂ G}
    (f : EquivHom X Y) (g : EquivHom Y Z) :
    (orbitTransportProjectiveMap K j g).comp (orbitTransportProjectiveMap K j f) =
      orbitTransportProjectiveMap K j (EquivHom.comp f g) :=
  reducedTransportCoefficientLMap_comp (S:=G ⧸ K.subgroup) X.alg.action Y.alg.action Z.alg.action
    f.toHom f.equivariant g.toHom g.equivariant j

def orbitTransportProjectiveObj (K : Orbit G) (j : ℤ) (X : Obj.{0} ℂ G) : AddCommGrpCat.{1} :=
  AddCommGrpCat.of (ReducedTransportRationalL (S:=G ⧸ K.subgroup) X.alg.action j)

def orbitTransportProjectiveGroups (K : Orbit G) (j : ℤ) :
    StarObj.{0} ℂ G ⥤ AddCommGrpCat.{1} where
  obj X := orbitTransportProjectiveObj K j X
  map f := AddCommGrpCat.ofHom (orbitTransportProjectiveMap K j f).toAddMonoidHom
  map_id X := by
    apply AddCommGrpCat.hom_ext
    exact congrArg LinearMap.toAddMonoidHom (orbitTransportProjectiveMap_id K j X)
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    exact congrArg LinearMap.toAddMonoidHom (orbitTransportProjectiveMap_comp K j f g).symm

def orbitTransportIsotropyIso (K : Orbit G) (s : G ⧸ K.subgroup) (j : ℤ) (X : Obj.{0} ℂ G) :
    AddCommGrpCat.of (ReducedProjectiveRationalL
        (CrossedProduct (X.alg.action.restrict (MulAction.stabilizer G s).subtype)) j) ≅
      orbitTransportProjectiveObj K j X :=
  (isotropyReducedProjectiveEquiv (S:=G ⧸ K.subgroup) X.alg.action s j).toAddEquiv.toAddCommGrpIso

omit [Countable G] [DiscreteTopology G] in
theorem orbitTransportIsotropyIso_natural (K : Orbit G) (s : G ⧸ K.subgroup) (j : ℤ)
    {X Y : Obj.{0} ℂ G} (f : EquivHom X Y) :
    (projectiveF (G:=MulAction.stabilizer G s) j).map
          (f.pullback (MulAction.stabilizer G s).subtype continuous_subtype_val) ≫
        (orbitTransportIsotropyIso K s j Y).hom =
      (orbitTransportIsotropyIso K s j X).hom ≫
        AddCommGrpCat.ofHom (orbitTransportProjectiveMap K j f).toAddMonoidHom := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  exact (isotropyReducedProjectiveEquiv_coefficient (S:=G ⧸ K.subgroup)
    X.alg.action Y.alg.action f.toHom f.equivariant s j x).symm

def orbitTransportIsotropyKK (K : Orbit G) (s : G ⧸ K.subgroup) (j : ℤ) :
    toKK ⋙ Bost.KK.res (MulAction.stabilizer G s) ⋙ projectiveLift j ≅
      orbitTransportProjectiveGroups K j :=
  NatIso.ofComponents
    (fun X => (projectiveLiftComparison j).app
        (((X : Obj.{0} ℂ G).res (MulAction.stabilizer G s)) : StarObj.{0} ℂ (MulAction.stabilizer G s)) ≪≫
      orbitTransportIsotropyIso K s j X)
    (fun {X Y} f => by
      let H := MulAction.stabilizer G s
      let fH := (show EquivHom (X : Obj.{0} ℂ G) Y from f).pullback H.subtype continuous_subtype_val
      change (projectiveLift j).map ((Bost.KK.res H).map (ofHom f)) ≫
          (projectiveLiftComparison j).hom.app (((Y : Obj.{0} ℂ G).res H) : StarObj.{0} ℂ H) ≫
            (orbitTransportIsotropyIso K s j Y).hom =
        ((projectiveLiftComparison j).hom.app (((X : Obj.{0} ℂ G).res H) : StarObj.{0} ℂ H) ≫
          (orbitTransportIsotropyIso K s j X).hom) ≫
            AddCommGrpCat.ofHom (orbitTransportProjectiveMap K j f).toAddMonoidHom
      rw [show (Bost.KK.res H).map (ofHom f) = ofHom fH from KKCone.res_ofHom H f]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (orbitTransportIsotropyIso K s j Y).hom)
          ((projectiveLiftComparison j).hom.naturality fH)).trans
          ((Category.assoc _ _ _).trans
            ((congrArg ((projectiveLiftComparison j).hom.app
                (((X : Obj.{0} ℂ G).res H) : StarObj.{0} ℂ H) ≫ ·)
              (orbitTransportIsotropyIso_natural K s j f)).trans (Category.assoc _ _ _).symm))))

def orbitTransportProjectiveKK (K : Orbit G) (j : ℤ) :
    orbitTransportProjectiveGroups K j ≅ orbitRestrictedProjectiveLift K j := by
  let s : G ⧸ K.subgroup := ((1:G) : G ⧸ K.subgroup)
  have hs : MulAction.stabilizer G s = K.subgroup := MulAction.stabilizer_quotient _
  exact (orbitTransportIsotropyKK K s j).symm ≪≫
    eqToIso (congrArg (fun H : Subgroup G => toKK ⋙ Bost.KK.res H ⋙ projectiveLift j) hs)

def orbitSpectrumKKIdentification_of_transport (valid : StrictProjectiveAdTransport)
    (h : ∀ (K : Orbit G) (j : ℤ),
      orbitSpectrumPointwiseHomology valid K j ≅ orbitTransportProjectiveGroups K j) :
    OrbitSpectrumKKIdentification (G:=G) valid :=
  fun K j => h K j ≪≫ orbitTransportProjectiveKK K j

structure AssemblyTransportHomologyIdentification (valid : StrictProjectiveAdTransport) where
  iso : ∀ {A : Type} [CStarAlgebra A] (α : IsometricAction ℂ G A) [α.PreservesStar]
    (K : Orbit G) (j : ℤ),
    ((transportOrbitProjectiveSpectrum valid α).obj K).homology j ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] TransportProjectiveL (S:=G ⧸ K.subgroup) α j)
  coefficient : ∀ {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a) = β g (f a)) (K : Orbit G) (j : ℤ)
    (x : ((transportOrbitProjectiveSpectrum valid α).obj K).homology j),
    iso β K j (homologyMap ((transportOrbitCoefficientSpectrumMap valid α β f hf).app K) j x) =
      rationalTransportCoefficientLMap (S:=G ⧸ K.subgroup) α β f hf j (iso α K j x)
  orbit : ∀ {A : Type} [CStarAlgebra A] (α : IsometricAction ℂ G A) [α.PreservesStar]
    {K L : Orbit G} (f : K ⟶ L) (j : ℤ)
    (x : ((transportOrbitProjectiveSpectrum valid α).obj K).homology j),
    iso α L j (homologyMap ((transportOrbitProjectiveSpectrum valid α).map f) j x) =
      rationalTransportLMap α f j (iso α K j x)

def AssemblyTransportHomologyIdentification.reduced {valid : StrictProjectiveAdTransport}
    (e : AssemblyTransportHomologyIdentification (G:=G) valid) {A : Type} [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] (K : Orbit G) (j : ℤ) :
    ((reducedOrbitRationalSpectrumDiagram valid α).obj K).homology j ≃ₗ[ℚ]
      ReducedTransportLQ (S:=G ⧸ K.subgroup) α j :=
  reducedOrbitHomologyLinearEquiv valid α j (fun L => e.iso (cstarUnitizationAction α) L j)
    (fun L => e.iso (AlgebraicTransport.trivialAction (G:=G)) L j)
    (fun L x => e.coefficient (cstarUnitizationAction α) AlgebraicTransport.trivialAction
      transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant α) L j x) K

def AssemblyTransportHomologyIdentification.reducedDiagram {valid : StrictProjectiveAdTransport}
    (e : AssemblyTransportHomologyIdentification (G:=G) valid) {A : Type} [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] (j : ℤ) :
    reducedOrbitRationalSpectrumDiagram valid α ⋙ homologyFunctor (ModuleCat.{1} ℚ) (ComplexShape.down ℤ) j ≅
      reducedOrbitLQDiagram α j :=
  reducedOrbitSpectrumHomologyIsoOfTransport valid α j
    (fun K => e.iso (cstarUnitizationAction α) K j)
    (fun K => e.iso (AlgebraicTransport.trivialAction (G:=G)) K j)
    (fun K x => e.coefficient (cstarUnitizationAction α) AlgebraicTransport.trivialAction
      transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant α) K j x)
    (fun f x => e.orbit (cstarUnitizationAction α) f j x)

omit [Countable G] [TopologicalSpace G] [DiscreteTopology G] in
theorem AssemblyTransportHomologyIdentification.reduced_coefficient {valid : StrictProjectiveAdTransport}
    (e : AssemblyTransportHomologyIdentification (G:=G) valid) {A B : Type}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]
    (f : A →⋆ₙₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a)) (K : Orbit G) (j : ℤ)
    (x : ((reducedOrbitRationalSpectrumDiagram valid α).obj K).homology j) :
    e.reduced β K j (homologyMap ((reducedOrbitRationalSpectrumCoefficientMap valid α β f hf).app K) j x) =
      reducedTransportLQCoefficientMap (S:=G ⧸ K.subgroup) α β f hf j (e.reduced α K j x) := by
  apply Subtype.ext
  let a := (transportOrbitAugmentationSpectrumMap valid α).app K
  let b := (transportOrbitAugmentationSpectrumMap valid β).app K
  let u := (reducedOrbitRationalSpectrumCoefficientMap valid α β f hf).app K
  let v := (unitizedOrbitCoefficientSpectrumMap valid α β f hf).app K
  have hs : u ≫ kernel.ι b = kernel.ι a ≫ v := reducedOrbitCoefficientChainMap_ι valid α β f hf K
  have ht : homologyMap u j ≫ homologyMap (kernel.ι b) j =
      homologyMap (kernel.ι a) j ≫ homologyMap v j := by
    exact (homologyMap_comp _ _ _).symm.trans
      ((congrArg (fun φ => homologyMap φ j) hs).trans (homologyMap_comp _ _ _))
  have hx : homologyMap (kernel.ι b) j (homologyMap u j x) =
      homologyMap v j (homologyMap (kernel.ι a) j x) := ConcreteCategory.congr_hom ht x
  change e.iso (cstarUnitizationAction β) K j (homologyMap (kernel.ι b) j (homologyMap u j x)) =
    rationalTransportCoefficientLMap (S:=G ⧸ K.subgroup) (cstarUnitizationAction α)
      (cstarUnitizationAction β) (Unitization.starMap f) (unitizationCoefficientMap_equivariant α β f hf) j
      (e.iso (cstarUnitizationAction α) K j (homologyMap (kernel.ι a) j x))
  rw [hx]
  exact e.coefficient _ _ _ _ K j _

def AssemblyTransportHomologyIdentification.reducedIso {valid : StrictProjectiveAdTransport}
    (e : AssemblyTransportHomologyIdentification (G:=G) valid) (K : Orbit G) (j : ℤ) (X : Obj.{0} ℂ G) :
    (orbitSpectrumPointwiseHomology valid K j).obj (X : StarObj.{0} ℂ G) ≅
      orbitTransportProjectiveObj K j X :=
  (e.reduced X.alg.action K j).toAddEquiv.toAddCommGrpIso

omit [Countable G] [DiscreteTopology G] in
theorem AssemblyTransportHomologyIdentification.reducedIso_natural {valid : StrictProjectiveAdTransport}
    (e : AssemblyTransportHomologyIdentification (G:=G) valid) (K : Orbit G) (j : ℤ)
    {X Y : Obj.{0} ℂ G} (f : EquivHom X Y) :
    (orbitSpectrumPointwiseHomology valid K j).map (X := X) (Y := Y) f ≫ (e.reducedIso K j Y).hom =
      (e.reducedIso K j X).hom ≫
        AddCommGrpCat.ofHom (orbitTransportProjectiveMap K j f).toAddMonoidHom := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  exact e.reduced_coefficient X.alg.action Y.alg.action f.toHom f.equivariant K j x

def AssemblyTransportHomologyIdentification.toOrbitKK {valid : StrictProjectiveAdTransport}
    (e : AssemblyTransportHomologyIdentification (G:=G) valid) :
    OrbitSpectrumKKIdentification (G:=G) valid :=
  orbitSpectrumKKIdentification_of_transport valid (fun K j =>
    NatIso.ofComponents (fun X => e.reducedIso K j X)
      (fun f => e.reducedIso_natural K j f))

omit [Countable G] [DiscreteTopology G] in
theorem projectiveTopRestriction_crossedMap {X Y : Obj.{0} ℂ G} (f : EquivHom X Y) :
    (CrossedProduct.domainStarEquiv Y.alg.action (Subgroup.topEquiv (G:=G))).toNonUnitalStarAlgHom.comp
        (crossedMap (X := X.res (⊤ : Subgroup G)) (Y := Y.res (⊤ : Subgroup G))
          (f.pullback (⊤ : Subgroup G).subtype continuous_subtype_val)) =
      (crossedMap (X := X) (Y := Y) f).comp
        (CrossedProduct.domainStarEquiv X.alg.action (Subgroup.topEquiv (G:=G))).toNonUnitalStarAlgHom := by
  ext a t
  let u := Subgroup.topEquiv (G:=G)
  obtain ⟨s,rfl⟩ := u.surjective t
  exact (CrossedProduct.extend_apply (α := Y.alg.action) u.toMonoidHom u.injective
      (crossedMap (X := X.res (⊤ : Subgroup G)) (Y := Y.res (⊤ : Subgroup G))
        (f.pullback (⊤ : Subgroup G).subtype continuous_subtype_val) a) s).trans
    (congrArg f.toHom (CrossedProduct.extend_apply (α := X.alg.action) u.toMonoidHom u.injective a s)).symm

def projectiveTopRestrictionIso (j : ℤ) :
    toKK ⋙ Bost.KK.res (⊤ : Subgroup G) ⋙ projectiveLift j ≅ projectiveF (G:=G) j := by
  let H : Subgroup G := ⊤
  let e (X : StarObj.{0} ℂ G) :=
    CrossedProduct.domainStarEquiv (X : Obj.{0} ℂ G).alg.action (Subgroup.topEquiv (G:=G))
  let d (X : StarObj.{0} ℂ G) :
      (projectiveF (G:=H) j).obj (((X : Obj.{0} ℂ G).res H) : StarObj.{0} ℂ H) ≅
        (projectiveF (G:=G) j).obj X :=
    (InducedTransportProjective.mapEquiv (e X) j).toAddEquiv.toAddCommGrpIso
  refine NatIso.ofComponents (fun X =>
    (projectiveLiftComparison j).app (((X : Obj.{0} ℂ G).res H) : StarObj.{0} ℂ H) ≪≫ d X) ?_
  intro X Y f
  let fH := (show EquivHom (X : Obj.{0} ℂ G) Y from f).pullback H.subtype continuous_subtype_val
  let c (Z : StarObj.{0} ℂ G) := (projectiveLiftComparison j).hom.app
    (((Z : Obj.{0} ℂ G).res H) : StarObj.{0} ℂ H)
  change (projectiveLift j).map ((Bost.KK.res H).map (ofHom f)) ≫ c Y ≫ (d Y).hom =
    (c X ≫ (d X).hom) ≫ (projectiveF j).map f
  have he : (e Y).toNonUnitalStarAlgHom.comp (crossedMap fH) =
      (crossedMap f).comp (e X).toNonUnitalStarAlgHom :=
    projectiveTopRestriction_crossedMap (X := (X : Obj.{0} ℂ G)) (Y := (Y : Obj.{0} ℂ G)) f
  have hd : (projectiveF (G:=H) j).map fH ≫ (d Y).hom = (d X).hom ≫ (projectiveF (G:=G) j).map f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    exact InducedTransportProjective.map_square_apply
      (crossedMap fH) (e Y).toNonUnitalStarAlgHom (e X).toNonUnitalStarAlgHom (crossedMap f) he j x
  rw [show (Bost.KK.res H).map (ofHom f) = ofHom fH from KKCone.res_ofHom H f]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (d Y).hom) ((projectiveLiftComparison j).hom.naturality fH)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (c X ≫ ·) hd).trans (Category.assoc _ _ _).symm)))

def reducedAssemblyTargetComparison {valid : StrictProjectiveAdTransport}
    (e : OrbitSpectrumKKIdentification (G:=G) valid) (j : ℤ) :
    reducedAssemblyTarget (G:=G) valid j ≅ projectiveF j :=
  e (Orbit.terminal G) j ≪≫ projectiveTopRestrictionIso j

variable {valid : StrictProjectiveAdTransport} (e : OrbitSpectrumKKIdentification (G:=G) valid)

include e in
theorem orbitSpectrumPointwise_quasiIso_of_projectiveMap (K : Orbit G) {X Y : StarObj.{0} ℂ G} (f : X ⟶ Y)
    (hf : ∀ j, IsIso ((orbitRestrictedProjectiveLift K j).map f)) :
    QuasiIso ((orbitSpectrumPointwiseChain valid K).map f) := by
  constructor
  intro j
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  have h : IsIso ((orbitSpectrumPointwiseHomology valid K j).map f) :=
    (NatIso.isIso_map_iff (e K j) f).mpr (hf j)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (ConcreteCategory.bijective_of_isIso
    ((orbitSpectrumPointwiseHomology valid K j).map f))

include e in
theorem orbitSpectrumPointwise_quasiIso (K : Orbit G) {X Y : StarObj.{0} ℂ G} (f : X ⟶ Y)
    (hf : IsIso ((Bost.KK.res K.subgroup).map (toKK.map f))) :
    QuasiIso ((orbitSpectrumPointwiseChain valid K).map f) := by
  have := hf
  exact orbitSpectrumPointwise_quasiIso_of_projectiveMap e K f (fun j =>
    Functor.map_isIso (projectiveLift (G:=K.subgroup) j) ((Bost.KK.res K.subgroup).map (toKK.map f)))

include e in
theorem orbitSpectrumPointwise_acyclic (K : Orbit G) (X : Obj.{0} ℂ G)
    (hX : IsZero (X.res K.subgroup)) :
    ((orbitSpectrumPointwiseChain valid K).obj (X : StarObj.{0} ℂ G)).Acyclic := by
  intro j
  apply (exactAt_iff_isZero_homology _ _).mpr
  apply ModuleCat.isZero_iff_subsingleton.mpr
  let F := projectiveLift (G:=K.subgroup) j
  have hzero : IsZero (F.obj (X.res K.subgroup)) := F.map_isZero hX
  let ψ := (e K j).app (X : StarObj.{0} ℂ G)
  constructor
  intro x y
  apply (ConcreteCategory.bijective_of_isIso ψ.hom).injective
  have hz := (IsZero.iff_id_eq_zero _).mp hzero
  exact (ConcreteCategory.congr_hom hz (ψ.hom x)).trans
    ((ConcreteCategory.congr_hom hz (ψ.hom y)).symm)

include e in
theorem reducedAssemblySource_vanishesOnFiniteRestriction (X : Obj.{0} ℂ G)
    (hX : TrivialOnFinite X) (j : ℤ) :
    Subsingleton ((reducedAssemblySource valid j).obj (X : StarObj.{0} ℂ G)) :=
  reducedAssemblySource_subsingleton valid X (fun K => orbitSpectrumPointwise_acyclic e K.obj X
    (hX ⟨K.obj.subgroup,K.property⟩)) j

include e in
theorem reducedAssemblySource_map_iso_of_restriction {X Y : StarObj.{0} ℂ G} (f : X ⟶ Y)
    (hf : ∀ K : (Orbit.FiniteOrbits G).FullSubcategory,
      IsIso ((Bost.KK.res K.obj.subgroup).map (toKK.map f))) (j : ℤ) :
    IsIso ((reducedAssemblySource valid j).map f) :=
  reducedAssemblySource_map_isIso valid f
    (fun K => orbitSpectrumPointwise_quasiIso e K.obj f (hf K)) j

private def constantPathKKIso (X : Obj.{0} ℂ G) : X ≅ X.path where
  hom := ofHom (Factorization.Kernel.constHom X)
  inv := ofHom (X.ev 0)
  hom_inv_id := by
    rw [← ofHom_comp,← ofHom_id]
    exact congrArg ofHom (EquivHom.ext fun _ => rfl)
  inv_hom_id := by
    rw [← ofHom_comp,← ofHom_id]
    let h (t : unitInterval) := Gluing.restrictPath X ⟨fun s => t*s,continuous_const.mul continuous_id⟩
    have hh (f : X.path.alg.carrier) : Continuous fun t => (h t).toHom f := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact f.continuous.comp (continuous_fst.mul continuous_snd)
    exact Loop.homotopic h hh (fun f => ContinuousMap.ext fun s => congrArg f (zero_mul s))
      (fun f => ContinuousMap.ext fun s => congrArg f (one_mul s))

include e in
theorem reducedAssemblySource_homotopyInvariant_of_orbitKK (j : ℤ) :
    HomotopyInvariant (reducedAssemblySource (G:=G) valid j) := by
  apply reducedAssemblySource_homotopyInvariant
  intro Y K
  have : IsIso (ofHom (Factorization.Kernel.constHom Y)) := (constantPathKKIso Y).isIso_hom
  exact orbitSpectrumPointwise_quasiIso e K.obj (Factorization.Kernel.constHom Y)
    (Functor.map_isIso (Bost.KK.res K.obj.subgroup) (ofHom (Factorization.Kernel.constHom Y)))

private theorem orbitRestrictedProjective_isIso_of_starRestriction (K : Orbit G) (j : ℤ)
    {X Y : Obj.{0} ℂ G} (f : EquivHom X Y)
    (hf : IsIso ((projectiveF (G:=K.subgroup) j).map (f.pullback K.subgroup.subtype continuous_subtype_val))) :
    IsIso ((orbitRestrictedProjectiveLift K j).map f) := by
  change IsIso ((projectiveLift (G:=K.subgroup) j).map ((Bost.KK.res K.subgroup).map (ofHom f)))
  rw [KKCone.res_ofHom]
  exact (NatIso.isIso_map_iff (projectiveLiftComparison j) _).mpr hf

include e in
theorem reducedAssemblySource_stable (j : ℤ) : Bost.Criterion.Stable (reducedAssemblySource (G:=G) valid j) := by
  constructor
  · intro V X hV
    apply reducedAssemblySource_map_isIso
    intro K
    apply orbitSpectrumPointwise_quasiIso_of_projectiveMap e K.obj
    intro n
    apply orbitRestrictedProjective_isIso_of_starRestriction
    exact projectiveF_restrictedFixedCorner_isIso V X K.obj.subgroup hV n
  · intro V W X f hf
    apply reducedAssemblySource_map_isIso
    intro K
    apply orbitSpectrumPointwise_quasiIso_of_projectiveMap e K.obj
    intro n
    apply orbitRestrictedProjective_isIso_of_starRestriction
    exact projectiveF_restrictedInclusionCorner_isIso V X K.obj.subgroup W f hf n

private def assemblyHomologyCoproductCofan {ι : Type} (D : ι → AssemblyChainComplex) (j : ℤ) :
    Cofan (fun i => (D i).homology j) :=
  Cofan.mk ((∐ D).homology j) (fun i => homologyMap (Sigma.ι D i) j)

private def assemblyHomologyCoproductIsColimit {ι : Type} (D : ι → AssemblyChainComplex) (j : ℤ) :
    IsColimit (assemblyHomologyCoproductCofan D j) := by
  let E := ModuleCat.coproductCocone (fun i => (D i).homology j)
  have h : E ≅ assemblyHomologyCoproductCofan D j := by
    refine Cofan.ext (rationalChainCoproductHomologyEquiv D j).toModuleIso fun i => ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact rationalChainCoproductHomologyEquiv_lof D j i
  exact (ModuleCat.coproductCoconeIsColimit _).ofIsoColimit h

include e in
theorem orbitSpectrumPointwise_sumQuasiIso (K : Orbit G) {ι : Type} [Countable ι] (A : ι → Obj.{0} ℂ G) :
    QuasiIso (Sigma.desc (fun i => (orbitSpectrumPointwiseChain valid K).map (Bost.KK.Coproduct.ιHom A i))) := by
  constructor
  intro j
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  let F := orbitSpectrumPointwiseChain valid K
  let L := Bost.KK.res K.subgroup ⋙ projectiveLift j
  let M := forget₂ (ModuleCat.{1} ℚ) AddCommGrpCat.{1}
  let X : ι → AssemblyChainComplex := fun i => F.obj (A i : StarObj.{0} ℂ G)
  let Y := F.obj (Bost.KK.Coproduct.obj A : StarObj.{0} ℂ G)
  let q : ∐ X ⟶ Y := Sigma.desc fun i => F.map (Bost.KK.Coproduct.ιHom A i)
  have : PreservesColimitsOfShape (Discrete ι) (Bost.KK.res (𝕜:=ℂ) K.subgroup) :=
    Bost.KK.Coproduct.restriction_preserves K.subgroup
  have hL := isColimitCofanMkObjOfIsColimit L A (fun i => Bost.KK.ofHom (Bost.KK.Coproduct.ιHom A i))
    (Bost.KK.Coproduct.isColimit A)
  let t : Cofan (fun i => M.obj ((X i).homology j)) :=
    Cofan.mk (M.obj (Y.homology j)) (fun i => M.map (homologyMap (F.map (Bost.KK.Coproduct.ιHom A i)) j))
  let v : Cofan (fun i => M.obj ((X i).homology j)) :=
    Cofan.mk (L.obj (Bost.KK.Coproduct.obj A))
      (fun i => ((e K j).app (A i : StarObj.{0} ℂ G)).hom ≫ L.map (Bost.KK.ofHom (Bost.KK.Coproduct.ιHom A i)))
  have hv : IsColimit v := by
    let i : Discrete.functor (fun i => M.obj ((X i).homology j)) ≅ Discrete.functor (fun i => L.obj (A i)) :=
      Discrete.natIso fun i => (e K j).app (A i.as : StarObj.{0} ℂ G)
    exact (IsColimit.precomposeHomEquiv i _).symm hL
  have ht : IsColimit t := by
    refine hv.ofIsoColimit (Cofan.ext ((e K j).app (Bost.KK.Coproduct.obj A : StarObj.{0} ℂ G)).symm
      fun i => ?_)
    change (e K j).hom.app (A i : StarObj.{0} ℂ G) ≫
        ((orbitRestrictedProjectiveLift K j).map (Bost.KK.Coproduct.ιHom A i)) ≫
          (e K j).inv.app (Bost.KK.Coproduct.obj A : StarObj.{0} ℂ G) =
        (orbitSpectrumPointwiseHomology valid K j).map (Bost.KK.Coproduct.ιHom A i)
    exact (congrArg (fun m => (e K j).hom.app (A i : StarObj.{0} ℂ G) ≫ m)
      ((e K j).inv.naturality (Bost.KK.Coproduct.ιHom A i))).trans
        (Iso.hom_inv_id_app_assoc (e K j) _ _)
  have hc := isColimitCofanMkObjOfIsColimit M _ _ (assemblyHomologyCoproductIsColimit X j)
  let r := hc.coconePointUniqueUpToIso ht
  have hq : r.hom = M.map (homologyMap q j) := by
    apply hc.hom_ext
    rintro ⟨i⟩
    refine (hc.comp_coconePointUniqueUpToIso_hom ht ⟨i⟩).trans ?_
    change M.map (homologyMap (F.map (Bost.KK.Coproduct.ιHom A i)) j) =
      M.map (homologyMap (Sigma.ι X i) j) ≫ M.map (homologyMap q j)
    rw [← Functor.map_comp, ← homologyMap_comp, Sigma.ι_comp_desc]
  have : IsIso (M.map (homologyMap q j)) := hq ▸ inferInstanceAs (IsIso r.hom)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (ConcreteCategory.bijective_of_isIso
    (M.map (homologyMap q j)))

def reducedAssemblySource_preservesCountableCofan {ι : Type} [Countable ι] (A : ι → Obj.{0} ℂ G)
    (j : ℤ) : IsColimit (Cofan.mk
      ((reducedAssemblySource valid j).obj (Bost.KK.Coproduct.obj A : StarObj.{0} ℂ G))
      (fun i => (reducedAssemblySource valid j).map (Bost.KK.Coproduct.ιHom A i)) :
      Cofan (fun i => (reducedAssemblySource valid j).obj (A i : StarObj.{0} ℂ G))) :=
  reducedAssemblySource_sumIsColimit valid A (Bost.KK.Coproduct.obj A) (Bost.KK.Coproduct.ιHom A)
    (fun K => orbitSpectrumPointwise_sumQuasiIso e K.obj A) j

private theorem splitExtensionKK {N E Q : Obj.{0} ℂ G} (i : EquivHom N E) (p : EquivHom E Q)
    (s : EquivHom Q E) (hi : Function.Injective i.toHom)
    (hp : ∀ x, p.toHom x=0 ↔ ∃ y, i.toHom y=x) (hs : ∀ x, p.toHom (s.toHom x)=x) :
    ∃ r : E ⟶ N,
      ofHom i ≫ r=𝟙 N ∧ ofHom s ≫ ofHom p=𝟙 Q ∧
        ofHom i ≫ ofHom p=0 ∧ r ≫ ofHom i + ofHom p ≫ ofHom s=𝟙 E := by
  let J := Factorization.Kernel.obj p
  let u : EquivHom N J := ⟨i.toHom.codRestrict (Factorization.Kernel.sub p)
      (fun x => (hp (i.toHom x)).mpr ⟨x,rfl⟩),
    fun g x => Subtype.ext (i.equivariant g x)⟩
  have hu : Function.Bijective u.toHom := by
    constructor
    · intro a b hab
      exact hi (congrArg Subtype.val hab)
    · intro b
      obtain ⟨a,ha⟩ := (hp b.val).mp b.property
      exact ⟨a,Subtype.ext ha⟩
  let b := KKCone.isoOfBijective u hu
  let k := ofHom (Factorization.Kernel.incl p)
  have hk : ofHom i = b.hom ≫ k := by
    change ofHom i=ofHom u ≫ ofHom (Factorization.Kernel.incl p)
    rw [← ofHom_comp]
    congr 1
  obtain ⟨r,hr,_,h₀,h₁⟩ := Factorization.Kernel.splitExact_kernel p s hs
  refine ⟨r ≫ b.inv,?_,?_,?_,?_⟩
  · rw [hk,Category.assoc,← Category.assoc k r,hr,Category.id_comp,b.hom_inv_id]
  · rw [← ofHom_comp,← ofHom_id]
    exact congrArg ofHom (EquivHom.ext hs)
  · rw [hk,Category.assoc,h₀,comp_zero]
  · rw [hk,Category.assoc, b.inv_hom_id_assoc,h₁]

private theorem orbitRestrictedProjective_splitExact (K : Orbit G) (j : ℤ)
    {N E Q : Obj.{0} ℂ G} (i : EquivHom N E) (p : EquivHom E Q) (s : EquivHom Q E)
    (hi : Function.Injective i.toHom) (hp : ∀ x, p.toHom x=0 ↔ ∃ y, i.toHom y=x)
    (hs : ∀ x, p.toHom (s.toHom x)=x) :
    Function.Injective ((orbitRestrictedProjectiveLift K j).map i) ∧
      Function.Exact ((orbitRestrictedProjectiveLift K j).map i) ((orbitRestrictedProjectiveLift K j).map p) := by
  obtain ⟨r,hr,hs',h₀,h₁⟩ := splitExtensionKK i p s hi hp hs
  let F := Bost.KK.res K.subgroup ⋙ projectiveLift j
  let S := ShortComplex.mk (ofHom i) (ofHom p) h₀
  let k : S.Splitting := ⟨r,ofHom s, hr,hs',h₁⟩
  let T := S.map F
  have hT : T.ShortExact := (k.map F).shortExact
  exact ⟨(AddCommGrpCat.mono_iff_injective T.f).mp hT.mono_f,
    (ShortComplex.ab_exact_iff_function_exact T).mp hT.exact⟩

include e in
private theorem orbitSpectrumPointwise_splitExact (K : Orbit G) (j : ℤ)
    {N E Q : Obj.{0} ℂ G} (i : EquivHom N E) (p : EquivHom E Q) (s : EquivHom Q E)
    (hi : Function.Injective i.toHom) (hp : ∀ x, p.toHom x=0 ↔ ∃ y, i.toHom y=x)
    (hs : ∀ x, p.toHom (s.toHom x)=x) :
    Function.Injective (homologyMap ((orbitSpectrumPointwiseChain valid K).map i) j) ∧
      Function.Exact (homologyMap ((orbitSpectrumPointwiseChain valid K).map i) j)
        (homologyMap ((orbitSpectrumPointwiseChain valid K).map p) j) := by
  obtain ⟨hi',hex⟩ := orbitRestrictedProjective_splitExact K j i p s hi hp hs
  let H := orbitSpectrumPointwiseHomology valid K j
  let L := orbitRestrictedProjectiveLift K j
  let a := (e K j).hom.app (N : StarObj.{0} ℂ G)
  let b := (e K j).hom.app (E : StarObj.{0} ℂ G)
  let c := (e K j).hom.app (Q : StarObj.{0} ℂ G)
  have : IsIso a := ((e K j).app (N : StarObj.{0} ℂ G)).isIso_hom
  have : IsIso b := ((e K j).app (E : StarObj.{0} ℂ G)).isIso_hom
  have : IsIso c := ((e K j).app (Q : StarObj.{0} ℂ G)).isIso_hom
  have ha := ConcreteCategory.bijective_of_isIso a
  have hb := ConcreteCategory.bijective_of_isIso b
  have hc := ConcreteCategory.bijective_of_isIso c
  have hir (x : H.obj (N : StarObj.{0} ℂ G)) : b (H.map i x)=L.map i (a x) :=
    ConcreteCategory.congr_hom ((e K j).hom.naturality i) x
  have hpr (x : H.obj (E : StarObj.{0} ℂ G)) : c (H.map p x)=L.map p (b x) :=
    ConcreteCategory.congr_hom ((e K j).hom.naturality p) x
  constructor
  · intro x y hxy
    apply ha.injective
    apply hi'
    exact (hir x).symm.trans ((congrArg b hxy).trans (hir y))
  · intro x
    constructor
    · intro hx
      have hx' : L.map p (b x)=0 := (hpr x).symm.trans
        ((congrArg (fun y => c y) (show H.map p x=0 from hx)).trans (map_zero c.hom))
      obtain ⟨y,hy⟩ := (hex (b x)).mp hx'
      obtain ⟨z,rfl⟩ := ha.surjective y
      exact ⟨z,hb.injective ((hir z).trans hy)⟩
    · rintro ⟨z,rfl⟩
      apply hc.injective
      change c (H.map p (H.map i z))=c 0
      refine (hpr _).trans ((congrArg (fun y => L.map p y) (hir z)).trans
        (Eq.trans ?_ (map_zero c.hom).symm))
      exact (hex (L.map i (a z))).mpr ⟨a z,rfl⟩

include e in
theorem reducedAssemblySource_splitExact (j : ℤ) : SplitExact (reducedAssemblySource (G:=G) valid j) := by
  apply splitExact_of_injective_exact
  intro N E Q i p s hi hp hs
  let O := orbitReducedSpectrumFunctor (G:=G) valid ⋙
    (Functor.whiskeringLeft _ _ _).obj (Orbit.FiniteOrbits G).ι
  have h₀ : O.map i ≫ O.map p=0 := by
    apply NatTrans.ext
    funext K
    have h := orbitReducedSpectrumFunctor_map_comp_zero valid i p
      (fun x => (hp (i.toHom x)).mpr ⟨x,rfl⟩)
    exact congrArg (fun f => f.app K.obj) h
  have h₁ : O.map s ≫ O.map p=𝟙 _ := by
    rw [← O.map_comp,show s ≫ p=𝟙 Q from EquivHom.ext hs,O.map_id]
  exact rationalSpectrumBar_splitExact (O.map i) (O.map p) h₀ (O.map s) h₁
    (fun K n => (orbitSpectrumPointwise_splitExact e K.obj n i p s hi hp hs).1)
    (fun K n => (orbitSpectrumPointwise_splitExact e K.obj n i p s hi hp hs).2) j

end Novikov.KK
