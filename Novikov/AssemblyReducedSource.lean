module

public import Novikov.AssemblySpectrumMap
public import Novikov.KKFunctor
public import Novikov.RationalBarColimits
public import Novikov.RationalChainCoproductHomology
public import Bost.KK.Descent.Factorization.SplitCycle

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Bost Bost.KK
open scoped Classical Simplicial unitInterval

namespace Novikov.KK

variable {G : Type} [Group G] [TopologicalSpace G]

def orbitReducedSpectrumObj (valid : StrictProjectiveAdTransport) (X : Obj.{0} ℂ G) :
    Orbit G ⥤ AssemblyChainComplex :=
  reducedOrbitRationalSpectrumDiagram valid X.alg.action

def orbitReducedSpectrumMap (valid : StrictProjectiveAdTransport) {X Y : Obj.{0} ℂ G}
    (f : EquivHom X Y) : orbitReducedSpectrumObj valid X ⟶ orbitReducedSpectrumObj valid Y :=
  reducedOrbitRationalSpectrumCoefficientMap valid X.alg.action Y.alg.action f.toHom f.equivariant

theorem orbitReducedSpectrumMap_id (valid : StrictProjectiveAdTransport) (X : Obj.{0} ℂ G) :
    orbitReducedSpectrumMap valid (EquivHom.id X) = 𝟙 (orbitReducedSpectrumObj valid X) :=
  reducedOrbitRationalSpectrumCoefficientMap_id valid X.alg.action

theorem orbitReducedSpectrumMap_comp (valid : StrictProjectiveAdTransport) {X Y Z : Obj.{0} ℂ G}
    (f : EquivHom X Y) (g : EquivHom Y Z) :
    orbitReducedSpectrumMap valid (EquivHom.comp f g) =
      orbitReducedSpectrumMap valid f ≫ orbitReducedSpectrumMap valid g :=
  (reducedOrbitRationalSpectrumCoefficientMap_comp valid X.alg.action Y.alg.action Z.alg.action
    f.toHom f.equivariant g.toHom g.equivariant).symm

def orbitReducedSpectrumFunctor (valid : StrictProjectiveAdTransport) :
    StarObj.{0} ℂ G ⥤ (Orbit G ⥤ AssemblyChainComplex) where
  obj X := orbitReducedSpectrumObj valid X
  map f := orbitReducedSpectrumMap valid f
  map_id X := orbitReducedSpectrumMap_id valid X
  map_comp f g := orbitReducedSpectrumMap_comp valid f g

theorem orbitReducedSpectrumFunctor_map_zero (valid : StrictProjectiveAdTransport)
    (X Y : Obj.{0} ℂ G) : (orbitReducedSpectrumFunctor valid).map (EquivHom.zero X Y)=0 := by
  apply NatTrans.ext
  funext K
  let α := X.alg.action
  let β := Y.alg.action
  let z := EquivHom.zero X Y
  let a := transportOrbitAugmentationSpectrumMap valid α
  let b := transportOrbitAugmentationSpectrumMap valid β
  let s := transportOrbitScalarSpectrumMap valid β
  let p := unitizedOrbitCoefficientSpectrumMap valid α β z.toHom z.equivariant
  have h : p.app K = a.app K ≫ s.app K := by
    change transportCoefficientSpectrumMap (S:=G ⧸ K.subgroup) valid
      (cstarUnitizationAction α) (cstarUnitizationAction β) (Unitization.starMap z.toHom) _ =
      transportCoefficientSpectrumMap (S:=G ⧸ K.subgroup) valid
        (cstarUnitizationAction α) AlgebraicTransport.trivialAction transportUnitizationAugmentation _ ≫
      transportCoefficientSpectrumMap (S:=G ⧸ K.subgroup) valid
        AlgebraicTransport.trivialAction (cstarUnitizationAction β) transportUnitizationScalar _
    rw [transportCoefficientSpectrumMap_comp]
    apply transportCoefficientSpectrumMap_congr
    apply StarAlgHom.ext
    intro x
    change Unitization.starMap (0 : X.alg.carrier →⋆ₙₐ[ℂ] Y.alg.carrier) x=Unitization.inl x.fst
    apply Unitization.ext <;> simp [Unitization.algebraMap_eq_inl]
  exact Banach.reducedStableChainMap_zero_of_factors (a.app K) (b.app K) (p.app K)
    (congrArg (fun η => η.app K)
      (unitizedOrbitCoefficientSpectrumMap_augmentation valid α β z.toHom z.equivariant))
    (s.app K) h

theorem orbitReducedSpectrumFunctor_map_comp_zero (valid : StrictProjectiveAdTransport)
    {X Y Z : Obj.{0} ℂ G} (f : EquivHom X Y) (g : EquivHom Y Z)
    (h : ∀ x, g.toHom (f.toHom x)=0) :
    (orbitReducedSpectrumFunctor valid).map f ≫ (orbitReducedSpectrumFunctor valid).map g=0 := by
  change orbitReducedSpectrumMap valid f ≫ orbitReducedSpectrumMap valid g=0
  rw [← orbitReducedSpectrumMap_comp,show EquivHom.comp f g=EquivHom.zero X Z from EquivHom.ext h]
  exact orbitReducedSpectrumFunctor_map_zero valid X Z

def reducedAssemblySourceChain (valid : StrictProjectiveAdTransport) :
    StarObj.{0} ℂ G ⥤ AssemblyChainComplex :=
  orbitReducedSpectrumFunctor valid ⋙
    (Functor.whiskeringLeft _ _ _).obj (Orbit.FiniteOrbits G).ι ⋙ rationalSpectrumBarFunctor

def reducedAssemblyTargetChain (valid : StrictProjectiveAdTransport) :
    StarObj.{0} ℂ G ⥤ AssemblyChainComplex :=
  orbitReducedSpectrumFunctor valid ⋙ (evaluation _ _).obj (Orbit.terminal G)

omit [TopologicalSpace G] in
theorem orbitAssemblyChainMap_natural {F E : Orbit G ⥤ AssemblyChainComplex} (η : F ⟶ E) :
    rationalSpectrumBarNatMap (Functor.whiskerLeft (Orbit.FiniteOrbits G).ι η) ≫ orbitAssemblyChainMap G E =
      orbitAssemblyChainMap G F ≫ η.app (Orbit.terminal G) := by
  unfold orbitAssemblyChainMap
  rw [rationalSpectrumBarAugmentation_natural,rationalSpectrumBarAugmentation_postcomp]
  congr 1
  apply NatTrans.ext
  funext K
  exact (η.naturality ((Orbit.terminalIsTerminal (G := G)).from K.obj)).symm

def reducedAssemblyChain (valid : StrictProjectiveAdTransport) :
    reducedAssemblySourceChain (G := G) valid ⟶ reducedAssemblyTargetChain valid where
  app X := orbitAssemblyChainMap G ((orbitReducedSpectrumFunctor valid).obj X)
  naturality X Y f := orbitAssemblyChainMap_natural ((orbitReducedSpectrumFunctor valid).map f)

def reducedAssemblySource (valid : StrictProjectiveAdTransport) (j : ℤ) :
    StarObj.{0} ℂ G ⥤ AddCommGrpCat.{1} :=
  reducedAssemblySourceChain valid ⋙ homologyFunctor _ _ j ⋙ forget₂ _ _

def reducedAssemblyTarget (valid : StrictProjectiveAdTransport) (j : ℤ) :
    StarObj.{0} ℂ G ⥤ AddCommGrpCat.{1} :=
  reducedAssemblyTargetChain valid ⋙ homologyFunctor _ _ j ⋙ forget₂ _ _

def reducedAssemblyHomology (valid : StrictProjectiveAdTransport) (j : ℤ) :
    reducedAssemblySource (G := G) valid j ⟶ reducedAssemblyTarget valid j :=
  Functor.whiskerRight (reducedAssemblyChain valid) (homologyFunctor _ _ j ⋙ forget₂ _ _)

variable (valid : StrictProjectiveAdTransport)

theorem reducedAssemblySourceChain_quasiIso {X Y : StarObj.{0} ℂ G} (f : X ⟶ Y)
    (h : ∀ K : (Orbit.FiniteOrbits G).FullSubcategory,
      QuasiIso (((orbitReducedSpectrumFunctor valid).map f).app K.obj)) :
    QuasiIso ((reducedAssemblySourceChain valid).map f) :=
  rationalSpectrumBarNatMap_quasiIso _ h

theorem reducedAssemblySourceChain_acyclic (X : StarObj.{0} ℂ G)
    (h : ∀ K : (Orbit.FiniteOrbits G).FullSubcategory,
      (((orbitReducedSpectrumFunctor valid).obj X).obj K.obj).Acyclic) :
    ((reducedAssemblySourceChain valid).obj X).Acyclic :=
  rationalSpectrumBar_acyclic h

theorem reducedAssemblySource_map_isIso {X Y : StarObj.{0} ℂ G} (f : X ⟶ Y)
    (h : ∀ K : (Orbit.FiniteOrbits G).FullSubcategory,
      QuasiIso (((orbitReducedSpectrumFunctor valid).map f).app K.obj)) (j : ℤ) :
    IsIso ((reducedAssemblySource valid j).map f) := by
  let q := homologyMap ((reducedAssemblySourceChain valid).map f) j
  have hq : IsIso q := (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    ((reducedAssemblySourceChain_quasiIso valid f h).quasiIsoAt j)
  exact (forget₂ (ModuleCat.{1} ℚ) AddCommGrpCat.{1}).map_isIso q

theorem reducedAssemblySource_subsingleton (X : StarObj.{0} ℂ G)
    (h : ∀ K : (Orbit.FiniteOrbits G).FullSubcategory,
      (((orbitReducedSpectrumFunctor valid).obj X).obj K.obj).Acyclic) (j : ℤ) :
    Subsingleton ((reducedAssemblySource valid j).obj X) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (((reducedAssemblySourceChain_acyclic valid X h) j).isZero_homology)

open Bost.Criterion

theorem reducedAssemblySource_homotopyInvariant
    (h : ∀ (Y : Obj.{0} ℂ G) (K : (Orbit.FiniteOrbits G).FullSubcategory),
      QuasiIso (((orbitReducedSpectrumFunctor valid).map (Factorization.Kernel.constHom Y)).app K.obj))
    (j : ℤ) : HomotopyInvariant (reducedAssemblySource (G := G) valid j) := by
  intro X Y H hH he
  let B : Obj.{0} ℂ G := Y
  let F := reducedAssemblySource (G := G) valid j
  let P : StarObj.{0} ℂ G := B.path
  let k : Y ⟶ P := Factorization.Kernel.constHom B
  let e₀ : P ⟶ Y := B.ev 0
  let e₁ : P ⟶ Y := B.ev 1
  let f : X ⟶ P := ⟨{
    toFun := fun a => ⟨fun t => H t a,hH.comp (continuous_id.prodMk continuous_const)⟩
    map_zero' := ContinuousMap.ext fun t => map_zero (H t)
    map_add' := fun a b => ContinuousMap.ext fun t => map_add (H t) a b
    map_mul' := fun a b => ContinuousMap.ext fun t => map_mul (H t) a b
    map_smul' := fun c a => ContinuousMap.ext fun t => map_smul (H t) c a
    map_star' := fun a => ContinuousMap.ext fun t => map_star (H t) a },
    fun g a => ContinuousMap.ext fun t => he t g a⟩
  have h₀ : f ≫ e₀ = (EquivHom.mk (H 0) (he 0) : X ⟶ Y) :=
    EquivHom.ext fun _ => rfl
  have h₁ : f ≫ e₁ = (EquivHom.mk (H 1) (he 1) : X ⟶ Y) :=
    EquivHom.ext fun _ => rfl
  have hk₀ : k ≫ e₀ = 𝟙 Y := EquivHom.ext fun _ => rfl
  have hk₁ : k ≫ e₁ = 𝟙 Y := EquivHom.ext fun _ => rfl
  have : IsIso (F.map k) := reducedAssemblySource_map_isIso valid k (h B) j
  have hen : F.map e₀ = F.map e₁ := by
    apply (cancel_epi (F.map k)).mp
    rw [← F.map_comp,← F.map_comp,hk₀,hk₁]
  change F.map _ = F.map _
  rw [← h₀,← h₁,F.map_comp,F.map_comp,hen]

theorem reducedAssemblySourceChain_sumQuasiIso {ι : Type} (A : ι → Obj.{0} ℂ G) (P : Obj.{0} ℂ G)
    (a : ∀ i, EquivHom (A i) P)
    (h : ∀ K : (Orbit.FiniteOrbits G).FullSubcategory,
      QuasiIso (Sigma.desc (fun i => ((orbitReducedSpectrumFunctor valid).map (a i)).app K.obj))) :
    QuasiIso (Sigma.desc (fun i => (reducedAssemblySourceChain valid).map (a i))) := by
  let O := orbitReducedSpectrumFunctor (G:=G) valid
  let D : ι → Orbit G ⥤ AssemblyChainComplex := fun i => O.obj (A i : StarObj.{0} ℂ G)
  let P' := O.obj (P : StarObj.{0} ℂ G)
  let φ : ∐ D ⟶ P' := Sigma.desc fun i => O.map (a i)
  let F := (Functor.whiskeringLeft _ _ _).obj (Orbit.FiniteOrbits G).ι ⋙
    rationalSpectrumBarFunctor
  have hpoint (K : (Orbit.FiniteOrbits G).FullSubcategory) : QuasiIso (φ.app K.obj) := by
    let E := (evaluation (Orbit G) AssemblyChainComplex).obj K.obj
    let e := PreservesCoproduct.iso E D
    let ψ : ∐ (fun i => (D i).obj K.obj) ⟶ P'.obj K.obj :=
      Sigma.desc fun i => (O.map (a i)).app K.obj
    have he : φ.app K.obj = e.hom ≫ ψ := by
      apply (isColimitOfHasCoproductOfPreservesColimit E D).hom_ext
      rintro ⟨i⟩
      change (Sigma.ι D i).app K.obj ≫ φ.app K.obj =
        E.map (Sigma.ι D i) ≫ e.hom ≫ ψ
      have hι : E.map (Sigma.ι D i) ≫ e.hom = Sigma.ι (fun l => E.obj (D l)) i :=
        (isColimitOfHasCoproductOfPreservesColimit E D).comp_coconePointUniqueUpToIso_hom
          (colimit.isColimit _) ⟨i⟩
      have hi := congrArg (fun m => m.app K.obj) (Sigma.ι_comp_desc (fun i => O.map (a i)) i)
      change (Sigma.ι D i).app K.obj ≫ φ.app K.obj = (O.map (a i)).app K.obj at hi
      exact hi.trans ((Sigma.ι_comp_desc _ _).symm.trans
        ((congrArg (fun k => k ≫ ψ) hι).symm.trans (Category.assoc _ _ _)))
    rw [he]
    exact quasiIso_comp _ _ (hφ:=quasiIso_of_isIso e.hom) (hφ':=h K)
  have hφ : QuasiIso (F.map φ) := rationalSpectrumBarNatMap_quasiIso _ hpoint
  let e := PreservesCoproduct.iso F D
  have he : Sigma.desc (fun i => (reducedAssemblySourceChain valid).map (a i)) = e.inv ≫ F.map φ := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc]
    change F.map (O.map (a i)) = Sigma.ι (fun l => F.obj (D l)) i ≫ (PreservesCoproduct.iso F D).inv ≫ F.map φ
    rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison_assoc, ← F.map_comp, Sigma.ι_comp_desc]
  rw [he]
  exact quasiIso_comp _ _ (hφ:=quasiIso_of_isIso e.inv) (hφ':=hφ)

def reducedAssemblySource_sumIsColimit {ι : Type} (A : ι → Obj.{0} ℂ G) (P : Obj.{0} ℂ G)
    (a : ∀ i, EquivHom (A i) P)
    (h : ∀ K : (Orbit.FiniteOrbits G).FullSubcategory,
      QuasiIso (Sigma.desc (fun i => ((orbitReducedSpectrumFunctor valid).map (a i)).app K.obj)))
    (j : ℤ) :
    IsColimit (Cofan.mk ((reducedAssemblySource valid j).obj (P : StarObj.{0} ℂ G))
      (fun i => (reducedAssemblySource valid j).map (a i)) :
        Cofan (fun i => (reducedAssemblySource valid j).obj (A i : StarObj.{0} ℂ G))) := by
  let F := reducedAssemblySourceChain (G:=G) valid
  let X : ι → AssemblyChainComplex := fun i => F.obj (A i : StarObj.{0} ℂ G)
  let Y := F.obj (P : StarObj.{0} ℂ G)
  let q : ∐ X ⟶ Y := Sigma.desc fun i => F.map (a i)
  haveI : QuasiIso q := reducedAssemblySourceChain_sumQuasiIso valid A P a h
  let e := (rationalChainCoproductHomologyEquiv X j).toModuleIso ≪≫ asIso (homologyMap q j)
  let t := ModuleCat.coproductCocone (fun i => (X i).homology j)
  let c : Cofan (fun i => (X i).homology j) :=
    Cofan.mk (Y.homology j) (fun i => homologyMap (F.map (a i)) j)
  have he : t ≅ c := by
    refine Cofan.ext e fun i => ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change homologyMap q j
        (rationalChainCoproductHomologyEquiv X j (DirectSum.lof ℚ _ _ i x)) =
      homologyMap (F.map (a i)) j x
    rw [rationalChainCoproductHomologyEquiv_lof]
    change (homologyMap (Sigma.ι X i) j ≫ homologyMap q j) x = _
    rw [← homologyMap_comp,Sigma.ι_comp_desc]
  let hc : IsColimit c := (ModuleCat.coproductCoconeIsColimit _).ofIsoColimit he
  exact isColimitCofanMkObjOfIsColimit (forget₂ (ModuleCat.{1} ℚ) AddCommGrpCat.{1}) _ _ hc

end Novikov.KK
