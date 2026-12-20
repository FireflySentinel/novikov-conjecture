module

public import Novikov.RelativeAssemblyBar

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicTopology HomologicalComplex
open scoped Classical Simplicial TensorProduct DirectSum

namespace Novikov

universe u v

section ElementsResolution

variable {C : Type u} [Category.{u} C] {G : Type u} [Group G]
    (F : C ⥤ Type u) [∀ c, MulAction G (F.obj c)]
    [EquivariantPointFunctor (G:=G) F]

open CategoryTheory.Limits

def elementsAugmentedAction : SimplicialObject.Augmented (Action (Type u) G) :=
  SimplicialObject.augment (elementsSimplicialAction (G:=G) F)
    (Action.trivial G (terminal (Type u)))
    ⟨terminal.from _, fun _ => terminalIsTerminal.hom_ext _ _⟩
    (fun _ _ _ => Action.hom_ext _ _ (terminalIsTerminal.hom_ext _ _))

def elementsAugmentedRep : SimplicialObject.Augmented (Rep.{u} ℚ G) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj (Rep.linearization ℚ G)).obj
    (elementsAugmentedAction (G:=G) F)

def elementsAugmentation : elementsComplex (G:=G) F ⟶
    (ChainComplex.single₀ (Rep.{u} ℚ G)).obj ((Rep.linearization ℚ G).obj
      (Action.trivial G (terminal (Type u)))) :=
  AlternatingFaceMapComplex.ε.app (elementsAugmentedRep (G:=G) F)

def relativeFreeModule : Type u ⥤ ModuleCat.{u} ℚ where
  obj X := ModuleCat.of ℚ (MonoidAlgebra ℚ X)
  map f := ModuleCat.ofHom (MonoidAlgebra.mapDomainLinearMap ℚ ℚ f)
  map_id X := by
    apply ModuleCat.hom_ext
    change MonoidAlgebra.mapDomainLinearMap ℚ ℚ (@id X) = LinearMap.id
    ext x r
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    change MonoidAlgebra.mapDomainLinearMap ℚ ℚ (g ∘ f) =
      (MonoidAlgebra.mapDomainLinearMap ℚ ℚ g).comp (MonoidAlgebra.mapDomainLinearMap ℚ ℚ f)
    ext x r
    simp

def initialNerveModuleAugmented (E : Type u) [Category.{u} E] :
    SimplicialObject.Augmented (ModuleCat.{u} ℚ) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj (relativeFreeModule.{u})).obj
    (initialNerveAugmented.{u} (C:=E))

def elementsUnderlyingAugmented :
    SimplicialObject.Augmented (ModuleCat.{u} ℚ) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    (forget₂ (Rep.{u} ℚ G) (ModuleCat.{u} ℚ))).obj (elementsAugmentedRep (G:=G) F)

theorem elementsUnderlyingAugmented_eq :
    elementsUnderlyingAugmented (G:=G) F = initialNerveModuleAugmented F.Elements := rfl

def elementsUnderlyingExtraDegeneracy (T : F.Elements) (hT : IsInitial T) :
    SimplicialObject.Augmented.ExtraDegeneracy (elementsUnderlyingAugmented (G:=G) F) := by
  rw [elementsUnderlyingAugmented_eq]
  exact (initialNerveExtraDegeneracy T hT).map (relativeFreeModule.{u})

def elementsUnderlyingComplexIso :
    ((forget₂ (Rep.{u} ℚ G) (ModuleCat.{u} ℚ)).mapHomologicalComplex _).obj
      (elementsComplex (G:=G) F) ≅
    AlternatingFaceMapComplex.obj (SimplicialObject.Augmented.drop.obj
      (elementsUnderlyingAugmented (G:=G) F)) :=
  eqToIso (Functor.congr_obj
    (map_alternatingFaceMapComplex (forget₂ (Rep.{u} ℚ G) (ModuleCat.{u} ℚ)))
    (elementsSimplicialAction (G:=G) F ⋙ Rep.linearization ℚ G))

set_option backward.isDefEq.respectTransparency false in
theorem elementsAugmentation_underlying :
    ((forget₂ (Rep.{u} ℚ G) (ModuleCat.{u} ℚ)).mapHomologicalComplex _).map
      (elementsAugmentation (G:=G) F) ≫
      (HomologicalComplex.singleMapHomologicalComplex _ _ _).hom.app _ =
      (elementsUnderlyingComplexIso (G:=G) F).hom ≫
      AlternatingFaceMapComplex.ε.app (elementsUnderlyingAugmented (G:=G) F) := by
  apply HomologicalComplex.to_single_hom_ext
  simp [elementsAugmentation,elementsUnderlyingComplexIso,elementsUnderlyingAugmented,
    HomologicalComplex.eqToHom_f,eqToIso.hom]
  rfl

theorem elementsAugmentation_quasiIso (T : F.Elements) (hT : IsInitial T) :
    QuasiIso (elementsAugmentation (G:=G) F) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (forget₂ (Rep.{u} ℚ G) (ModuleCat.{u} ℚ))]
  have : QuasiIso (AlternatingFaceMapComplex.ε.app (elementsUnderlyingAugmented (G:=G) F)) :=
    inferInstanceAs (QuasiIso (elementsUnderlyingExtraDegeneracy (G:=G) F T hT).homotopyEquiv.hom)
  have h : QuasiIso ((elementsUnderlyingComplexIso (G:=G) F).hom ≫
      AlternatingFaceMapComplex.ε.app (elementsUnderlyingAugmented (G:=G) F)) := inferInstance
  rw [←elementsAugmentation_underlying] at h
  let e := HomologicalComplex.singleMapHomologicalComplex
    (forget₂ (Rep.{u} ℚ G) (ModuleCat.{u} ℚ)) (ComplexShape.down ℕ) 0
  have he : IsIso (e.hom.app ((Rep.linearization ℚ G).obj (Action.trivial G (Limits.terminal (Type u))))) := inferInstance
  have hq : QuasiIso (e.hom.app ((Rep.linearization ℚ G).obj (Action.trivial G (Limits.terminal (Type u))))) := by
    let _ := he
    infer_instance
  exact quasiIso_of_comp_right _ _ (hφ := hq) (hφφ' := h)

def elementsResolution (hf : ∀ c (x : F.obj c), Finite (MulAction.stabilizer G x))
    (T : F.Elements) (hT : IsInitial T) :
    ProjectiveResolution ((Rep.linearization ℚ G).obj (Action.trivial G (terminal (Type u)))) where
  complex := elementsComplex (G:=G) F
  projective n := by
    change Projective (Rep.ofMulAction ℚ G ((nerve F.Elements).obj (op ⦋n⦌)))
    exact permutationRep_projective (elementsSimplex_finiteStabilizer F hf _)
  π := elementsAugmentation (G:=G) F
  quasiIso := elementsAugmentation_quasiIso (G:=G) F T hT

end ElementsResolution

section ElementsComparison

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
    {G : Type u} [Group G]
    (F : C ⥤ Type u) [∀ c, MulAction G (F.obj c)]
    [EquivariantPointFunctor (G:=G) F]
    (F' : D ⥤ Type u) [∀ d, MulAction G (F'.obj d)]
    [EquivariantPointFunctor (G:=G) F']
    (J : C ⥤ D) (η : F ⟶ J ⋙ F')

def elementsFunctorMap : F.Elements ⥤ F'.Elements where
  obj x := F'.elementsMk (J.obj x.obj) (η.app x.obj x.val)
  map {x y} f := ⟨J.map f.hom,by
    have h := ConcreteCategory.congr_hom (η.naturality f.hom) x.val
    exact h.symm.trans (congrArg (η.app y.obj) f.map_val)⟩
  map_id _ := Functor.Elements.hom_ext (J.map_id _)
  map_comp f g := Functor.Elements.hom_ext (J.map_comp _ _)

variable (hη : ∀ c (g : G) (x : F.obj c), η.app c (g • x)=g • η.app c x)

set_option backward.isDefEq.respectTransparency false in
include hη in
theorem elementsFunctorMap_equivariant (g : G) :
    elementsTranslate (G:=G) F g ⋙ elementsFunctorMap F F' J η =
      elementsFunctorMap F F' J η ⋙ elementsTranslate (G:=G) F' g := by
  fapply CategoryTheory.Functor.ext
  · intro x
    exact Functor.Elements.ext _ _ rfl (by
      simpa [elementsFunctorMap,elementsTranslate,elementsPointTranslate] using hη x.obj g x.val)
  · intro x y f
    apply Functor.Elements.hom_ext
    simp [elementsFunctorMap,elementsTranslate,elementsPointTranslate,elements_eqToHom_hom]

include hη in
def elementsSimplicialMap : elementsSimplicialAction (G:=G) F ⟶ elementsSimplicialAction (G:=G) F' where
  app Δ := ⟨TypeCat.ofHom fun x => x ⋙ elementsFunctorMap F F' J η, fun g => by
    apply ConcreteCategory.hom_ext
    intro x
    change (x ⋙ elementsTranslate (G:=G) F g) ⋙ elementsFunctorMap F F' J η =
      (x ⋙ elementsFunctorMap F F' J η) ⋙ elementsTranslate (G:=G) F' g
    let y : (nerve F.Elements).obj Δ := x
    exact congrArg (y ⋙ ·) (elementsFunctorMap_equivariant (G:=G) F F' J η hη g)⟩
  naturality _ _ _ := rfl

def elementsComplexMap : elementsComplex (G:=G) F ⟶ elementsComplex (G:=G) F' :=
  (alternatingFaceMapComplex _).map
    (Functor.whiskerRight (elementsSimplicialMap (G:=G) F F' J η hη) (Rep.linearization ℚ G))

set_option backward.isDefEq.respectTransparency false in
theorem elementsComplexMap_augmentation :
    elementsComplexMap (G:=G) F F' J η hη ≫ elementsAugmentation (G:=G) F' = elementsAugmentation (G:=G) F := by
  let a : elementsAugmentedAction (G:=G) F ⟶ elementsAugmentedAction (G:=G) F' :=
    { left := elementsSimplicialMap F F' J η hη
      right := 𝟙 _
      w := by
        ext1 n
        apply Action.hom_ext
        exact Limits.terminalIsTerminal.hom_ext _ _ }
  let b := ((SimplicialObject.Augmented.whiskering _ _).obj (Rep.linearization ℚ G)).map a
  have h := AlternatingFaceMapComplex.ε.naturality b
  change elementsComplexMap F F' J η hη ≫ elementsAugmentation (G:=G) F' =
    elementsAugmentation (G:=G) F ≫ (ChainComplex.single₀ _).map ((Rep.linearization ℚ G).map (𝟙 _)) at h
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.comp_id] at h
  exact h

def elementsComplexHomotopyEquiv
    (hf : ∀ c (x : F.obj c), Finite (MulAction.stabilizer G x))
    (hf' : ∀ d (x : F'.obj d), Finite (MulAction.stabilizer G x))
    (T : F.Elements) (hT : Limits.IsInitial T)
    (T' : F'.Elements) (hT' : Limits.IsInitial T') :
    HomotopyEquiv (elementsComplex (G:=G) F) (elementsComplex (G:=G) F') := by
  let P := elementsResolution (G:=G) F hf T hT
  let Q := elementsResolution (G:=G) F' hf' T' hT'
  let E := ProjectiveResolution.homotopyEquiv P Q
  let f := elementsComplexMap (G:=G) F F' J η hη
  have h : Homotopy f E.hom :=
    ProjectiveResolution.liftHomotopy (𝟙 _) (P:=P) (Q:=Q) f E.hom
      (by simpa [P,Q,f,elementsResolution] using elementsComplexMap_augmentation (G:=G) F F' J η hη)
      (ProjectiveResolution.lift_commutes _ _ _)
  refine ⟨f,E.inv,?_,?_⟩
  · exact (h.compRight _).trans E.homotopyHomInvId
  · exact (h.compLeft _).trans E.homotopyInvHomId

def elementsCoinvariantComplex :=
  ((Rep.coinvariantsFunctor ℚ G).mapHomologicalComplex _).obj (elementsComplex (G:=G) F)

def elementsCoinvariantMap : elementsCoinvariantComplex (G:=G) F ⟶ elementsCoinvariantComplex (G:=G) F' :=
  ((Rep.coinvariantsFunctor ℚ G).mapHomologicalComplex _).map
    (elementsComplexMap (G:=G) F F' J η hη)

def elementsCoinvariantHomotopyEquiv
    (hf : ∀ c (x : F.obj c), Finite (MulAction.stabilizer G x))
    (hf' : ∀ d (x : F'.obj d), Finite (MulAction.stabilizer G x))
    (T : F.Elements) (hT : Limits.IsInitial T)
    (T' : F'.Elements) (hT' : Limits.IsInitial T') :
    HomotopyEquiv (elementsCoinvariantComplex (G:=G) F) (elementsCoinvariantComplex (G:=G) F') :=
  (Rep.coinvariantsFunctor ℚ G).mapHomotopyEquiv
    (elementsComplexHomotopyEquiv (G:=G) F F' J η hη hf hf' T hT T' hT')

theorem elementsCoinvariantMap_quasiIso
    (hf : ∀ c (x : F.obj c), Finite (MulAction.stabilizer G x))
    (hf' : ∀ d (x : F'.obj d), Finite (MulAction.stabilizer G x))
    (T : F.Elements) (hT : Limits.IsInitial T)
    (T' : F'.Elements) (hT' : Limits.IsInitial T') :
    QuasiIso (elementsCoinvariantMap (G:=G) F F' J η hη) :=
  inferInstanceAs (QuasiIso (elementsCoinvariantHomotopyEquiv (G:=G) F F' J η hη hf hf' T hT T' hT').hom)

end ElementsComparison

section ElementsOrbitBar

variable {C : Type u} [Category.{u} C] {G : Type u} [Group G]
    (F : C ⥤ Type u) [∀ c, MulAction G (F.obj c)]
    [EquivariantPointFunctor (G:=G) F]

def EquivariantPointFunctor.orbitMap {c d : C} (f : c ⟶ d) :
    actionOrbit (G:=G) (X:=F.obj c) → actionOrbit (G:=G) (X:=F.obj d) :=
  Quotient.map (F.map f) fun x y h => by
    obtain ⟨g,hg⟩ := h
    exact ⟨g,(EquivariantPointFunctor.map_smul f g y).symm.trans (congrArg (F.map f) hg)⟩

def orbitClassModule : C ⥤ ModuleCat.{u} ℚ where
  obj c := ModuleCat.of ℚ (actionOrbit (G:=G) (X:=F.obj c) →₀ ℚ)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ (EquivariantPointFunctor.orbitMap F f))
  map_id c := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha,hb]
    | single x r =>
      refine Quotient.inductionOn x ?_
      intro y
      simp [EquivariantPointFunctor.orbitMap]
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha,hb]
    | single x r =>
      refine Quotient.inductionOn x ?_
      intro y
      simp [EquivariantPointFunctor.orbitMap]

omit [∀ c, MulAction G (F.obj c)] [EquivariantPointFunctor (G:=G) F] in
theorem elementsLift_point {Δ : SimplexCategoryᵒᵖ} (x : (nerve C).obj Δ)
    (p : F.obj (x.obj 0)) : (elementsLift F x p).obj 0 = F.elementsMk (x.obj 0) p := by
  exact Functor.Elements.ext _ _ rfl (by
    change F.map (𝟙 _) (F.map (x.map (𝟙 0)) p) = p
    rw [x.map_id,F.map_id]
    rfl)

theorem elementsProjection_smul (Δ : SimplexCategoryᵒᵖ) (x : (nerve F.Elements).obj Δ) (g : G) :
    elementsProjection F Δ (g • x) = elementsProjection F Δ x := rfl

theorem elementsLift_smul {Δ : SimplexCategoryᵒᵖ} (x : (nerve C).obj Δ)
    (p : F.obj (x.obj 0)) (g : G) : elementsLift F x (g • p) = g • elementsLift F x p := by
  have h := elementsLift_unique F (g • elementsLift F x p)
  change elementsLift F x (g • ((elementsLift F x p).obj 0).val) = _ at h
  have hp : ((elementsLift F x p).obj 0).val = p := by
    change F.map (x.map (𝟙 0)) p = p
    rw [x.map_id,F.map_id]
    rfl
  rwa [hp] at h

abbrev ElementsOrbitIndex (Δ : SimplexCategoryᵒᵖ) :=
  Σ a : (nerve C).obj Δ, actionOrbit (G:=G) (X:=F.obj (a.obj 0))

def elementsOrbitIndexMap (Δ : SimplexCategoryᵒᵖ) :
    actionOrbit (G:=G) (X:=(nerve F.Elements).obj Δ) → ElementsOrbitIndex (G:=G) F Δ :=
  Quotient.lift (fun x => ⟨elementsProjection F Δ x, ⟦(x.obj 0).val⟧⟩)
    fun x y h => by
      obtain ⟨g,rfl⟩ := h
      change (⟨elementsProjection F Δ y, ⟦g • (y.obj 0).val⟧⟩ :
        ElementsOrbitIndex (G:=G) F Δ) = ⟨elementsProjection F Δ y, ⟦(y.obj 0).val⟧⟩
      exact congrArg (Sigma.mk (elementsProjection F Δ y))
        MulAction.orbitRel.Quotient.quotient_smul_eq

def elementsOrbitIndexInverse (Δ : SimplexCategoryᵒᵖ) :
    ElementsOrbitIndex (G:=G) F Δ → actionOrbit (G:=G) (X:=(nerve F.Elements).obj Δ) :=
  fun z => Quotient.lift (fun p => ⟦elementsLift F z.1 p⟧) (fun p q h => by
    obtain ⟨g,rfl⟩ := h
    rw [elementsLift_smul]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq) z.2

def elementsOrbitIndexEquiv (Δ : SimplexCategoryᵒᵖ) :
    actionOrbit (G:=G) (X:=(nerve F.Elements).obj Δ) ≃ ElementsOrbitIndex (G:=G) F Δ where
  toFun := elementsOrbitIndexMap (G:=G) F Δ
  invFun := elementsOrbitIndexInverse (G:=G) F Δ
  left_inv z := Quotient.inductionOn z fun x => by
    change (⟦elementsLift F (elementsProjection F Δ x) (x.obj 0).val⟧ :
      actionOrbit (G:=G) (X:=(nerve F.Elements).obj Δ)) = ⟦x⟧
    rw [elementsLift_unique]
  right_inv z := by
    obtain ⟨x,z⟩ := z
    refine Quotient.inductionOn z ?_
    intro p
    change (⟨elementsProjection F Δ (elementsLift F x p), ⟦((elementsLift F x p).obj 0).val⟧⟩ :
      ElementsOrbitIndex (G:=G) F Δ) = ⟨x,⟦p⟧⟩
    have ha := elementsLift_projection F x p
    simpa [elementsProjection] using
      Sigma.ext ha (by
        change HEq (⟦((elementsLift F x p).obj 0).val⟧ :
          actionOrbit (G:=G) (X:=F.obj (x.obj 0))) (⟦p⟧ :
          actionOrbit (G:=G) (X:=F.obj (x.obj 0)))
        have hp' : ((elementsLift F x p).obj 0).val = p := by
          change F.map (x.map (𝟙 0)) p = p
          rw [x.map_id,F.map_id]
          rfl
        rw [hp'])

def elementsCoinvariantLinearEquiv (Δ : SimplexCategoryᵒᵖ) :
    (Rep.coinvariantsFunctor ℚ G).obj ((elementsSimplicialAction (G:=G) F ⋙ Rep.linearization ℚ G).obj Δ)
      ≃ₗ[ℚ] ModuleBarSpace.{u,u} (orbitClassModule (G:=G) F) Δ :=
  (permutationCoinvariantsEquiv (G:=G) (X:=(nerve F.Elements).obj Δ)).trans
    ((Finsupp.lcongr (elementsOrbitIndexEquiv (G:=G) F Δ) (LinearEquiv.refl ℚ ℚ)).trans
      (sigmaFinsuppLequivDFinsupp ℚ))

set_option backward.isDefEq.respectTransparency false in
theorem elementsCoinvariantLinearEquiv_single (Δ : SimplexCategoryᵒᵖ)
    (x : (nerve F.Elements).obj Δ) (r : ℚ) :
    elementsCoinvariantLinearEquiv (G:=G) F Δ
      (Representation.Coinvariants.mk (Representation.ofMulAction ℚ G ((nerve F.Elements).obj Δ)) (MonoidAlgebra.single x r)) =
      DirectSum.lof ℚ (ModuleBarIndex (C:=C) Δ) (ModuleBarSummand.{u,u} (orbitClassModule (G:=G) F) Δ) (elementsProjection F Δ x) (Finsupp.single (⟦(x.obj 0).val⟧ : actionOrbit (G:=G) (X:=F.obj (x.obj 0).obj)) r) := by
  change (sigmaFinsuppLequivDFinsupp ℚ)
    ((Finsupp.lcongr (elementsOrbitIndexEquiv (G:=G) F Δ) (LinearEquiv.refl ℚ ℚ))
      (permutationCoinvariantsMap (Representation.Coinvariants.mk _ (MonoidAlgebra.single x r)))) = _
  rw [permutationCoinvariantsMap_single,Finsupp.lcongr_single]
  exact sigmaFinsuppEquivDFinsupp_single _ _

@[simp] theorem orbitClassModule_map_single {c d : C} (f : c ⟶ d) (x : F.obj c) (r : ℚ) :
    (orbitClassModule (G:=G) F).map f (Finsupp.single ⟦x⟧ r) =
      Finsupp.single ⟦F.map f x⟧ r :=
  by
    change Finsupp.mapDomain (EquivariantPointFunctor.orbitMap F f) (Finsupp.single ⟦x⟧ r) = _
    rw [Finsupp.mapDomain_single]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem elementsCoinvariantLinearEquiv_natural {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ) :
    (Rep.coinvariantsFunctor ℚ G).map ((elementsSimplicialAction (G:=G) F ⋙ Rep.linearization ℚ G).map f) ≫
      ModuleCat.ofHom (elementsCoinvariantLinearEquiv (G:=G) F Γ).toLinearMap =
    ModuleCat.ofHom (elementsCoinvariantLinearEquiv (G:=G) F Δ).toLinearMap ≫
      (simplicialModuleBar.{u,u} (orbitClassModule (G:=G) F)).map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  refine Representation.Coinvariants.induction_on a ?_
  intro b
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha,hb]
  | single x r =>
    change elementsCoinvariantLinearEquiv (G:=G) F Γ (Representation.Coinvariants.map _ _
      (Representation.linearizeMap ((elementsSimplicialAction (G:=G) F).map f))
      (Representation.Coinvariants.mk _ (MonoidAlgebra.single x r))) =
      moduleBarMap.{u,u} (orbitClassModule (G:=G) F) f
        (elementsCoinvariantLinearEquiv (G:=G) F Δ (Representation.Coinvariants.mk _ (MonoidAlgebra.single x r)))
    rw [Representation.Coinvariants.map_mk,Representation.linearizeMap_single]
    let x' : (nerve F.Elements).obj Δ := x
    change elementsCoinvariantLinearEquiv (G:=G) F Γ
      (Representation.Coinvariants.mk (Representation.ofMulAction ℚ G ((nerve F.Elements).obj Γ))
        (MonoidAlgebra.single ((nerve F.Elements).map f x') r)) =
      moduleBarMap.{u,u} (orbitClassModule (G:=G) F) f
        (elementsCoinvariantLinearEquiv (G:=G) F Δ
          (Representation.Coinvariants.mk (Representation.ofMulAction ℚ G ((nerve F.Elements).obj Δ))
            (MonoidAlgebra.single x' r)))
    rw [elementsCoinvariantLinearEquiv_single,elementsCoinvariantLinearEquiv_single,moduleBarMap_lof]
    let i : ModuleBarIndex (C:=C) Γ :=
      (elementsProjection F Δ x').whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor
    let h := x'.map (barFirstArrow f)
    have hval : F.map h.hom (x'.obj 0).val = (x'.obj ((SimplexCategory.toCat.map f.unop).toFunctor.obj (0 : Fin (Γ.unop.len+1)))).val := h.map_val
    calc
      _ = DirectSum.lof ℚ (ModuleBarIndex (C:=C) Γ)
        (ModuleBarSummand.{u,u} (orbitClassModule (G:=G) F) Γ) i
        (Finsupp.single ⟦F.map h.hom (x'.obj 0).val⟧ r) :=
        congrArg (fun z => DirectSum.lof ℚ (ModuleBarIndex (C:=C) Γ)
          (ModuleBarSummand.{u,u} (orbitClassModule (G:=G) F) Γ) i (Finsupp.single ⟦z⟧ r)) hval.symm
      _ = _ := congrArg
        (DirectSum.lof ℚ (ModuleBarIndex (C:=C) Γ)
          (ModuleBarSummand.{u,u} (orbitClassModule (G:=G) F) Γ) i)
        (orbitClassModule_map_single (G:=G) F h.hom (x'.obj 0).val r).symm

def elementsCoinvariantBarIso :
    (elementsSimplicialAction (G:=G) F ⋙ Rep.linearization ℚ G ⋙ Rep.coinvariantsFunctor ℚ G) ≅
      simplicialModuleBar.{u,u} (orbitClassModule (G:=G) F) :=
  NatIso.ofComponents (fun Δ => (elementsCoinvariantLinearEquiv (G:=G) F Δ).toModuleIso)
    (fun f => elementsCoinvariantLinearEquiv_natural (G:=G) F f)

def elementsChainBarIso :
    elementsCoinvariantComplex (G:=G) F ≅ moduleBarComplex.{u,u} (orbitClassModule (G:=G) F) :=
  eqToIso (Functor.congr_obj (map_alternatingFaceMapComplex (Rep.coinvariantsFunctor ℚ G))
      (elementsSimplicialAction (G:=G) F ⋙ Rep.linearization ℚ G)) ≪≫
    (alternatingFaceMapComplex _).mapIso (elementsCoinvariantBarIso (G:=G) F)

end ElementsOrbitBar

section OrbitClassComparison

variable {C D : Type u} [Category.{u} C] [Category.{u} D] {G : Type u} [Group G]
    (F : C ⥤ Type u) [∀ c, MulAction G (F.obj c)] [EquivariantPointFunctor (G:=G) F]
    (F' : D ⥤ Type u) [∀ d, MulAction G (F'.obj d)] [EquivariantPointFunctor (G:=G) F']
    (J : C ⥤ D) (η : F ⟶ J ⋙ F')
    (hη : ∀ c (g : G) (x : F.obj c), η.app c (g • x)=g • η.app c x)

def orbitPointTransform (c : C) :
    actionOrbit (G:=G) (X:=F.obj c) → actionOrbit (G:=G) (X:=F'.obj (J.obj c)) :=
  Quotient.map (η.app c) fun x y h => by
    obtain ⟨g,hg⟩ := h
    exact ⟨g,(hη c g y).symm.trans (congrArg (η.app c) hg)⟩

def orbitClassTransform : orbitClassModule (G:=G) F ⟶ J ⋙ orbitClassModule (G:=G) F' where
  app c := ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ (orbitPointTransform F F' J η hη c))
  naturality c d f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Finsupp.mapDomain (orbitPointTransform F F' J η hη d)
      (Finsupp.mapDomain (EquivariantPointFunctor.orbitMap F f) x) =
      Finsupp.mapDomain (EquivariantPointFunctor.orbitMap F' (J.map f))
        (Finsupp.mapDomain (orbitPointTransform F F' J η hη c) x)
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [Finsupp.mapDomain_add] at ha hb ⊢; rw [ha,hb]
    | single x r =>
      refine Quotient.inductionOn x ?_
      intro y
      simp only [Finsupp.mapDomain_single]
      exact congrArg (fun z => Finsupp.single ⟦z⟧ r)
        (ConcreteCategory.congr_hom (η.naturality f) y)

@[simp] theorem orbitClassTransform_single (c : C) (x : F.obj c) (r : ℚ) :
    (orbitClassTransform (G:=G) F F' J η hη).app c (Finsupp.single ⟦x⟧ r) =
      Finsupp.single ⟦η.app c x⟧ r := by
  change Finsupp.mapDomain (orbitPointTransform F F' J η hη c) (Finsupp.single ⟦x⟧ r) = _
  rw [Finsupp.mapDomain_single]
  rfl

def orbitClassBarMap : moduleBarComplex.{u,u} (orbitClassModule (G:=G) F) ⟶
    moduleBarComplex.{u,u} (orbitClassModule (G:=G) F') :=
  (alternatingFaceMapComplex _).map
    (moduleBarTransform.{u,u} (orbitClassModule (G:=G) F) (orbitClassModule (G:=G) F') J
      (orbitClassTransform (G:=G) F F' J η hη))

set_option backward.isDefEq.respectTransparency false in
theorem orbitClassBarMap_compatible_simplicial (Δ : SimplexCategoryᵒᵖ) :
    (Rep.coinvariantsFunctor ℚ G).map ((Rep.linearization ℚ G).map
      ((elementsSimplicialMap (G:=G) F F' J η hη).app Δ)) ≫
      (elementsCoinvariantBarIso (G:=G) F').hom.app Δ =
    (elementsCoinvariantBarIso (G:=G) F).hom.app Δ ≫
      (moduleBarTransform.{u,u} (orbitClassModule (G:=G) F) (orbitClassModule (G:=G) F') J
        (orbitClassTransform (G:=G) F F' J η hη)).app Δ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  refine Representation.Coinvariants.induction_on a ?_
  intro b
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha,hb]
  | single x r =>
    change elementsCoinvariantLinearEquiv (G:=G) F' Δ (Representation.Coinvariants.map _ _
      (Representation.linearizeMap ((elementsSimplicialMap (G:=G) F F' J η hη).app Δ))
      (Representation.Coinvariants.mk _ (MonoidAlgebra.single x r))) =
      moduleBarTransformLinear.{u,u} (orbitClassModule (G:=G) F) (orbitClassModule (G:=G) F') J
        (orbitClassTransform (G:=G) F F' J η hη) Δ
        (elementsCoinvariantLinearEquiv (G:=G) F Δ
          (Representation.Coinvariants.mk _ (MonoidAlgebra.single x r)))
    rw [Representation.Coinvariants.map_mk,Representation.linearizeMap_single]
    let x' : (nerve F.Elements).obj Δ := x
    change elementsCoinvariantLinearEquiv (G:=G) F' Δ
      (Representation.Coinvariants.mk (Representation.ofMulAction ℚ G ((nerve F'.Elements).obj Δ))
        (MonoidAlgebra.single (x' ⋙ elementsFunctorMap F F' J η) r)) =
      moduleBarTransformLinear.{u,u} (orbitClassModule (G:=G) F) (orbitClassModule (G:=G) F') J
        (orbitClassTransform (G:=G) F F' J η hη) Δ
        (elementsCoinvariantLinearEquiv (G:=G) F Δ
          (Representation.Coinvariants.mk (Representation.ofMulAction ℚ G ((nerve F.Elements).obj Δ))
            (MonoidAlgebra.single x' r)))
    rw [elementsCoinvariantLinearEquiv_single,elementsCoinvariantLinearEquiv_single,
      moduleBarTransformLinear_lof]
    let i : ModuleBarIndex (C:=D) Δ := elementsProjection F Δ x' ⋙ J
    exact congrArg (DirectSum.lof ℚ (ModuleBarIndex (C:=D) Δ)
      (ModuleBarSummand.{u,u} (orbitClassModule (G:=G) F') Δ) i)
      (orbitClassTransform_single (G:=G) F F' J η hη (x'.obj 0).obj (x'.obj 0).val r).symm

set_option backward.isDefEq.respectTransparency false in
theorem orbitClassBarMap_compatible :
    elementsCoinvariantMap (G:=G) F F' J η hη ≫ (elementsChainBarIso (G:=G) F').hom =
      (elementsChainBarIso (G:=G) F).hom ≫ orbitClassBarMap (G:=G) F F' J η hη := by
  ext1 n
  simpa [elementsCoinvariantMap,elementsComplexMap,elementsChainBarIso,orbitClassBarMap,
    HomologicalComplex.eqToHom_f] using orbitClassBarMap_compatible_simplicial (G:=G) F F' J η hη (op ⦋n⦌)

theorem orbitClassBarMap_quasiIso
    (hf : ∀ c (x : F.obj c), Finite (MulAction.stabilizer G x))
    (hf' : ∀ d (x : F'.obj d), Finite (MulAction.stabilizer G x))
    (T : F.Elements) (hT : Limits.IsInitial T)
    (T' : F'.Elements) (hT' : Limits.IsInitial T') :
    QuasiIso (orbitClassBarMap (G:=G) F F' J η hη) := by
  have := elementsCoinvariantMap_quasiIso (G:=G) F F' J η hη hf hf' T hT T' hT'
  have h : QuasiIso (elementsCoinvariantMap (G:=G) F F' J η hη ≫
    (elementsChainBarIso (G:=G) F').hom) := inferInstance
  rw [orbitClassBarMap_compatible] at h
  exact quasiIso_of_comp_left _ _ (hφφ' := h)

end OrbitClassComparison

end Novikov
