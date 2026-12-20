module

public import Novikov.RelativeAssemblyFixed
public import Novikov.RelativeAssemblyDirectSum
public import Novikov.RelativeAssemblyCharacter

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicTopology HomologicalComplex
open scoped Classical Simplicial TensorProduct DirectSum

namespace Novikov

universe u

section GlobalConjugacyCoeff

variable {G : Type u} [Group G] (P : ObjectProperty (Orbit G))

def finiteConjugacyOrbitDiagram (c : FiniteConjClass G) : P.FullSubcategory ⥤ ModuleCat.{u} ℚ :=
  orbitClassModule (G:=elementCentralizer (finiteConjRepresentative c))
    (fixedOrbitPoints (finiteConjRepresentative c) P)

@[reducible] def globalConjugacyOrbitCoeff : P.FullSubcategory ⥤ ModuleCat.{u} ℚ :=
  sumCoefficientFunctor (finiteConjugacyOrbitDiagram P)

variable {P} {Q : ObjectProperty (Orbit G)} (h : P ≤ Q)

def finiteConjugacyOrbitDiagramTransform (c : FiniteConjClass G) :
    finiteConjugacyOrbitDiagram P c ⟶ ObjectProperty.ιOfLE h ⋙ finiteConjugacyOrbitDiagram Q c :=
  orbitClassTransform _ _ (ObjectProperty.ιOfLE h) (fixedOrbitPointsInclusion (finiteConjRepresentative c) h)
    (fixedOrbitPointsInclusion_equivariant (finiteConjRepresentative c) h)

def globalConjugacyOrbitCoeffMap :
    globalConjugacyOrbitCoeff P ⟶ ObjectProperty.ιOfLE h ⋙ globalConjugacyOrbitCoeff Q :=
  sumCoefficientTransform (finiteConjugacyOrbitDiagram P) (finiteConjugacyOrbitDiagram Q)
    (ObjectProperty.ιOfLE h) (finiteConjugacyOrbitDiagramTransform h)

def finiteConjugacyOrbitBarMap (c : FiniteConjClass G) :
    moduleBarComplex.{u,u} (finiteConjugacyOrbitDiagram P c) ⟶
    moduleBarComplex.{u,u} (finiteConjugacyOrbitDiagram Q c) :=
  (alternatingFaceMapComplex _).map (moduleBarTransform.{u,u} _ _ (ObjectProperty.ιOfLE h)
    (finiteConjugacyOrbitDiagramTransform h c))

def globalConjugacyOrbitBarMap :
    moduleBarComplex.{u,u} (globalConjugacyOrbitCoeff P) ⟶
    moduleBarComplex.{u,u} (globalConjugacyOrbitCoeff Q) :=
  (alternatingFaceMapComplex _).map (moduleBarTransform.{u,u} _ _ (ObjectProperty.ιOfLE h)
    (globalConjugacyOrbitCoeffMap h))

def finiteConjugacyOrbitBarHomotopyEquiv
    (hf : ∀ K, P K → Finite K.subgroup)
    (hf' : ∀ K, Q K → Finite K.subgroup)
    (hP : Orbit.FiniteCyclicOrbits G ≤ P) (hQ : Orbit.FiniteCyclicOrbits G ≤ Q)
    (c : FiniteConjClass G) :
    HomotopyEquiv (moduleBarComplex.{u,u} (finiteConjugacyOrbitDiagram P c))
      (moduleBarComplex.{u,u} (finiteConjugacyOrbitDiagram Q c)) :=
  orbitClassBarHomotopyEquiv
    (G:=elementCentralizer (finiteConjRepresentative c)) _ _
    (ObjectProperty.ιOfLE h) (fixedOrbitPointsInclusion (finiteConjRepresentative c) h)
    (fixedOrbitPointsInclusion_equivariant (finiteConjRepresentative c) h)
    (fixedOrbitPoints_finiteStabilizer _ _ hf) (fixedOrbitPoints_finiteStabilizer _ _ hf')
    _ (pointedCyclicOrbitIsInitial _ _ (hP _ (finiteCyclic_zpowers _ c.property)))
    _ (pointedCyclicOrbitIsInitial _ _ (hQ _ (finiteCyclic_zpowers _ c.property)))

theorem finiteConjugacyOrbitBarHomotopyEquiv_hom
    (hf : ∀ K, P K → Finite K.subgroup)
    (hf' : ∀ K, Q K → Finite K.subgroup)
    (hP : Orbit.FiniteCyclicOrbits G ≤ P) (hQ : Orbit.FiniteCyclicOrbits G ≤ Q)
    (c : FiniteConjClass G) :
    (finiteConjugacyOrbitBarHomotopyEquiv h hf hf' hP hQ c).hom = finiteConjugacyOrbitBarMap h c :=
  orbitClassBarHomotopyEquiv_hom _ _ _ _ _ _ _ _ _ _ _

theorem globalConjugacyOrbitBarMap_compatible :
    sumChainMap (finiteConjugacyOrbitBarMap h) ≫
      (sumCoefficientChainIso (finiteConjugacyOrbitDiagram Q)).hom =
    (sumCoefficientChainIso (finiteConjugacyOrbitDiagram P)).hom ≫ globalConjugacyOrbitBarMap h :=
  sumCoefficientChainIso_natural (finiteConjugacyOrbitDiagram P) (finiteConjugacyOrbitDiagram Q)
    (ObjectProperty.ιOfLE h) (finiteConjugacyOrbitDiagramTransform h)

def globalConjugacyOrbitBarHomotopyEquiv
    (hf : ∀ K, P K → Finite K.subgroup)
    (hf' : ∀ K, Q K → Finite K.subgroup)
    (hP : Orbit.FiniteCyclicOrbits G ≤ P) (hQ : Orbit.FiniteCyclicOrbits G ≤ Q) :
    HomotopyEquiv (moduleBarComplex.{u,u} (globalConjugacyOrbitCoeff P))
      (moduleBarComplex.{u,u} (globalConjugacyOrbitCoeff Q)) :=
  (HomotopyEquiv.ofIso (sumCoefficientChainIso (finiteConjugacyOrbitDiagram P)).symm).trans
    ((sumChainHomotopyEquiv (finiteConjugacyOrbitBarHomotopyEquiv h hf hf' hP hQ)).trans
      (HomotopyEquiv.ofIso (sumCoefficientChainIso (finiteConjugacyOrbitDiagram Q))))

set_option backward.isDefEq.respectTransparency false in
theorem globalConjugacyOrbitBarHomotopyEquiv_hom
    (hf : ∀ K, P K → Finite K.subgroup)
    (hf' : ∀ K, Q K → Finite K.subgroup)
    (hP : Orbit.FiniteCyclicOrbits G ≤ P) (hQ : Orbit.FiniteCyclicOrbits G ≤ Q) :
    (globalConjugacyOrbitBarHomotopyEquiv h hf hf' hP hQ).hom = globalConjugacyOrbitBarMap h := by
  change (sumCoefficientChainIso (finiteConjugacyOrbitDiagram P)).inv ≫
    (sumChainMap (fun c => (finiteConjugacyOrbitBarHomotopyEquiv h hf hf' hP hQ c).hom) ≫
      (sumCoefficientChainIso (finiteConjugacyOrbitDiagram Q)).hom) = _
  simp_rw [finiteConjugacyOrbitBarHomotopyEquiv_hom]
  rw [globalConjugacyOrbitBarMap_compatible,←Category.assoc,Iso.inv_hom_id,Category.id_comp]

theorem globalConjugacyOrbitBarMap_quasiIso
    (hf : ∀ K, P K → Finite K.subgroup)
    (hf' : ∀ K, Q K → Finite K.subgroup)
    (hP : Orbit.FiniteCyclicOrbits G ≤ P) (hQ : Orbit.FiniteCyclicOrbits G ≤ Q) :
    QuasiIso (globalConjugacyOrbitBarMap h) := by
  rw [←globalConjugacyOrbitBarHomotopyEquiv_hom h hf hf' hP hQ]
  infer_instance

end GlobalConjugacyCoeff

section GlobalConjugacyBasis

variable {G : Type u} [Group G] (P : ObjectProperty (Orbit G))
    (K : P.FullSubcategory)

def globalConjugacyCoeffLinearEquiv [Finite K.obj.subgroup] :
    (globalConjugacyOrbitCoeff P).obj K ≃ₗ[ℚ] (ConjClasses K.obj.subgroup →₀ ℚ) :=
  (sigmaFinsuppLequivDFinsupp ℚ).symm.trans
    (Finsupp.domLCongr (finiteConjugacyOrbitEquiv K.obj.subgroup))

theorem globalConjugacyCoeffLinearEquiv_single [Finite K.obj.subgroup]
    (c : FiniteConjClass G) (x : fixedCoset (finiteConjRepresentative c) K.obj.subgroup) (r : ℚ) :
    globalConjugacyCoeffLinearEquiv P K
      (DirectSum.lof ℚ (FiniteConjClass G) (fun c => (finiteConjugacyOrbitDiagram P c).obj K) c
        (Finsupp.single ⟦x⟧ r)) =
      Finsupp.single (ConjClasses.mk (fixedConjugate (finiteConjRepresentative c) K.obj.subgroup x)) r := by
  have h := sigmaFinsuppEquivDFinsupp_single
    (⟨c,⟦x⟧⟩ : FiniteConjugacyOrbit K.obj.subgroup) r
  change (sigmaFinsuppLequivDFinsupp ℚ) (Finsupp.single (⟨c,⟦x⟧⟩ :
    FiniteConjugacyOrbit K.obj.subgroup) r) =
      DirectSum.lof ℚ (FiniteConjClass G) (fun c => (finiteConjugacyOrbitDiagram P c).obj K) c
        (Finsupp.single ⟦x⟧ r) at h
  change (Finsupp.domLCongr (finiteConjugacyOrbitEquiv K.obj.subgroup) :
    (FiniteConjugacyOrbit K.obj.subgroup →₀ ℚ) ≃ₗ[ℚ] (ConjClasses K.obj.subgroup →₀ ℚ))
    ((sigmaFinsuppLequivDFinsupp ℚ).symm (DirectSum.lof ℚ (FiniteConjClass G)
      (fun c => (finiteConjugacyOrbitDiagram P c).obj K) c (Finsupp.single ⟦x⟧ r))) = _
  rw [←h,LinearEquiv.symm_apply_apply,Finsupp.domLCongr_single]
  rfl

variable {K} {L : P.FullSubcategory} [Finite K.obj.subgroup] [Finite L.obj.subgroup]
    (f : K ⟶ L)

abbrev globalOrbitMap := (show (G ⧸ K.obj.subgroup) →[G] (G ⧸ L.obj.subgroup) from f.hom)

set_option backward.isDefEq.respectTransparency false in
theorem globalConjugacyCoeffLinearEquiv_natural :
    (globalConjugacyCoeffLinearEquiv P L).toLinearMap.comp
      ((globalConjugacyOrbitCoeff P).map f).hom =
    (Finsupp.lmapDomain ℚ ℚ (ConjClasses.map (algebraicOrbitMapSubgroupHom (globalOrbitMap P f)))).comp
      (globalConjugacyCoeffLinearEquiv P K).toLinearMap := by
  apply DirectSum.linearMap_ext
  intro c
  apply LinearMap.ext
  intro a
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha,hb]
  | single x r =>
    refine Quotient.inductionOn x ?_
    intro y
    change globalConjugacyCoeffLinearEquiv P L
      (DirectSum.lmap (fun c => ((finiteConjugacyOrbitDiagram P c).map f).hom)
        (DirectSum.lof ℚ _ _ c (Finsupp.single ⟦y⟧ r))) =
      Finsupp.lmapDomain ℚ ℚ (ConjClasses.map (algebraicOrbitMapSubgroupHom (globalOrbitMap P f)))
        (globalConjugacyCoeffLinearEquiv P K (DirectSum.lof ℚ _ _ c (Finsupp.single ⟦y⟧ r)))
    rw [DirectSum.lmap_lof]
    change globalConjugacyCoeffLinearEquiv P L
      (DirectSum.lof ℚ _ _ c (Finsupp.mapDomain _ (Finsupp.single ⟦y⟧ r))) = _
    rw [Finsupp.mapDomain_single]
    change globalConjugacyCoeffLinearEquiv P L
      (DirectSum.lof ℚ _ _ c (Finsupp.single ⟦fixedCosetMap (globalOrbitMap P f) (finiteConjRepresentative c) y⟧ r)) = _
    rw [globalConjugacyCoeffLinearEquiv_single,globalConjugacyCoeffLinearEquiv_single]
    change _ = Finsupp.mapDomain _ (Finsupp.single _ r)
    rw [Finsupp.mapDomain_single,fixedConjugate_natural]

end GlobalConjugacyBasis

end Novikov
