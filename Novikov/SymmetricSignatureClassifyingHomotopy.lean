module

public import Novikov.ClassifyingMapHomotopy
public import Novikov.SymmetricSignatureNaturality
public import Novikov.CompactSupportOpenNaturality

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex Novikov.AdditiveAdjoint
open scoped Classical Simplicial

namespace Novikov

variable {G : Type} [Group G] {n : ℕ} {M : ClosedOrientedManifold n}
    {f g : M.space ⟶ classifyingSpace G} (H : ContinuousMap.Homotopy f.hom g.hom)

abbrev coverTransportChain :=
  equivariantSimplicialMap (classifyingCoverSingularAction f) (classifyingCoverSingularAction g)
    (TopCat.toSSet.map (classifyingCoverTransportIso H).hom) (classifyingCoverTransport_simplicialEquivariant H)

theorem coverTransportChain_homotopyEquivalence : homotopyEquivalences (Rep ℚ G) (.down ℕ) (coverTransportChain H) := by
  let (k : ℕ) : Projective ((equivariantSimplicialComplex (classifyingCoverSingularAction f)).X k) :=
    orbitChain_projective (classifyingCoverSingularFreeOrbit f) k
  let (k : ℕ) : Projective ((equivariantSimplicialComplex (classifyingCoverSingularAction g)).X k) :=
    orbitChain_projective (classifyingCoverSingularFreeOrbit g) k
  apply (ChainComplex.quasiIso_iff_of_projective (coverTransportChain H)).mp
  apply equivariantSimplicialMap_quasiIso
  unfold SSet.chainComplexMap
  infer_instance

def coverTransportChainEquiv : HomotopyEquiv (equivariantSimplicialComplex (classifyingCoverSingularAction f))
    (equivariantSimplicialComplex (classifyingCoverSingularAction g)) :=
  (coverTransportChain_homotopyEquivalence H).choose

theorem coverTransportChainEquiv_hom : (coverTransportChainEquiv H).hom = coverTransportChain H :=
  (coverTransportChain_homotopyEquivalence H).choose_spec

abbrev coverTransportSingularDual := extendMap (signedGroupRingDualMap
  (TopCat.toSSet.map (classifyingCoverTransportIso H).hom)
  (classifyingCoverTransport_simplicialEquivariant H)) (ComplexShape.embeddingUpIntGE 0)

abbrev coverTransportSingularTarget := extendMap (coverTransportChain H) (ComplexShape.embeddingUpIntLE n)

theorem coverTransportCap_eq :
    coverTransportSingularDual H ≫ coverFundamentalCapMap M f ≫ coverTransportSingularTarget H =
      coverFundamentalCapMap M g := by
  have key : ∀ (z : freeSimplicialChain (TopCat.toSSet.obj M.space) n)
      (hz : ∀ k, ∀ h : n = k + 1, freeSimplicialBoundary (TopCat.toSSet.obj M.space) k (h ▸ z) = 0),
      coverTransportSingularDual H ≫ groupRingCapComplexMap (classifyingCoverSingularFreeOrbit f) n z hz ≫
          coverTransportSingularTarget H =
        groupRingCapComplexMap (classifyingCoverSingularFreeOrbit g) n z hz := by
    intro z hz
    have e : freeSimplicialMap (𝟙 (TopCat.toSSet.obj M.space)) n z = z := freeSimplicialMap_id_apply _ _ _
    have h := groupRingCapComplexMap_natural
      (TopCat.toSSet.map (classifyingCoverTransportIso H).hom) (classifyingCoverTransport_simplicialEquivariant H)
      (classifyingCoverSingularFreeOrbit f) (classifyingCoverSingularFreeOrbit g) (𝟙 _)
      (by simpa only [Category.comp_id] using classifyingCoverTransport_simplicialSquare H)
      n z hz (fun k hk => by rw [e]; exact hz k hk)
    have congr_cap : ∀ (w : freeSimplicialChain (TopCat.toSSet.obj M.space) n)
        (hw : ∀ k, ∀ h : n = k + 1, freeSimplicialBoundary (TopCat.toSSet.obj M.space) k (h ▸ w) = 0),
        w = z → groupRingCapComplexMap (classifyingCoverSingularFreeOrbit g) n w hw =
          groupRingCapComplexMap (classifyingCoverSingularFreeOrbit g) n z hz := by
      intro w hw ew
      subst ew
      rfl
    exact h.trans (congr_cap _ _ e)
  exact key M.fundamentalFreeCycle _

variable (P : MatrixCoverModel M f) (Q : MatrixCoverModel M g)

abbrev coverTransportModelRepEquiv : HomotopyEquiv (matrixCoverRepChain P.K) (matrixCoverRepChain Q.K) :=
  P.equivalence.trans ((coverTransportChainEquiv H).trans Q.equivalence.symm)

def coverTransportModelSingular_homotopy : Homotopy
    (P.equivalence.inv ≫ (coverTransportModelRepEquiv H P Q).hom)
    (coverTransportChain H ≫ Q.equivalence.inv) := by
  have h := P.equivalence.homotopyInvHomId.compRightId (coverTransportChain H ≫ Q.equivalence.inv)
  exact (Homotopy.ofEq (by
    change P.equivalence.inv ≫ P.equivalence.hom ≫ (coverTransportChainEquiv H).hom ≫ Q.equivalence.inv =
      (P.equivalence.inv ≫ P.equivalence.hom) ≫ coverTransportChain H ≫ Q.equivalence.inv
    simp only [coverTransportChainEquiv_hom,Category.assoc])).trans h

def coverTransportModelTarget_homotopy : Homotopy
    (coverSingularToModelTarget P ≫ coverModelEquivTarget P Q (coverTransportModelRepEquiv H P Q))
    (coverTransportSingularTarget H ≫ coverSingularToModelTarget Q) := by
  have h := (coverTransportModelSingular_homotopy H P Q).extend (ComplexShape.embeddingUpIntLE n)
  rw [HomologicalComplex.extendMap_comp,HomologicalComplex.extendMap_comp] at h
  exact h

def coverTransportModelDual_homotopy : Homotopy
    (coverModelEquivDual P Q (coverTransportModelRepEquiv H P Q) ≫ coverModelToSingularDual P)
    (coverModelToSingularDual Q ≫ coverTransportSingularDual H) := by
  let I := repSignedDual_equivariantSingularIso (classifyingCoverSingularAction f)
  let J := repSignedDual_equivariantSingularIso (classifyingCoverSingularAction g)
  have h := (repSignedDualHomotopy (coverTransportModelSingular_homotopy H P Q)).compRight I.hom
  rw [repSignedDualMap_comp,repSignedDualMap_comp] at h
  have h' : Homotopy (repSignedDualMap (coverTransportModelRepEquiv H P Q).hom ≫
      (repSignedDualMap P.equivalence.inv ≫ I.hom))
      ((repSignedDualMap Q.equivalence.inv ≫ J.hom) ≫
        (J.inv ≫ repSignedDualMap (coverTransportChain H) ≫ I.hom)) := by
    exact (Homotopy.ofEq (Category.assoc _ _ _).symm).trans
      (h.trans (Homotopy.ofEq (by simp only [Category.assoc,Iso.hom_inv_id_assoc])))
  change Homotopy (extendMap (repSignedDualMap (coverTransportModelRepEquiv H P Q).hom) (ComplexShape.embeddingUpIntGE 0) ≫
      extendMap (repSignedDualMap P.equivalence.inv ≫ I.hom) (ComplexShape.embeddingUpIntGE 0))
      (extendMap (repSignedDualMap Q.equivalence.inv ≫ J.hom) (ComplexShape.embeddingUpIntGE 0) ≫
        extendMap (J.inv ≫ repSignedDualMap (coverTransportChain H) ≫ I.hom) (ComplexShape.embeddingUpIntGE 0))
  rw [← HomologicalComplex.extendMap_comp,← HomologicalComplex.extendMap_comp]
  exact h'.extend (ComplexShape.embeddingUpIntGE 0)

theorem coverTransportModelCap_homotopy : Nonempty (Homotopy
    (coverModelEquivDual P Q (coverTransportModelRepEquiv H P Q) ≫ coverMatrixCapMap P ≫
      coverModelEquivTarget P Q (coverTransportModelRepEquiv H P Q)) (coverMatrixCapMap Q)) := by
  let a := coverModelEquivDual P Q (coverTransportModelRepEquiv H P Q)
  let b := coverModelEquivTarget P Q (coverTransportModelRepEquiv H P Q)
  let u := coverModelToSingularDual P
  let v := coverModelToSingularDual Q
  let c := coverFundamentalCapMap M f
  let s := coverSingularToModelTarget P
  let t := coverSingularToModelTarget Q
  let x := coverTransportSingularDual H
  let y := coverTransportSingularTarget H
  have h₁ : Homotopy (a ≫ u ≫ c ≫ s ≫ b) (v ≫ x ≫ c ≫ s ≫ b) := by
    simpa only [Category.assoc] using (coverTransportModelDual_homotopy H P Q).compRight (c ≫ s ≫ b)
  have h₂ : Homotopy (v ≫ x ≫ c ≫ s ≫ b) (v ≫ x ≫ c ≫ y ≫ t) := by
    simpa only [Category.assoc] using (coverTransportModelTarget_homotopy H P Q).compLeft (v ≫ x ≫ c)
  have h₃ : Homotopy (v ≫ x ≫ c ≫ y ≫ t) (v ≫ coverFundamentalCapMap M g ≫ t) := by
    simpa only [Category.assoc] using ((Homotopy.ofEq (coverTransportCap_eq H)).compLeft v).compRight t
  rw [coverMatrixCapMap_comparison,coverMatrixCapMap_comparison]
  exact ⟨by simpa only [Category.assoc] using h₁.trans (h₂.trans h₃)⟩

include H in
theorem actualSymmetricSignature_classifyingHomotopy : actualSymmetricSignature M f = actualSymmetricSignature M g := by
  let P := (matrixCoverModel_exists M f).some
  let Q := (matrixCoverModel_exists M g).some
  obtain ⟨h⟩ := coverTransportModelCap_homotopy H P Q
  exact actualSymmetricSignatureOfModel_eq_of_cap_homotopy P Q (coverTransportModelRepEquiv H P Q) h

include H in
theorem rationalComplexSymmetricSignature_classifyingHomotopy :
    rationalComplexSymmetricSignature M f = rationalComplexSymmetricSignature M g := by
  rw [rationalComplexSymmetricSignature,rationalComplexSymmetricSignature,complexSymmetricSignature,
    complexSymmetricSignature,actualSymmetricSignature_classifyingHomotopy H]

end Novikov
