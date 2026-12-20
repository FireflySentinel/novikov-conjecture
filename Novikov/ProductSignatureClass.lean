module

public import Novikov.ProductSignatureMonomial
public import Novikov.FormTensorClass
public import Novikov.SymmetricSignature
public import Novikov.InducedSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Novikov.AdditiveAdjoint
open scoped Simplicial Classical

namespace Novikov

section Forms

variable {C : Type*} [Category C] [Preadditive C] (d : AdditiveAdjoint C) [CategoryTheory.Linear ℚ C]

theorem pairingTranspose_rat_smul (P Q : Karoubi C) (c : ℚ) (f : projectiveDualObj d P ⟶ Q) :
    pairingTranspose d (c • f)=c • pairingTranspose d f :=
  map_rat_smul (AddMonoidHom.mk' (pairingTranspose d (P:=P) (Q:=Q)) (fun x y => by
    apply Karoubi.hom_ext
    exact map_add _ _ _)) c f

variable {X T : ProjectiveChain (C:=C)} {ι : Type} [Fintype ι] (F : FormFrame X T ι) (N : ℤ)

theorem formPairing_congr_form (B₁ B₂ : ι → ι → ℚ)
    (hB : ∀ i j, F.degree i+F.degree j=N → B₁ i j=B₂ i j) (r r' : ℤ) (h : r'=r+N) (p : GradedPairing d X r) :
    formPairing d F N B₁ r r' h p=formPairing d F N B₂ r r' h p := by
  funext q
  rw [formPairing_apply,formPairing_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold formTerm
  split
  next e =>
    have hc : formCoefficient F B₁ i j q.val.2=formCoefficient F B₂ i j q.val.2 := by
      unfold formCoefficient
      rw [hB i j e]
    rw [hc]
  next => rfl

theorem formPairing_average (H : ProjectiveHomUniqueHalf (C:=C)) (B : ι → ι → ℚ)
    (hB : ∀ i j, B i j=(orientationSign (F.degree i*F.degree j) : ℚ)*B j i) (r r' : ℤ) (h : r'=r+N)
    (p : GradedPairing d X r) :
    formPairing d F N B r r' h (averageGradedPairing d H X r p) =
      averageGradedPairing d H T r' (formPairing d F N B r r' h p) := by
  apply (gradedPairingUniqueHalf d H T r').injective
  change formPairing d F N B r r' h (averageGradedPairing d H X r p) +
      formPairing d F N B r r' h (averageGradedPairing d H X r p) =
    averageGradedPairing d H T r' (formPairing d F N B r r' h p) +
      averageGradedPairing d H T r' (formPairing d F N B r r' h p)
  rw [←map_add,averageGradedPairing_apply,averageGradedPairing_apply,halfPairing_double,halfPairing_double,
    map_add,formPairing_transpose d F N B (pairingTranspose_rat_smul d) hB]

end Forms

section Class

variable {l : ℕ} (N : ClosedOrientedManifold.{0} (4*l))

def signatureMonomialForm {C : Type*} [Category C] [Preadditive C] {X T : ProjectiveChain (C:=C)}
    (F : FormFrame X T (SignatureIndex N)) (hF : ∀ i, F.degree i=(signatureDegree N i:ℤ)) :
    MonomialForm ℚ F ((4*l : ℕ):ℤ) where
  partner := signaturePartner N
  involutive := signaturePartner_involutive N
  degree_add i := by
    rw [hF,hF]
    exact_mod_cast signatureDegree_add N i
  weight := signatureWeight N
  weight_ne := signatureWeight_ne N
  weight_symm i := by
    rw [hF,hF]
    exact signatureWeight_symm N i

variable {G : Type} [Group G] {dM : ℕ} (M : ClosedOrientedManifold.{0} dM) (g : M.space ⟶ classifyingSpace G)
  (Q : MatrixCoverModel M g) (P : ClosedOrientedManifold.{0} (dM+4*l))
  (e : P.space ≅ topologicalProduct M.space N.space)

theorem signatureDegree_le (i : SignatureIndex N) : (signatureChainBasis N).degree i≤4*l := by
  have h := signatureDegree_add N i
  change signatureDegree N i≤4*l
  omega

def productSignatureModel : MatrixCoverModel P (e.hom ≫ topologicalProductFst M.space N.space ≫ g) :=
  productCoverModel e g Q (signatureChainBasis N) (signatureDegree_le N)

def productSignatureFrame := productFrame Q.K (signatureDegree N)

def productSignaturePoincare : SymmetricPoincareComplex (coverAdjoint G) ((dM+4*l : ℕ):ℤ) :=
  monomialPoincare (coverAdjoint G) (pairingTranspose_rat_smul (coverAdjoint G)) (by push_cast; rfl)
    (actualCoverSymmetricPoincare (M:=M) Q) (productSignatureFrame N M g Q)
    (signatureMonomialForm N (productSignatureFrame N M g Q) (fun _ => rfl))

theorem productSignatureModel_class
    (hfund : rationalHomologyMap e.hom (dM+4*l) P.rationalFundamentalClass=productRationalFundamentalClass M N) :
    actualSymmetricSignatureOfModel (M:=P) (productSignatureModel N M g Q P e) =
      symmetricLClass (coverAdjoint G) (productSignaturePoincare N M g Q) := by
  refine symmetricLClass_equivalent (coverAdjoint G) _ _ ⟨HomotopyEquiv.refl _,?_⟩
  obtain ⟨H,hH⟩ := productCoverModel_fundamentalDiagonal M N g Q (signatureChainBasis N) (signatureDegree_le N)
    P e hfund
  let F := productSignatureFrame N M g Q
  let A := signatureMonomialForm N F (fun _ => rfl)
  have hn : ((dM+4*l : ℕ):ℤ)=(dM:ℤ)+((4*l : ℕ):ℤ) := by push_cast; rfl
  have hA : ∀ i j, pairedForm A.partner A.weight i j =
      (orientationSign (F.degree i*F.degree j) : ℚ)*pairedForm A.partner A.weight j i :=
    pairedForm_symmetric A.partner A.weight A.involutive F.degree A.weight_symm
  let q := formPairing (coverAdjoint G) F ((4*l : ℕ):ℤ) (pairedForm A.partner A.weight) (dM:ℤ)
    ((dM+4*l : ℕ):ℤ) hn (coverMatrixDiagonal (M:=M) Q)
  have hq : pairingBoundary (coverAdjoint G) _ ((dM+4*l : ℕ):ℤ) q=0 := by
    refine (formPairing_boundary (coverAdjoint G) F _ _ (dM:ℤ) ((dM+4*l : ℕ):ℤ) hn
      (coverMatrixDiagonal (M:=M) Q)).trans ?_
    have h0 : pairingBoundary (coverAdjoint G) (matrixCoverModelExtended Q) (dM:ℤ)
        (coverMatrixDiagonal (M:=M) Q)=0 := coverMatrixDiagonal_cycle (M:=M) Q
    exact (congrArg _ h0).trans (map_zero _)
  have hmono : monomialStructure (coverAdjoint G) F (pairingTranspose_rat_smul (coverAdjoint G)) A hn
        (actualCoverSymmetricStructure (M:=M) Q) =
      symmetricStructureOfDiagonal (coverAdjoint G) coverUniqueHalf q hq := by
    refine symmetricStructure_eq ?_ ?_
    · exact formPairing_average (coverAdjoint G) F _ coverUniqueHalf _ hA _ _ hn _
    · funext s
      exact map_zero _
  change structureHomotopic (coverAdjoint G)
    (pushSymmetricStructure (coverAdjoint G) (𝟙 _)
      (actualCoverSymmetricStructure (M:=P) (productSignatureModel N M g Q P e)))
    (monomialStructure (coverAdjoint G) F (pairingTranspose_rat_smul (coverAdjoint G)) A hn
      (actualCoverSymmetricStructure (M:=M) Q))
  rw [hmono,pushSymmetricStructure_id]
  refine symmetricStructureOfDiagonal_homotopic (coverAdjoint G) coverUniqueHalf _ hq (-H) fun t => ?_
  have hf : formPairing (coverAdjoint G) F ((4*l : ℕ):ℤ)
        (fun i j => cupChainEval (TopCat.toSSet.obj N.space) ((signatureChainBasis N).degree i)
          ((signatureChainBasis N).degree j) ((signatureChainBasis N).coord i ((signatureChainBasis N).degree i))
          ((signatureChainBasis N).coord j ((signatureChainBasis N).degree j)) (4*l) N.fundamentalFreeCycle)
        (dM:ℤ) ((dM+4*l : ℕ):ℤ) hn (coverMatrixDiagonal (M:=M) Q) = q :=
    formPairing_congr_form (coverAdjoint G) F _ _ _ (fun i j hij => by
      have hd : signatureDegree N i+signatureDegree N j=4*l := by
        have h' : (signatureDegree N i:ℤ)+(signatureDegree N j:ℤ)=((4*l : ℕ):ℤ) := hij
        exact_mod_cast h'
      refine (cupChainEval_signature N i j hd).trans ?_
      unfold pairedForm
      by_cases c : j=signaturePartner N i
      · rw [ite_eq_left c,ite_eq_left (show j=A.partner i from c)]
        rfl
      · rw [ite_eq_right c,ite_eq_right (show ¬j=A.partner i from c)]) _ _ hn _
  let q' : GradedPairing (coverAdjoint G) (matrixCoverModelExtended (productSignatureModel N M g Q P e))
      ((dM+4*l : ℕ):ℤ) := q
  have h : coverMatrixDiagonal (M:=P) (productSignatureModel N M g Q P e) t =
      q' t + pairingBoundary (coverAdjoint G) (matrixCoverModelExtended (productSignatureModel N M g Q P e))
        ((dM+4*l+1 : ℕ):ℤ) H ⟨t.val,by have _ht := t.property; omega⟩ :=
    (hH t).trans (congrArg₂ (·+·) (congrFun hf t) rfl)
  show pairingBoundary (coverAdjoint G) (matrixCoverModelExtended (productSignatureModel N M g Q P e))
      ((dM+4*l+1 : ℕ):ℤ) (-H) ⟨t.val,by have _ht := t.property; omega⟩ =
    q' t - coverMatrixDiagonal (M:=P) (productSignatureModel N M g Q P e) t
  refine (congrFun (map_neg (pairingBoundary (coverAdjoint G)
    (matrixCoverModelExtended (productSignatureModel N M g Q P e)) ((dM+4*l+1 : ℕ):ℤ)) H) _).trans ?_
  rw [h]
  exact (show ∀ a b : projectiveDualObj (coverAdjoint G)
      ((matrixCoverModelExtended (productSignatureModel N M g Q P e)).X t.val.1) ⟶
      (matrixCoverModelExtended (productSignatureModel N M g Q P e)).X t.val.2, -b=a-(a+b) by
    intro a b
    abel) _ _

end Class

end Novikov
