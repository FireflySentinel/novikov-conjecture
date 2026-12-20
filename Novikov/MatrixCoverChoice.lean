module

public import Novikov.MatrixCoverDualComplex
public import Novikov.ReverseChainLift

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Representation HomologicalComplex Novikov.AdditiveAdjoint
open scoped Classical Simplicial

namespace Novikov

variable {G : Type} [Group G] {n : ℕ} {M : ClosedOrientedManifold n}
    {f : M.space ⟶ classifyingSpace G} (P : MatrixCoverModel M f)

section
variable (Q : MatrixCoverModel M f)

abbrev matrixModelRepEquiv : HomotopyEquiv (matrixCoverRepChain P.K) (matrixCoverRepChain Q.K) :=
  P.equivalence.trans Q.equivalence.symm

instance naturalChainEmbedding_relIff : naturalChainEmbedding.IsRelIff where
  rel' i j h := by
    change (j:ℤ)+1=i at h
    change j+1=i
    exact_mod_cast h


end

variable {M' : ClosedOrientedManifold n} {f' : M'.space ⟶ classifyingSpace G}
    (Q : MatrixCoverModel M' f')

def matrixModelEquivOfRep (E : HomotopyEquiv (matrixCoverRepChain P.K) (matrixCoverRepChain Q.K)) :
    HomotopyEquiv P.K Q.K where
  hom := ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).preimage E.hom
  inv := ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).preimage E.inv
  homotopyHomInvId := by
    let F := matrixCoverRepFunctor (G:=G)
    let L := F.mapHomologicalComplex (.down ℕ)
    apply F.preimageHomotopy
    change Homotopy (L.map (L.preimage E.hom ≫ L.preimage E.inv)) (L.map (𝟙 P.K))
    rw [L.map_comp,L.map_preimage,L.map_preimage,L.map_id]
    exact E.homotopyHomInvId
  homotopyInvHomId := by
    let F := matrixCoverRepFunctor (G:=G)
    let L := F.mapHomologicalComplex (.down ℕ)
    apply F.preimageHomotopy
    change Homotopy (L.map (L.preimage E.inv ≫ L.preimage E.hom)) (L.map (𝟙 Q.K))
    rw [L.map_comp,L.map_preimage,L.map_preimage,L.map_id]
    exact E.homotopyInvHomId

def matrixModelExtendedEquivOfRep (E : HomotopyEquiv (matrixCoverRepChain P.K) (matrixCoverRepChain Q.K)) :
    HomotopyEquiv (matrixCoverModelExtended P) (matrixCoverModelExtended Q) where
  hom := extendMap (matrixModelEquivOfRep P Q E).hom naturalChainEmbedding
  inv := extendMap (matrixModelEquivOfRep P Q E).inv naturalChainEmbedding
  homotopyHomInvId := by
    have h := (matrixModelEquivOfRep P Q E).homotopyHomInvId.extend naturalChainEmbedding
    rw [HomologicalComplex.extendMap_comp,HomologicalComplex.extendMap_id] at h
    exact h
  homotopyInvHomId := by
    have h := (matrixModelEquivOfRep P Q E).homotopyInvHomId.extend naturalChainEmbedding
    rw [HomologicalComplex.extendMap_comp,HomologicalComplex.extendMap_id] at h
    exact h

theorem matrixModelEquivOfRep_map (E : HomotopyEquiv (matrixCoverRepChain P.K) (matrixCoverRepChain Q.K)) :
    ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map (matrixModelEquivOfRep P Q E).hom=E.hom :=
    ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map_preimage _

theorem coverMatrixModelDegreeIso_map (h : P.K ⟶ Q.K) (p : ℕ) :
    (coverMatrixModelDegreeIso P p).inv ≫
      (matrixCoverRepFunctor (G:=G)).map ((extendMap h naturalChainEmbedding).f p) ≫
      (coverMatrixModelDegreeIso Q p).hom =
      (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map h).f p := by
  let F := matrixCoverRepFunctor (G:=G)
  change F.map (P.K.extendXIso naturalChainEmbedding (naturalChainEmbedding_apply p)).inv ≫
    F.map ((extendMap h naturalChainEmbedding).f p) ≫
    F.map (Q.K.extendXIso naturalChainEmbedding (naturalChainEmbedding_apply p)).hom = F.map (h.f p)
  rw [HomologicalComplex.extendMap_f _ _ (naturalChainEmbedding_apply p),F.map_comp,F.map_comp]
  simp

theorem coverRealizedTargetDegreeIso_map (h : P.K ⟶ Q.K) (i : ℤ) (p : ℕ) (hp : (n:ℤ)-i=p) :
    (coverRealizedTargetDegreeIso P i p hp).inv ≫
      (reversedCoverRepMap n (extendMap h naturalChainEmbedding)).f i ≫
      (coverRealizedTargetDegreeIso Q i p hp).hom =
      (matrixCoverRepFunctor (G:=G)).map ((extendMap h naturalChainEmbedding).f p) := by
  let F := matrixCoverRepFunctor (G:=G)
  let X := matrixCoverModelExtended P
  let Y := matrixCoverModelExtended Q
  let u : X ⟶ Y := extendMap h naturalChainEmbedding
  have he : ∀ i j (hij : i=j), eqToHom (congrArg (fun i=>F.obj (X.X i)) hij.symm) ≫
      F.map (u.f i) ≫ eqToHom (congrArg (fun i=>F.obj (Y.X i)) hij)=F.map (u.f j) := by
    intro i j h
    subst j
    simp
  exact he _ _ hp

theorem coverDualDegreeIso_map (h : P.K ⟶ Q.K) (i : ℤ) :
    (coverDualDegreeIso Q i).inv ≫
      (reversedCoverRepMap n (projectiveDualChainMap (coverAdjoint G) n (extendMap h naturalChainEmbedding))).f i ≫
      (coverDualDegreeIso P i).hom =
      (matrixCoverRepFunctor (G:=G)).map (projectiveAdjoint (coverAdjoint G) ((extendMap h naturalChainEmbedding).f i)) := by
  let F := matrixCoverRepFunctor (G:=G)
  let X := matrixCoverModelExtended P
  let Y := matrixCoverModelExtended Q
  let d := coverAdjoint G
  let u : X ⟶ Y := extendMap h naturalChainEmbedding
  have he : ∀ i j (hij : i=j),
    eqToHom (congrArg (fun i=>F.obj (projectiveDualObj d (Y.X i))) hij.symm) ≫
      F.map (projectiveAdjoint d (u.f i)) ≫
      eqToHom (congrArg (fun i=>F.obj (projectiveDualObj d (X.X i))) hij)=F.map (projectiveAdjoint d (u.f j)) := by
    intro i j h
    subst j
    simp
  exact he _ _ (show (n:ℤ)-((n:ℤ)-i)=i by ring)

set_option backward.isDefEq.respectTransparency false in
theorem coverMatrixTargetIsoAt_map (h : P.K ⟶ Q.K) (p : ℕ) :
    (coverMatrixTargetIsoAt P p).inv ≫
      (reversedCoverRepMap n (extendMap h naturalChainEmbedding)).f ((n:ℤ)-p) ≫
      (coverMatrixTargetIsoAt Q p).hom =
      (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map h).f p := by
  let a := coverRealizedTargetDegreeIso P ((n:ℤ)-p) p (by ring)
  let b := coverRealizedTargetDegreeIso Q ((n:ℤ)-p) p (by ring)
  let e := coverMatrixModelDegreeIso P p
  let f := coverMatrixModelDegreeIso Q p
  let t := (reversedCoverRepMap n (extendMap h naturalChainEmbedding)).f ((n:ℤ)-p)
  let F := matrixCoverRepFunctor (G:=G)
  change (e.inv ≫ a.inv) ≫ t ≫ (b.hom ≫ f.hom)=_
  have he : a.inv ≫ t ≫ b.hom=F.map ((extendMap h naturalChainEmbedding).f p) :=
    coverRealizedTargetDegreeIso_map P Q h _ p (by ring)
  calc
    _ = e.inv ≫ (a.inv ≫ t ≫ b.hom) ≫ f.hom := by simp only [Category.assoc]
    _ = _ := by rw [he]; exact coverMatrixModelDegreeIso_map P Q h p

set_option backward.isDefEq.respectTransparency false in
theorem coverMatrixDualIsoAt_map_aux (h : P.K ⟶ Q.K) (p : ℕ) :
    ((repGroupDualFunctor (G:=G)).mapIso (coverMatrixModelDegreeIso Q p).symm.op).inv ≫
      repGroupDualMap ((matrixCoverRepFunctor (G:=G)).map ((extendMap h naturalChainEmbedding).f p)) ≫
      ((repGroupDualFunctor (G:=G)).mapIso (coverMatrixModelDegreeIso P p).symm.op).hom =
      repGroupDualMap ((((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map h).f p) := by
  change repGroupDualMap (coverMatrixModelDegreeIso Q p).hom ≫ _ ≫
    repGroupDualMap (coverMatrixModelDegreeIso P p).inv=_
  rw [←repGroupDualMap_comp,←repGroupDualMap_comp,Category.assoc,coverMatrixModelDegreeIso_map P Q h p]

set_option backward.isDefEq.respectTransparency false in
theorem coverMatrixDualRepIso_map (h : P.K ⟶ Q.K) (p : ℕ) :
    (coverMatrixDualRepIso ((matrixCoverModelExtended Q).X p)).inv ≫
      (matrixCoverRepFunctor (G:=G)).map (projectiveAdjoint (coverAdjoint G) ((extendMap h naturalChainEmbedding).f p)) ≫
      (coverMatrixDualRepIso ((matrixCoverModelExtended P).X p)).hom =
      repGroupDualMap ((matrixCoverRepFunctor (G:=G)).map ((extendMap h naturalChainEmbedding).f p)) := by
  let u : (matrixCoverModelExtended P).X (p:ℤ) ⟶ (matrixCoverModelExtended Q).X (p:ℤ) :=
    (extendMap h naturalChainEmbedding).f p
  change (coverMatrixDualRepIso ((matrixCoverModelExtended Q).X p)).inv ≫
    ((matrixCoverRepFunctor (G:=G)).map (projectiveAdjoint (coverAdjoint G) u) ≫
      (coverMatrixDualRepIso ((matrixCoverModelExtended P).X p)).hom)=_
  rw [coverMatrixDualRepIso_natural u,Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem coverMatrixDualIsoAt_map (h : P.K ⟶ Q.K) (p : ℕ) :
    (coverMatrixDualIsoAt Q p).inv ≫
      (reversedCoverRepMap n (projectiveDualChainMap (coverAdjoint G) n (extendMap h naturalChainEmbedding))).f p ≫
      (coverMatrixDualIsoAt P p).hom =
      repGroupDualMap ((((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map h).f p) := by
  let F := matrixCoverRepFunctor (G:=G)
  let X := matrixCoverModelExtended P
  let Y := matrixCoverModelExtended Q
  let d₀ := coverMatrixDualRepIso (Y.X (p:ℤ))
  let d₁ := coverMatrixDualRepIso (X.X (p:ℤ))
  let e₀ := (repGroupDualFunctor (G:=G)).mapIso (coverMatrixModelDegreeIso Q p).symm.op
  let e₁ := (repGroupDualFunctor (G:=G)).mapIso (coverMatrixModelDegreeIso P p).symm.op
  let a₀ := coverDualDegreeIso Q p
  let a₁ := coverDualDegreeIso P p
  let t := (reversedCoverRepMap n (projectiveDualChainMap (coverAdjoint G) n (extendMap h naturalChainEmbedding))).f (p:ℤ)
  let u := (extendMap h naturalChainEmbedding).f (p:ℤ)
  have hd : a₀.inv ≫ t ≫ a₁.hom=F.map (projectiveAdjoint (coverAdjoint G) u) :=
    coverDualDegreeIso_map P Q h p
  have he : d₀.inv ≫ F.map (projectiveAdjoint (coverAdjoint G) u) ≫ d₁.hom =
      repGroupDualMap (F.map u) := coverMatrixDualRepIso_map P Q h p
  have hf : e₀.inv ≫ repGroupDualMap (F.map u) ≫ e₁.hom =
      repGroupDualMap (((F.mapHomologicalComplex (.down ℕ)).map h).f p) :=
    coverMatrixDualIsoAt_map_aux P Q h p
  change (e₀.inv ≫ d₀.inv ≫ a₀.inv) ≫ t ≫ (a₁.hom ≫ d₁.hom ≫ e₁.hom)=_
  have hg : (e₀.inv ≫ d₀.inv ≫ a₀.inv) ≫ t ≫ (a₁.hom ≫ d₁.hom ≫ e₁.hom) =
    e₀.inv ≫ d₀.inv ≫ (a₀.inv ≫ t ≫ a₁.hom) ≫ d₁.hom ≫ e₁.hom := by simp only [Category.assoc]
  rw [hg,hd]
  have hh : e₀.inv ≫ d₀.inv ≫ F.map (projectiveAdjoint (coverAdjoint G) u) ≫ d₁.hom ≫ e₁.hom =
    e₀.inv ≫ (d₀.inv ≫ F.map (projectiveAdjoint (coverAdjoint G) u) ≫ d₁.hom) ≫ e₁.hom := by simp only [Category.assoc]
  rw [hh,he,hf]

set_option backward.isDefEq.respectTransparency false in
theorem coverRealizedTargetIso_map (h : P.K ⟶ Q.K) :
    (coverRealizedTargetIso P).inv ≫ reversedCoverRepMap n (extendMap h naturalChainEmbedding) ≫
      (coverRealizedTargetIso Q).hom =
      extendMap (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map h)
        (ComplexShape.embeddingUpIntLE n) := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : (n:ℤ) < i
  · exact (coverModelTarget_zero P i hi).eq_of_src _ _
  obtain ⟨p,hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (n:ℤ)-i by omega)
  have he : i=(n:ℤ)-p := by omega
  subst i
  let e := ComplexShape.embeddingUpIntLE (n:ℤ)
  have hp' : e.f p=(n:ℤ)-p := rfl
  change (coverMatrixTargetComponent P ((n:ℤ)-p)).inv ≫
    (reversedCoverRepMap n (extendMap h naturalChainEmbedding)).f ((n:ℤ)-p) ≫
    (coverMatrixTargetComponent Q ((n:ℤ)-p)).hom = _
  rw [coverMatrixTargetComponent_nat,coverMatrixTargetComponent_nat,
    HomologicalComplex.extendMap_f _ _ hp']
  let a := ((matrixCoverRepChain P.K).extendXIso e hp').hom
  let b := ((matrixCoverRepChain Q.K).extendXIso e hp').inv
  have hh := congrArg (fun k=>a ≫ k ≫ b) (coverMatrixTargetIsoAt_map P Q h p)
  simpa only [a,b,e,Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Iso.symm_inv,Category.assoc] using hh

set_option backward.isDefEq.respectTransparency false in
theorem coverRealizedDualIso_map (h : P.K ⟶ Q.K) :
    (coverRealizedDualIso Q).inv ≫
      reversedCoverRepMap n (projectiveDualChainMap (coverAdjoint G) n (extendMap h naturalChainEmbedding)) ≫
      (coverRealizedDualIso P).hom =
      extendMap (repSignedDualMap (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map h))
        (ComplexShape.embeddingUpIntGE 0) := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i < 0
  · exact ((repSignedDual (matrixCoverRepChain Q.K)).isZero_extend_X (ComplexShape.embeddingUpIntGE 0) i
      (fun p hp=>by change 0+(p:ℤ)=i at hp; omega)).eq_of_src _ _
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  let e := ComplexShape.embeddingUpIntGE 0
  have hp : e.f p=(p:ℤ) := by simp [e,ComplexShape.embeddingUpIntGE]
  change (coverMatrixDualComponent Q p).inv ≫
    (reversedCoverRepMap n (projectiveDualChainMap (coverAdjoint G) n (extendMap h naturalChainEmbedding))).f (p:ℤ) ≫
      (coverMatrixDualComponent P p).hom = _
  rw [coverMatrixDualComponent_nat,coverMatrixDualComponent_nat,
    HomologicalComplex.extendMap_f _ _ hp,repSignedDualMap_f]
  let a := ((repSignedDual (matrixCoverRepChain Q.K)).extendXIso e hp).hom
  let b := ((repSignedDual (matrixCoverRepChain P.K)).extendXIso e hp).inv
  have hh := congrArg (fun k=>a ≫ k ≫ b) (coverMatrixDualIsoAt_map P Q h p)
  simpa only [a,b,e,Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Iso.symm_inv,Category.assoc] using hh


end Novikov
