module

public import Novikov.MatrixCoverDualComplex
public import Novikov.MatrixCoverCapFormula

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Representation HomologicalComplex Novikov.AdditiveAdjoint
open scoped Classical Simplicial

namespace Novikov

variable {G : Type} [Group G] {n : ℕ} {M : ClosedOrientedManifold n}
    {f : M.space ⟶ classifyingSpace G} (P : MatrixCoverModel M f)

abbrev coverMatrixDiagonal :=
  coverDiagonal (coverAdjoint G) f (matrixCoverEquivariantPath P) n M.fundamentalFreeCycle

theorem coverMatrixDiagonal_cycle :
    pairingBoundary (coverAdjoint G) (matrixCoverModelExtended P) n (coverMatrixDiagonal P)=0 :=
  coverDiagonal_cycle (coverAdjoint G) f (matrixCoverEquivariantPath P) n M.fundamentalFreeCycle
    (fun k h=>by subst n; exact M.fundamentalFreeCycle_cycle k rfl)

abbrev coverMatrixRawCap := pairingChainMap (coverAdjoint G) (matrixCoverModelExtended P) n
  (coverMatrixDiagonal P) (coverMatrixDiagonal_cycle P)

def coverMatrixCapMap : coverModelRepDual P ⟶ coverModelRepTarget P :=
  (coverRealizedDualIso P).inv ≫ reversedCoverRepMap n (coverMatrixRawCap P) ≫ (coverRealizedTargetIso P).hom

abbrev coverModelToSingularDual :=
  extendMap (repSignedDualMap P.equivalence.inv ≫
    (repSignedDual_equivariantSingularIso (classifyingCoverSingularAction f)).hom)
    (ComplexShape.embeddingUpIntGE 0)

abbrev coverSingularToModelTarget :=
  extendMap P.equivalence.inv (ComplexShape.embeddingUpIntLE n)

theorem coverMatrixRawCap_degree (p q : ℕ) (h : p+q=n) :
    (coverDualDegreeIso P p).inv ≫ (reversedCoverRepMap n (coverMatrixRawCap P)).f (p:ℤ) ≫
      (coverRealizedTargetDegreeIso P p q (by omega)).hom =
    (matrixCoverRepFunctor (G:=G)).map
      (diagonalOrbitToPairing (classifyingCoverSingularAction f) (coverAdjoint G)
        (matrixCoverEquivariantPath P) p q
        (orbitAlexanderWhitneyComponent (classifyingCoverSingularFreeOrbit f) p q n h M.fundamentalFreeCycle)) := by
  let X := matrixCoverModelExtended P
  let F := matrixCoverRepFunctor (G:=G)
  let d := coverAdjoint G
  let j := (n:ℤ)-p
  let a := (n:ℤ)-j
  have ha : a=p := by dsimp [a,j]; omega
  have hj : j=q := by dsimp [j]; omega
  let z := coverMatrixDiagonal P
  let t (a b : ℤ) (h : a+b=n) : F.obj (projectiveDualObj d (X.X a)) ⟶ F.obj (X.X b) :=
    F.map (z ⟨(a,b),h⟩)
  have he : ∀ (a' b' : ℤ) (ha' : a'=p) (hb' : b'=q) (hab : a'+b'=n),
      eqToHom (congrArg (fun i => F.obj (projectiveDualObj d (X.X i))) ha'.symm) ≫
        t a' b' hab ≫ eqToHom (congrArg (fun i => F.obj (X.X i)) hb')=t p q (by omega) := by
    intro a' b' ha' hb' hab
    subst a' b'
    simp
  change eqToHom (congrArg (fun i => F.obj (projectiveDualObj d (X.X i))) ha.symm) ≫
    t a j (by dsimp [a,j]; omega) ≫ eqToHom (congrArg (fun i => F.obj (X.X i)) hj)=_
  rw [he a j ha hj]
  change F.map (projectiveDiagonal (classifyingCoverSingularAction f) d (matrixCoverEquivariantPath P)
    (classifyingCoverSingularFreeOrbit f) n M.fundamentalFreeCycle ⟨(p,q),by omega⟩)=_
  rw [show projectiveDiagonal (classifyingCoverSingularAction f) d (matrixCoverEquivariantPath P)
    (classifyingCoverSingularFreeOrbit f) n M.fundamentalFreeCycle ⟨(p,q),by omega⟩ = _
    from projectiveDiagonalComponent_nat (classifyingCoverSingularAction f) d (matrixCoverEquivariantPath P)
      (classifyingCoverSingularFreeOrbit f) p q n h M.fundamentalFreeCycle]

theorem coverMatrixDualIsoAt_eval (p : ℕ) (x : (matrixCoverRepFunctor (G:=G)).obj
    (projectiveDualObj (coverAdjoint G) ((matrixCoverModelExtended P).X p))) :
    (coverMatrixDualIsoAt P p).hom.hom ((coverDualDegreeIso P p).inv.hom x)=
      (coverMatrixModelDegreeIso P p).inv ≫
        (coverMatrixDualRepIso ((matrixCoverModelExtended P).X p)).hom.hom x := by
  let e := coverDualDegreeIso P p
  change (repGroupDualMap (coverMatrixModelDegreeIso P p).inv).hom
      ((coverMatrixDualRepIso _).hom.hom (e.hom.hom (e.inv.hom x)))=_
  rw [Rep.hom_inv_apply]
  rfl

theorem coverMatrixDualIsoAt_inv_eval (p : ℕ) (φ : (repSignedDual (matrixCoverRepChain P.K)).X p) :
    (coverMatrixModelDegreeIso P p).inv ≫ (coverMatrixDualRepIso ((matrixCoverModelExtended P).X p)).hom.hom
      ((coverDualDegreeIso P p).hom.hom ((coverMatrixDualIsoAt P p).inv.hom φ))=φ := by
  have h := coverMatrixDualIsoAt_eval P p ((coverDualDegreeIso P p).hom.hom
    ((coverMatrixDualIsoAt P p).inv.hom φ))
  rw [Rep.inv_hom_apply,Rep.hom_inv_apply] at h
  exact h.symm

theorem coverMatrixCapMap_on_degree (p q : ℕ) (h : p+q=n) :
    (coverMatrixDualIsoAt P p).inv ≫ (reversedCoverRepMap n (coverMatrixRawCap P)).f (p:ℤ) ≫
      (coverRealizedTargetDegreeIso P p q (by omega)).hom ≫ (coverMatrixModelDegreeIso P q).hom =
      repGroupDualMap (P.equivalence.inv.f p) ≫
      groupRingCapMap (classifyingCoverSingularFreeOrbit f) p q n h M.fundamentalFreeCycle ≫ P.equivalence.inv.f q := by
  let x₀ := coverDualDegreeIso P p
  let y₀ := coverMatrixModelDegreeIso P q
  let y₁ := coverRealizedTargetDegreeIso P p q (by omega)
  let z₀ := (reversedCoverRepMap n (coverMatrixRawCap P)).f (p:ℤ)
  let e := coverMatrixDualIsoAt P p
  let T := classifyingCoverSingularFreeOrbit f
  let A := classifyingCoverSingularAction f
  let F := matrixCoverRepFunctor (G:=G)
  let L := matrixCoverEquivariantPath P
  let w := orbitAlexanderWhitneyComponent T p q n h M.fundamentalFreeCycle
  have ht : x₀.inv ≫ z₀ ≫ y₁.hom=F.map (diagonalOrbitToPairing A (coverAdjoint G) L p q w) :=
    coverMatrixRawCap_degree P p q h
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro φ
  let x := x₀.hom.hom (e.inv.hom φ)
  have hφ : coverVertexDual P p x=P.equivalence.inv.f p ≫ φ := by
    change P.equivalence.inv.f p ≫ (coverMatrixModelDegreeIso P p).inv ≫
      (coverMatrixDualRepIso ((matrixCoverModelExtended P).X p)).hom.hom x=_
    rw [coverMatrixDualIsoAt_inv_eval P p φ]
  have hx : x₀.inv.hom x=e.inv.hom φ := Rep.inv_hom_apply _ _ _ _
  have hh := ConcreteCategory.congr_hom ht x
  change y₁.hom.hom (z₀.hom (x₀.inv.hom x))=
    (F.map (diagonalOrbitToPairing A (coverAdjoint G) L p q w)).hom x at hh
  rw [hx] at hh
  change y₀.hom.hom (y₁.hom.hom (z₀.hom (e.inv.hom φ)))=_
  rw [hh]
  have hc := coverOrbitPairing_cap_formula P p q w x
  change y₀.hom.hom _ = _ at hc
  rw [hc,hφ]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem coverMatrixCapMap_component (p q : ℕ) (h : p+q=n) :
    (coverMatrixCapMap P).f (p:ℤ)=
      ((coverModelToSingularDual P ≫ coverFundamentalCapMap M f) ≫ coverSingularToModelTarget P).f (p:ℤ) := by
  let A := classifyingCoverSingularAction f
  let e := ComplexShape.embeddingUpIntGE 0
  let u := ComplexShape.embeddingUpIntLE (n:ℤ)
  have hp : e.f p=(p:ℤ) := by simp [e,ComplexShape.embeddingUpIntGE]
  have hq : u.f q=(p:ℤ) := by change (n:ℤ)-q=p; omega
  change ((coverRealizedDualIso P).inv.f (p:ℤ) ≫
    (reversedCoverRepMap n (coverMatrixRawCap P)).f (p:ℤ) ≫ (coverRealizedTargetIso P).hom.f (p:ℤ)) =
    (coverModelToSingularDual P).f (p:ℤ) ≫ (coverFundamentalCapMap M f).f (p:ℤ) ≫
      (coverSingularToModelTarget P).f (p:ℤ)
  rw [coverRealizedDualIso_inv_f,coverRealizedTargetIso_f P (p:ℤ) q hq]
  change _ =
    (extendMap (repSignedDualMap P.equivalence.inv ≫ (repSignedDual_equivariantSingularIso A).hom) e).f (p:ℤ) ≫
      groupRingCapComponent (classifyingCoverSingularFreeOrbit f) n M.fundamentalFreeCycle (p:ℤ) ≫
      (extendMap P.equivalence.inv u).f (p:ℤ)
  rw [HomologicalComplex.extendMap_f _ _ hp,HomologicalComplex.extendMap_f _ _ hq,
    groupRingCapComponent_nat (classifyingCoverSingularFreeOrbit f) p q n h]
  have hα : ((repSignedDual_equivariantSingularIso A).hom.f p)=𝟙 _ := rfl
  simp only [HomologicalComplex.comp_f,repSignedDualMap_f,hα,Category.assoc]
  have hc := coverMatrixCapMap_on_degree P p q h
  let U := ((repSignedDual (matrixCoverRepChain P.K)).extendXIso e hp).hom
  let V := ((matrixCoverRepChain P.K).extendXIso u hq).inv
  have hh := congrArg (fun k=> U ≫ k ≫ V) hc
  simpa only [U,V,A,e,u,Category.assoc,Category.comp_id,Category.id_comp,Iso.inv_hom_id_assoc] using hh

theorem coverMatrixCapMap_comparison :
    coverMatrixCapMap P=(coverModelToSingularDual P ≫ coverFundamentalCapMap M f) ≫ coverSingularToModelTarget P := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i < 0
  · exact ((repSignedDual (matrixCoverRepChain P.K)).isZero_extend_X (ComplexShape.embeddingUpIntGE 0) i
      (fun p hp=>by change 0+(p:ℤ)=i at hp; omega)).eq_of_src _ _
  by_cases hj : (n:ℤ) < i
  · exact (coverModelTarget_zero P i hj).eq_of_tgt _ _
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  let q := n-p
  have h : p+q=n := by dsimp only [q]; omega
  exact coverMatrixCapMap_component P p q h


end Novikov
