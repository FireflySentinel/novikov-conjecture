module

public import Novikov.MatrixCoverUnit
public import Novikov.RepDualHomotopy
public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Representation HomologicalComplex Novikov.AdditiveAdjoint
open scoped Classical Simplicial

namespace Novikov

def reverseChainEmbedding (n : ℤ) : ComplexShape.Embedding (.up ℤ) (.down ℤ) :=
  ComplexShape.Embedding.mk' _ _ (fun i=>n-i) (by intro i j h; change n-i=n-j at h; omega) (by
    intro i j
    change i+1=j ↔ n-j+1=n-i
    omega)

instance reverseChainEmbedding_relIff (n : ℤ) : (reverseChainEmbedding n).IsRelIff where
  rel' i j h := by
    change n-j+1=n-i at h
    change i+1=j
    omega

abbrev reversedCoverRepChain {G : Type} [Group G] (n : ℕ)
    (X : ProjectiveChain (C:=CoverMatrixCategory G)) :=
  (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℤ)).obj X).restriction (reverseChainEmbedding n)

abbrev reversedCoverRepMap {G : Type} [Group G] (n : ℕ)
    {X Y : ProjectiveChain (C:=CoverMatrixCategory G)} (h : X ⟶ Y) :
    reversedCoverRepChain n X ⟶ reversedCoverRepChain n Y :=
  restrictionMap (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℤ)).map h) (reverseChainEmbedding n)

variable {G : Type} [Group G] {Y : TopCat.{0}} {f : Y ⟶ classifyingSpace G} {n : ℕ}
    (P : CoverChainModel f n)

abbrev coverModelRepDual := (repSignedDual (matrixCoverRepChain P.K)).extend (ComplexShape.embeddingUpIntGE 0)
abbrev coverModelRepTarget := (matrixCoverRepChain P.K).extend (ComplexShape.embeddingUpIntLE n)

abbrev coverRealizedDual := reversedCoverRepChain n
  (projectiveDualChain (coverAdjoint G) n (matrixCoverModelExtended P))

abbrev coverRealizedTarget := reversedCoverRepChain n (matrixCoverModelExtended P)

def coverDualDegreeIso (i : ℤ) :
    (coverRealizedDual P).X i ≅
      (matrixCoverRepFunctor (G:=G)).obj (projectiveDualObj (coverAdjoint G) ((matrixCoverModelExtended P).X i)) :=
  eqToIso (congrArg (fun j => (matrixCoverRepFunctor (G:=G)).obj
    (projectiveDualObj (coverAdjoint G) ((matrixCoverModelExtended P).X j)))
    (show (n:ℤ)-((n:ℤ)-i)=i by ring))

def coverRealizedTargetDegreeIso (i : ℤ) (q : ℕ) (h : (n:ℤ)-i=q) :
    (coverRealizedTarget P).X i ≅
      (matrixCoverRepFunctor (G:=G)).obj ((matrixCoverModelExtended P).X q) :=
  eqToIso (congrArg (fun j => (matrixCoverRepFunctor (G:=G)).obj ((matrixCoverModelExtended P).X j)) h)

def coverMatrixDualIsoAt (p : ℕ) :
    (coverRealizedDual P).X (p:ℤ) ≅ (repSignedDual (matrixCoverRepChain P.K)).X p :=
  coverDualDegreeIso P p ≪≫ coverMatrixDualRepIso _ ≪≫
    (repGroupDualFunctor (G:=G)).mapIso
    (((matrixCoverRepFunctor (G:=G)).mapIso (P.K.extendXIso naturalChainEmbedding
      (naturalChainEmbedding_apply p))).symm.op)

def coverMatrixTargetIsoAt (q : ℕ) :
    (coverRealizedTarget P).X ((n:ℤ)-q) ≅ (matrixCoverRepChain P.K).X q :=
  coverRealizedTargetDegreeIso P _ q (by ring) ≪≫
    (matrixCoverRepFunctor (G:=G)).mapIso (P.K.extendXIso naturalChainEmbedding (naturalChainEmbedding_apply q))

def coverMatrixDualComponentAt (i : ℤ) (p : ℕ) (h : (ComplexShape.embeddingUpIntGE 0).f p=i) :
    (coverRealizedDual P).X i ≅ (coverModelRepDual P).X i :=
  eqToIso (congrArg (coverRealizedDual P).X (show (p:ℤ)=i by simpa [ComplexShape.embeddingUpIntGE] using h).symm) ≪≫
    coverMatrixDualIsoAt P p ≪≫ ((repSignedDual (matrixCoverRepChain P.K)).extendXIso
      (ComplexShape.embeddingUpIntGE 0) h).symm

def coverMatrixDualComponent (i : ℤ) : (coverRealizedDual P).X i ≅ (coverModelRepDual P).X i :=
  if hi : (∃ p, (ComplexShape.embeddingUpIntGE 0).f p=i) then
    coverMatrixDualComponentAt P i hi.choose hi.choose_spec
  else by
    have hz : i<0 := by
      by_contra! hi'
      apply hi
      exact ⟨i.toNat,by change 0+(i.toNat:ℤ)=i; rw [zero_add,Int.toNat_of_nonneg hi']⟩
    have h0 : IsZero ((matrixCoverModelExtended P).X i) := matrixCoverModelExtended_bounded P i (Or.inl hz)
    have hdual : IsZero ((coverAdjoint G).projectiveDualObj ((matrixCoverModelExtended P).X i)) := by
      rw [IsZero.iff_id_eq_zero] at h0 ⊢
      rw [←projectiveAdjoint_id, h0, projectiveAdjoint_zero]
    have hx : IsZero ((coverRealizedDual P).X i) :=
      ((matrixCoverRepFunctor (G:=G)).map_isZero hdual).of_iso (coverDualDegreeIso P i)
    exact hx.iso ((repSignedDual (matrixCoverRepChain P.K)).isZero_extend_X
      (ComplexShape.embeddingUpIntGE 0) i (fun p hp=>hi ⟨p,hp⟩))

theorem coverMatrixDualComponent_nat (p : ℕ) :
    coverMatrixDualComponent P p=coverMatrixDualIsoAt P p ≪≫
      ((repSignedDual (matrixCoverRepChain P.K)).extendXIso (ComplexShape.embeddingUpIntGE 0)
        (show (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) by simp [ComplexShape.embeddingUpIntGE])).symm := by
  have hp : (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) := by simp [ComplexShape.embeddingUpIntGE]
  let h : ∃ q, (ComplexShape.embeddingUpIntGE 0).f q=(p:ℤ) := ⟨p,hp⟩
  rw [coverMatrixDualComponent,dite_eq_left h]
  have he : h.choose=p := (ComplexShape.embeddingUpIntGE 0).injective_f (h.choose_spec.trans hp.symm)
  have hh : coverMatrixDualComponentAt P (p:ℤ) h.choose h.choose_spec=
      coverMatrixDualComponentAt P (p:ℤ) p hp := by
    congr
  rw [hh]
  simp [coverMatrixDualComponentAt]

def coverMatrixTargetComponentAt (i : ℤ) (q : ℕ) (h : (ComplexShape.embeddingUpIntLE n).f q=i) :
    (coverRealizedTarget P).X i ≅ (coverModelRepTarget P).X i :=
  eqToIso (congrArg (coverRealizedTarget P).X (show (n:ℤ)-q=i by exact h).symm) ≪≫
    coverMatrixTargetIsoAt P q ≪≫ ((matrixCoverRepChain P.K).extendXIso
      (ComplexShape.embeddingUpIntLE n) h).symm

def coverMatrixTargetComponent (i : ℤ) : (coverRealizedTarget P).X i ≅ (coverModelRepTarget P).X i :=
  if hi : (∃ q, (ComplexShape.embeddingUpIntLE n).f q=i) then
    coverMatrixTargetComponentAt P i hi.choose hi.choose_spec
  else by
    have hz : (n:ℤ) < i := by
      by_contra! hi'
      apply hi
      refine ⟨((n:ℤ)-i).toNat,?_⟩
      change (n:ℤ)-(((n:ℤ)-i).toNat:ℤ)=i
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hi')]
      ring
    have hx : IsZero ((coverRealizedTarget P).X i) := by
      exact (matrixCoverRepFunctor (G:=G)).map_isZero
        (matrixCoverModelExtended_bounded P ((n:ℤ)-i) (Or.inl (by omega)))
    exact hx.iso ((matrixCoverRepChain P.K).isZero_extend_X (ComplexShape.embeddingUpIntLE n) i
      (fun q hq=>hi ⟨q,hq⟩))

theorem coverMatrixTargetComponent_nat (q : ℕ) :
    coverMatrixTargetComponent P ((n:ℤ)-q)=coverMatrixTargetIsoAt P q ≪≫
      ((matrixCoverRepChain P.K).extendXIso (ComplexShape.embeddingUpIntLE n)
        (show (ComplexShape.embeddingUpIntLE n).f q=(n:ℤ)-q by rfl)).symm := by
  let h : ∃ r, (ComplexShape.embeddingUpIntLE n).f r=(n:ℤ)-q := ⟨q,rfl⟩
  rw [coverMatrixTargetComponent,dite_eq_left h]
  have he : h.choose=q := (ComplexShape.embeddingUpIntLE n).injective_f h.choose_spec
  have hh : coverMatrixTargetComponentAt P ((n:ℤ)-q) h.choose h.choose_spec=
      coverMatrixTargetComponentAt P ((n:ℤ)-q) q rfl := by congr
  rw [hh]
  simp [coverMatrixTargetComponentAt]

theorem conjugateIndexedMorphism {C : Type*} [Category C] {I : Type*} (X : I→C)
    (d : ∀ i j, X i ⟶ X j) {i j a b : I} (hi : i=a) (hj : j=b) :
    eqToHom (congrArg X hi.symm) ≫ d i j ≫ eqToHom (congrArg X hj)=d a b := by
  subst a b
  simp

theorem coverDualDegreeIso_d (i j : ℤ) :
    (coverDualDegreeIso P i).inv ≫ (coverRealizedDual P).d i j ≫ (coverDualDegreeIso P j).hom =
      (matrixCoverRepFunctor (G:=G)).map (orientationSign (i+1) • projectiveAdjoint (coverAdjoint G)
        ((matrixCoverModelExtended P).d j i)) := by
  let F := matrixCoverRepFunctor (G:=G)
  let X := matrixCoverModelExtended P
  exact conjugateIndexedMorphism
    (fun i => F.obj (projectiveDualObj (coverAdjoint G) (X.X i)))
    (fun i j => F.map (orientationSign (i+1) • projectiveAdjoint (coverAdjoint G) (X.d j i)))
    (show (n:ℤ)-((n:ℤ)-i)=i by ring) (show (n:ℤ)-((n:ℤ)-j)=j by ring)

theorem coverRealizedTargetDegreeIso_d (i j : ℤ) (p q : ℕ)
    (hi : (n:ℤ)-i=p) (hj : (n:ℤ)-j=q) :
    (coverRealizedTargetDegreeIso P i p hi).inv ≫ (coverRealizedTarget P).d i j ≫
      (coverRealizedTargetDegreeIso P j q hj).hom =
      (matrixCoverRepFunctor (G:=G)).map ((matrixCoverModelExtended P).d p q) := by
  let F := matrixCoverRepFunctor (G:=G)
  let X := matrixCoverModelExtended P
  exact conjugateIndexedMorphism (fun i => F.obj (X.X i)) (fun i j => F.map (X.d i j)) hi hj

theorem orientationSign_nat_cast (p : ℕ) : (orientationSign (p:ℤ):ℚ)=(-1:ℚ)^p := by
  rcases Nat.even_or_odd p with h|h
  · have he : Even (p:ℤ) := by exact_mod_cast h
    rw [orientationSign,ite_eq_left he,h.neg_one_pow]
    norm_num
  · have he : ¬Even (p:ℤ) := by exact_mod_cast Nat.not_even_iff_odd.mpr h
    rw [orientationSign,ite_eq_right he,h.neg_one_pow]
    norm_num

abbrev coverMatrixModelDegreeIso (p : ℕ) :=
  (matrixCoverRepFunctor (G:=G)).mapIso (P.K.extendXIso naturalChainEmbedding (naturalChainEmbedding_apply p))

theorem coverMatrixModelDegreeIso_d (p q : ℕ) :
    (coverMatrixModelDegreeIso P p).inv ≫
      (matrixCoverRepFunctor (G:=G)).map ((matrixCoverModelExtended P).d p q) ≫
        (coverMatrixModelDegreeIso P q).hom = (matrixCoverRepChain P.K).d p q := by
  let F := matrixCoverRepFunctor (G:=G)
  change F.map (P.K.extendXIso naturalChainEmbedding (naturalChainEmbedding_apply p)).inv ≫
    F.map ((P.K.extend naturalChainEmbedding).d p q) ≫
    F.map (P.K.extendXIso naturalChainEmbedding (naturalChainEmbedding_apply q)).hom=F.map (P.K.d p q)
  rw [HomologicalComplex.extend_d_eq _ _ (naturalChainEmbedding_apply p) (naturalChainEmbedding_apply q)]
  rw [F.map_comp,F.map_comp]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem coverMatrixDualIsoAt_d_aux (p : ℕ) :
    ((repGroupDualFunctor (G:=G)).mapIso (coverMatrixModelDegreeIso P p).symm.op).inv ≫
      repGroupDualMap ((matrixCoverRepFunctor (G:=G)).map ((matrixCoverModelExtended P).d (p+1:ℕ) p)) ≫
      ((repGroupDualFunctor (G:=G)).mapIso (coverMatrixModelDegreeIso P (p+1)).symm.op).hom =
      repGroupDualMap ((matrixCoverRepChain P.K).d (p+1) p) := by
  change repGroupDualMap (coverMatrixModelDegreeIso P p).hom ≫ _ ≫
      repGroupDualMap (coverMatrixModelDegreeIso P (p+1)).inv = _
  rw [←repGroupDualMap_comp,←repGroupDualMap_comp,Category.assoc,coverMatrixModelDegreeIso_d]

theorem coverMatrixDualRepIso_d (p : ℕ) :
    (coverMatrixDualRepIso ((matrixCoverModelExtended P).X p)).inv ≫
      (matrixCoverRepFunctor (G:=G)).map (projectiveAdjoint (coverAdjoint G)
        ((matrixCoverModelExtended P).d (p+1:ℕ) p)) ≫
      (coverMatrixDualRepIso ((matrixCoverModelExtended P).X (p+1:ℕ))).hom =
      repGroupDualMap ((matrixCoverRepFunctor (G:=G)).map ((matrixCoverModelExtended P).d (p+1:ℕ) p)) := by
  let u := (matrixCoverModelExtended P).d (p+1:ℕ) p
  let F := matrixCoverRepFunctor (G:=G)
  let X := matrixCoverModelExtended P
  change (coverMatrixDualRepIso (X.X p)).inv ≫
      (F.map (projectiveAdjoint (coverAdjoint G) u) ≫ (coverMatrixDualRepIso (X.X (p+1:ℕ))).hom)=_
  rw [coverMatrixDualRepIso_natural u,Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem coverMatrixDualIsoAt_d (p : ℕ) :
    (coverMatrixDualIsoAt P p).inv ≫ (coverRealizedDual P).d (p:ℤ) ((p+1:ℕ):ℤ) ≫
      (coverMatrixDualIsoAt P (p+1)).hom = (repSignedDual (matrixCoverRepChain P.K)).d p (p+1) := by
  let F := matrixCoverRepFunctor (G:=G)
  let X := matrixCoverModelExtended P
  let d₀ := coverMatrixDualRepIso (X.X (p:ℤ))
  let d₁ := coverMatrixDualRepIso (X.X ((p+1:ℕ):ℤ))
  let e₀ := (repGroupDualFunctor (G:=G)).mapIso (coverMatrixModelDegreeIso P p).symm.op
  let e₁ := (repGroupDualFunctor (G:=G)).mapIso (coverMatrixModelDegreeIso P (p+1)).symm.op
  let a₀ := coverDualDegreeIso P p
  let a₁ := coverDualDegreeIso P (p+1)
  let t := (coverRealizedDual P).d (p:ℤ) ((p+1:ℕ):ℤ)
  let u := X.d (p+1:ℕ) p
  have hd : a₀.inv ≫ t ≫ a₁.hom=orientationSign ((p:ℤ)+1) • F.map (projectiveAdjoint (coverAdjoint G) u) := by
    rw [show a₀.inv ≫ t ≫ a₁.hom = _ from coverDualDegreeIso_d P (p:ℤ) ((p+1:ℕ):ℤ),F.map_zsmul]
  have he : d₀.inv ≫ F.map (projectiveAdjoint (coverAdjoint G) u) ≫ d₁.hom =
      repGroupDualMap (F.map u) := coverMatrixDualRepIso_d P p
  have hf : e₀.inv ≫ repGroupDualMap (F.map u) ≫ e₁.hom =
      repGroupDualMap ((matrixCoverRepChain P.K).d (p+1) p) := coverMatrixDualIsoAt_d_aux P p
  change (e₀.inv ≫ d₀.inv ≫ a₀.inv) ≫ t ≫ (a₁.hom ≫ d₁.hom ≫ e₁.hom) = _
  have hg : (e₀.inv ≫ d₀.inv ≫ a₀.inv) ≫ t ≫ (a₁.hom ≫ d₁.hom ≫ e₁.hom) =
    e₀.inv ≫ d₀.inv ≫ (a₀.inv ≫ t ≫ a₁.hom) ≫ d₁.hom ≫ e₁.hom := by simp only [Category.assoc]
  rw [hg,hd]
  have hh : e₀.inv ≫ d₀.inv ≫ (orientationSign ((p:ℤ)+1) • F.map (projectiveAdjoint (coverAdjoint G) u)) ≫
      d₁.hom ≫ e₁.hom = orientationSign ((p:ℤ)+1) •
        (e₀.inv ≫ (d₀.inv ≫ F.map (projectiveAdjoint (coverAdjoint G) u) ≫ d₁.hom) ≫ e₁.hom) := by
    simp only [zsmul_comp,comp_zsmul,Category.assoc]
  rw [hh,he,hf,repSignedDual_d,←Int.cast_smul_eq_zsmul ℚ,←Int.natCast_succ,orientationSign_nat_cast]



theorem coverRealizedDual_zero (i : ℤ) (hi : i < 0) : IsZero ((coverRealizedDual P).X i) :=
  ((repSignedDual (matrixCoverRepChain P.K)).isZero_extend_X (ComplexShape.embeddingUpIntGE 0) i
    (fun p hp => by change 0+(p:ℤ)=i at hp; omega)).of_iso (coverMatrixDualComponent P i)

theorem coverModelTarget_zero (i : ℤ) (hi : (n:ℤ) < i) : IsZero ((coverModelRepTarget P).X i) :=
  (matrixCoverRepChain P.K).isZero_extend_X (ComplexShape.embeddingUpIntLE n) i
    (fun q hq => by change (n:ℤ)-q=i at hq; omega)

set_option backward.isDefEq.respectTransparency false in
theorem coverMatrixTargetIsoAt_d (p q : ℕ) :
    (coverMatrixTargetIsoAt P p).inv ≫
      (coverRealizedTarget P).d ((n:ℤ)-p) ((n:ℤ)-q) ≫
      (coverMatrixTargetIsoAt P q).hom = (matrixCoverRepChain P.K).d p q := by
  let a := coverRealizedTargetDegreeIso P ((n:ℤ)-p) p (by ring)
  let b := coverRealizedTargetDegreeIso P ((n:ℤ)-q) q (by ring)
  let e := coverMatrixModelDegreeIso P p
  let h := coverMatrixModelDegreeIso P q
  let d₀ := (coverRealizedTarget P).d ((n:ℤ)-p) ((n:ℤ)-q)
  change (e.inv ≫ a.inv) ≫ d₀ ≫ (b.hom ≫ h.hom)=_
  have he : a.inv ≫ d₀ ≫ b.hom=(matrixCoverRepFunctor (G:=G)).map ((matrixCoverModelExtended P).d p q) :=
    coverRealizedTargetDegreeIso_d P _ _ p q (by ring) (by ring)
  calc
    _=e.inv ≫ (a.inv ≫ d₀ ≫ b.hom) ≫ h.hom := by simp only [Category.assoc]
    _=_ := by rw [he]; exact coverMatrixModelDegreeIso_d P p q

theorem conjugate_to_square {C : Type*} [Category C] {A B U V : C}
    (e : A ≅ U) (f : B ≅ V) (a : A ⟶ B) (b : U ⟶ V)
    (h : e.inv ≫ a ≫ f.hom=b) : e.hom ≫ b=a ≫ f.hom := by
  rw [←h,Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem coverMatrixDualComponent_comm (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    (coverMatrixDualComponent P i).hom ≫ (coverModelRepDual P).d i j =
      (coverRealizedDual P).d i j ≫ (coverMatrixDualComponent P j).hom := by
  change i+1=j at hij
  by_cases hi : i < 0
  · exact (coverRealizedDual_zero P i hi).eq_of_src _ _
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  have hj : j=((p+1:ℕ):ℤ) := by omega
  clear hij
  subst j
  rw [coverMatrixDualComponent_nat,coverMatrixDualComponent_nat]
  have hp : (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) := by simp [ComplexShape.embeddingUpIntGE]
  have hp1 : (ComplexShape.embeddingUpIntGE 0).f (p+1)=((p+1:ℕ):ℤ) := by simp [ComplexShape.embeddingUpIntGE]
  rw [show (coverModelRepDual P).d (p:ℤ) ((p+1:ℕ):ℤ)=_ from
    HomologicalComplex.extend_d_eq _ _ hp hp1]
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc]
  have hz := conjugate_to_square (coverMatrixDualIsoAt P p) (coverMatrixDualIsoAt P (p+1))
      _ _ (coverMatrixDualIsoAt_d P p)
  have he := congrArg (fun k=>k ≫
    ((repSignedDual (matrixCoverRepChain P.K)).extendXIso (ComplexShape.embeddingUpIntGE 0) hp1).inv) hz
  simpa only [Category.assoc] using he

set_option backward.isDefEq.respectTransparency false in
theorem coverMatrixTargetComponent_comm (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    (coverMatrixTargetComponent P i).hom ≫ (coverModelRepTarget P).d i j =
      (coverRealizedTarget P).d i j ≫ (coverMatrixTargetComponent P j).hom := by
  change i+1=j at hij
  by_cases hj : (n:ℤ) < j
  · exact (coverModelTarget_zero P j hj).eq_of_tgt _ _
  obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (show 0≤(n:ℤ)-j by omega)
  have hi : i=(n:ℤ)-(q+1:ℕ) := by omega
  have hj' : j=(n:ℤ)-q := by omega
  subst i j
  rw [coverMatrixTargetComponent_nat,coverMatrixTargetComponent_nat]
  rw [show (coverModelRepTarget P).d ((n:ℤ)-(q+1:ℕ)) ((n:ℤ)-q)=_ from
    HomologicalComplex.extend_d_eq _ _
      (show (ComplexShape.embeddingUpIntLE n).f (q+1)=(n:ℤ)-(q+1:ℕ) by rfl)
      (show (ComplexShape.embeddingUpIntLE n).f q=(n:ℤ)-q by rfl)]
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc]
  have hz := conjugate_to_square (coverMatrixTargetIsoAt P (q+1)) (coverMatrixTargetIsoAt P q)
      _ _ (coverMatrixTargetIsoAt_d P (q+1) q)
  have he := congrArg (fun k=>k ≫ ((matrixCoverRepChain P.K).extendXIso (ComplexShape.embeddingUpIntLE n)
    (show (ComplexShape.embeddingUpIntLE n).f q=(n:ℤ)-q by rfl)).inv) hz
  simpa only [Category.assoc] using he

def coverRealizedDualIso : coverRealizedDual P ≅ coverModelRepDual P :=
  HomologicalComplex.Hom.isoOfComponents (coverMatrixDualComponent P) (coverMatrixDualComponent_comm P)

def coverRealizedTargetIso : coverRealizedTarget P ≅ coverModelRepTarget P :=
  HomologicalComplex.Hom.isoOfComponents (coverMatrixTargetComponent P) (coverMatrixTargetComponent_comm P)


theorem coverRealizedTargetIso_f (i : ℤ) (q : ℕ) (h : (n:ℤ)-q=i) :
    (coverRealizedTargetIso P).hom.f i =
      (coverRealizedTargetDegreeIso P i q (by omega)).hom ≫ (coverMatrixModelDegreeIso P q).hom ≫
      ((matrixCoverRepChain P.K).extendXIso (ComplexShape.embeddingUpIntLE n)
        (show (ComplexShape.embeddingUpIntLE n).f q=i by exact h)).inv := by
  subst i
  change (coverMatrixTargetComponent P ((n:ℤ)-q)).hom=_
  rw [coverMatrixTargetComponent_nat]
  rfl

theorem coverRealizedDualIso_inv_f (p : ℕ) :
    (coverRealizedDualIso P).inv.f p =
      ((repSignedDual (matrixCoverRepChain P.K)).extendXIso (ComplexShape.embeddingUpIntGE 0)
        (show (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) by simp [ComplexShape.embeddingUpIntGE])).hom ≫
        (coverMatrixDualIsoAt P p).inv := by
  change (coverMatrixDualComponent P p).inv=_
  rw [coverMatrixDualComponent_nat]
  rfl


end Novikov
