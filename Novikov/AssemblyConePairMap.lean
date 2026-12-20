module

public import Novikov.AssemblyConePair
public import NovikovDefinitions.ReducedProjectiveL
public import NovikovDefinitions.ProjectiveAdFunctor

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex Matrix
open scoped Classical

namespace Novikov.ConePair

open AdditiveAdjoint

variable {R S : Type} [CommRing R] [StarRing R] [CommRing S] [StarRing S]
  (f : R →+* S) (hf : ∀ x, f (star x)=star (f x))

omit [StarRing R] [StarRing S] in
theorem karMap_idempotent (m : ℕ) :
    ((completedProjectiveFunctor (ringFunctor f)).obj (kar R m)).p=𝟙 (mobj S m) :=
  (ringFunctor f).mapMat_.map_id (mobj R m)

def karMapHom (m : ℕ) : (completedProjectiveFunctor (ringFunctor f)).obj (kar R m) ⟶ kar S m :=
  ⟨𝟙 (mobj S m),by
    rw [karMap_idempotent]
    change 𝟙 (mobj S m) ≫ 𝟙 (mobj S m) ≫ 𝟙 (mobj S m)=𝟙 (mobj S m)
    rw [Category.id_comp,Category.id_comp]⟩

def karMapInv (m : ℕ) : kar S m ⟶ (completedProjectiveFunctor (ringFunctor f)).obj (kar R m) :=
  ⟨𝟙 (mobj S m),by
    rw [karMap_idempotent]
    change 𝟙 (mobj S m) ≫ 𝟙 (mobj S m) ≫ 𝟙 (mobj S m)=𝟙 (mobj S m)
    rw [Category.id_comp,Category.id_comp]⟩

def karMapIso (m : ℕ) : (completedProjectiveFunctor (ringFunctor f)).obj (kar R m) ≅ kar S m where
  hom := karMapHom f m
  inv := karMapInv f m
  hom_inv_id := by
    apply Karoubi.hom_ext
    change 𝟙 (mobj S m) ≫ 𝟙 (mobj S m)=_
    rw [Category.id_comp]
    exact (karMap_idempotent f m).symm
  inv_hom_id := by
    apply Karoubi.hom_ext
    change 𝟙 (mobj S m) ≫ 𝟙 (mobj S m)=𝟙 (mobj S m)
    rw [Category.id_comp]

def lineObjMapIso (m n : ℕ) : (i : ℤ) →
    ((completedProjectiveFunctor (ringFunctor f)).obj (lineObj R m n i) ≅ lineObj S m n i)
  | .ofNat 0 => karMapIso f m
  | .negSucc 0 => karMapIso f n
  | .ofNat (_+1) => karMapIso f 0
  | .negSucc (_+1) => karMapIso f 0

omit [StarRing R] [StarRing S] in
theorem karMap_kh {m n : ℕ} (F : Matrix (Fin m) (Fin n) R) :
    (completedProjectiveFunctor (ringFunctor f)).map (kh F) ≫ karMapHom f n=
      karMapHom f m ≫ kh (F.map f) := by
  apply Karoubi.hom_ext
  change mat (F.map f) ≫ 𝟙 (mobj S n)=𝟙 (mobj S m) ≫ mat (F.map f)
  rw [Category.comp_id,Category.id_comp]

def lineChainMapIso {m n : ℕ} (D : Matrix (Fin m) (Fin n) R) :
    (projectiveChainMapFunctor (ringFunctor f)).obj (lineChain D) ≅ lineChain (D.map f) :=
  HomologicalComplex.Hom.isoOfComponents (lineObjMapIso f m n) (fun i j _ => by
    change (lineObjMapIso f m n i).hom ≫ lineD (D.map f) i j=
      (completedProjectiveFunctor (ringFunctor f)).map (lineD D i j) ≫ (lineObjMapIso f m n j).hom
    rcases i with (_|a)|(_|a) <;> rcases j with (_|b)|(_|b)
    all_goals first
      | exact (karMap_kh f D).symm
      | (change _ ≫ 0=(completedProjectiveFunctor (ringFunctor f)).map 0 ≫ _
         rw [(completedProjectiveFunctor (ringFunctor f)).map_zero,comp_zero,zero_comp]))

include hf in
theorem ringFunctor_adjoint {X Y : SingleObj R} (g : X ⟶ Y) :
    (ringFunctor f).map ((singleObjAdjointData R).adj X Y g)=
      (singleObjAdjointData S).adj _ _ ((ringFunctor f).map g) :=
  hf g

theorem dualMapIso_inv_kar (m : ℕ) :
    ((projectiveDualMapIso (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
      (ringFunctor_adjoint f hf) (kar R m)).inv).f=𝟙 (mobj S m) := by
  unfold projectiveDualMapIso
  rw [eqToIso.inv,Karoubi.eqToHom_f]
  refine (Category.comp_id _).trans ?_
  change (formData S).adj _ _ ((ringFunctor f).mapMat_.map (𝟙 (mobj R m)))=_
  rw [(ringFunctor f).mapMat_.map_id]
  exact (formData S).adj_id _

include hf in
theorem pushMap_dkh {m n : ℕ} (F : Matrix (Fin m) (Fin n) R) :
    (formData S).projectiveAdjoint (karMapHom f m) ≫
      mapProjectivePairing (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
        (ringFunctor_adjoint f hf) (dkh F) ≫ karMapHom f n=dkh (F.map f) := by
  apply Karoubi.hom_ext
  change (formData S).adj _ _ (𝟙 (mobj S m)) ≫
    ((projectiveDualMapIso (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
      (ringFunctor_adjoint f hf) (kar R m)).inv.f ≫ mat (F.map f)) ≫ 𝟙 (mobj S n)=mat (F.map f)
  rw [dualMapIso_inv_kar f hf,(formData S).adj_id,Category.id_comp,Category.comp_id]
  exact Category.id_comp _

include hf in
theorem pushMap_linePair {m n : ℕ} (D : Matrix (Fin m) (Fin n) R)
    (M00 : Matrix (Fin m) (Fin m) R) (M01 : Matrix (Fin m) (Fin n) R)
    (M10 : Matrix (Fin n) (Fin m) R) (M11 : Matrix (Fin n) (Fin n) R) (i j : ℤ) :
    (formData S).projectiveAdjoint ((lineChainMapIso f D).hom.f i) ≫
      mapProjectivePairing (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
        (ringFunctor_adjoint f hf) (linePair M00 M01 M10 M11 i j) ≫ (lineChainMapIso f D).hom.f j=
      linePair (M00.map f) (M01.map f) (M10.map f) (M11.map f) i j := by
  by_cases hi : i=0 ∨ i = -1
  swap
  · refine IsZero.eq_of_src (dual_lineObj_isZero ?_ ?_) _ _ <;> omega
  by_cases hj : j=0 ∨ j = -1
  swap
  · refine IsZero.eq_of_tgt (lineObj_isZero ?_ ?_) _ _ <;> omega
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  all_goals exact pushMap_dkh f hf _

omit [StarRing R] [StarRing S] in
theorem karMap_obj (m : ℕ) : (completedProjectiveFunctor (ringFunctor f)).obj (kar R m)=kar S m := by
  refine Karoubi.ext rfl ?_
  exact (congrArg (· ≫ _) (karMap_idempotent f m)).trans ((Category.id_comp _).trans (Category.comp_id _).symm)

omit [StarRing R] [StarRing S] in
theorem karMapHom_eq (m : ℕ) : karMapHom f m=eqToHom (karMap_obj f m) := by
  apply Karoubi.hom_ext
  rw [Karoubi.eqToHom_f]
  refine Eq.symm ((congrArg (· ≫ _) (karMap_idempotent f m)).trans ?_)
  exact Category.id_comp _

omit [StarRing R] [StarRing S] in
theorem lineObjMap_obj (m n : ℕ) (i : ℤ) :
    (completedProjectiveFunctor (ringFunctor f)).obj (lineObj R m n i)=lineObj S m n i := by
  rcases i with (_|a)|(_|a) <;> exact karMap_obj f _

omit [StarRing R] [StarRing S] in
theorem lineObjMapIso_hom (m n : ℕ) (i : ℤ) :
    (lineObjMapIso f m n i).hom=eqToHom (lineObjMap_obj f m n i) := by
  rcases i with (_|a)|(_|a) <;> exact karMapHom_eq f _

omit [StarRing R] [StarRing S] in
theorem lineChainMap_obj {m n : ℕ} (D : Matrix (Fin m) (Fin n) R) :
    (projectiveChainMapFunctor (ringFunctor f)).obj (lineChain D)=lineChain (D.map f) := by
  refine HomologicalComplex.ext (funext fun i => lineObjMap_obj f m n i) (fun i j h => ?_)
  have hn := (lineChainMapIso f D).hom.comm i j
  change (lineObjMapIso f m n i).hom ≫ (lineChain (D.map f)).d i j=
    ((projectiveChainMapFunctor (ringFunctor f)).obj (lineChain D)).d i j ≫ (lineObjMapIso f m n j).hom at hn
  rw [lineObjMapIso_hom,lineObjMapIso_hom] at hn
  exact hn.symm

omit [StarRing R] [StarRing S] in
theorem lineChainMapIso_hom {m n : ℕ} (D : Matrix (Fin m) (Fin n) R) :
    (lineChainMapIso f D).hom=eqToHom (lineChainMap_obj f D) := by
  apply HomologicalComplex.Hom.ext
  funext i
  rw [HomologicalComplex.eqToHom_f]
  exact lineObjMapIso_hom f m n i

omit [StarRing R] [StarRing S] in
theorem lineMap_map {m n m' n' : ℕ} {D : Matrix (Fin m) (Fin n) R} {D' : Matrix (Fin m') (Fin n') R}
    (F0 : Matrix (Fin m) (Fin m') R) (F1 : Matrix (Fin n) (Fin n') R) (h : F0*D'=D*F1)
    (h' : F0.map f*D'.map f=D.map f*F1.map f) :
    (projectiveChainMapFunctor (ringFunctor f)).map (lineMap F0 F1 h) ≫ (lineChainMapIso f D').hom=
      (lineChainMapIso f D).hom ≫ lineMap (F0.map f) (F1.map f) h' := by
  apply HomologicalComplex.Hom.ext
  funext i
  rcases i with (_|a)|(_|a)
  · exact karMap_kh f F0
  · change _ ≫ (lineObjMapIso f m' n' (Int.ofNat (a+1))).hom=(lineObjMapIso f m n (Int.ofNat (a+1))).hom ≫ 0
    exact IsZero.eq_of_tgt (kar_isZero (R:=S)) _ _
  · exact karMap_kh f F1
  · change _ ≫ (lineObjMapIso f m' n' (Int.negSucc (a+1))).hom=
      (lineObjMapIso f m n (Int.negSucc (a+1))).hom ≫ 0
    exact IsZero.eq_of_tgt (kar_isZero (R:=S)) _ _

end Novikov.ConePair
