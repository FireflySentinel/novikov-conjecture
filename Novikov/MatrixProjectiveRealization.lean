module

public import Novikov.ModuleKaroubiModel
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Algebra.Homology.Additive

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents HomologicalComplex
open scoped Classical

namespace Novikov

variable (R : Type) [Ring R] [StarRing R]

abbrev matrixProjectiveModuleFunctor := moduleKaroubiFunctor (matrixLeftModuleFunctor R)

abbrev matrixProjectiveModule (P : Karoubi (Mat_ (SingleObj R))) :=
  moduleKaroubiObj (matrixLeftModuleFunctor R) P

abbrev matrixProjectiveInclusion (P : Karoubi (Mat_ (SingleObj R))) :=
  moduleKaroubiInclusion (matrixLeftModuleFunctor R) P

abbrev matrixProjectiveProjection (P : Karoubi (Mat_ (SingleObj R))) :=
  moduleKaroubiProjection (matrixLeftModuleFunctor R) P

theorem finiteProjective_matrixRealization (P : ModuleCat R) [Projective P] [Module.Finite R P] :
    ∃ K : Karoubi (Mat_ (SingleObj R)), Nonempty (matrixProjectiveModule R K ≅ P) := by
  obtain ⟨n,a,ha⟩ := Module.Finite.exists_fin' R P
  obtain ⟨b,hb⟩ := Module.projective_lifting_property a (LinearMap.id (R:=R) (M:=P)) ha
  let X : Mat_ (SingleObj R) := ⟨Fin n,fun _=>SingleObj.star R⟩
  let a' : (matrixLeftModuleFunctor R).obj X ⟶ P := ModuleCat.ofHom a
  let b' : P ⟶ (matrixLeftModuleFunctor R).obj X := ModuleCat.ofHom b
  have hh : b' ≫ a'=𝟙 P := ModuleCat.hom_ext hb
  exact ⟨moduleKaroubiOfSplit (matrixLeftModuleFunctor R) P X a' b' hh,
    ⟨moduleKaroubiOfSplitIso (matrixLeftModuleFunctor R) P X a' b' hh⟩⟩

set_option backward.isDefEq.respectTransparency false in
def realizeProjectiveChain
    (D : ChainComplex (ModuleCat R) ℕ) (hD : ∀ q, Projective (D.X q))
    (hfinite : ∀ q, Module.Finite R (D.X q)) :
    Σ' K : ChainComplex (Karoubi (Mat_ (SingleObj R))) ℕ,
      ((matrixProjectiveModuleFunctor R).mapHomologicalComplex (.down ℕ)).obj K ≅ D := by
  have hc (q : ℕ) : ∃ K : Karoubi (Mat_ (SingleObj R)), Nonempty (matrixProjectiveModule R K ≅ D.X q) := by
    let _ := hD q
    let _ := hfinite q
    exact finiteProjective_matrixRealization R (D.X q)
  let X q := (hc q).choose
  let F := matrixProjectiveModuleFunctor R
  let e (q : ℕ) : F.obj (X q) ≅ D.X q := (hc q).choose_spec.some
  let d (q : ℕ) : X (q+1) ⟶ X q := F.preimage ((e (q+1)).hom ≫ D.d (q+1) q ≫ (e q).inv)
  have hd (q : ℕ) : F.map (d q)=(e (q+1)).hom ≫ D.d (q+1) q ≫ (e q).inv := F.map_preimage _
  let K := ChainComplex.of X d (by
    intro q
    apply F.map_injective
    rw [F.map_comp,F.map_zero,hd,hd]
    simp only [Category.assoc,Iso.inv_hom_id_assoc,D.d_comp_d_assoc,comp_zero,zero_comp])
  refine ⟨K, HomologicalComplex.Hom.isoOfComponents e ?_⟩
  intro i j hij
  have hi : i=j+1 := hij.symm
  subst i
  change (e (j+1)).hom ≫ D.d (j+1) j=F.map (K.d (j+1) j) ≫ (e j).hom
  have hkd : K.d (j+1) j = d j := by simp [K]
  rw [hkd,hd]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

end Novikov
