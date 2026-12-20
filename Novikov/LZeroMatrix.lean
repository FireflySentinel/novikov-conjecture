module

public import Novikov.LZeroCompression

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Matrix
open scoped Classical Matrix

namespace Novikov

variable {R : Type*} [Ring R] [StarRing R]

def matrixOfMorphism {X Y : Mat_ (SingleObj R)} {ι κ : Type*}
    (e : ι ≃ X.ι) (f : κ ≃ Y.ι) (a : X ⟶ Y) : Matrix κ ι R :=
  fun j i => a (e i) (f j)

omit [StarRing R] in
theorem matrixOfMorphism_injective {X Y : Mat_ (SingleObj R)} {ι κ : Type*}
    (e : ι ≃ X.ι) (f : κ ≃ Y.ι) : Function.Injective (matrixOfMorphism e f) := by
  intro a b h
  apply Mat_.hom_ext
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := f.surjective j
  exact congrFun (congrFun h j) i

omit [StarRing R] in
theorem matrixOfMorphism_comp {X Y Z : Mat_ (SingleObj R)} {ι κ υ : Type*}
    [Fintype κ] (e : ι ≃ X.ι) (f : κ ≃ Y.ι) (g : υ ≃ Z.ι)
    (a : X ⟶ Y) (b : Y ⟶ Z) :
    matrixOfMorphism e g (a≫b) = matrixOfMorphism f g b * matrixOfMorphism e f a := by
  ext j i
  change (∑ k : Y.ι, b k (g j) * a (e i) k) =
    ∑ k : κ, b (f k) (g j) * a (e i) (f k)
  exact (Fintype.sum_equiv f _ _ fun _ => rfl).symm

omit [StarRing R] in
theorem matrixOfMorphism_id {X : Mat_ (SingleObj R)} {ι : Type*}
    [DecidableEq ι] (e : ι ≃ X.ι) : matrixOfMorphism e e (𝟙 X) = 1 := by
  ext j i
  by_cases h : j=i
  · subst j
    change (𝟙 X : X ⟶ X) (e i) (e i) = _
    rw [Mat_.id_apply_self,Matrix.one_apply_eq]
    rfl
  · change (𝟙 X : X ⟶ X) (e i) (e j) = _
    rw [Mat_.id_apply_of_ne X _ _ (fun h' => h (e.injective h').symm),Matrix.one_apply_ne h]

theorem matrixOfMorphism_adjoint {X Y : Mat_ (SingleObj R)} {ι κ : Type*}
    (e : ι ≃ X.ι) (f : κ ≃ Y.ι) (a : X ⟶ Y) :
    matrixOfMorphism f e ((singleObjAdjointData R).matrixAdjoint a) =
      (matrixOfMorphism e f a)ᴴ := rfl

def morphismOfMatrix {X Y : Mat_ (SingleObj R)} {ι κ : Type*}
    (e : ι ≃ X.ι) (f : κ ≃ Y.ι) (a : Matrix κ ι R) : X ⟶ Y :=
  fun i j => a (f.symm j) (e.symm i)

omit [StarRing R] in
@[simp] theorem matrixOfMorphism_morphismOfMatrix {X Y : Mat_ (SingleObj R)}
    {ι κ : Type*} (e : ι ≃ X.ι) (f : κ ≃ Y.ι) (a : Matrix κ ι R) :
    matrixOfMorphism e f (morphismOfMatrix e f a) = a := by
  ext j i
  simp only [matrixOfMorphism,morphismOfMatrix,e.symm_apply_apply,f.symm_apply_apply]

variable (P : Karoubi (Mat_ (SingleObj R)))

set_option backward.isDefEq.respectTransparency false in
def matrixHermitianForm {ι : Type} [Fintype ι] (e : ι ≃ P.X.ι)
    (b : (singleObjAdjointData R).matrixAdjointData.projectiveDualObj P ≅ P) (hb : (singleObjAdjointData R).matrixAdjointData.pairingTranspose b.hom=b.hom) :
    HermitianFormData R ι := by
  let p := matrixOfMorphism e e P.p
  let v₀ : P.X ⟶ P.X := b.hom.f
  let g₀ : P.X ⟶ P.X := b.inv.f
  let v := matrixOfMorphism e e v₀
  let g := matrixOfMorphism e e g₀
  have hP : p*p=p := by
    rw [← matrixOfMorphism_comp e e e,P.idem]
  have hv : p*v*pᴴ=v := by
    have h := congrArg (matrixOfMorphism e e) b.hom.comm
    change matrixOfMorphism e e ((singleObjAdjointData R).matrixAdjoint P.p ≫ v₀ ≫ P.p) = v at h
    rwa [matrixOfMorphism_comp e e e, matrixOfMorphism_comp e e e,matrixOfMorphism_adjoint] at h
  have hg : pᴴ*g*p=g := by
    have h := congrArg (matrixOfMorphism e e) b.inv.comm
    change matrixOfMorphism e e (P.p ≫ g₀ ≫ (singleObjAdjointData R).matrixAdjoint P.p) = g at h
    rwa [matrixOfMorphism_comp e e e,matrixOfMorphism_comp e e e,matrixOfMorphism_adjoint] at h
  have hvS : vᴴ=v := by
    have h := congrArg (fun a => matrixOfMorphism e e
      (a : (singleObjAdjointData R).matrixAdjointData.projectiveDualObj P ⟶ P).f) hb
    change matrixOfMorphism e e ((singleObjAdjointData R).matrixAdjoint b.hom.f) = v at h
    rwa [matrixOfMorphism_adjoint] at h
  have hvg : v*g=p := by
    have h := congrArg (fun a => matrixOfMorphism e e (a : P ⟶ P).f) b.inv_hom_id
    change matrixOfMorphism e e (g₀≫v₀) = p at h
    rwa [matrixOfMorphism_comp e e e] at h
  have hgv : g*v=pᴴ := by
    have h := congrArg (fun a => matrixOfMorphism e e
      (a : (singleObjAdjointData R).matrixAdjointData.projectiveDualObj P ⟶ (singleObjAdjointData R).matrixAdjointData.projectiveDualObj P).f) b.hom_inv_id
    change matrixOfMorphism e e (v₀≫g₀) =
      matrixOfMorphism e e ((singleObjAdjointData R).matrixAdjoint P.p) at h
    rwa [matrixOfMorphism_comp e e e,matrixOfMorphism_adjoint] at h
  have hpt : pᴴ*pᴴ=pᴴ := by rw [← conjTranspose_mul,hP]
  have hleft : pᴴ*g=g := by
    calc
      pᴴ*g = pᴴ*(pᴴ*g*p) := congrArg (fun x => pᴴ*x) hg.symm
      _ = (pᴴ*pᴴ)*g*p := by simp only [mul_assoc]
      _ = g := by rw [hpt,hg]
  have hstar : gᴴ*v=pᴴ := by
    have h := congrArg conjTranspose hvg
    rwa [conjTranspose_mul,hvS] at h
  have hh : gᴴ*p=gᴴ := by
    have h := congrArg conjTranspose hleft
    rwa [conjTranspose_mul,conjTranspose_conjTranspose] at h
  exact ⟨p,g,v,hP,hg,by rw [← hh,← hvg,← mul_assoc,hstar,hleft],hv,hvg,hgv⟩

set_option backward.isDefEq.respectTransparency false in
theorem matrixHermitianForm_equivalent {ι : Type} [Fintype ι] (e : ι ≃ P.X.ι)
    (b : (singleObjAdjointData R).matrixAdjointData.projectiveDualObj P ≅ P) (hb : (singleObjAdjointData R).matrixAdjointData.pairingTranspose b.hom=b.hom) :
    ((singleObjAdjointData R).matrixAdjointData.degreeZeroPoincareComplex P b hb).equivalent (singleObjAdjointData R).matrixAdjointData
      (hermitianPoincareComplex (matrixHermitianForm P e b hb)) := by
  let a := matrixHermitianForm P e b hb
  let Q := hermitianProjective a
  let q : ι ≃ Q.X.ι := Equiv.refl ι
  let F : P.X ⟶ Q.X := morphismOfMatrix e q a.projection
  let G : Q.X ⟶ P.X := morphismOfMatrix q e a.projection
  have hP : matrixOfMorphism e e P.p = a.projection := rfl
  have hQ : matrixOfMorphism q q Q.p = a.projection := rfl
  have hF : matrixOfMorphism e q F = a.projection := matrixOfMorphism_morphismOfMatrix _ _ _
  have hG : matrixOfMorphism q e G = a.projection := matrixOfMorphism_morphismOfMatrix _ _ _
  let U : P ⟶ Q := ⟨F,by
    apply matrixOfMorphism_injective e q
    rw [matrixOfMorphism_comp e e q,matrixOfMorphism_comp e q q,hP,hF,hQ,a.projection_sq,a.projection_sq]⟩
  let V : Q ⟶ P := ⟨G,by
    apply matrixOfMorphism_injective q e
    rw [matrixOfMorphism_comp q q e,matrixOfMorphism_comp q e e,hP,hG,hQ,a.projection_sq,a.projection_sq]⟩
  let H : P ≅ Q := ⟨U,V,by
    apply Karoubi.hom_ext
    apply matrixOfMorphism_injective e e
    change matrixOfMorphism e e (F≫G)=matrixOfMorphism e e P.p
    rw [matrixOfMorphism_comp e q e,hP,hF,hG,a.projection_sq],by
    apply Karoubi.hom_ext
    apply matrixOfMorphism_injective q q
    change matrixOfMorphism q q (G≫F)=matrixOfMorphism q q Q.p
    rw [matrixOfMorphism_comp q e q,hQ,hF,hG,a.projection_sq]⟩
  let c := hermitianDegreeZeroIso a
  have hc : (singleObjAdjointData R).matrixAdjointData.pairingTranspose c.hom = c.hom := by
    apply Karoubi.hom_ext
    change matrixAsMorphism a.inverseᴴ = matrixAsMorphism a.inverse
    rw [a.inverse_selfAdjoint]
  have hbc : (singleObjAdjointData R).matrixAdjointData.projectiveAdjoint H.hom ≫ b.hom ≫ H.hom = c.hom := by
    apply Karoubi.hom_ext
    apply matrixOfMorphism_injective q q
    let φ : P.X ⟶ P.X := b.hom.f
    change matrixOfMorphism q q ((singleObjAdjointData R).matrixAdjoint F ≫ φ ≫ F) = a.inverse
    have hh : matrixOfMorphism e e φ = a.inverse := rfl
    rw [matrixOfMorphism_comp q e q,matrixOfMorphism_comp e e q,matrixOfMorphism_adjoint,hF,hh,
      a.inverse_corner]
  exact (singleObjAdjointData R).matrixAdjointData.degreeZeroPoincareComplex_equivalent H b c hb hc hbc

theorem wittToSymmetricL_represents_nonpositive
    (p : (singleObjAdjointData R).matrixAdjointData.SymmetricPoincareComplex 0)
    (hp : ∀ i : ℤ, 0 < i → IsZero (p.chain.X i)) :
    ∃ x : Witt R, wittToSymmetricL x = (singleObjAdjointData R).matrixAdjointData.symmetricLClass p := by
  obtain ⟨P,b,hb,hp'⟩ := (singleObjAdjointData R).matrixAdjointData.nonpositivePoincare_equivalent_form p hp
  let e : Fin (Fintype.card P.X.ι) ≃ P.X.ι := (Fintype.equivFin P.X.ι).symm
  refine ⟨Witt.of ⟨Fintype.card P.X.ι,matrixHermitianForm P e b hb⟩,?_⟩
  rw [wittToSymmetricL_of,hermitianLClass]
  exact (((singleObjAdjointData R).matrixAdjointData.symmetricLClass_equivalent _ _ hp').trans
    ((singleObjAdjointData R).matrixAdjointData.symmetricLClass_equivalent _ _ (matrixHermitianForm_equivalent P e b hb))).symm

theorem wittToSymmetricL_surjective_of_generators
    (h : ∀ p : (singleObjAdjointData R).matrixAdjointData.SymmetricPoincareComplex 0,
      ∃ x : Witt R, wittToSymmetricL x = (singleObjAdjointData R).matrixAdjointData.symmetricLClass p) :
    Function.Surjective (wittToSymmetricL (R:=R)) := by
  intro x
  let d := (singleObjAdjointData R).matrixAdjointData
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (d.symmetricLRelations 0) x
  let q := QuotientAddGroup.mk' (d.symmetricLRelations 0)
  change ∃ a : Witt R, wittToSymmetricL a=q z
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨0,by rw [map_zero,map_zero]⟩
  | of p => exact h p
  | neg p hp =>
    obtain ⟨a,ha⟩ := hp
    exact ⟨-a,by rw [map_neg,ha,map_neg]⟩
  | add p r hp hr =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hr
    exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩

end Novikov
