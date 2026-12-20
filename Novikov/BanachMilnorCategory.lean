module

public import Novikov.BanachMilnorProjectives
public import Novikov.ProjectiveProduct

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Matrix
open scoped Classical Matrix

namespace Novikov.Banach

open ProjectiveLFunctor

section MatrixCategory

variable {R : Type*} [Ring R]

def matrixHom {X Y : RingFree R} (a : X ⟶ Y) : Matrix Y.ι X.ι R := fun i j => a j i

def homMatrix {X Y : RingFree R} (a : Matrix Y.ι X.ι R) : X ⟶ Y := fun i j => a j i

theorem matrixHom_comp {X Y Z : RingFree R} (a : X ⟶ Y) (b : Y ⟶ Z) :
    matrixHom (a≫b)=matrixHom b*matrixHom a := rfl

theorem matrixHom_injective {X Y : RingFree R} : Function.Injective (matrixHom (X:=X) (Y:=Y)) := by
  intro a b h
  apply Mat_.hom_ext
  intro i j
  exact congrFun (congrFun h j) i

def projectiveMatrix (P : Karoubi (RingFree R)) : Matrix P.X.ι P.X.ι R := matrixHom P.p

theorem projectiveMatrix_sq (P : Karoubi (RingFree R)) : projectiveMatrix P*projectiveMatrix P=projectiveMatrix P :=
  (matrixHom_comp P.p P.p).symm.trans (congrArg matrixHom P.idem)

def projectiveMorphismMatrix {P Q : Karoubi (RingFree R)} (a : P ⟶ Q) : Matrix Q.X.ι P.X.ι R := matrixHom a.f

theorem projectiveMorphismMatrix_left {P Q : Karoubi (RingFree R)} (a : P ⟶ Q) :
    projectiveMatrix Q*projectiveMorphismMatrix a=projectiveMorphismMatrix a :=
  (matrixHom_comp a.f Q.p).symm.trans (congrArg matrixHom (Karoubi.comp_p a))

theorem projectiveMorphismMatrix_right {P Q : Karoubi (RingFree R)} (a : P ⟶ Q) :
    projectiveMorphismMatrix a*projectiveMatrix P=projectiveMorphismMatrix a :=
  (matrixHom_comp P.p a.f).symm.trans (congrArg matrixHom (Karoubi.p_comp a))

theorem projectiveMorphismMatrix_sandwich {P Q : Karoubi (RingFree R)} (a : P ⟶ Q) :
    projectiveMatrix Q*projectiveMorphismMatrix a*projectiveMatrix P=projectiveMorphismMatrix a := by
  rw [projectiveMorphismMatrix_left a,projectiveMorphismMatrix_right a]

def projectiveMorphismOfMatrix {P Q : Karoubi (RingFree R)} (a : Matrix Q.X.ι P.X.ι R)
    (h : projectiveMatrix Q*a*projectiveMatrix P=a) : P ⟶ Q where
  f := homMatrix a
  comm := matrixHom_injective (by
    rw [matrixHom_comp,matrixHom_comp]
    exact h)

theorem projectiveMorphismMatrix_injective {P Q : Karoubi (RingFree R)} :
    Function.Injective (projectiveMorphismMatrix (P:=P) (Q:=Q)) := by
  intro a b h
  exact Karoubi.hom_ext _ _ (matrixHom_injective h)

theorem projectiveMorphismMatrix_comp {P Q S : Karoubi (RingFree R)} (a : P ⟶ Q) (b : Q ⟶ S) :
    projectiveMorphismMatrix (a≫b)=projectiveMorphismMatrix b*projectiveMorphismMatrix a := rfl

def projectiveOfMatrix {ι : Type} [Fintype ι] (p : Matrix ι ι R) (hp : p*p=p) : Karoubi (RingFree R) where
  X := ⟨ι,fun _ => SingleObj.star R⟩
  p := homMatrix p
  idem := matrixHom_injective hp

def isoToMatrix {P Q : Karoubi (RingFree R)} (e : P ≅ Q) :
    IdempotentIsomorphism (projectiveMatrix P) (projectiveMatrix Q) where
  forward := projectiveMorphismMatrix e.hom
  backward := projectiveMorphismMatrix e.inv
  forward_left := projectiveMorphismMatrix_left e.hom
  forward_right := projectiveMorphismMatrix_right e.hom
  backward_left := projectiveMorphismMatrix_left e.inv
  backward_right := projectiveMorphismMatrix_right e.inv
  backward_forward := congrArg projectiveMorphismMatrix e.hom_inv_id
  forward_backward := congrArg projectiveMorphismMatrix e.inv_hom_id

def matrixToIso {P Q : Karoubi (RingFree R)} (e : IdempotentIsomorphism (projectiveMatrix P) (projectiveMatrix Q)) : P ≅ Q where
  hom := projectiveMorphismOfMatrix e.forward (by rw [e.forward_left,e.forward_right])
  inv := projectiveMorphismOfMatrix e.backward (by rw [e.backward_left,e.backward_right])
  hom_inv_id := projectiveMorphismMatrix_injective e.backward_forward
  inv_hom_id := projectiveMorphismMatrix_injective e.forward_backward

end MatrixCategory

section CategoryPatch

universe u

variable {A B D : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
  (f : A →⋆ₐ[ℂ] D) (g : B →⋆ₐ[ℂ] D)

abbrev projectiveBaseChangeObject {R S : Type u} [Ring R] [StarRing R] [Algebra ℂ R] [Ring S] [StarRing S] [Algebra ℂ S]
    (h : R →⋆ₐ[ℂ] S) (P : Karoubi (RingFree R)) : Karoubi (RingFree S) where
  X := ⟨P.X.ι,P.X.X⟩
  p := homMatrix ((projectiveMatrix P).map h)
  idem := matrixHom_injective (by
    change (projectiveMatrix P).map h*(projectiveMatrix P).map h=(projectiveMatrix P).map h
    rw [← Matrix.map_mul,projectiveMatrix_sq])

abbrev projectiveBaseChange {R S : Type u} [Ring R] [StarRing R] [Algebra ℂ R] [Ring S] [StarRing S] [Algebra ℂ S]
    (h : R →⋆ₐ[ℂ] S) : Karoubi (RingFree R) ⥤ Karoubi (RingFree S) where
  obj := projectiveBaseChangeObject h
  map {P Q} a := projectiveMorphismOfMatrix ((projectiveMorphismMatrix a).map h) (by
    change (projectiveMatrix Q).map h*(projectiveMorphismMatrix a).map h*(projectiveMatrix P).map h=
      (projectiveMorphismMatrix a).map h
    rw [← Matrix.map_mul,← Matrix.map_mul,projectiveMorphismMatrix_left,projectiveMorphismMatrix_right])
  map_id _ := rfl
  map_comp a b := projectiveMorphismMatrix_injective (by
    change (projectiveMorphismMatrix (a≫b)).map h=(projectiveMorphismMatrix b).map h*(projectiveMorphismMatrix a).map h
    rw [projectiveMorphismMatrix_comp,Matrix.map_mul])

theorem projectiveBaseChange_eq {R S : Type u} [Ring R] [StarRing R] [Algebra ℂ R] [Ring S] [StarRing S] [Algebra ℂ S]
    (h : R →⋆ₐ[ℂ] S) : projectiveBaseChange h=(entrywiseAdjointMap (NonUnitalStarRingHom.ofClass h)).projectiveFunctor := rfl

instance projectiveBaseChange_additive {R S : Type u} [Ring R] [StarRing R] [Algebra ℂ R] [Ring S] [StarRing S] [Algebra ℂ S]
    (h : R →⋆ₐ[ℂ] S) : (projectiveBaseChange h).Additive :=
  (entrywiseAdjointMap (NonUnitalStarRingHom.ofClass h)).projectiveFunctor_additive

omit [StarModule ℂ D] in
theorem projectiveBaseChange_joint_injective {P Q : Karoubi (RingFree (milnorPullback f g))}
    (a b : P ⟶ Q) (h₁ : (projectiveBaseChange (milnorLeft f g)).map a=(projectiveBaseChange (milnorLeft f g)).map b)
    (h₂ : (projectiveBaseChange (milnorRight f g)).map a=(projectiveBaseChange (milnorRight f g)).map b) : a=b := by
  apply projectiveMorphismMatrix_injective
  apply milnorMatrix_joint_injective f g
  exact Prod.ext (congrArg projectiveMorphismMatrix h₁) (congrArg projectiveMorphismMatrix h₂)

def baseChangePullbackIso (P : Karoubi (RingFree (milnorPullback f g))) :
    (projectiveBaseChange f).obj ((projectiveBaseChange (milnorLeft f g)).obj P) ≅
      (projectiveBaseChange g).obj ((projectiveBaseChange (milnorRight f g)).obj P) :=
  eqToIso (by
    let L := (projectiveBaseChange f).obj ((projectiveBaseChange (milnorLeft f g)).obj P)
    let U := (projectiveBaseChange g).obj ((projectiveBaseChange (milnorRight f g)).obj P)
    have h : L.X=U.X := rfl
    apply Karoubi.ext h
    change L.p ≫ 𝟙 L.X = 𝟙 L.X ≫ U.p
    rw [Category.comp_id,Category.id_comp]
    apply Mat_.hom_ext
    intro i j
    exact (P.p i j : milnorPullback f g).property)

omit [StarModule ℂ D] in
theorem existsUnique_projectiveGlueMorphism {P Q : Karoubi (RingFree (milnorPullback f g))}
    (a : (projectiveBaseChange (milnorLeft f g)).obj P ⟶ (projectiveBaseChange (milnorLeft f g)).obj Q)
    (b : (projectiveBaseChange (milnorRight f g)).obj P ⟶ (projectiveBaseChange (milnorRight f g)).obj Q)
    (h : (projectiveMorphismMatrix a).map f=(projectiveMorphismMatrix b).map g) :
    ∃! r : P ⟶ Q, (projectiveBaseChange (milnorLeft f g)).map r=a ∧
      (projectiveBaseChange (milnorRight f g)).map r=b := by
  have ha : (projectiveMatrix Q).map (milnorLeft f g)*projectiveMorphismMatrix a*
      (projectiveMatrix P).map (milnorLeft f g)=projectiveMorphismMatrix a := projectiveMorphismMatrix_sandwich a
  have hb : (projectiveMatrix Q).map (milnorRight f g)*projectiveMorphismMatrix b*
      (projectiveMatrix P).map (milnorRight f g)=projectiveMorphismMatrix b := projectiveMorphismMatrix_sandwich b
  obtain ⟨m,⟨hl,hr,hm⟩,_⟩ := existsUnique_milnor_projectiveMorphism f g (projectiveMatrix P) (projectiveMatrix Q)
    (projectiveMorphismMatrix a) (projectiveMorphismMatrix b) h ha hb
  let r := projectiveMorphismOfMatrix m hm
  have h₁ : (projectiveBaseChange (milnorLeft f g)).map r=a := projectiveMorphismMatrix_injective hl
  have h₂ : (projectiveBaseChange (milnorRight f g)).map r=b := projectiveMorphismMatrix_injective hr
  exact ⟨r,⟨h₁,h₂⟩,fun s hs => projectiveBaseChange_joint_injective f g s r (hs.1.trans h₁.symm) (hs.2.trans h₂.symm)⟩

omit [StarModule ℂ D] in
theorem exists_projectiveGlueObject (hf : Function.Surjective f)
    (P : Karoubi (RingFree A)) (Q : Karoubi (RingFree B))
    (e : (projectiveBaseChange f).obj P ≅ (projectiveBaseChange g).obj Q) :
    ∃ (Z : Karoubi (RingFree (milnorPullback f g)))
      (a : P ≅ (projectiveBaseChange (milnorLeft f g)).obj Z)
      (b : Q ≅ (projectiveBaseChange (milnorRight f g)).obj Z),
      (projectiveMorphismMatrix a.hom).map f=(projectiveMorphismMatrix b.hom).map g*projectiveMorphismMatrix e.hom := by
  obtain ⟨r,hr,a,b,h⟩ := exists_gluedProjective f g hf (projectiveMatrix P) (projectiveMatrix Q)
    (projectiveMatrix_sq P) (projectiveMatrix_sq Q) (isoToMatrix e)
  let Z := projectiveOfMatrix r hr
  refine ⟨Z,matrixToIso a,matrixToIso b,h⟩

end CategoryPatch

end Novikov.Banach
