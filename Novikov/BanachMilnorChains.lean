module

public import Novikov.BanachMilnorCategory

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Matrix HomologicalComplex
open scoped Classical Matrix

namespace Novikov.Banach

open ProjectiveLFunctor AdditiveAdjoint

universe u

variable {A B D : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  [Ring D] [StarRing D] [Algebra ℂ D]
  (f : A →⋆ₐ[ℂ] D) (g : B →⋆ₐ[ℂ] D)

local notation "L" => projectiveBaseChange (milnorLeft f g)
local notation "U" => projectiveBaseChange (milnorRight f g)
local notation "G" => projectiveBaseChange g
local notation "F" => projectiveBaseChange f

theorem transported_projectiveMorphism_compatible
    {P P' : Karoubi (RingFree A)} {Q Q' : Karoubi (RingFree B)}
    {Z Z' : Karoubi (RingFree (milnorPullback f g))}
    (a : P ≅ (L).obj Z) (a' : P' ≅ (L).obj Z') (b : Q ≅ (U).obj Z) (b' : Q' ≅ (U).obj Z')
    (e : (F).obj P ≅ (G).obj Q) (e' : (F).obj P' ≅ (G).obj Q')
    (h : (projectiveMorphismMatrix a.hom).map f=(projectiveMorphismMatrix b.hom).map g*projectiveMorphismMatrix e.hom)
    (h' : (projectiveMorphismMatrix a'.hom).map f=(projectiveMorphismMatrix b'.hom).map g*projectiveMorphismMatrix e'.hom)
    (x : P ⟶ P') (y : Q ⟶ Q') (hd : e.hom≫(G).map y=(F).map x≫e'.hom) :
    (projectiveMorphismMatrix (a.inv≫x≫a'.hom)).map f=
      (projectiveMorphismMatrix (b.inv≫y≫b'.hom)).map g := by
  let a₀ := (isoToMatrix a).map f.toRingHom
  let a₁ := (isoToMatrix a').map f.toRingHom
  let b₀ := (isoToMatrix b).map g.toRingHom
  let b₁ := (isoToMatrix b').map g.toRingHom
  have hd' : projectiveMorphismMatrix e'.hom*(projectiveMorphismMatrix x).map f=
      (projectiveMorphismMatrix y).map g*projectiveMorphismMatrix e.hom :=
    congrArg projectiveMorphismMatrix hd.symm
  have hy : (projectiveMorphismMatrix y).map g*(projectiveMatrix Q).map g=(projectiveMorphismMatrix y).map g := by
    rw [← Matrix.map_mul,projectiveMorphismMatrix_right]
  rw [projectiveMorphismMatrix_comp,projectiveMorphismMatrix_comp,projectiveMorphismMatrix_comp,projectiveMorphismMatrix_comp,
    Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul]
  have hz (P : Karoubi (RingFree (milnorPullback f g))) :
      (projectiveMatrix ((L).obj P)).map f=(projectiveMatrix ((U).obj P)).map g := by
    ext i j
    exact (P.p j i : milnorPullback f g).property
  exact compatible_morphism_transport_of_equal a₀ b₀ (isoToMatrix e) (hz Z) h a₁ b₁ (isoToMatrix e') (hz Z') h' 
    ((projectiveMorphismMatrix x).map f) ((projectiveMorphismMatrix y).map g) hy hd'

abbrev projectiveChainBaseChangeObj {R S : Type u} [Ring R] [StarRing R] [Algebra ℂ R] [Ring S] [StarRing S] [Algebra ℂ S]
    (h : R →⋆ₐ[ℂ] S) (X : ProjectiveChain (C:=RingFree R)) : ProjectiveChain (C:=RingFree S) where
  X i := (projectiveBaseChange h).obj (X.X i)
  d i j := (projectiveBaseChange h).map (X.d i j)
  shape i j hij := by rw [X.shape _ _ hij,Functor.map_zero]
  d_comp_d' i j k _ _ := by rw [← Functor.map_comp,X.d_comp_d,Functor.map_zero]

abbrev projectiveChainBaseChange {R S : Type u} [Ring R] [StarRing R] [Algebra ℂ R] [Ring S] [StarRing S] [Algebra ℂ S]
    (h : R →⋆ₐ[ℂ] S) : ProjectiveChain (C:=RingFree R) ⥤ ProjectiveChain (C:=RingFree S) where
  obj := projectiveChainBaseChangeObj h
  map t := by
    refine { f := fun i => (projectiveBaseChange h).map (t.f i), comm' := ?_ }
    intro i j _
    change (projectiveBaseChange h).map (t.f i) ≫ (projectiveBaseChange h).map (_)=
      (projectiveBaseChange h).map (_) ≫ (projectiveBaseChange h).map (t.f j)
    rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,t.comm]
  map_id _ := rfl
  map_comp a b := by apply HomologicalComplex.Hom.ext; funext i; exact CategoryTheory.Functor.map_comp (projectiveBaseChange h) (a.f i) (b.f i)

theorem exists_gluedProjectiveChain (hf : Function.Surjective f)
    (X : ProjectiveChain (C:=RingFree A)) (Y : ProjectiveChain (C:=RingFree B))
    (e : (projectiveChainBaseChange f).obj X ≅ (projectiveChainBaseChange g).obj Y) :
    ∃ (Z : ProjectiveChain (C:=RingFree (milnorPullback f g)))
      (a : X ≅ (projectiveChainBaseChange (milnorLeft f g)).obj Z)
      (b : Y ≅ (projectiveChainBaseChange (milnorRight f g)).obj Z),
      (boundedProjectiveChain X → boundedProjectiveChain Y → boundedProjectiveChain Z) ∧
      ∀ i, (projectiveMorphismMatrix (a.hom.f i)).map f=
        (projectiveMorphismMatrix (b.hom.f i)).map g*projectiveMorphismMatrix (e.hom.f i) := by
  have hx (i : ℤ) : ∃ (Z : Karoubi (RingFree (milnorPullback f g)))
      (a : X.X i ≅ (L).obj Z) (b : Y.X i ≅ (U).obj Z),
      (projectiveMorphismMatrix a.hom).map f=(projectiveMorphismMatrix b.hom).map g*projectiveMorphismMatrix (e.hom.f i) :=
    exists_projectiveGlueObject f g hf (X.X i) (Y.X i) ((HomologicalComplex.eval _ _ i).mapIso e)
  choose Z a b h using hx
  let l (i j : ℤ) := (a i).inv≫X.d i j≫(a j).hom
  let r (i j : ℤ) := (b i).inv≫Y.d i j≫(b j).hom
  have hd (i j : ℤ) : (projectiveMorphismMatrix (l i j)).map f=(projectiveMorphismMatrix (r i j)).map g :=
    transported_projectiveMorphism_compatible f g (a i) (a j) (b i) (b j)
      ((HomologicalComplex.eval _ _ i).mapIso e) ((HomologicalComplex.eval _ _ j).mapIso e)
      (h i) (h j) (X.d i j) (Y.d i j) (e.hom.comm i j)
  have hm (i j : ℤ) : ∃ d : Z i ⟶ Z j, (L).map d=l i j ∧ (U).map d=r i j :=
    (existsUnique_projectiveGlueMorphism f g (l i j) (r i j) (hd i j)).exists
  choose d hl hr using hm
  let K : ProjectiveChain (C:=RingFree (milnorPullback f g)) := {
    X := Z
    d := d
    shape := fun i j hij => by
      apply projectiveBaseChange_joint_injective f g
      · rw [hl,Functor.map_zero]; simp only [l,X.shape _ _ hij,zero_comp,comp_zero]
      · rw [hr,Functor.map_zero]; simp only [r,Y.shape _ _ hij,zero_comp,comp_zero]
    d_comp_d' := fun i j k _ _ => by
      apply projectiveBaseChange_joint_injective f g
      · rw [CategoryTheory.Functor.map_comp,hl,hl,Functor.map_zero]
        simp [l,Category.assoc]
      · rw [CategoryTheory.Functor.map_comp,hr,hr,Functor.map_zero]
        simp [r,Category.assoc] }
  let aK : X ≅ (projectiveChainBaseChange (milnorLeft f g)).obj K :=
    HomologicalComplex.Hom.isoOfComponents a (fun i j _ => by
      change (a i).hom≫(L).map (d i j)=X.d i j≫(a j).hom
      rw [hl]; simp [l])
  let bK : Y ≅ (projectiveChainBaseChange (milnorRight f g)).obj K :=
    HomologicalComplex.Hom.isoOfComponents b (fun i j _ => by
      change (b i).hom≫(U).map (d i j)=Y.d i j≫(b j).hom
      rw [hr]; simp [r])
  refine ⟨K,aK,bK,?_,h⟩
  intro hX hY
  obtain ⟨a₀,a₁,ha⟩ := hX
  obtain ⟨b₀,b₁,hb⟩ := hY
  refine ⟨min a₀ b₀,max a₁ b₁,fun i hi => ?_⟩
  have hL : IsZero ((L).obj (Z i)) := (ha i (by omega)).of_iso (a i).symm
  have hU : IsZero ((U).obj (Z i)) := (hb i (by omega)).of_iso (b i).symm
  change IsZero (Z i)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply projectiveBaseChange_joint_injective f g
  · rw [CategoryTheory.Functor.map_id,Functor.map_zero,(IsZero.iff_id_eq_zero _).mp hL]
  · rw [CategoryTheory.Functor.map_id,Functor.map_zero,(IsZero.iff_id_eq_zero _).mp hU]

end Novikov.Banach
