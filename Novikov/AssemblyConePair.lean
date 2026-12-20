module

public import Novikov.ProjectiveEdgeFromPair
public import Novikov.ProjectiveAdFunctor
public import Novikov.ProjectiveGeneralCylinder
public import Novikov.SurgeryRelative
public import Novikov.SurgeryOrthogonal
public import Novikov.ProjectiveLSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex Matrix
open scoped Classical

namespace Novikov.AdditiveAdjoint

universe u v

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    (d : AdditiveAdjoint C)

omit [HasFiniteBiproducts C] in
theorem componentComp {A B X T W N Y : Karoubi C} (s : ℤ) (x : A ⟶ B) (l : B ⟶ X) (i₁ : X ⟶ T)
    (y : A ⟶ Y) (i₂ : Y ⟶ T) (m : T ⟶ W) (n : X ⟶ N) (j₁ : N ⟶ W) (j₂ : Y ⟶ W)
    (h₁ : i₁ ≫ m=n ≫ j₁) (h₂ : i₂ ≫ m=j₂) :
    ((s • (x ≫ l)) ≫ i₁+y ≫ i₂) ≫ m=(s • ((x ≫ l) ≫ n)) ≫ j₁+y ≫ j₂ := by
  simp only [add_comp,zsmul_comp,Category.assoc,h₁,h₂]

def EdgePairData.ofNullPair {k : ℤ} (P Z : SymmetricPoincareComplex d ((1:ℤ)-k-1))
    (hZ : ∀ i, IsZero (Z.chain.X i)) (Y : ProjectiveChain (C:=C)) (hY : boundedProjectiveChain Y)
    (J : P.chain ⟶ Y) (hJ : ∀ i, IsSplitMono (J.f i))
    (s : RelativeSymmetricStructure d J (1-k)) (hs : s.boundaryStructure=P.structureData)
    (E : HomotopyEquiv (projectiveDualChain d (1-k) Y) (homotopyCofiber J))
    (hE : ∀ i, E.hom.f i=s.relativeComponent d i) : EdgePairData d P Z := by
  let inc : binaryChain P.chain Z.chain ⟶ Y := binaryChainDesc J 0
  have hinl : binaryChainInl P.chain Z.chain ≫ inc=J := binaryChainInl_desc _ _
  have hinr : binaryChainInr P.chain Z.chain ≫ inc=0 := binaryChainInr_desc _ _
  have hsnd : ∀ i, (binaryChainSnd P.chain Z.chain).f i=0 := fun i => (hZ i).eq_of_tgt _ _
  have htotal : ∀ i, (binaryChainFst P.chain Z.chain).f i ≫ (binaryChainInl P.chain Z.chain).f i=𝟙 _ := by
    intro i
    have h := congrArg (fun t => t.f i) (binaryChain_total P.chain Z.chain)
    change (binaryChainFst P.chain Z.chain).f i ≫ (binaryChainInl P.chain Z.chain).f i+
      (binaryChainSnd P.chain Z.chain).f i ≫ (binaryChainInr P.chain Z.chain).f i=𝟙 _ at h
    rwa [hsnd,zero_comp,add_zero] at h
  have hpush : ∀ (m : ℤ) (a : GradedPairing d P.chain m) (b : GradedPairing d Z.chain m),
      pushPairing d inc m (pushPairing d (binaryChainInl P.chain Z.chain) m a+
        pushPairing d (binaryChainInr P.chain Z.chain) m b)=pushPairing d J m a := by
    intro m a b
    rw [map_add,← pushPairing_comp,← pushPairing_comp,hinl,hinr]
    have h0 : pushPairing d (0 : Z.chain ⟶ Y) m b=0 := by
      funext q
      change projectiveAdjoint d ((0 : Z.chain ⟶ Y).f q.val.1) ≫ b q ≫ (0 : Z.chain ⟶ Y).f q.val.2=0
      rw [HomologicalComplex.zero_f,HomologicalComplex.zero_f,comp_zero,comp_zero]
    rw [h0,add_zero]
  let t : RelativeSymmetricStructure d inc (1-k) := {
    boundaryStructure := orthogonalSymmetricStructure d P.structureData
      (negativeSymmetricStructure d Z.structureData)
    leading := s.leading
    higher := s.higher
    leadingBoundary := s.leadingBoundary.trans (by rw [hs]; exact (hpush _ _ _).symm)
    firstBoundary := fun q => (s.firstBoundary q).trans
      (congrArg (· + -(s.leading q - gradedTranspose d Y (1-k) s.leading q)) (by
        rw [hs]
        exact (congrFun (hpush _ (P.structureData.higher 0)
          ((negativeSymmetricStructure d Z.structureData).higher 0)) _).symm))
    higherBoundary := fun j q => (s.higherBoundary j q).trans
      (congrArg (· + -(s.higher j q + orientationSign ((j+2 : ℕ) : ℤ) •
        gradedTranspose d Y (1-k+(j+1 : ℕ)) (s.higher j) q)) (by
        rw [hs]
        exact (congrFun (hpush _ (P.structureData.higher (j+1))
          ((negativeSymmetricStructure d Z.structureData).higher (j+1))) _).symm)) }
  let β : P.chain ≅ binaryChain P.chain Z.chain := {
    hom := binaryChainInl P.chain Z.chain
    inv := binaryChainFst P.chain Z.chain
    hom_inv_id := binaryChainInl_fst _ _
    inv_hom_id := by
      apply HomologicalComplex.Hom.ext
      funext i
      exact htotal i }
  let α : Arrow.mk J ≅ Arrow.mk inc := Arrow.isoMk β (Iso.refl Y) (by
    change binaryChainInl P.chain Z.chain ≫ inc=J ≫ 𝟙 Y
    rw [hinl,Category.comp_id])
  have hc : ∀ j : ℤ, ∃ i, (ComplexShape.down ℤ).Rel i j := fun j => ⟨j+1,rfl⟩
  let E' := E.trans (HomotopyEquiv.ofIso (homotopyCofiber.mapArrowIso J inc hc α))
  let Q := orthogonalPoincareComplex d P (negativeSymmetricComplex d Z)
  refine ⟨Y,hY,inc,?_,t,rfl,⟨⟨Q.structureData.chainMap d,Q.homotopyInverse,Q.formInv,Q.invForm⟩,rfl⟩,E',?_⟩
  · intro i
    obtain ⟨⟨r,hr⟩⟩ := hJ i
    refine IsSplitMono.mk' ⟨r ≫ (binaryChainInl P.chain Z.chain).f i,?_⟩
    have hi : inc.f i=(binaryChainFst P.chain Z.chain).f i ≫ J.f i := by
      change (binaryChainFst P.chain Z.chain).f i ≫ J.f i+
        (binaryChainSnd P.chain Z.chain).f i ≫ (0 : Z.chain ⟶ Y).f i=_
      rw [HomologicalComplex.zero_f,comp_zero,add_zero]
    rw [hi,Category.assoc,← Category.assoc (J.f i),hr,Category.id_comp,htotal]
  · intro i
    have hn : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    have h₁ : homotopyCofiber.inlX J (i-1) i hn ≫
        (homotopyCofiber.mapArrowHom J inc hc α.hom).f i=
        (binaryChainInl P.chain Z.chain).f (i-1) ≫ homotopyCofiber.inlX inc (i-1) i hn := by
      rw [homotopyCofiber.mapArrowHom,homotopyCofiber.inlX_desc_f]
      simp [α,β,Homotopy.trans,Homotopy.compLeft,Homotopy.ofEq,
        homotopyCofiber.inrCompHomotopy_hom _ _ _ _ hn]
    have h₂ : homotopyCofiber.inrX J i ≫ (homotopyCofiber.mapArrowHom J inc hc α.hom).f i=
        homotopyCofiber.inrX inc i := by
      rw [homotopyCofiber.mapArrowHom,homotopyCofiber.inrX_desc_f]
      change 𝟙 (Y.X i) ≫ homotopyCofiber.inrX inc i=_
      rw [Category.id_comp]
    have hl : ∀ m, (binaryChainInl P.chain Z.chain).f m ≫ inc.f m=J.f m :=
      fun m => congrArg (fun t => t.f m) hinl
    have hr : ∀ m, (binaryChainInr P.chain Z.chain).f m ≫ inc.f m=0 :=
      fun m => congrArg (fun t => t.f m) hinr
    have adj0 : ∀ A B : Karoubi C, projectiveAdjoint d (0 : A ⟶ B)=0 :=
      fun A B => map_zero (projectiveAdjointHom d A B)
    have hcomp : ∀ (m : ℤ) (h : m+(i-1)=1-k-1),
        projectiveAdjoint d (inc.f m) ≫ t.boundaryStructure.leading ⟨(m,i-1),h⟩=
          (projectiveAdjoint d (J.f m) ≫ P.structureData.leading ⟨(m,i-1),h⟩) ≫
            (binaryChainInl P.chain Z.chain).f (i-1) := by
      intro m h
      change projectiveAdjoint d (inc.f m) ≫
        (projectiveAdjoint d ((binaryChainInl P.chain Z.chain).f m) ≫
          P.structureData.leading ⟨(m,i-1),h⟩ ≫ (binaryChainInl P.chain Z.chain).f (i-1)+
        projectiveAdjoint d ((binaryChainInr P.chain Z.chain).f m) ≫
          (negativeSymmetricStructure d Z.structureData).leading ⟨(m,i-1),h⟩ ≫
            (binaryChainInr P.chain Z.chain).f (i-1))=_
      rw [comp_add,← Category.assoc,
        ← Category.assoc (projectiveAdjoint d (inc.f m))
          (projectiveAdjoint d ((binaryChainInr P.chain Z.chain).f m)),
        ← projectiveAdjoint_comp,← projectiveAdjoint_comp,hl,hr,adj0,zero_comp,add_zero,Category.assoc]
    change E.hom.f i ≫ (homotopyCofiber.mapArrowHom J inc hc α.hom).f i=t.relativeComponent d i
    rw [hE]
    unfold RelativeSymmetricStructure.relativeComponent
    rw [hs,hcomp]
    exact componentComp _ _ _ _ _ _ _ _ _ _ h₁ h₂

end Novikov.AdditiveAdjoint

namespace Novikov.ConePair

open AdditiveAdjoint

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Generic

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V]

omit [Preadditive V] in
theorem retract_factor {A D T : V} (β : A ⟶ D) (x : D ⟶ A) (i : A ⟶ T) (h : β ≫ x=𝟙 A) :
    i=β ≫ x ≫ i := by
  rw [← Category.assoc,h,Category.id_comp]

theorem split_left {A A' B D T : V} (a : A ⟶ A') (q : A' ⟶ B) (β : A ⟶ D) (x : D ⟶ A) (l : D ⟶ B)
    (iX : A ⟶ T) (iY : B ⟶ T) (h₁ : β ≫ x=𝟙 A) (h₂ : a ≫ q+β ≫ l=0) :
    iX=a ≫ q ≫ iY+β ≫ (x ≫ iX+l ≫ iY) := by
  rw [comp_add,← Category.assoc β x,h₁,Category.id_comp,add_left_comm,← Category.assoc a q,
    ← Category.assoc β l,← add_comp,h₂,zero_comp,add_zero]

theorem split_right {A B D T : V} (a : B ⟶ A) (q : A ⟶ B) (β : B ⟶ D) (x : D ⟶ A) (l : D ⟶ B)
    (iX : A ⟶ T) (iY : B ⟶ T) (h₁ : β ≫ x=0) (h₂ : a ≫ q+β ≫ l=𝟙 B) :
    iY=a ≫ q ≫ iY+β ≫ (x ≫ iX+l ≫ iY) := by
  rw [comp_add,← Category.assoc β x,h₁,zero_comp,zero_add,← Category.assoc a q,
    ← Category.assoc β l,← add_comp,h₂,Category.id_comp]

theorem neg_zero_term {A B T : V} (i : B ⟶ T) (x : A ⟶ T) : -((0 : A ⟶ B) ≫ i)+x=x := by
  rw [zero_comp,neg_zero,zero_add]

theorem zero_both {S U W : V} (δ₁ : S ⟶ U) (δ₂ : W ⟶ S) (x y : S ⟶ S) (h : x=y) :
    x=δ₁ ≫ (0 : U ⟶ S)+(0 : S ⟶ W) ≫ δ₂+y := by
  rw [comp_zero,zero_comp,zero_add,zero_add,h]

theorem zero_second {S W : V} (P y x : S ⟶ S) (δ₂ : W ⟶ S) (h : x=P+y) :
    x=P+(0 : S ⟶ W) ≫ δ₂+y := by
  rw [zero_comp,add_zero,h]

theorem bottom_step {S U D : V} (δ₁ : S ⟶ U) (P : S ⟶ S) (g : S ⟶ D) (e : D ⟶ S) (x : S ⟶ S) (hg : g=0)
    (h : x=P) : x=δ₁ ≫ (0 : U ⟶ S)+P+g ≫ e := by
  rw [hg,comp_zero,zero_comp,zero_add,add_zero,h]

theorem single_component {A B C T : V} (s : ℤ) (x y : A ⟶ B) (i : B ⟶ T) (j : C ⟶ T) (hs : s=1)
    (h : x=y) : (s • x) ≫ i+(0 : A ⟶ C) ≫ j=y ≫ i := by
  rw [hs,one_zsmul,zero_comp,add_zero,h]

theorem two_terms {A B C T W : V} (x : A ⟶ B) (i : B ⟶ T) (y : A ⟶ C) (j : C ⟶ T) (g : T ⟶ W)
    (a : B ⟶ W) (b : C ⟶ W) (h₁ : i ≫ g=a) (h₂ : j ≫ g=b) : (x ≫ i+y ≫ j) ≫ g=x ≫ a+y ≫ b := by
  rw [add_comp,Category.assoc,Category.assoc,h₁,h₂]

omit [Preadditive V] in
theorem one_term {A B T W : V} (x : A ⟶ B) (i : B ⟶ T) (g : T ⟶ W) (a : B ⟶ W) (h : i ≫ g=a) :
    (x ≫ i) ≫ g=x ≫ a := by
  rw [Category.assoc,h]

theorem zero_term_left {A B T : V} (a : A ⟶ B) (x y : A ⟶ T) (h : x=y) :
    a ≫ (0 : B ⟶ T)+x=y := by
  rw [comp_zero,zero_add,h]

theorem zero_term_right {A B T : V} (s : ℤ) (a : B ⟶ T) (x y : A ⟶ T) (h : x=y) :
    x+s • ((0 : A ⟶ B) ≫ a)=y := by
  rw [zero_comp,smul_zero,add_zero,h]

omit [Preadditive V] in
theorem split_bottom {A B S E : V} (i : A ⟶ S) (s : S ⟶ A) (q : A ⟶ B) (j : B ⟶ E) (δ : E ⟶ S)
    (D : B ⟶ A) (h₁ : i ≫ s=𝟙 A) (h₂ : j ≫ δ=D ≫ i) (h₃ : q ≫ D=𝟙 A) :
    i=i ≫ (s ≫ q ≫ j) ≫ δ := by
  rw [Category.assoc,Category.assoc,h₂,← Category.assoc i,h₁,Category.id_comp,← Category.assoc,h₃,
    Category.id_comp]

theorem left_step {A A' B S U D : V} (i : A ⟶ S) (δ : S ⟶ U) (s : U ⟶ A') (q : A' ⟶ B) (r : B ⟶ S)
    (g : S ⟶ D) (e : D ⟶ S) (a : A ⟶ A') (k : A' ⟶ U) (β : A ⟶ D) (x : D ⟶ A) (l : D ⟶ B)
    (hd : i ≫ δ=a ≫ k) (hs : k ≫ s=𝟙 A') (hg : i ≫ g=β) (he : e=x ≫ i+l ≫ r) (h₁ : β ≫ x=𝟙 A)
    (h₂ : a ≫ q+β ≫ l=0) : i ≫ 𝟙 S=i ≫ (δ ≫ (s ≫ q ≫ r)+g ≫ e) := by
  rw [Category.comp_id,comp_add,← Category.assoc i δ,hd,Category.assoc,← Category.assoc k s,hs,
    Category.id_comp,← Category.assoc i g,hg,he]
  exact split_left a q β x l i r h₁ h₂

theorem right_step {A B S U D : V} (j : B ⟶ S) (δ : S ⟶ U) (s : U ⟶ A) (q : A ⟶ B) (g : S ⟶ D)
    (e : D ⟶ S) (iX : A ⟶ S) (a : B ⟶ A) (k : A ⟶ U) (β : B ⟶ D) (x : D ⟶ A) (l : D ⟶ B)
    (hd : j ≫ δ=a ≫ k) (hs : k ≫ s=𝟙 A) (hg : j ≫ g=β) (he : e=x ≫ iX+l ≫ j) (h₁ : β ≫ x=0)
    (h₂ : a ≫ q+β ≫ l=𝟙 B) : j ≫ 𝟙 S=j ≫ (δ ≫ (s ≫ q ≫ j)+g ≫ e) := by
  rw [Category.comp_id,comp_add,← Category.assoc j δ,hd,Category.assoc,← Category.assoc k s,hs,
    Category.id_comp,← Category.assoc j g,hg,he]
  exact split_right a q β x l iX j h₁ h₂

end Generic

variable (R : Type) [CommRing R] [StarRing R]

abbrev formData := (singleObjAdjointData R).matrixAdjointData

def mobj (m : ℕ) : Mat_ (SingleObj R) := ⟨Fin m,fun _ => SingleObj.star R⟩

def kar (m : ℕ) : Karoubi (Mat_ (SingleObj R)) := ⟨mobj R m,𝟙 _,by rw [Category.comp_id]⟩

variable {R}

def mat {m n : ℕ} (F : Matrix (Fin m) (Fin n) R) : mobj R m ⟶ mobj R n := fun i j => F i j

omit [StarRing R] in
theorem mat_comp {m n l : ℕ} (F : Matrix (Fin m) (Fin n) R) (G : Matrix (Fin n) (Fin l) R) :
    mat F ≫ mat G=mat (F*G) := by
  apply Mat_.hom_ext
  intro i k
  change (∑ j : Fin n, (G j k*F i j : R))=∑ j : Fin n, F i j*G j k
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [StarRing R] in
theorem mat_one (m : ℕ) : mat (1 : Matrix (Fin m) (Fin m) R)=𝟙 (mobj R m) := by
  apply Mat_.hom_ext
  intro i j
  by_cases h : i=j
  · subst j
    rw [Mat_.id_apply_self]
    change (1 : Matrix (Fin m) (Fin m) R) i i=(1:R)
    exact @Matrix.one_apply_eq (Fin m) R _ _ _ i
  · rw [Mat_.id_apply_of_ne _ _ _ h]
    change (1 : Matrix (Fin m) (Fin m) R) i j=(0:R)
    exact @Matrix.one_apply_ne (Fin m) R _ _ _ i j h

omit [StarRing R] in
theorem mat_add {m n : ℕ} (F G : Matrix (Fin m) (Fin n) R) : mat F+mat G=mat (F+G) := rfl

omit [StarRing R] in
theorem mat_neg {m n : ℕ} (F : Matrix (Fin m) (Fin n) R) : -mat F=mat (-F) := rfl

def kh {m n : ℕ} (F : Matrix (Fin m) (Fin n) R) : kar R m ⟶ kar R n :=
  ⟨mat F,by change 𝟙 _ ≫ mat F ≫ 𝟙 _=mat F; rw [Category.id_comp,Category.comp_id]⟩

def dkh {m n : ℕ} (F : Matrix (Fin m) (Fin n) R) : projectiveDualObj (formData R) (kar R m) ⟶ kar R n :=
  ⟨mat F,by
    change (formData R).adj _ _ (𝟙 (mobj R m)) ≫ mat F ≫ 𝟙 _=mat F
    rw [(formData R).adj_id,Category.id_comp,Category.comp_id]⟩

def khd {m n : ℕ} (F : Matrix (Fin m) (Fin n) R) : kar R m ⟶ projectiveDualObj (formData R) (kar R n) :=
  ⟨mat F,by
    change 𝟙 _ ≫ mat F ≫ (formData R).adj _ _ (𝟙 (mobj R n))=mat F
    rw [(formData R).adj_id,Category.id_comp,Category.comp_id]⟩

omit [StarRing R] in
theorem kar_isZero : IsZero (kar R 0) := by
  rw [IsZero.iff_id_eq_zero]
  apply Karoubi.hom_ext
  apply Mat_.hom_ext
  intro i
  exact Fin.elim0 i

theorem dual_kar_isZero : IsZero (projectiveDualObj (formData R) (kar R 0)) := by
  rw [IsZero.iff_id_eq_zero]
  apply Karoubi.hom_ext
  apply Mat_.hom_ext
  intro i
  exact Fin.elim0 i

variable (R) in
def lineObj (m n : ℕ) : ℤ → Karoubi (Mat_ (SingleObj R))
  | .ofNat 0 => kar R m
  | .negSucc 0 => kar R n
  | _ => kar R 0

omit [StarRing R] in
theorem lineObj_isZero {m n : ℕ} {i : ℤ} (h₀ : i≠0) (h₁ : i≠-1) : IsZero (lineObj R m n i) := by
  rcases i with (_|a)|(_|a)
  · exact absurd rfl h₀
  · exact kar_isZero
  · exact absurd rfl h₁
  · exact kar_isZero

theorem dual_lineObj_isZero {m n : ℕ} {i : ℤ} (h₀ : i≠0) (h₁ : i≠-1) :
    IsZero (projectiveDualObj (formData R) (lineObj R m n i)) := by
  rcases i with (_|a)|(_|a)
  · exact absurd rfl h₀
  · exact dual_kar_isZero
  · exact absurd rfl h₁
  · exact dual_kar_isZero

def lineD {m n : ℕ} (D : Matrix (Fin m) (Fin n) R) : (i j : ℤ) → (lineObj R m n i ⟶ lineObj R m n j)
  | .ofNat 0, .negSucc 0 => kh D
  | _, _ => 0

def lineChain {m n : ℕ} (D : Matrix (Fin m) (Fin n) R) : ProjectiveChain (C:=Mat_ (SingleObj R)) where
  X i := lineObj R m n i
  d i j := lineD D i j
  shape i j h := by
    rcases i with (_|a)|(_|a) <;> rcases j with (_|b)|(_|b) <;> first | rfl | exact absurd rfl h
  d_comp_d' i j l _ _ := by
    rcases i with (_|a)|(_|a) <;> rcases j with (_|b)|(_|b) <;> rcases l with (_|e)|(_|e) <;>
      first | exact zero_comp | exact comp_zero

omit [StarRing R] in
theorem lineChain_bounded {m n : ℕ} (D : Matrix (Fin m) (Fin n) R) :
    boundedProjectiveChain (lineChain D) :=
  ⟨-1,0,fun i hi => lineObj_isZero (by omega) (by omega)⟩

def linePair {m n : ℕ} (M00 : Matrix (Fin m) (Fin m) R) (M01 : Matrix (Fin m) (Fin n) R)
    (M10 : Matrix (Fin n) (Fin m) R) (M11 : Matrix (Fin n) (Fin n) R) :
    (i j : ℤ) → (projectiveDualObj (formData R) (lineObj R m n i) ⟶ lineObj R m n j)
  | .ofNat 0, .ofNat 0 => dkh M00
  | .ofNat 0, .negSucc 0 => dkh M01
  | .negSucc 0, .ofNat 0 => dkh M10
  | .negSucc 0, .negSucc 0 => dkh M11
  | _, _ => 0

def lineMap {m n m' n' : ℕ} {D : Matrix (Fin m) (Fin n) R} {D' : Matrix (Fin m') (Fin n') R}
    (F0 : Matrix (Fin m) (Fin m') R) (F1 : Matrix (Fin n) (Fin n') R) (h : F0*D'=D*F1) :
    lineChain D ⟶ lineChain D' where
  f
    | .ofNat 0 => kh F0
    | .negSucc 0 => kh F1
    | .ofNat (_+1) => 0
    | .negSucc (_+1) => 0
  comm' i j hij := by
    rcases i with (_|a)|(_|a)
    · have hj : j = -1 := by change j+1=0 at hij; omega
      subst j
      change kh F0 ≫ kh D'=kh D ≫ kh F1
      apply Karoubi.hom_ext
      change mat F0 ≫ mat D'=mat D ≫ mat F1
      rw [mat_comp,mat_comp,h]
    · exact (kar_isZero (R:=R)).eq_of_src _ _
    · have hj : j = -2 := by change j+1 = -1 at hij; omega
      subst j
      exact (kar_isZero (R:=R)).eq_of_tgt _ _
    · exact (kar_isZero (R:=R)).eq_of_src _ _

theorem orientationSign_zero' : orientationSign 0=1 := by simp [orientationSign]

theorem orientationSign_neg_one' : orientationSign (-1) = -1 := by
  simp [orientationSign]

theorem orientationSign_one' : orientationSign 1 = -1 := by simp [orientationSign]

theorem orientationSign_two' : orientationSign ((0+2 : ℕ) : ℤ)=1 := by
  simp [orientationSign]

section Data

variable (z ι a w w' : R) (hz : z*star z=1) (hι : star ι = -ι) (hι2 : ι*ι = -1)
  (ha : a-star a=ι) (hwd : w=ι*z-(1+z)*a) (hw : w*w'=1)

def aChain : ProjectiveChain (C:=Mat_ (SingleObj R)) := lineChain !![1+z]

def aLeading : GradedPairing (formData R) (aChain z) ((1:ℤ)-1-1) := fun p =>
  linePair (m:=1) (n:=1) 0 !![ι*z] !![ι] 0 p.val.1 p.val.2

def aHigher : (s : ℕ) → GradedPairing (formData R) (aChain z) ((1:ℤ)-1-1+((s+1 : ℕ) : ℤ))
  | 0 => fun p => linePair (m:=1) (n:=1) !![ι] 0 0 0 p.val.1 p.val.2
  | _+1 => 0

include hz in
theorem aCycle : pairingBoundary (formData R) (aChain z) ((1:ℤ)-1-1) (aLeading z ι)=0 := by
  funext q
  obtain ⟨⟨i,j⟩,h⟩ := q
  dsimp only at h
  by_cases hi : i=0 ∨ i = -1
  swap
  · refine IsZero.eq_of_src (dual_lineObj_isZero ?_ ?_) _ _ <;> (try dsimp only) <;> omega
  by_cases hj : j=0 ∨ j = -1
  swap
  · refine IsZero.eq_of_tgt (lineObj_isZero ?_ ?_) _ _ <;> (try dsimp only) <;> omega
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · omega
  · omega
  · omega
  · change projectiveAdjoint (formData R) (kh !![1+z]) ≫ dkh !![ι*z]+
      orientationSign (-1) • (dkh !![ι] ≫ kh !![1+z])=0
    rw [orientationSign_neg_one',neg_one_zsmul]
    apply Karoubi.hom_ext
    change mat ((!![1+z])ᴴ) ≫ mat !![ι*z]+ -(mat !![ι] ≫ mat !![1+z])=0
    rw [mat_comp,mat_comp]
    change mat ((!![1+z])ᴴ*!![ι*z]+ -(!![ι]*!![1+z]))=mat 0
    refine congrArg mat ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
    linear_combination ι*hz

include hι in
theorem aFirst (q : GradingIndex ((1:ℤ)-1-1)) :
    pairingBoundary (formData R) (aChain z) ((1:ℤ)-1-1+1) (aHigher z ι 0)
        ⟨q.val,by have _h:=q.property; omega⟩=
      aLeading z ι q-gradedTranspose (formData R) (aChain z) ((1:ℤ)-1-1) (aLeading z ι) q := by
  obtain ⟨⟨i,j⟩,h⟩ := q
  dsimp only at h
  by_cases hi : i=0 ∨ i = -1
  swap
  · refine IsZero.eq_of_src (dual_lineObj_isZero ?_ ?_) _ _ <;> (try dsimp only) <;> omega
  by_cases hj : j=0 ∨ j = -1
  swap
  · refine IsZero.eq_of_tgt (lineObj_isZero ?_ ?_) _ _ <;> (try dsimp only) <;> omega
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · omega
  · change projectiveAdjoint (formData R) ((aChain z).d 1 0) ≫ 0+
        orientationSign 0 • (dkh !![ι] ≫ kh !![1+z])=
      dkh !![ι*z]-orientationSign 0 • pairingTranspose (formData R) (dkh !![ι])
    refine zero_term_left _ _ _ ?_
    rw [orientationSign_zero',one_zsmul,one_zsmul,sub_eq_add_neg]
    apply Karoubi.hom_ext
    change mat !![ι] ≫ mat !![1+z]=mat !![ι*z]+ -(mat ((!![ι])ᴴ))
    rw [mat_comp]
    change mat (!![ι]*!![1+z])=mat (!![ι*z]+ -(!![ι])ᴴ)
    refine congrArg mat ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply,hι]
    ring
  · change projectiveAdjoint (formData R) (kh !![1+z]) ≫ dkh !![ι]+
        orientationSign (-1) • (0 ≫ (aChain z).d 1 0)=
      dkh !![ι]-orientationSign 0 • pairingTranspose (formData R) (dkh !![ι*z])
    refine zero_term_right _ _ _ _ ?_
    rw [orientationSign_zero',one_zsmul,sub_eq_add_neg]
    apply Karoubi.hom_ext
    change mat ((!![1+z])ᴴ) ≫ mat !![ι]=mat !![ι]+ -(mat ((!![ι*z])ᴴ))
    rw [mat_comp]
    change mat ((!![1+z])ᴴ*!![ι])=mat (!![ι]+ -(!![ι*z])ᴴ)
    refine congrArg mat ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply,hι]
    ring
  · omega

include hι in
theorem aNext (s : ℕ) (q : GradingIndex ((1:ℤ)-1-1+((s+1 : ℕ) : ℤ))) :
    pairingBoundary (formData R) (aChain z) ((1:ℤ)-1-1+((s+2 : ℕ) : ℤ)) (aHigher z ι (s+1))
        ⟨q.val,by have _h:=q.property; omega⟩=
      aHigher z ι s q+orientationSign ((s+2 : ℕ) : ℤ) •
        gradedTranspose (formData R) (aChain z) ((1:ℤ)-1-1+((s+1 : ℕ) : ℤ)) (aHigher z ι s) q := by
  cases s with
  | succ s => simp [aHigher]
  | zero =>
    have h0 : aHigher z ι (0+1)=0 := rfl
    rw [h0,map_zero]
    obtain ⟨⟨i,j⟩,h⟩ := q
    dsimp only at h
    by_cases hi : i=0 ∨ i = -1
    swap
    · refine IsZero.eq_of_src (dual_lineObj_isZero ?_ ?_) _ _ <;> (try dsimp only) <;> omega
    by_cases hj : j=0 ∨ j = -1
    swap
    · refine IsZero.eq_of_tgt (lineObj_isZero ?_ ?_) _ _ <;> (try dsimp only) <;> omega
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · change (0 : projectiveDualObj (formData R) (kar R 1) ⟶ kar R 1)=
        dkh !![ι]+orientationSign ((0+2 : ℕ) : ℤ) •
          (orientationSign 0 • pairingTranspose (formData R) (dkh !![ι]))
      rw [orientationSign_two',orientationSign_zero',one_zsmul,one_zsmul]
      apply Karoubi.hom_ext
      change mat 0=mat (!![ι]+(!![ι])ᴴ)
      refine congrArg mat ?_
      ext i j
      fin_cases i
      fin_cases j
      simp [hι]
    · omega
    · omega
    · omega

def aStruct : SymmetricStructure (formData R) (aChain z) ((1:ℤ)-1-1) where
  leading := aLeading z ι
  higher := aHigher z ι
  leadingCycle := aCycle z ι hz
  firstBoundary := aFirst z ι hι
  higherBoundary := aNext z ι hι

def aInverse : aChain z ⟶ projectiveDualChain (formData R) ((1:ℤ)-1-1) (aChain z) where
  f
    | .ofNat 0 => khd !![-ι]
    | .negSucc 0 => khd !![-ι*star z]
    | .ofNat (_+1) => 0
    | .negSucc (_+1) => 0
  comm' i j hij := by
    rcases i with (_|b)|(_|b)
    · have hj : j = -1 := by change j+1=0 at hij; omega
      subst j
      change khd !![-ι] ≫ (orientationSign 0 • projectiveAdjoint (formData R) (kh !![1+z]))=
        kh !![1+z] ≫ khd !![-ι*star z]
      rw [orientationSign_zero',one_zsmul]
      apply Karoubi.hom_ext
      change mat !![-ι] ≫ mat ((!![1+z])ᴴ)=mat !![1+z] ≫ mat !![-ι*star z]
      rw [mat_comp,mat_comp]
      refine congrArg mat ?_
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply]
      linear_combination -ι*hz
    · exact (kar_isZero (R:=R)).eq_of_src _ _
    · have hj : j = -2 := by change j+1 = -1 at hij; omega
      subst j
      exact (dual_kar_isZero (R:=R)).eq_of_tgt _ _
    · exact (kar_isZero (R:=R)).eq_of_src _ _

include hz hι2 in
theorem aUnit_one : !![-ι]*!![ι]=(1 : Matrix (Fin 1) (Fin 1) R) ∧
    !![ι]*!![-ι]=(1 : Matrix (Fin 1) (Fin 1) R) ∧
    !![-ι*star z]*!![ι*z]=(1 : Matrix (Fin 1) (Fin 1) R) ∧
    !![ι*z]*!![-ι*star z]=(1 : Matrix (Fin 1) (Fin 1) R) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
    first
      | linear_combination -hι2
      | linear_combination hι2
      | linear_combination (-(z*star z))*hι2+hz

def aForm : SymmetricPoincareComplex (formData R) ((1:ℤ)-1-1) where
  chain := aChain z
  bounded := lineChain_bounded _
  structureData := aStruct z ι hz hι
  homotopyInverse := aInverse z ι hz
  formInv := Homotopy.ofEq (by
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i=0 ∨ i = -1
    swap
    · refine IsZero.eq_of_src (dual_lineObj_isZero ?_ ?_) _ _ <;> omega
    rcases hi with rfl|rfl
    · change dkh !![ι] ≫ khd !![-ι]=𝟙 _
      apply Karoubi.hom_ext
      change mat !![ι] ≫ mat !![-ι]=(formData R).adj _ _ (𝟙 (mobj R 1))
      rw [(formData R).adj_id,mat_comp,(aUnit_one z ι hz hι2).2.1,mat_one]
    · change dkh !![ι*z] ≫ khd !![-ι*star z]=𝟙 _
      apply Karoubi.hom_ext
      change mat !![ι*z] ≫ mat !![-ι*star z]=(formData R).adj _ _ (𝟙 (mobj R 1))
      rw [(formData R).adj_id,mat_comp,(aUnit_one z ι hz hι2).2.2.2,mat_one])
  invForm := Homotopy.ofEq (by
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i=0 ∨ i = -1
    swap
    · refine IsZero.eq_of_src (lineObj_isZero ?_ ?_) _ _ <;> omega
    rcases hi with rfl|rfl
    · change khd !![-ι] ≫ dkh !![ι]=𝟙 (kar R 1)
      apply Karoubi.hom_ext
      change mat !![-ι] ≫ mat !![ι]=𝟙 (mobj R 1)
      rw [mat_comp,(aUnit_one z ι hz hι2).1,mat_one]
    · change khd !![-ι*star z] ≫ dkh !![ι*z]=𝟙 (kar R 1)
      apply Karoubi.hom_ext
      change mat !![-ι*star z] ≫ mat !![ι*z]=𝟙 (mobj R 1)
      rw [mat_comp,(aUnit_one z ι hz hι2).2.2.1,mat_one])

variable (R) in
def zeroChain : ProjectiveChain (C:=Mat_ (SingleObj R)) := canonicalZeroProjectiveChain (SingleObj R)

omit [StarRing R] in
theorem zeroChain_isZero (i : ℤ) : IsZero ((zeroChain R).X i) :=
  (HomologicalComplex.eval _ _ i).map_isZero (canonicalZeroProjectiveChain_isZero (SingleObj R))

theorem dual_zeroChain_isZero (i : ℤ) : IsZero (projectiveDualObj (formData R) ((zeroChain R).X i)) := by
  rw [IsZero.iff_id_eq_zero]
  apply Karoubi.hom_ext
  apply Mat_.hom_ext
  intro j
  exact Empty.elim j

variable (R) in
def zeroForm : SymmetricPoincareComplex (formData R) ((1:ℤ)-1-1) where
  chain := zeroChain R
  bounded := ⟨0,0,fun i _ => zeroChain_isZero i⟩
  structureData := {
    leading := 0
    higher := fun _ => 0
    leadingCycle := map_zero _
    firstBoundary := fun _ => (zeroChain_isZero _).eq_of_tgt _ _
    higherBoundary := fun _ _ => (zeroChain_isZero _).eq_of_tgt _ _ }
  homotopyInverse := 0
  formInv := Homotopy.ofEq (by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (dual_zeroChain_isZero _).eq_of_src _ _)
  invForm := Homotopy.ofEq (by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (zeroChain_isZero _).eq_of_src _ _)

def nChain : ProjectiveChain (C:=Mat_ (SingleObj R)) := lineChain !![1+z; 1]

def nInclusion : aChain z ⟶ nChain z :=
  lineMap !![1,0] !![1] (by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply,Fin.sum_univ_two])

def nPairing : Matrix (Fin 2) (Fin 2) R := !![a,w; star w,-(1+z)*star w]

def nLeading : GradedPairing (formData R) (nChain z) ((1:ℤ)-1) := fun p =>
  linePair (m:=2) (n:=1) (nPairing z a w) 0 0 0 p.val.1 p.val.2

include hz hι ha hwd in
theorem star_w : star w=star z*w := by
  have hsa : star a=a-ι := by linear_combination -ha
  rw [hwd]
  simp only [star_sub,star_mul',star_add,star_one,hι,hsa]
  linear_combination (a-ι)*hz

include hz hι ha hwd in
theorem nLeadingBoundary :
    pairingBoundary (formData R) (nChain z) ((1:ℤ)-1) (nLeading z a w)=
      pushPairing (formData R) (nInclusion z) ((1:ℤ)-1-1) (aLeading z ι) := by
  have hsw := star_w z ι a w hz hι ha hwd
  funext q
  obtain ⟨⟨i,j⟩,h⟩ := q
  dsimp only at h
  by_cases hi : i=0 ∨ i = -1
  swap
  · refine IsZero.eq_of_src (dual_lineObj_isZero ?_ ?_) _ _ <;> (try dsimp only) <;> omega
  by_cases hj : j=0 ∨ j = -1
  swap
  · refine IsZero.eq_of_tgt (lineObj_isZero ?_ ?_) _ _ <;> (try dsimp only) <;> omega
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · omega
  · change projectiveAdjoint (formData R) ((nChain z).d 1 0) ≫ 0+
        orientationSign 0 • (dkh (nPairing z a w) ≫ kh !![1+z; 1])=
      projectiveAdjoint (formData R) (kh !![1,0]) ≫ dkh !![ι*z] ≫ kh !![1]
    refine zero_term_left _ _ _ ?_
    rw [orientationSign_zero',one_zsmul]
    apply Karoubi.hom_ext
    change mat (nPairing z a w) ≫ mat !![1+z; 1]=mat ((!![1,0])ᴴ) ≫ mat !![ι*z] ≫ mat !![1]
    rw [mat_comp,mat_comp,mat_comp]
    refine congrArg mat ?_
    ext i j
    fin_cases j
    fin_cases i <;> simp [nPairing,Matrix.mul_apply,Fin.sum_univ_two] <;>
      first
        | linear_combination hwd
        | linear_combination -hwd
        | ring
  · change projectiveAdjoint (formData R) (kh !![1+z; 1]) ≫ dkh (nPairing z a w)+
        orientationSign (-1) • (0 ≫ (nChain z).d 1 0)=
      projectiveAdjoint (formData R) (kh !![1]) ≫ dkh !![ι] ≫ kh !![1,0]
    refine zero_term_right _ _ _ _ ?_
    apply Karoubi.hom_ext
    change mat ((!![1+z; 1])ᴴ) ≫ mat (nPairing z a w)=mat ((!![1])ᴴ) ≫ mat !![ι] ≫ mat !![1,0]
    rw [mat_comp,mat_comp,mat_comp]
    refine congrArg mat ?_
    ext i j
    fin_cases i
    fin_cases j <;> simp [nPairing,Matrix.mul_apply,Fin.sum_univ_two] <;>
      first
        | linear_combination hsw+(star z)*hwd+(ι-a)*hz
        | linear_combination -hsw-(star z)*hwd-(ι-a)*hz
        | linear_combination (1+z)*hsw+w*hz
        | linear_combination -(1+z)*hsw-w*hz
  · omega

include hz hι ha hwd in
theorem nFirst (q : GradingIndex ((1:ℤ)-1)) :
    pairingBoundary (formData R) (nChain z) ((1:ℤ)-1+1) 0 ⟨q.val,by have _h:=q.property; omega⟩=
      pushPairing (formData R) (nInclusion z) ((1:ℤ)-1-1+1) (aHigher z ι 0)
          ⟨q.val,by have _h:=q.property; omega⟩+
        - (nLeading z a w q-gradedTranspose (formData R) (nChain z) ((1:ℤ)-1) (nLeading z a w) q) := by
  have hsw := star_w z ι a w hz hι ha hwd
  have hsa : star a=a-ι := by linear_combination -ha
  rw [map_zero]
  obtain ⟨⟨i,j⟩,h⟩ := q
  dsimp only at h
  by_cases hi : i=0 ∨ i = -1
  swap
  · refine IsZero.eq_of_src (dual_lineObj_isZero ?_ ?_) _ _ <;> (try dsimp only) <;> omega
  by_cases hj : j=0 ∨ j = -1
  swap
  · refine IsZero.eq_of_tgt (lineObj_isZero ?_ ?_) _ _ <;> (try dsimp only) <;> omega
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · change (0 : projectiveDualObj (formData R) (kar R 2) ⟶ kar R 2)=
      projectiveAdjoint (formData R) (kh !![1,0]) ≫ dkh !![ι] ≫ kh !![1,0]+
        -(dkh (nPairing z a w)-orientationSign 0 •
          pairingTranspose (formData R) (dkh (nPairing z a w)))
    rw [orientationSign_zero',one_zsmul,sub_eq_add_neg]
    apply Karoubi.hom_ext
    change mat 0=mat ((!![1,0])ᴴ) ≫ mat !![ι] ≫ mat !![1,0]+
      -(mat (nPairing z a w)+ -(mat ((nPairing z a w)ᴴ)))
    rw [mat_comp,mat_comp,mat_neg,mat_add,mat_neg,mat_add]
    refine congrArg mat ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nPairing,Matrix.add_apply,Matrix.conjTranspose_apply,Matrix.mul_apply,hsa] <;>
      first
        | linear_combination (1+z)*hsw+w*hz
        | linear_combination -(1+z)*hsw-w*hz
        | ring
  · omega
  · omega
  · omega

def nStruct : RelativeSymmetricStructure (formData R) (nInclusion z) ((1:ℤ)-1) where
  boundaryStructure := aStruct z ι hz hι
  leading := nLeading z a w
  higher := fun _ => 0
  leadingBoundary := nLeadingBoundary z ι a w hz hι ha hwd
  firstBoundary := nFirst z ι a w hz hι ha hwd
  higherBoundary := fun s q => by
    have h0 : (aStruct z ι hz hι).higher (s+1)=0 := rfl
    rw [h0]
    simp

def nAlpha0 : Matrix (Fin 2) (Fin 2) R := !![0,-ι; 0,-(w'*(1-ι*star a))]

def nAlpha : nChain z ⟶ projectiveDualChain (formData R) ((1:ℤ)-1) (nChain z) where
  f
    | .ofNat 0 => khd (nAlpha0 ι a w')
    | .negSucc 0 => 0
    | .ofNat (_+1) => 0
    | .negSucc (_+1) => 0
  comm' i j hij := by
    rcases i with (_|b)|(_|b)
    · have hj : j = -1 := by change j+1=0 at hij; omega
      subst j
      exact (dual_kar_isZero (R:=R)).eq_of_tgt _ _
    · exact (kar_isZero (R:=R)).eq_of_src _ _
    · have hj : j = -2 := by change j+1 = -1 at hij; omega
      subst j
      exact zero_comp.trans comp_zero.symm
    · exact (kar_isZero (R:=R)).eq_of_src _ _

def nBeta : (i j : ℤ) → ((aChain z).X i ⟶
    (projectiveDualChain (formData R) ((1:ℤ)-1) (nChain z)).X j)
  | .ofNat 0, .ofNat 1 => khd !![-ι]
  | .negSucc 0, .ofNat 0 => khd !![ι*star z,0]
  | _, _ => 0

include hz in
def nHomotopy : Homotopy (nInclusion z ≫ nAlpha z ι a w') 0 where
  hom := nBeta z ι
  zero i j hij := by
    rcases i with (_|b)|(_|b) <;> rcases j with (_|_|e)|(_|e) <;>
      first | rfl | exact absurd rfl hij
  comm i := by
    rw [dNext_eq (nBeta z ι) (show (ComplexShape.down ℤ).Rel i (i-1) by change i-1+1=i; omega),
      prevD_eq (nBeta z ι) (show (ComplexShape.down ℤ).Rel (i+1) i from rfl),
      HomologicalComplex.zero_f,add_zero]
    by_cases hi : i=0 ∨ i = -1
    swap
    · refine IsZero.eq_of_src (lineObj_isZero ?_ ?_) _ _ <;> omega
    rcases hi with rfl|rfl
    · change kh !![1,0] ≫ khd (nAlpha0 ι a w')=kh !![1+z] ≫ khd !![ι*star z,0]+
        khd !![-ι] ≫ (orientationSign 0 • projectiveAdjoint (formData R) (kh !![1+z; 1]))
      rw [orientationSign_zero',one_zsmul]
      apply Karoubi.hom_ext
      change mat !![1,0] ≫ mat (nAlpha0 ι a w')=mat !![1+z] ≫ mat !![ι*star z,0]+
        mat !![-ι] ≫ mat ((!![1+z; 1])ᴴ)
      rw [mat_comp,mat_comp,mat_comp]
      change mat (!![1,0]*nAlpha0 ι a w')=
        mat (!![1+z]*!![ι*star z,0]+!![-ι]*(!![1+z; 1])ᴴ)
      refine congrArg mat ?_
      ext i j
      fin_cases i
      fin_cases j
      · simp [nAlpha0,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
        linear_combination -ι*hz
      · simp [nAlpha0,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    · exact (dual_kar_isZero (R:=R)).eq_of_tgt _ _

def nQR : Matrix (Fin 1) (Fin 2) R := !![-ι*star z*a,-ι*star w]

def nCorrection : (i j : ℤ) → ((homotopyCofiber (nInclusion z)).X i ⟶
    (homotopyCofiber (nInclusion z)).X j)
  | .negSucc 0, .ofNat 0 =>
    homotopyCofiber.sndX (nInclusion z) (-1) ≫ kh (nQR z ι a w) ≫
      homotopyCofiber.inrX (nInclusion z) 0
  | _, _ => 0

include hz hι hι2 ha hwd hw in
theorem nMatrices :
    !![ι]*!![-ι]=(1 : Matrix (Fin 1) (Fin 1) R) ∧
    -((!![(1:R),0])ᴴ*!![ι*z])*!![ι*star z,0]+nPairing z a w*nAlpha0 ι a w'=1 ∧
    !![(1:R)]*nQR z ι a w+!![ι*star z,0]*nPairing z a w=0 ∧
    !![ι*star z,0]*(-((!![(1:R),0])ᴴ*!![ι*z]))=1 ∧
    nAlpha0 ι a w'*(-((!![(1:R),0])ᴴ*!![ι*z]))=0 ∧
    !![1+z; 1]*nQR z ι a w+nAlpha0 ι a w'*nPairing z a w=1 ∧
    nQR z ι a w*!![1+z; 1]=1 := by
  have hsw := star_w z ι a w hz hι ha hwd
  have hsa : star a=a-ι := by linear_combination -ha
  refine ⟨(aUnit_one z ι hz hι2).2.1,?_,?_,?_,?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nPairing,nAlpha0,Matrix.mul_apply] <;>
      first
        | linear_combination (-(z*star z))*hι2+hz
        | linear_combination -(1-ι*star a)*hw+ι*hsa-hι2
        | linear_combination (-ι+(1+z)*(w'*(1-ι*star a)))*hsw+(1+z)*star z*(1-ι*star a)*hw+
            star z*hι2-(1+z)*star z*ι*hsa+hz-ι*star z*hwd
  · ext i j
    fin_cases i
    fin_cases j
    · simp [nPairing,nQR]
    · simp [nPairing,nQR]
      linear_combination -ι*hsw
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply,Fin.sum_univ_two]
    linear_combination (-(z*star z))*hι2+hz
  · ext i j
    fin_cases j
    fin_cases i <;> simp [nAlpha0,Matrix.mul_apply,Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nPairing,nAlpha0,nQR] <;>
      first
        | linear_combination -ι*hsw-ι*star z*hwd-(z*star z)*hι2+hz
        | linear_combination -(w'*(1-ι*star a))*hsw-star z*(1-ι*star a)*hw-star z*hι2+ι*star z*hsa
        | linear_combination (-ι+(1+z)*(w'*(1-ι*star a)))*hsw+(1+z)*star z*(1-ι*star a)*hw+
            star z*hι2-(1+z)*star z*ι*hsa+hz-ι*star z*hwd
        | ring
  · ext i j
    fin_cases i
    fin_cases j
    simp [nQR,Matrix.mul_apply,Fin.sum_univ_two]
    linear_combination -ι*hsw-ι*star z*hwd-(z*star z)*hι2+hz

theorem nComponent_one :
    (nStruct z ι a w hz hι ha hwd).relativeComponent (formData R) 1=
      (dkh !![ι] : projectiveDualObj (formData R) (kar R 1) ⟶ kar R 1) ≫
        homotopyCofiber.inlX (nInclusion z) 0 1 rfl := by
  refine single_component _ _ _ _ _ orientationSign_zero' ?_
  apply Karoubi.hom_ext
  change mat ((!![1])ᴴ) ≫ mat !![ι]=mat !![ι]
  rw [mat_comp]
  refine congrArg mat ?_
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply]

theorem nComponent_zero :
    (nStruct z ι a w hz hι ha hwd).relativeComponent (formData R) 0=
      (-(projectiveAdjoint (formData R) (kh !![1,0]) ≫ dkh !![ι*z])) ≫
        homotopyCofiber.inlX (nInclusion z) (-1) 0 (by simp)+
      dkh (nPairing z a w) ≫ homotopyCofiber.inrX (nInclusion z) 0 := by
  change (orientationSign 1 • (projectiveAdjoint (formData R) (kh !![1,0]) ≫ dkh !![ι*z])) ≫
      homotopyCofiber.inlX (nInclusion z) (-1) 0 (by simp)+
    dkh (nPairing z a w) ≫ homotopyCofiber.inrX (nInclusion z) 0=_
  rw [orientationSign_one',neg_one_zsmul]

def nEquiv : HomotopyEquiv (projectiveDualChain (formData R) ((1:ℤ)-1) (nChain z))
    (homotopyCofiber (nInclusion z)) := by
  let e := relativeStructureChainMap (formData R) (nStruct z ι a w hz hι ha hwd)
  let g := homotopyCofiber.desc (nInclusion z) (nAlpha z ι a w') (nHomotopy z ι a w' hz)
  obtain ⟨m1,m2,m3,m4,m5,m6,m7⟩ := nMatrices z ι a w w' hz hι hι2 ha hwd hw
  have e1 := nComponent_one z ι a w hz hι ha hwd
  have e0 := nComponent_zero z ι a w hz hι ha hwd
  have g1 : homotopyCofiber.inlX (nInclusion z) 0 1 rfl ≫ g.f 1=(nBeta z ι 0 1) :=
    homotopyCofiber.inlX_desc_f _ _ _ _ _ _
  have gx : homotopyCofiber.inlX (nInclusion z) (-1) 0 (by simp) ≫ g.f 0=(nBeta z ι (-1) 0) :=
    homotopyCofiber.inlX_desc_f _ _ _ _ _ _
  have gy : homotopyCofiber.inrX (nInclusion z) 0 ≫ g.f 0=(nAlpha z ι a w').f 0 :=
    homotopyCofiber.inrX_desc_f _ _ _ _
  have u1 : (khd !![-ι] : kar R 1 ⟶ projectiveDualObj (formData R) (kar R 1)) ≫ dkh !![ι]=
      𝟙 (kar R 1) := by
    apply Karoubi.hom_ext
    change mat !![-ι] ≫ mat !![ι]=𝟙 (mobj R 1)
    rw [mat_comp,(aUnit_one z ι hz hι2).1,mat_one]
  refine { hom := e, inv := g, homotopyHomInvId := Homotopy.ofEq ?_, homotopyInvHomId := Homotopy.symm ?_ }
  · apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i=0 ∨ i=1
    swap
    · refine IsZero.eq_of_src (dual_lineObj_isZero ?_ ?_) _ _ <;> omega
    rcases hi with rfl|rfl
    · change (nStruct z ι a w hz hι ha hwd).relativeComponent (formData R) 0 ≫ g.f 0=𝟙 _
      rw [e0]
      refine (two_terms _ _ _ _ _ _ _ gx gy).trans ?_
      change (-(projectiveAdjoint (formData R) (kh !![1,0]) ≫ dkh !![ι*z])) ≫ khd !![ι*star z,0]+
        dkh (nPairing z a w) ≫ khd (nAlpha0 ι a w')=𝟙 _
      apply Karoubi.hom_ext
      change (-(mat ((!![1,0])ᴴ) ≫ mat !![ι*z])) ≫ mat !![ι*star z,0]+
        mat (nPairing z a w) ≫ mat (nAlpha0 ι a w')=(formData R).adj _ _ (𝟙 (mobj R 2))
      rw [(formData R).adj_id,mat_comp,mat_comp]
      change mat (-((!![1,0])ᴴ*!![ι*z])) ≫ mat !![ι*star z,0]+
        mat (nPairing z a w*nAlpha0 ι a w')=𝟙 (mobj R 2)
      rw [mat_comp,← mat_one]
      exact congrArg mat m2
    · change (nStruct z ι a w hz hι ha hwd).relativeComponent (formData R) 1 ≫ g.f 1=𝟙 _
      rw [e1]
      refine (one_term _ _ _ _ g1).trans ?_
      change dkh !![ι] ≫ khd !![-ι]=𝟙 _
      apply Karoubi.hom_ext
      change mat !![ι] ≫ mat !![-ι]=(formData R).adj _ _ (𝟙 (mobj R 1))
      rw [(formData R).adj_id,mat_comp,m1,mat_one]
  · refine { hom := nCorrection z ι a w, zero := ?_, comm := ?_ }
    · intro i j hij
      rcases i with (_|b)|(_|b) <;> rcases j with (_|c)|(_|c) <;>
        first | rfl | exact absurd rfl hij
    intro i
    by_cases hi : i=1 ∨ i=0 ∨ i = -1
    swap
    · apply homotopyCofiber.ext_from_X (nInclusion z) (i-1) i (show (ComplexShape.down ℤ).Rel i (i-1) by
        change i-1+1=i; omega)
      · exact IsZero.eq_of_src (lineObj_isZero (by omega) (by omega)) _ _
      · exact IsZero.eq_of_src (lineObj_isZero (by omega) (by omega)) _ _
    rcases hi with rfl|rfl|rfl
    · rw [dNext_eq (nCorrection z ι a w) (show (ComplexShape.down ℤ).Rel 1 0 by simp),
        prevD_eq (nCorrection z ι a w) (show (ComplexShape.down ℤ).Rel 2 1 by simp)]
      have h1 : nCorrection z ι a w 0 1=0 := rfl
      have h2 : nCorrection z ι a w 1 2=0 := rfl
      rw [h1,h2]
      refine zero_both _ _ _ _ ?_
      apply homotopyCofiber.ext_from_X (nInclusion z) 0 1 (by simp)
      · change homotopyCofiber.inlX (nInclusion z) 0 1 (by simp) ≫ 𝟙 _=
          homotopyCofiber.inlX (nInclusion z) 0 1 (by simp) ≫ g.f 1 ≫ e.f 1
        rw [Category.comp_id,← Category.assoc,g1]
        change _=khd !![-ι] ≫ (nStruct z ι a w hz hι ha hwd).relativeComponent (formData R) 1
        rw [e1]
        exact retract_factor _ _ _ u1
      · exact IsZero.eq_of_src (kar_isZero (R:=R)) _ _
    · rw [dNext_eq (nCorrection z ι a w) (show (ComplexShape.down ℤ).Rel 0 (-1) by simp),
        prevD_eq (nCorrection z ι a w) (show (ComplexShape.down ℤ).Rel 1 0 by simp)]
      have h1 : nCorrection z ι a w (-1) 0=
          homotopyCofiber.sndX (nInclusion z) (-1) ≫ kh (nQR z ι a w) ≫ homotopyCofiber.inrX (nInclusion z) 0 := rfl
      have h2 : nCorrection z ι a w 0 1=0 := rfl
      rw [h1,h2]
      refine zero_second _ _ _ _ ?_
      have hs : homotopyCofiber.inrX (nInclusion z) (-1) ≫ homotopyCofiber.sndX (nInclusion z) (-1)=𝟙 _ :=
        homotopyCofiber.inrX_sndX _ _
      apply homotopyCofiber.ext_from_X (nInclusion z) (-1) 0 (by simp)
      · have hd : homotopyCofiber.inlX (nInclusion z) (-1) 0 (by simp) ≫ (homotopyCofiber (nInclusion z)).d 0 (-1)=
            (nInclusion z).f (-1) ≫ homotopyCofiber.inrX (nInclusion z) (-1) := by
          change homotopyCofiber.inlX (nInclusion z) (-1) 0 (by simp) ≫ homotopyCofiber.d (nInclusion z) 0 (-1)=_
          rw [homotopyCofiber.inlX_d (nInclusion z) 0 (-1) (-2) (by simp) (by simp)]
          exact neg_zero_term _ _
        have v1 : (khd !![ι*star z,0] : kar R 1 ⟶ projectiveDualObj (formData R) (kar R 2)) ≫
            (-(projectiveAdjoint (formData R) (kh !![1,0]) ≫ dkh !![ι*z]))=𝟙 (kar R 1) := by
          apply Karoubi.hom_ext
          change mat !![ι*star z,0] ≫ (-(mat ((!![1,0])ᴴ) ≫ mat !![ι*z]))=𝟙 (mobj R 1)
          rw [mat_comp]
          change mat !![ι*star z,0] ≫ mat (-((!![1,0])ᴴ*!![ι*z]))=_
          rw [mat_comp,m4,mat_one]
        have v2 : (kh !![1] : kar R 1 ⟶ kar R 1) ≫ kh (nQR z ι a w)+
            (khd !![ι*star z,0] : kar R 1 ⟶ projectiveDualObj (formData R) (kar R 2)) ≫
              dkh (nPairing z a w)=0 := by
          apply Karoubi.hom_ext
          change mat !![1] ≫ mat (nQR z ι a w)+mat !![ι*star z,0] ≫ mat (nPairing z a w)=0
          rw [mat_comp,mat_comp]
          exact congrArg mat m3
        exact left_step _ _ _ _ _ _ _ _ _ _ _ _ hd hs gx e0 v1 v2
      · have hd : homotopyCofiber.inrX (nInclusion z) 0 ≫ (homotopyCofiber (nInclusion z)).d 0 (-1)=
            (nChain z).d 0 (-1) ≫ homotopyCofiber.inrX (nInclusion z) (-1) :=
          homotopyCofiber.inrX_d (nInclusion z) 0 (-1)
        have v1 : (khd (nAlpha0 ι a w') : kar R 2 ⟶ projectiveDualObj (formData R) (kar R 2)) ≫
            (-(projectiveAdjoint (formData R) (kh !![1,0]) ≫ dkh !![ι*z]))=0 := by
          apply Karoubi.hom_ext
          change mat (nAlpha0 ι a w') ≫ (-(mat ((!![1,0])ᴴ) ≫ mat !![ι*z]))=0
          rw [mat_comp]
          change mat (nAlpha0 ι a w') ≫ mat (-((!![1,0])ᴴ*!![ι*z]))=_
          rw [mat_comp,m5]
          rfl
        have v2 : (kh !![1+z; 1] : kar R 2 ⟶ kar R 1) ≫ kh (nQR z ι a w)+
            (khd (nAlpha0 ι a w') : kar R 2 ⟶ projectiveDualObj (formData R) (kar R 2)) ≫
              dkh (nPairing z a w)=𝟙 (kar R 2) := by
          apply Karoubi.hom_ext
          change mat !![1+z; 1] ≫ mat (nQR z ι a w)+
            mat (nAlpha0 ι a w') ≫ mat (nPairing z a w)=𝟙 (mobj R 2)
          rw [mat_comp,mat_comp,← mat_one]
          exact congrArg mat m6
        exact right_step _ _ _ _ _ _ _ _ _ _ _ _ hd hs gy e0 v1 v2
    · rw [dNext_eq (nCorrection z ι a w) (show (ComplexShape.down ℤ).Rel (-1) (-2) by simp),
        prevD_eq (nCorrection z ι a w) (show (ComplexShape.down ℤ).Rel 0 (-1) by simp)]
      have h1 : nCorrection z ι a w (-2) (-1)=0 := rfl
      have h2 : nCorrection z ι a w (-1) 0=
          homotopyCofiber.sndX (nInclusion z) (-1) ≫ kh (nQR z ι a w) ≫ homotopyCofiber.inrX (nInclusion z) 0 := rfl
      have h3 : g.f (-1)=0 := IsZero.eq_of_tgt (dual_kar_isZero (R:=R)) _ _
      rw [h1,h2]
      refine bottom_step _ _ _ _ _ h3 ?_
      apply homotopyCofiber.ext_from_X (nInclusion z) (-2) (-1) (by simp)
      · exact IsZero.eq_of_src (kar_isZero (R:=R)) _ _
      have hd : homotopyCofiber.inrX (nInclusion z) 0 ≫ (homotopyCofiber (nInclusion z)).d 0 (-1)=
          (nChain z).d 0 (-1) ≫ homotopyCofiber.inrX (nInclusion z) (-1) :=
        homotopyCofiber.inrX_d (nInclusion z) 0 (-1)
      have hs : homotopyCofiber.inrX (nInclusion z) (-1) ≫ homotopyCofiber.sndX (nInclusion z) (-1)=𝟙 _ :=
        homotopyCofiber.inrX_sndX _ _
      have v2 : (kh (nQR z ι a w) : kar R 1 ⟶ kar R 2) ≫ kh !![1+z; 1]=𝟙 (kar R 1) := by
        apply Karoubi.hom_ext
        change mat (nQR z ι a w) ≫ mat !![1+z; 1]=𝟙 (mobj R 1)
        rw [mat_comp,m7,mat_one]
      change homotopyCofiber.inrX (nInclusion z) (-1) ≫ 𝟙 _=_
      rw [Category.comp_id]
      exact split_bottom _ _ _ _ _ _ hs hd v2

omit [StarRing R] in
theorem nInclusion_split (i : ℤ) : IsSplitMono ((nInclusion z).f i) := by
  by_cases hi : i=0 ∨ i = -1
  swap
  · exact IsSplitMono.mk' ⟨0,(lineObj_isZero (R:=R) (m:=1) (n:=1) (by omega) (by omega)).eq_of_src _ _⟩
  rcases hi with rfl|rfl
  · change IsSplitMono (kh !![1,0] : kar R 1 ⟶ kar R 2)
    refine IsSplitMono.mk' ⟨kh !![1; 0],?_⟩
    apply Karoubi.hom_ext
    change mat !![1,0] ≫ mat !![1; 0]=𝟙 (mobj R 1)
    rw [mat_comp,← mat_one]
    refine congrArg mat ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  · change IsSplitMono (kh !![1] : kar R 1 ⟶ kar R 1)
    refine IsSplitMono.mk' ⟨kh !![1],?_⟩
    apply Karoubi.hom_ext
    change mat !![1] ≫ mat !![1]=𝟙 (mobj R 1)
    rw [mat_comp,← mat_one]
    refine congrArg mat ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]

def coneEdge : EdgePairData (formData R) (k:=1) (aForm z ι hz hι hι2) (zeroForm R) :=
  EdgePairData.ofNullPair (formData R) _ _ (zeroChain_isZero) (nChain z) (lineChain_bounded _)
    (nInclusion z) (nInclusion_split z) (nStruct z ι a w hz hι ha hwd) rfl
    (nEquiv z ι a w w' hz hι hι2 ha hwd hw) (fun _ => rfl)

open scoped Simplicial in
def coneEdgeAd : (formData R).ProjectiveAd 1 ⦋1⦌ₛ :=
  projectiveAdOfEdgePair (formData R) _ _ (coneEdge z ι a w w' hz hι hι2 ha hwd hw)

end Data

end Novikov.ConePair
