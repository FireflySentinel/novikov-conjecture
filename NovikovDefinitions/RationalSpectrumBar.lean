module

public import Mathlib

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicTopology HomologicalComplex CategoryTheory.Preadditive
open scoped Classical DirectSum Simplicial

namespace Novikov

universe u v

section BarIndex

variable {C : Type u} [Category.{u} C]

abbrev SpectrumBarIndex (Δ : SimplexCategoryᵒᵖ) := ComposableArrows C Δ.unop.len

end BarIndex

def spectrumBarFirstArrow {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ) :
    (0 : Fin (Δ.unop.len+1)) ⟶ (SimplexCategory.toCat.map f.unop).toFunctor.obj (0 : Fin (Γ.unop.len+1)) :=
  homOfLE (Fin.zero_le _)

instance rationalSpectrumTotalComplexShape :
    TotalComplexShape (ComplexShape.down ℕ) (ComplexShape.down ℤ) (ComplexShape.down ℤ) where
  π x := (x.1 : ℤ) + x.2
  ε₁ _ := 1
  ε₂ x := (-1 : ℤˣ) ^ x.1
  rel₁ h q := by
    change _ + 1 = _ at h
    change _ + 1 = _
    omega
  rel₂ p _ _ h := by
    change _ + 1 = _ at h
    change _ + 1 = _
    omega
  ε₂_ε₁ h₁ _ := by
    change _ + 1 = _ at h₁
    subst_vars
    simp [pow_succ]

section RationalSpectrumTotalAugmentation

open CategoryTheory.Limits CategoryTheory.Preadditive

variable (K : HomologicalComplex₂ (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℤ))
    {X : ChainComplex (ModuleCat.{u} ℚ) ℤ} (a : K.X 0 ⟶ X)

def rationalTotalAugmentationComponent (n : ℤ) (p : ℕ) (q : ℤ)
    (h : (p : ℤ) + q = n) : (K.X p).X q ⟶ X.X n :=
  match p with
  | 0 => a.f q ≫ eqToHom (congrArg X.X (by simpa using h))
  | _+1 => 0

def rationalTotalAugmentationDegree (n : ℤ) :
    (K.total (ComplexShape.down ℤ)).X n ⟶ X.X n :=
  K.totalDesc (fun p q h => rationalTotalAugmentationComponent K a n p q h)

set_option backward.isDefEq.respectTransparency false in
def rationalTotalAugmentation (ha : K.d 1 0 ≫ a = 0) :
    K.total (ComplexShape.down ℤ) ⟶ X where
  f := rationalTotalAugmentationDegree K a
  comm' n m hn := by
    have component_zero (q : ℤ) :
        rationalTotalAugmentationComponent K a q 0 q (by simp) = a.f q := by
      simp [rationalTotalAugmentationComponent]
    have component_succ (n q : ℤ) (p : ℕ) (h : ((p+1 : ℕ) : ℤ) + q = n) :
        rationalTotalAugmentationComponent K a n (p+1) q h = 0 := rfl
    have degree_ι (n : ℤ) (p : ℕ) (q : ℤ) (h : (p : ℤ) + q = n) :
        K.ιTotal (ComplexShape.down ℤ) p q n h ≫ rationalTotalAugmentationDegree K a n =
          rationalTotalAugmentationComponent K a n p q h :=
      K.ι_totalDesc _ p q h
    have degree_ι_assoc (n : ℤ) (p : ℕ) (q : ℤ) (h : (p : ℤ) + q = n)
        {Y : ModuleCat.{u} ℚ} (f : X.X n ⟶ Y) :
        K.ιTotal (ComplexShape.down ℤ) p q n h ≫ rationalTotalAugmentationDegree K a n ≫ f =
          rationalTotalAugmentationComponent K a n p q h ≫ f := by
      rw [← Category.assoc, degree_ι]
    change m+1=n at hn
    subst n
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    change (p : ℤ) + q = m+1 at h
    simp only [HomologicalComplex₂.total_d,Preadditive.add_comp,
      Preadditive.comp_add,HomologicalComplex₂.ι_D₁_assoc,
      HomologicalComplex₂.ι_D₂_assoc,degree_ι_assoc]
    cases p with
    | zero =>
      have hq : q=m+1 := by omega
      subst q
      rw [K.d₁_eq_zero (ComplexShape.down ℤ) 0 (m+1) m (by decide),
        K.d₂_eq (ComplexShape.down ℤ) 0 (show (ComplexShape.down ℤ).Rel (m+1) m from rfl)
          m (by change (0:ℤ)+m=m; simp)]
      rw [zero_comp,zero_add,component_zero]
      have hε : ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℤ)
          (ComplexShape.down ℤ) (0,m+1) = 1 := rfl
      rw [hε,one_smul,Category.assoc,degree_ι,
        component_zero]
      exact a.comm (m+1) m
    | succ p =>
      have h₁ : (ComplexShape.down ℕ).Rel (p+1) p := rfl
      have h₂ : (ComplexShape.down ℤ).Rel q (q-1) := by
        change q-1+1=q
        omega
      rw [K.d₁_eq (ComplexShape.down ℤ) h₁ q m (by change (p:ℤ)+q=m; omega),
        K.d₂_eq (ComplexShape.down ℤ) (p+1) h₂ m (by change ((p+1:ℕ):ℤ)+(q-1)=m; omega)]
      have hε : ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℤ)
          (ComplexShape.down ℤ) (p+1,q) = 1 := rfl
      rw [hε,one_smul]
      simp only [Linear.units_smul_comp,Category.assoc,degree_ι,
        component_succ,comp_zero,smul_zero,add_zero,zero_comp]
      cases p with
      | zero =>
        have hq : q=m := by omega
        subst q
        rw [component_zero]
        exact (congrArg (fun f : K.X 1 ⟶ X => f.f m) ha).symm
      | succ p =>
        simp only [component_succ, comp_zero]

end RationalSpectrumTotalAugmentation

section RationalSpectrumChainDiagram

open CategoryTheory.Limits

variable {C : Type u} [Category.{u} C]
    (F : C ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)

abbrev rationalSpectrumBarLevel (Δ : SimplexCategoryᵒᵖ) :
    ChainComplex (ModuleCat.{max u v} ℚ) ℤ :=
  ∐ fun x : SpectrumBarIndex (C:=C) Δ => F.obj (x.obj 0)

def rationalSpectrumBarSimplicialMap {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ) :
    rationalSpectrumBarLevel F Δ ⟶ rationalSpectrumBarLevel F Γ :=
  Sigma.desc fun x =>
    F.map (x.map (spectrumBarFirstArrow f)) ≫
      Sigma.ι (fun x : SpectrumBarIndex (C:=C) Γ => F.obj (x.obj 0))
        (x.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor)

set_option backward.isDefEq.respectTransparency false in
abbrev rationalSpectrumBarSimplicial :
    SimplicialObject (ChainComplex (ModuleCat.{max u v} ℚ) ℤ) where
  obj := rationalSpectrumBarLevel F
  map := rationalSpectrumBarSimplicialMap F
  map_id Δ := by
    apply Sigma.hom_ext
    intro x
    rw [Category.comp_id]
    erw [rationalSpectrumBarSimplicialMap, Sigma.ι_comp_desc]
    change F.map (x.map (𝟙 (0 : Fin (Δ.unop.len+1)))) ≫
      Sigma.ι (fun x : SpectrumBarIndex (C:=C) Δ => F.obj (x.obj 0)) x = _
    rw [x.map_id,F.map_id,Category.id_comp]
  map_comp {Δ Γ Λ} f g := by
    apply Sigma.hom_ext
    intro x
    erw [rationalSpectrumBarSimplicialMap, Sigma.ι_comp_desc]
    rw [←Category.assoc]
    erw [rationalSpectrumBarSimplicialMap, Sigma.ι_comp_desc]
    rw [Category.assoc]
    erw [rationalSpectrumBarSimplicialMap, Sigma.ι_comp_desc]
    let a : Fin (Γ.unop.len+1) ⥤ Fin (Δ.unop.len+1) :=
      (SimplexCategory.toCat.map f.unop).toFunctor
    let h₁ := spectrumBarFirstArrow f
    let h₂ := a.map (spectrumBarFirstArrow g)
    have hh : spectrumBarFirstArrow (f≫g) = h₁ ≫ h₂ := Subsingleton.elim _ _
    change F.map (x.map (spectrumBarFirstArrow (f≫g))) ≫
        Sigma.ι (fun y : SpectrumBarIndex (C:=C) Λ => F.obj (y.obj 0))
          (x.whiskerLeft (SimplexCategory.toCat.map (f≫g).unop).toFunctor) =
      F.map (x.map h₁) ≫ F.map (x.map h₂) ≫
        Sigma.ι (fun y : SpectrumBarIndex (C:=C) Λ => F.obj (y.obj 0))
          ((x.whiskerLeft a).whiskerLeft (SimplexCategory.toCat.map g.unop).toFunctor)
    rw [hh,x.map_comp,F.map_comp,Category.assoc]
    rfl

abbrev rationalSpectrumBarBicomplex :
    HomologicalComplex₂ (ModuleCat.{max u v} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℤ) :=
  (alternatingFaceMapComplex _).obj (rationalSpectrumBarSimplicial F)

variable {D : Type u} [Category.{u} D] (E : D ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)
    (J : C ⥤ D) (η : F ⟶ J ⋙ E)

def rationalSpectrumBarTransformLevel (Δ : SimplexCategoryᵒᵖ) :
    rationalSpectrumBarLevel F Δ ⟶ rationalSpectrumBarLevel E Δ :=
  Sigma.desc fun x => η.app (x.obj 0) ≫
    Sigma.ι (fun x : SpectrumBarIndex (C:=D) Δ => E.obj (x.obj 0)) (x ⋙ J)

set_option backward.isDefEq.respectTransparency false in
def rationalSpectrumBarTransform : rationalSpectrumBarSimplicial F ⟶ rationalSpectrumBarSimplicial E where
  app Δ := rationalSpectrumBarTransformLevel F E J η Δ
  naturality Δ Γ f := by
    have simplicialMap_ι {A : Type u} [Category.{u} A]
        (P : A ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ) {Δ Γ : SimplexCategoryᵒᵖ}
        (g : Δ ⟶ Γ) (x : SpectrumBarIndex (C:=A) Δ) :
        Sigma.ι (fun x : SpectrumBarIndex (C:=A) Δ => P.obj (x.obj 0)) x ≫
            rationalSpectrumBarSimplicialMap P g =
          P.map (x.map (spectrumBarFirstArrow g)) ≫
            Sigma.ι (fun x : SpectrumBarIndex (C:=A) Γ => P.obj (x.obj 0))
              (x.whiskerLeft (SimplexCategory.toCat.map g.unop).toFunctor) :=
      Sigma.ι_comp_desc _ _
    have transformLevel_ι (Δ : SimplexCategoryᵒᵖ) (x : SpectrumBarIndex (C:=C) Δ) :
        Sigma.ι (fun x : SpectrumBarIndex (C:=C) Δ => F.obj (x.obj 0)) x ≫
            rationalSpectrumBarTransformLevel F E J η Δ =
          η.app (x.obj 0) ≫
            Sigma.ι (fun x : SpectrumBarIndex (C:=D) Δ => E.obj (x.obj 0)) (x ⋙ J) :=
      Sigma.ι_comp_desc _ _
    apply Sigma.hom_ext
    intro x
    change _ ≫ (rationalSpectrumBarSimplicialMap F f ≫ rationalSpectrumBarTransformLevel F E J η Γ) =
      _ ≫ (rationalSpectrumBarTransformLevel F E J η Δ ≫ rationalSpectrumBarSimplicialMap E f)
    rw [←Category.assoc,←Category.assoc]
    erw [simplicialMap_ι,transformLevel_ι]
    rw [Category.assoc,Category.assoc]
    erw [transformLevel_ι,simplicialMap_ι]
    let y := x.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor
    change (F.map (x.map (spectrumBarFirstArrow f)) ≫ η.app (y.obj 0)) ≫
      Sigma.ι (fun z : SpectrumBarIndex (C:=D) Γ => E.obj (z.obj 0)) (y ⋙ J) =
      (η.app (x.obj 0) ≫ E.map (J.map (x.map (spectrumBarFirstArrow f)))) ≫
      Sigma.ι (fun z : SpectrumBarIndex (C:=D) Γ => E.obj (z.obj 0)) (y ⋙ J)
    exact congrArg (fun a => a ≫ Sigma.ι (fun z : SpectrumBarIndex (C:=D) Γ => E.obj (z.obj 0)) (y ⋙ J))
      (η.naturality (x.map (spectrumBarFirstArrow f)))

def rationalSpectrumBarBicomplexMap : rationalSpectrumBarBicomplex F ⟶ rationalSpectrumBarBicomplex E :=
  (alternatingFaceMapComplex _).map (rationalSpectrumBarTransform F E J η)

def rationalSpectrumBarTotal : ChainComplex (ModuleCat.{max u v} ℚ) ℤ :=
  (rationalSpectrumBarBicomplex F).total (ComplexShape.down ℤ)

def rationalSpectrumBarTotalMap : rationalSpectrumBarTotal F ⟶ rationalSpectrumBarTotal E :=
  HomologicalComplex₂.total.map (rationalSpectrumBarBicomplexMap F E J η) (ComplexShape.down ℤ)

variable {X : ChainComplex (ModuleCat.{max u v} ℚ) ℤ}
    (c : F ⟶ (Functor.const C).obj X)

def rationalSpectrumBarAugmentLevel (Δ : SimplexCategoryᵒᵖ) :
    rationalSpectrumBarLevel F Δ ⟶ X :=
  Sigma.desc fun x => c.app (x.obj 0)

set_option backward.isDefEq.respectTransparency false in
private def rationalSpectrumBarAugmentationInput :
    {a : (rationalSpectrumBarBicomplex F).X 0 ⟶ X //
      (rationalSpectrumBarBicomplex F).d 1 0 ≫ a = 0} :=
  ⟨rationalSpectrumBarAugmentLevel F c (op ⦋0⦌), by
    have rationalSpectrumBarAugmentLevel_natural {Δ Γ : SimplexCategoryᵒᵖ} (f : Δ ⟶ Γ) :
        rationalSpectrumBarSimplicialMap F f ≫ rationalSpectrumBarAugmentLevel F c Γ =
          rationalSpectrumBarAugmentLevel F c Δ := by
      apply Sigma.hom_ext
      intro x
      rw [←Category.assoc]
      erw [rationalSpectrumBarSimplicialMap, Sigma.ι_comp_desc]
      rw [Category.assoc]
      simp only [rationalSpectrumBarAugmentLevel, Sigma.ι_comp_desc]
      have h := c.naturality (x.map (spectrumBarFirstArrow f))
      change F.map (x.map (spectrumBarFirstArrow f)) ≫
          c.app ((x.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor).obj 0) =
        c.app (x.obj 0) ≫ 𝟙 X at h
      exact h.trans (Category.comp_id _)
    rw [alternatingFaceMapComplex_obj_d,AlternatingFaceMapComplex.objD]
    change (∑ i : Fin 2, (-1:ℤ)^(i:ℕ) •
      rationalSpectrumBarSimplicialMap F (SimplexCategory.δ i).op) ≫
        rationalSpectrumBarAugmentLevel F c (op ⦋0⦌) = 0
    rw [sum_comp,Fin.sum_univ_two,zsmul_comp,zsmul_comp,
      rationalSpectrumBarAugmentLevel_natural,rationalSpectrumBarAugmentLevel_natural]
    simp⟩

def rationalSpectrumBarOuterAugmentation :
    rationalSpectrumBarBicomplex F ⟶
      (ChainComplex.single₀ (ChainComplex (ModuleCat.{max u v} ℚ) ℤ)).obj X :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨rationalSpectrumBarAugmentLevel F c (op ⦋0⦌), by
      exact (rationalSpectrumBarAugmentationInput F c).property⟩

def rationalSpectrumBarAugmentation : rationalSpectrumBarTotal F ⟶ X :=
  rationalTotalAugmentation (rationalSpectrumBarBicomplex F)
    (rationalSpectrumBarAugmentLevel F c (op ⦋0⦌))
    (by exact (rationalSpectrumBarAugmentationInput F c).property)

end RationalSpectrumChainDiagram

end Novikov
