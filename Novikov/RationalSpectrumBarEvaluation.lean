module

public import Novikov.RelativeSpectrumAssembly
public import Novikov.RationalChainCoproduct
public import Novikov.RationalBarVerticalHomology
public import Novikov.RationalSpectrumBarExact
public import Novikov.RationalSpectrumHorizontalHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex Opposite
open scoped Classical Simplicial DirectSum

namespace Novikov

universe u v w

variable {C : Type u} [Category.{u} C]
    (F : C ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)

abbrev rationalChainEvaluation (q : ℤ) :=
  HomologicalComplex.eval (ModuleCat.{w} ℚ) (ComplexShape.down ℤ) q

abbrev spectrumBarEvaluatedDiagram (q : ℤ) := F ⋙ rationalChainEvaluation.{max u v} q

def spectrumBarEvalLevelIso (q : ℤ) (Δ : SimplexCategoryᵒᵖ) :
    ModuleCat.of ℚ (ModuleBarSpace (spectrumBarEvaluatedDiagram F q) Δ) ≅
      (rationalSpectrumBarLevel F Δ).X q :=
  (rationalChainEvaluation.{max u v} q).mapIso
    (rationalChainSumIso (fun x : ModuleBarIndex (C:=C) Δ => F.obj (x.obj 0))).symm

@[reassoc]
theorem spectrumBarEvalLevelIso_lof (q : ℤ) (Δ : SimplexCategoryᵒᵖ)
    (x : ModuleBarIndex (C:=C) Δ) :
    ModuleCat.ofHom (DirectSum.lof ℚ (ModuleBarIndex (C:=C) Δ)
      (ModuleBarSummand (spectrumBarEvaluatedDiagram F q) Δ) x) ≫
      (spectrumBarEvalLevelIso F q Δ).hom =
    (Sigma.ι (fun y : SpectrumBarIndex (C:=C) Δ => F.obj (y.obj 0)) x).f q := by
  let d := rationalChainSumIso (fun y : ModuleBarIndex (C:=C) Δ => F.obj (y.obj 0))
  have h : rationalChainSumInclusion (fun y : ModuleBarIndex (C:=C) Δ => F.obj (y.obj 0)) x ≫ d.inv =
      Sigma.ι (fun y : SpectrumBarIndex (C:=C) Δ => F.obj (y.obj 0)) x := by
    rw [← rationalChainSumIso_incl, Category.assoc, d.hom_inv_id, Category.comp_id]
  exact congrArg (fun f => f.f q) h

theorem spectrumBarEvalLevelIso_lof_apply (q : ℤ) (Δ : SimplexCategoryᵒᵖ)
    (x : ModuleBarIndex (C:=C) Δ) (a : (F.obj (x.obj 0)).X q) :
    (spectrumBarEvalLevelIso F q Δ).hom (DirectSum.lof ℚ _ _ x a) =
      (Sigma.ι (fun y : SpectrumBarIndex (C:=C) Δ => F.obj (y.obj 0)) x).f q a :=
  ConcreteCategory.congr_hom (spectrumBarEvalLevelIso_lof F q Δ x) a

set_option backward.isDefEq.respectTransparency false in
def spectrumBarEvalSimplicialIso (q : ℤ) :
    simplicialModuleBar (spectrumBarEvaluatedDiagram F q) ≅
      rationalSpectrumBarSimplicial F ⋙ rationalChainEvaluation.{max u v} q :=
  NatIso.ofComponents (spectrumBarEvalLevelIso F q) (by
    intro Δ Γ f
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro x
    apply LinearMap.ext
    intro y
    have hx := congrArg (fun a => a.f q) (rationalSpectrumBarSimplicialMap_ι F f x)
    have h := ConcreteCategory.congr_hom hx y
    change (spectrumBarEvalLevelIso F q Γ).hom
        (moduleBarMap (spectrumBarEvaluatedDiagram F q) f (DirectSum.lof ℚ _ _ x y)) =
      (rationalSpectrumBarSimplicialMap F f).f q
        ((spectrumBarEvalLevelIso F q Δ).hom (DirectSum.lof ℚ _ _ x y))
    rw [moduleBarMap_lof, spectrumBarEvalLevelIso_lof_apply, spectrumBarEvalLevelIso_lof_apply]
    exact h.symm)

def spectrumBarEvalChainIso (q : ℤ) :
    moduleBarComplex (spectrumBarEvaluatedDiagram F q) ≅
      ((rationalChainEvaluation.{max u v} q).mapHomologicalComplex (.down ℕ)).obj
        (rationalSpectrumBarBicomplex F) :=
  (alternatingFaceMapComplex _).mapIso (spectrumBarEvalSimplicialIso F q) ≪≫
    (alternatingFaceMapComplexCompMapHomologicalComplexIso (rationalChainEvaluation.{max u v} q)).symm.app
      (rationalSpectrumBarSimplicial F)

theorem spectrumBarLevel_d_eq_zero
    (hF : ∀ c n m, (F.obj c).d n m = 0) (Δ : SimplexCategoryᵒᵖ) (n m : ℤ) :
    (rationalSpectrumBarLevel F Δ).d n m = 0 := by
  let d := rationalChainSumIso (fun x : ModuleBarIndex (C:=C) Δ => F.obj (x.obj 0))
  have h₀ : (rationalChainSum (fun x : ModuleBarIndex (C:=C) Δ => F.obj (x.obj 0))).d n m = 0 := by
    apply ModuleCat.hom_ext
    change DirectSum.lmap (fun i : ModuleBarIndex (C:=C) Δ => ((F.obj (i.obj 0)).d n m).hom) = 0
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    change DirectSum.lmap (fun i : ModuleBarIndex (C:=C) Δ => ((F.obj (i.obj 0)).d n m).hom)
      (DirectSum.lof ℚ _ _ i x) = 0
    rw [DirectSum.lmap_lof]
    change DirectSum.lof ℚ (ModuleBarIndex (C:=C) Δ) (fun j => ↑((F.obj (j.obj 0)).X m))
      i ((F.obj (i.obj 0)).d n m x) = 0
    rw [hF]
    exact map_zero _
  have hd := d.hom.comm n m
  rw [h₀, comp_zero] at hd
  have : IsIso (d.hom.f m) := inferInstance
  apply (cancel_mono (d.hom.f m)).mp
  rw [← hd, zero_comp]

variable {D : Type u} [Category.{u} D]
    (E : D ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)
    (J : C ⥤ D) (η : F ⟶ J ⋙ E)

abbrev spectrumBarEvaluatedTransform (q : ℤ) :
    spectrumBarEvaluatedDiagram F q ⟶ J ⋙ spectrumBarEvaluatedDiagram E q :=
  Functor.whiskerRight η (rationalChainEvaluation.{max u v} q)

def spectrumBarEvaluatedChainMap (q : ℤ) :
    moduleBarComplex (spectrumBarEvaluatedDiagram F q) ⟶
      moduleBarComplex (spectrumBarEvaluatedDiagram E q) :=
  (alternatingFaceMapComplex _).map
    (moduleBarTransform (spectrumBarEvaluatedDiagram F q) (spectrumBarEvaluatedDiagram E q)
      J (spectrumBarEvaluatedTransform F E J η q))

set_option backward.isDefEq.respectTransparency false in
theorem spectrumBarEvalChainIso_natural (q : ℤ) :
    spectrumBarEvaluatedChainMap F E J η q ≫ (spectrumBarEvalChainIso E q).hom =
      (spectrumBarEvalChainIso F q).hom ≫
        ((rationalChainEvaluation.{max u v} q).mapHomologicalComplex (.down ℕ)).map
          (rationalSpectrumBarBicomplexMap F E J η) := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro x
  apply LinearMap.ext
  intro y
  let Δ := op ⦋p⦌
  change (spectrumBarEvalLevelIso E q Δ).hom
      (moduleBarTransformLinear (spectrumBarEvaluatedDiagram F q) (spectrumBarEvaluatedDiagram E q)
        J (spectrumBarEvaluatedTransform F E J η q) Δ (DirectSum.lof ℚ _ _ x y)) =
    (rationalSpectrumBarTransformLevel F E J η Δ).f q
      ((spectrumBarEvalLevelIso F q Δ).hom (DirectSum.lof ℚ _ _ x y))
  rw [moduleBarTransformLinear_lof, spectrumBarEvalLevelIso_lof_apply, spectrumBarEvalLevelIso_lof_apply]
  exact (ConcreteCategory.congr_hom
    (congrArg (fun a => a.f q) (rationalSpectrumBarTransformLevel_ι F E J η Δ x)) y).symm

theorem spectrumBarBicomplex_d_eq_zero
    (hF : ∀ c n m, (F.obj c).d n m = 0) (p : ℕ) (n m : ℤ) :
    ((rationalSpectrumBarBicomplex F).X p).d n m = 0 :=
  spectrumBarLevel_d_eq_zero F hF (op ⦋p⦌) n m

section HorizontalRows

open RationalSpectrumBicomplex

variable (K : HomologicalComplex₂ (ModuleCat.{w} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℤ))

abbrev spectrumEvaluatedBicomplex (q : ℤ) :=
  ((rationalChainEvaluation.{w} q).mapHomologicalComplex (.down ℕ)).obj K

def columnHorizontalShortIso (n : ℤ) (p : ℕ) :
    (columnBicomplex K).horizontalShortComplex n p ≅
      (spectrumEvaluatedBicomplex K (n-(p:ℤ))).sc' (p+1) p (p-1) := by
  let q := n-(p:ℤ)
  have e₁ : (n+1)-((p+1:ℕ):ℤ)=q := by dsimp [q]; omega
  have e₃ : horizontalOutDegree n p - ((p-1:ℕ):ℤ)=q := by
    cases p with
    | zero => rfl
    | succ p => simp only [horizontalOutDegree, Nat.succ_sub_one, q, Nat.cast_succ]; omega
  refine CategoryTheory.ShortComplex.isoMk
      (eqToIso (congrArg ((K.X (p+1)).X) e₁)) (Iso.refl _)
      (eqToIso (congrArg ((K.X (p-1)).X) e₃)) ?_ ?_
  · change eqToHom (congrArg ((K.X (p+1)).X) e₁) ≫ (K.d (p+1) p).f q =
        ModuleCat.ofHom ((columnBicomplex K).h (n+1) n p) ≫ 𝟙 _
    exact (columnH_eval K p (n+1) n q (by omega) e₁ rfl).symm
  · cases p with
    | zero =>
      change 𝟙 ((K.X 0).X q) ≫ (K.d 0 0).f q =
        (0 : (K.X 0).X q ⟶ (K.X 0).X q) ≫ 𝟙 ((K.X 0).X q)
      rw [K.shape 0 0 (by decide), HomologicalComplex.zero_f, Category.id_comp, Category.comp_id]
    | succ p =>
      change 𝟙 _ ≫ (K.d (p+1) p).f q =
        ModuleCat.ofHom ((columnBicomplex K).h n (n-1) p) ≫
          eqToHom (congrArg ((K.X p).X) e₃)
      rw [Category.id_comp]
      exact (columnH_eval K p n (n-1) q rfl rfl e₃).symm

def columnHorizontalRowHomologyEquiv (n : ℤ) (p : ℕ) :
    (columnBicomplex K).HorizontalRowHomology n p ≃ₗ[ℚ]
      (spectrumEvaluatedBicomplex K (n-(p:ℤ))).homology p :=
  ((columnBicomplex K).horizontalShortComplexHomologyEquiv n p).trans
    ((((CategoryTheory.ShortComplex.homologyFunctor (ModuleCat.{w} ℚ)).mapIso
      (columnHorizontalShortIso K n p)).toLinearEquiv).trans
      (((spectrumEvaluatedBicomplex K (n-(p:ℤ))).homologyIsoSc' (p+1) p (p-1)
        (by simp) (by cases p <;> simp)).symm.toLinearEquiv))

def spectrumBarZeroHomologyEquiv
    (hF : ∀ c n m, (F.obj c).d n m = 0) (n : ℤ) :
    (rationalSpectrumBarTotal F).homology n ≃ₗ[ℚ]
      ⨁ p : ℕ, (moduleBarComplex (spectrumBarEvaluatedDiagram F (n-(p:ℤ)))).homology p :=
  (((homologyFunctor _ _ n).mapIso (columnTotalIso (rationalSpectrumBarBicomplex F))).toLinearEquiv).trans
    (((columnBicomplex (rationalSpectrumBarBicomplex F)).horizontalTotalHomologyEquiv
      (columnV_eq_zero _ (spectrumBarBicomplex_d_eq_zero F hF)) n).trans
      (DirectSum.congrLinearEquiv (fun p =>
        (columnHorizontalRowHomologyEquiv (rationalSpectrumBarBicomplex F) n p).trans
          (((homologyFunctor _ _ p).mapIso (spectrumBarEvalChainIso F (n-(p:ℤ))).symm).toLinearEquiv))))

end HorizontalRows

def constantSpectrumBarHomologyEquiv
    (X : ChainComplex (ModuleCat.{max u v} ℚ) ℤ) (n : ℤ) :
    (rationalSpectrumBarTotal ((Functor.const C).obj X)).homology n ≃ₗ[ℚ]
      ⨁ p : ℕ, (moduleBarComplex ((Functor.const C).obj (X.homology (n-(p:ℤ))))).homology p := by
  let η := (Functor.const C).map (rationalHomologySection X)
  have hη : QuasiIso (rationalSpectrumBarNatMap η) :=
    rationalSpectrumBarNatMap_quasiIso η (fun _ => rationalHomologySection_quasiIso X)
  let : IsIso (homologyMap (rationalSpectrumBarNatMap η) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hη.quasiIsoAt n)
  let e := asIso (homologyMap (rationalSpectrumBarNatMap η) n)
  exact e.symm.toLinearEquiv.trans
    (spectrumBarZeroHomologyEquiv ((Functor.const C).obj (rationalHomologyComplex X)) (fun _ _ _ => rfl) n)

theorem constantSpectrumBarMap_injective_of_coefficients
    {X Y : ChainComplex (ModuleCat.{max u v} ℚ) ℤ}
    (f : X ⟶ Y) (hf : ∀ q, Function.Injective (homologyMap f q)) (n : ℤ) :
    Function.Injective (homologyMap (rationalSpectrumBarNatMap ((Functor.const C).map f)) n) := by
  let B : ChainComplex (ModuleCat.{max u v} ℚ) ℤ ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ :=
    Functor.const C ⋙ rationalSpectrumBarFunctor
  let a := rationalHomologySection X
  let b := rationalHomologyProjection Y
  let h := rationalHomologyComplexMap f
  let k := rationalHomologyLeftInverse f hf
  have hs : B.map h ≫ B.map k = 𝟙 _ := by
    rw [← B.map_comp, show h ≫ k = 𝟙 _ from rationalHomologyLeftInverse_comp f hf, B.map_id]
  have hs' : homologyMap (B.map h) n ≫ homologyMap (B.map k) n = 𝟙 _ := by
    rw [← homologyMap_comp, hs, homologyMap_id]
  have hi : Function.Injective (homologyMap (B.map h) n) :=
    Function.LeftInverse.injective (fun x => ConcreteCategory.congr_hom hs' x)
  have hc : B.map h = B.map a ≫ B.map f ≫ B.map b := by
    rw [← B.map_comp, ← B.map_comp]
    exact congrArg B.map (rationalHomologyComplexMap_as_composite f)
  have hh := congrArg (fun g => homologyMap g n) hc
  rw [homologyMap_comp, homologyMap_comp] at hh
  have hq : QuasiIso (B.map a) :=
    rationalSpectrumBarNatMap_quasiIso _ (fun _ => rationalHomologySection_quasiIso X)
  have ha : IsIso (homologyMap (B.map a) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hq.quasiIsoAt n)
  have he : Function.Surjective (homologyMap (B.map a) n) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp ha).2
  intro x y hxy
  obtain ⟨x₀,rfl⟩ := he x
  obtain ⟨y₀,rfl⟩ := he y
  suffices x₀ = y₀ by rw [this]
  apply hi
  change homologyMap (B.map f) n _ = homologyMap (B.map f) n _ at hxy
  rw [hh]
  exact congrArg (homologyMap (B.map b) n) hxy

theorem spectrumBarTotalMap_quasiIso_zero
    (hF : ∀ c n m, (F.obj c).d n m = 0)
    (hE : ∀ c n m, (E.obj c).d n m = 0)
    (hq : ∀ q, QuasiIso (spectrumBarEvaluatedChainMap F E J η q)) :
    QuasiIso (rationalSpectrumBarTotalMap F E J η) := by
  apply rationalSpectrumBarTotalMap_quasiIso_of_rows
  intro q
  let φ := rationalSpectrumBarBicomplexMap F E J η
  let f := ((rationalChainEvaluation.{max u v} q).mapHomologicalComplex (.down ℕ)).map φ
  have h₁ : QuasiIso (spectrumBarEvaluatedChainMap F E J η q ≫ (spectrumBarEvalChainIso E q).hom) := by
    let := hq q
    infer_instance
  rw [spectrumBarEvalChainIso_natural] at h₁
  have h₂ : QuasiIso f := quasiIso_of_comp_left _ _ (hφφ' := h₁)
  let e₁ := columnRowZeroIso (rationalSpectrumBarBicomplex F) (spectrumBarBicomplex_d_eq_zero F hF) q
  let e₂ := columnRowZeroIso (rationalSpectrumBarBicomplex E) (spectrumBarBicomplex_d_eq_zero E hE) q
  have h₃ : QuasiIso (e₁.hom ≫ f) := by
    let := h₂
    infer_instance
  change QuasiIso (e₁.hom ≫ _) at h₃
  rw [← columnRowZeroIso_natural (φ:=φ) (hz:=spectrumBarBicomplex_d_eq_zero F hF)
    (hw:=spectrumBarBicomplex_d_eq_zero E hE)] at h₃
  exact quasiIso_of_comp_right _ e₂.hom (hφφ' := h₃)

section ConstantSpectrum

variable {G : Type u} [Group G] {P Q : ObjectProperty (Orbit G)}
    (h : P ≤ Q) (X : ChainComplex (ModuleCat.{max u v} ℚ) ℤ)

theorem relativeConstantSpectrumBarMap_natural
    {Y : ChainComplex (ModuleCat.{max u v} ℚ) ℤ} (f : X ⟶ Y) :
    relativeConstantSpectrumBarMap (X:=X) h ≫
        rationalSpectrumBarNatMap ((Functor.const Q.FullSubcategory).map f) =
      rationalSpectrumBarNatMap ((Functor.const P.FullSubcategory).map f) ≫
        relativeConstantSpectrumBarMap (X:=Y) h := by
  unfold relativeConstantSpectrumBarMap rationalSpectrumBarNatMap
  rw [rationalSpectrumBarTotalMap_comp, rationalSpectrumBarTotalMap_comp]
  congr 1

theorem relativeConstantSpectrumBarMap_quasiIso
    (hf : ∀ K, P K → Finite K.subgroup)
    (hf' : ∀ K, Q K → Finite K.subgroup)
    (hP : Orbit.TrivialOrbits G ≤ P) (hQ : Orbit.TrivialOrbits G ≤ Q) :
    QuasiIso (relativeConstantSpectrumBarMap (X:=X) h) := by
  let X₀ := rationalHomologyComplex X
  let f := rationalHomologySection X
  have h₀ : QuasiIso (relativeConstantSpectrumBarMap (X:=X₀) h) := by
    apply spectrumBarTotalMap_quasiIso_zero
    · intro c n m
      rfl
    · intro c n m
      rfl
    · intro q
      exact familyConstantBarMap_quasiIso.{u,v} h (X₀.X q) hf hf' hP hQ
  have h₁ : QuasiIso (rationalSpectrumBarNatMap ((Functor.const P.FullSubcategory).map f)) :=
    rationalSpectrumBarNatMap_quasiIso _ (fun _ => rationalHomologySection_quasiIso X)
  have h₂ : QuasiIso (rationalSpectrumBarNatMap ((Functor.const Q.FullSubcategory).map f)) :=
    rationalSpectrumBarNatMap_quasiIso _ (fun _ => rationalHomologySection_quasiIso X)
  have h₃ : QuasiIso (relativeConstantSpectrumBarMap (X:=X₀) h ≫
      rationalSpectrumBarNatMap ((Functor.const Q.FullSubcategory).map f)) := by
    let := h₀
    let := h₂
    infer_instance
  rw [relativeConstantSpectrumBarMap_natural] at h₃
  let := h₁
  exact quasiIso_of_comp_left _ _ (hφφ' := h₃)

end ConstantSpectrum

end Novikov
