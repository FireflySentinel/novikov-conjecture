module

public import Novikov.ModuleBarAugmentation

@[expose] public section

noncomputable section

open CategoryTheory Opposite HomologicalComplex AlgebraicTopology
open scoped Classical DirectSum Simplicial

namespace Novikov

universe u v

variable {C : Type u} [Category.{u} C] (F : C ⥤ ModuleCat.{max u v} ℚ)
    {X : ModuleCat.{max u v} ℚ} (c : F ⟶ (Functor.const C).obj X)

structure FreeModuleBarBasis (T : C) (B : Type v) where
  generator : B → F.obj T
  bijective : ∀ x, Function.Bijective
    (Finsupp.linearCombination ℚ (fun p : B × (T ⟶ x) => F.map p.2 (generator p.1)))
  target : Function.Bijective (Finsupp.linearCombination ℚ (fun b : B => c.app T (generator b)))

namespace FreeModuleBarBasis

variable {F c} {T : C} {B : Type v} (β : FreeModuleBarBasis F c T B)

def coefficientEquiv (x : C) : (B × (T ⟶ x) →₀ ℚ) ≃ₗ[ℚ] F.obj x :=
  LinearEquiv.ofBijective _ (β.bijective x)

def targetEquiv : (B →₀ ℚ) ≃ₗ[ℚ] X := LinearEquiv.ofBijective _ β.target

theorem coefficientEquiv_symm {x : C} (b : B) (f : T ⟶ x) :
    (β.coefficientEquiv x).symm (F.map f (β.generator b)) = Finsupp.single (b, f) 1 := by
  apply (β.coefficientEquiv x).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = Finsupp.linearCombination ℚ _ (Finsupp.single (b, f) 1)
  rw [Finsupp.linearCombination_single, one_smul]

theorem targetEquiv_symm (b : B) :
    β.targetEquiv.symm (c.app T (β.generator b)) = Finsupp.single b 1 := by
  apply β.targetEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = Finsupp.linearCombination ℚ _ (Finsupp.single b 1)
  rw [Finsupp.linearCombination_single, one_smul]

include β in
theorem hom_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {Δ : SimplexCategoryᵒᵖ}
    {φ ψ : ModuleBarSpace F Δ →ₗ[ℚ] M}
    (h : ∀ (x : ModuleBarIndex (C:=C) Δ) (b : B) (f : T ⟶ x.obj 0),
      φ (DirectSum.lof ℚ _ _ x (F.map f (β.generator b))) =
        ψ (DirectSum.lof ℚ _ _ x (F.map f (β.generator b)))) : φ = ψ := by
  apply DirectSum.linearMap_ext
  intro x
  have e : (φ.comp (DirectSum.lof ℚ _ _ x)).comp (β.coefficientEquiv (x.obj 0)).toLinearMap =
      (ψ.comp (DirectSum.lof ℚ _ _ x)).comp (β.coefficientEquiv (x.obj 0)).toLinearMap := by
    apply Finsupp.lhom_ext'
    intro p
    apply LinearMap.ext_ring
    change φ (DirectSum.lof ℚ _ _ x (Finsupp.linearCombination ℚ _ (Finsupp.single p 1))) =
      ψ (DirectSum.lof ℚ _ _ x (Finsupp.linearCombination ℚ _ (Finsupp.single p 1)))
    rw [Finsupp.linearCombination_single, one_smul]
    exact h x p.1 p.2
  apply LinearMap.ext
  intro y
  have := LinearMap.congr_fun e ((β.coefficientEquiv (x.obj 0)).symm y)
  simpa using this

def cone (n : ℕ) : ModuleBarSpace F (op ⦋n⦌) →ₗ[ℚ] ModuleBarSpace F (op ⦋n+1⦌) :=
  DirectSum.toModule ℚ _ _ fun x : ComposableArrows C n =>
    (Finsupp.linearCombination ℚ (fun p : B × (T ⟶ x.obj 0) =>
      DirectSum.lof ℚ (ModuleBarIndex (C:=C) (op ⦋n+1⦌)) (ModuleBarSummand F (op ⦋n+1⦌))
        (x.precomp p.2) (β.generator p.1))).comp (β.coefficientEquiv (x.obj 0)).symm.toLinearMap

theorem cone_lof (n : ℕ) (x : ComposableArrows C n) (b : B) (f : T ⟶ x.obj 0) :
    β.cone n (DirectSum.lof ℚ (ModuleBarIndex (C:=C) (op ⦋n⦌)) (ModuleBarSummand F (op ⦋n⦌)) x
        (F.map f (β.generator b))) =
      DirectSum.lof ℚ (ModuleBarIndex (C:=C) (op ⦋n+1⦌)) (ModuleBarSummand F (op ⦋n+1⦌))
        (x.precomp f) (β.generator b) := by
  rw [cone, DirectSum.toModule_lof]
  change Finsupp.linearCombination ℚ _
    ((β.coefficientEquiv (x.obj 0)).symm (F.map f (β.generator b))) = _
  rw [β.coefficientEquiv_symm, Finsupp.linearCombination_single, one_smul]

def base : X →ₗ[ℚ] ModuleBarSpace F (op ⦋0⦌) :=
  (Finsupp.linearCombination ℚ (fun b : B =>
    DirectSum.lof ℚ (ModuleBarIndex (C:=C) (op ⦋0⦌)) (ModuleBarSummand F (op ⦋0⦌))
      (ComposableArrows.mk₀ T) (β.generator b))).comp β.targetEquiv.symm.toLinearMap

theorem base_apply (b : B) :
    β.base (c.app T (β.generator b)) =
      DirectSum.lof ℚ (ModuleBarIndex (C:=C) (op ⦋0⦌)) (ModuleBarSummand F (op ⦋0⦌))
        (ComposableArrows.mk₀ T) (β.generator b) := by
  change Finsupp.linearCombination ℚ _ (β.targetEquiv.symm (c.app T (β.generator b))) = _
  rw [β.targetEquiv_symm, Finsupp.linearCombination_single, one_smul]

theorem precomp_map_zero_heq {n : ℕ} (x : ComposableArrows C n) (f : T ⟶ x.obj 0) (k : Fin (n+1))
    (j : Fin (n+2)) (hj : j = k.succ) (h : (0 : Fin (n+2)) ≤ j) :
    HEq ((x.precomp f).map (homOfLE h)) (f ≫ x.map (homOfLE (Fin.zero_le k))) := by
  obtain ⟨k, hk⟩ := k
  subst hj
  cases k with
  | zero =>
    refine heq_of_eq ?_
    change f = f ≫ x.map (𝟙 0)
    rw [x.map_id]
    exact (Category.comp_id _).symm
  | succ k => rfl

theorem lof_index_congr {n : ℕ} (y z : ComposableArrows C n) (h : y = z)
    (a : F.obj (y.obj 0)) (a' : F.obj (z.obj 0)) (ha : HEq a a') :
    DirectSum.lof ℚ (ModuleBarIndex (C:=C) (op ⦋n⦌)) (ModuleBarSummand F (op ⦋n⦌)) y a =
      DirectSum.lof ℚ (ModuleBarIndex (C:=C) (op ⦋n⦌)) (ModuleBarSummand F (op ⦋n⦌)) z a' := by
  subst h
  rw [eq_of_heq ha]

theorem face_cone_index (n : ℕ) (i : Fin (n+2)) (x : ComposableArrows C (n+1)) (f : T ⟶ x.obj 0) :
    (nerve C).δ i.succ (x.precomp f) =
      ((nerve C).δ i x : ComposableArrows C n).precomp
        (f ≫ x.map (barFirstArrow (SimplexCategory.δ i).op)) := by
  have htail : ((nerve C).δ i.succ (x.precomp f)).δ₀ =
      (((nerve C).δ i x : ComposableArrows C n).precomp
        (f ≫ x.map (barFirstArrow (SimplexCategory.δ i).op))).δ₀ := by
    change (nerve C).δ 0 ((nerve C).δ i.succ (x.precomp f)) = (nerve C).δ i x
    have h := SSet.δ_comp_δ_apply (S:=nerve C) (Fin.zero_le i) (x.precomp f)
    exact h
  refine ComposableArrows.ext_succ rfl htail ((conj_eqToHom_iff_heq' _ _ _ _).mpr ?_)
  exact precomp_map_zero_heq x f (i.succAbove 0) _ (Fin.succ_succAbove_succ i 0) (Fin.zero_le _)

theorem degeneracy_cone_index (n : ℕ) (i : Fin (n+1)) (x : ComposableArrows C n) (f : T ⟶ x.obj 0) :
    (nerve C).σ i.succ (x.precomp f) =
      ((nerve C).σ i x : ComposableArrows C (n+1)).precomp
        (f ≫ x.map (barFirstArrow (SimplexCategory.σ i).op)) := by
  have htail : ((nerve C).σ i.succ (x.precomp f)).δ₀ =
      (((nerve C).σ i x : ComposableArrows C (n+1)).precomp
        (f ≫ x.map (barFirstArrow (SimplexCategory.σ i).op))).δ₀ := by
    change (nerve C).δ 0 ((nerve C).σ i.succ (x.precomp f)) = (nerve C).σ i x
    have h := SSet.δ_comp_σ_of_le_apply (S:=nerve C) (Fin.zero_le i.castSucc) (x.precomp f)
    exact h
  refine ComposableArrows.ext_succ rfl htail ((conj_eqToHom_iff_heq' _ _ _ _).mpr ?_)
  exact precomp_map_zero_heq x f (i.predAbove 0) _ (Fin.succ_predAbove_succ i 0) (Fin.zero_le _)

theorem face_zero_precomp (n : ℕ) (x : ComposableArrows C n) (f : T ⟶ x.obj 0) (a : F.obj T) :
    moduleBarMap F (SimplexCategory.δ (0 : Fin (n+2))).op
        (DirectSum.lof ℚ (ModuleBarIndex (C:=C) (op ⦋n+1⦌)) (ModuleBarSummand F (op ⦋n+1⦌))
          (x.precomp f) a) =
      DirectSum.lof ℚ (ModuleBarIndex (C:=C) (op ⦋n⦌)) (ModuleBarSummand F (op ⦋n⦌)) x
        (F.map f a) := by
  refine (moduleBarMap_lof F _ _ _).trans ?_
  have hx : (x.precomp f).whiskerLeft
      (SimplexCategory.toCat.map (SimplexCategory.δ (0 : Fin (n+2))).op.unop).toFunctor = x := rfl
  have hv : (x.precomp f).map (barFirstArrow (SimplexCategory.δ (0 : Fin (n+2))).op) = f :=
    ComposableArrows.Precomp.map_zero_one x f
  exact lof_index_congr _ x hx _ _
    (heq_of_eq (congrArg (fun t : T ⟶ x.obj 0 => F.map t a) hv))

theorem precomp_map_apply_zero {n : ℕ} (x : ComposableArrows C n) (f : T ⟶ x.obj 0)
    (j : Fin (n+2)) (hj : j = 0) (h : (0 : Fin (n+2)) ≤ j) (a : F.obj T) :
    HEq (F.map ((x.precomp f).map (homOfLE h)) a) a := by
  subst hj
  refine heq_of_eq ?_
  change F.map (𝟙 T) a = a
  rw [F.map_id]
  rfl

theorem face_succ_precomp (n : ℕ) (i : Fin (n+2)) (x : ComposableArrows C (n+1))
    (f : T ⟶ x.obj 0) (a : F.obj T) :
    moduleBarMap F (SimplexCategory.δ i.succ).op
        (DirectSum.lof ℚ (ModuleBarIndex (C:=C) (op ⦋n+2⦌)) (ModuleBarSummand F (op ⦋n+2⦌))
          (x.precomp f) a) =
      DirectSum.lof ℚ (ModuleBarIndex (C:=C) (op ⦋n+1⦌)) (ModuleBarSummand F (op ⦋n+1⦌))
        (((nerve C).δ i x : ComposableArrows C n).precomp
          (f ≫ x.map (barFirstArrow (SimplexCategory.δ i).op))) a := by
  refine (moduleBarMap_lof F _ _ _).trans ?_
  exact lof_index_congr _ _ (face_cone_index n i x f) _ _
    (precomp_map_apply_zero x f _ (Fin.succ_succAbove_zero i) _ a)

theorem degeneracy_succ_precomp (n : ℕ) (i : Fin (n+1)) (x : ComposableArrows C n)
    (f : T ⟶ x.obj 0) (a : F.obj T) :
    moduleBarMap F (SimplexCategory.σ i.succ).op
        (DirectSum.lof ℚ (ModuleBarIndex (C:=C) (op ⦋n+1⦌)) (ModuleBarSummand F (op ⦋n+1⦌))
          (x.precomp f) a) =
      DirectSum.lof ℚ (ModuleBarIndex (C:=C) (op ⦋n+2⦌)) (ModuleBarSummand F (op ⦋n+2⦌))
        (((nerve C).σ i x : ComposableArrows C (n+1)).precomp
          (f ≫ x.map (barFirstArrow (SimplexCategory.σ i).op))) a := by
  refine (moduleBarMap_lof F _ _ _).trans ?_
  exact lof_index_congr _ _ (degeneracy_cone_index n i x f) _ _
    (precomp_map_apply_zero x f (i.succ.predAbove 0) Fin.predAbove_right_zero _ a)

def extraDegeneracy :
    SimplicialObject.Augmented.ExtraDegeneracy (moduleBarAugmented F c) where
  s' := ModuleCat.ofHom β.base
  s n := ModuleCat.ofHom (β.cone n)
  s'_comp_ε := by
    apply ModuleCat.hom_ext
    change (moduleBarAugmentLinear F c (op ⦋0⦌)).comp β.base = LinearMap.id
    have e : ((moduleBarAugmentLinear F c (op ⦋0⦌)).comp β.base).comp β.targetEquiv.toLinearMap =
        β.targetEquiv.toLinearMap := by
      apply Finsupp.lhom_ext'
      intro b
      apply LinearMap.ext_ring
      change moduleBarAugmentLinear F c (op ⦋0⦌)
        (β.base (Finsupp.linearCombination ℚ _ (Finsupp.single b 1))) =
          Finsupp.linearCombination ℚ _ (Finsupp.single b 1)
      rw [Finsupp.linearCombination_single, one_smul, β.base_apply]
      exact moduleBarAugmentLinear_lof F c (op ⦋0⦌) (ComposableArrows.mk₀ T) (β.generator b)
    apply LinearMap.ext
    intro y
    have := LinearMap.congr_fun e (β.targetEquiv.symm y)
    simpa using this
  s₀_comp_δ₁ := by
    apply ModuleCat.hom_ext
    change (moduleBarMap F (SimplexCategory.δ (1 : Fin 2)).op).comp (β.cone 0) =
      β.base.comp (moduleBarAugmentLinear F c (op ⦋0⦌))
    refine β.hom_ext fun x b f => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    erw [β.cone_lof, moduleBarMap_lof, moduleBarAugmentLinear_lof]
    have hn : c.app (x.obj 0) (F.map f (β.generator b)) = c.app T (β.generator b) := by
      have h := ConcreteCategory.congr_hom (c.naturality f) (β.generator b)
      exact h
    rw [hn, β.base_apply]
    have hi : (nerve C).δ 1 (ComposableArrows.precomp x f) = ComposableArrows.mk₀ T :=
      ComposableArrows.ext₀ rfl
    have hv : F.map ((ComposableArrows.precomp x f).map
        (barFirstArrow (SimplexCategory.δ (1 : Fin 2)).op)) (β.generator b) = β.generator b :=
      ConcreteCategory.congr_hom (F.map_id T) (β.generator b)
    exact lof_index_congr _ _ hi _ _ (heq_of_eq hv)
  s_comp_δ₀ n := by
    apply ModuleCat.hom_ext
    change (moduleBarMap F (SimplexCategory.δ (0 : Fin (n+2))).op).comp (β.cone n) = LinearMap.id
    refine β.hom_ext fun x b f => ?_
    rw [LinearMap.comp_apply]
    erw [β.cone_lof]
    exact face_zero_precomp n x f (β.generator b)
  s_comp_δ n i := by
    apply ModuleCat.hom_ext
    change (moduleBarMap F (SimplexCategory.δ i.succ).op).comp (β.cone (n+1)) =
      (β.cone n).comp (moduleBarMap F (SimplexCategory.δ i).op)
    refine β.hom_ext fun x b f => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    erw [β.cone_lof]
    refine (face_succ_precomp n i x f _).trans ?_
    refine (β.cone_lof n ((nerve C).δ i x) b
      (f ≫ x.map (barFirstArrow (SimplexCategory.δ i).op))).symm.trans (congrArg (β.cone n) ?_)
    refine Eq.trans ?_ (moduleBarMap_lof F _ _ _).symm
    exact lof_index_congr _ _ rfl _ _ (heq_of_eq
      (ConcreteCategory.congr_hom (F.map_comp f _) (β.generator b)))
  s_comp_σ n i := by
    apply ModuleCat.hom_ext
    change (moduleBarMap F (SimplexCategory.σ i.succ).op).comp (β.cone n) =
      (β.cone (n+1)).comp (moduleBarMap F (SimplexCategory.σ i).op)
    refine β.hom_ext fun x b f => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    erw [β.cone_lof]
    refine (degeneracy_succ_precomp n i x f _).trans ?_
    refine (β.cone_lof (n+1) ((nerve C).σ i x) b
      (f ≫ x.map (barFirstArrow (SimplexCategory.σ i).op))).symm.trans (congrArg (β.cone (n+1)) ?_)
    refine Eq.trans ?_ (moduleBarMap_lof F _ _ _).symm
    exact lof_index_congr _ _ rfl _ _ (heq_of_eq
      (ConcreteCategory.congr_hom (F.map_comp f _) (β.generator b)))

include β in
theorem augmentation_quasiIso : QuasiIso (moduleBarAugmentation F c) :=
  (β.extraDegeneracy).homotopyEquiv.quasiIso_hom

end FreeModuleBarBasis

end Novikov
