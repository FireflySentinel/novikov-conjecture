module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.IsTensorProduct

@[expose] public section

namespace Novikov

open CategoryTheory Abelian Polynomial TensorProduct

universe u

def GlobalDimensionLT (R : Type u) [CommRing R] (n : ℕ) : Prop :=
  ∀ M : ModuleCat.{u} R, HasProjectiveDimensionLT M n

theorem globalDimensionLT_int : GlobalDimensionLT ℤ 2 := by
  have key (A B : Type) [AddCommGroup A] [AddCommGroup B] (k : ℕ)
      (e : Ext (ModuleCat.of ℤ A) (ModuleCat.of ℤ B) (k + 1 + 1)) : e = 0 := by
    let I := CharacterModule B → AddCircle (1 : ℚ)
    let ι : B →+ I := AddMonoidHom.pi fun χ : CharacterModule B => χ
    have hι : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun y hy =>
      CharacterModule.eq_zero_of_character_apply fun χ => congrFun hy χ
    have : Injective (ModuleCat.of ℤ I) :=
      have := (Module.Baer.of_divisible I).injective
      Module.injective_object_of_injective_module ℤ I
    have : Injective (ModuleCat.of ℤ (I ⧸ ι.range)) :=
      have : DivisibleBy (I ⧸ ι.range) ℤ := divisibleByOfSMulRightSurj _ _ fun {n} hn q => by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective ι.range q
        refine ⟨QuotientAddGroup.mk' ι.range (DivisibleBy.div x n), ?_⟩
        change n • QuotientAddGroup.mk' ι.range (DivisibleBy.div x n) = _
        rw [← map_zsmul, DivisibleBy.div_cancel x hn]
      have := (Module.Baer.of_divisible (I ⧸ ι.range)).injective
      Module.injective_object_of_injective_module ℤ _
    let f : B →ₗ[ℤ] I := ι.toIntLinearMap
    let g : I →ₗ[ℤ] I ⧸ ι.range := (QuotientAddGroup.mk' ι.range).toIntLinearMap
    have hfg : Function.Exact f g := fun x => QuotientAddGroup.eq_zero_iff x
    let S : ShortComplex (ModuleCat.{0} ℤ) :=
      ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
        ext y
        exact hfg.apply_apply_eq_zero y)
    have hS : S.ShortExact :=
      ModuleCat.shortComplex_shortExact S hfg hι (QuotientAddGroup.mk'_surjective _)
    have : Injective S.X₂ := inferInstanceAs (Injective (ModuleCat.of ℤ I))
    have : Injective S.X₃ := inferInstanceAs (Injective (ModuleCat.of ℤ (I ⧸ ι.range)))
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ _ hS e (Ext.eq_zero_of_injective _) rfl
    rw [← hx, Ext.eq_zero_of_injective x, Ext.zero_comp]
  have key' (A B : Type) [AddCommGroup A] [AddCommGroup B] [hA : Module ℤ A] [hB : Module ℤ B]
      (k : ℕ) (e : Ext (ModuleCat.of ℤ A) (ModuleCat.of ℤ B) (k + 1 + 1)) : e = 0 := by
    obtain rfl : hA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
    obtain rfl : hB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
    exact key A B k e
  intro M
  refine HasProjectiveDimensionLT.mk fun i hi Y e => ?_
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 + 1 := ⟨i - 2, by omega⟩
  exact key' M Y k e

theorem hasProjectiveDimensionLT_baseChange {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Flat R B] (n : ℕ) (N : ModuleCat.{u} R) (hN : HasProjectiveDimensionLT N n) :
    HasProjectiveDimensionLT (ModuleCat.of B (B ⊗[R] N)) n := by
  induction n generalizing N with
  | zero =>
    have : Subsingleton N :=
      ModuleCat.subsingleton_of_isZero (isZero_of_hasProjectiveDimensionLT_zero N)
    exact (ModuleCat.isZero_of_subsingleton _).hasProjectiveDimensionLT_zero
  | succ n ih =>
    cases n with
    | zero =>
      have : Projective N := projective_iff_hasProjectiveDimensionLT_one.2 hN
      have : Module.Projective R N := (IsProjective.iff_projective N).2 this
      exact projective_iff_hasProjectiveDimensionLT_one.1
        ((IsProjective.iff_projective (B ⊗[R] N)).1 inferInstance)
    | succ n =>
      let g : (N →₀ R) →ₗ[R] N := Finsupp.linearCombination R id
      have hg : Function.Surjective g := Finsupp.linearCombination_id_surjective R N
      have hS := g.shortExact_shortComplexKer hg
      have : Projective g.shortComplexKer.X₂ :=
        (IsProjective.iff_projective (N →₀ R)).1 inferInstance
      have h3 : HasProjectiveDimensionLT g.shortComplexKer.X₃ (n + 2) := hN
      have h1 : HasProjectiveDimensionLT g.shortComplexKer.X₁ (n + 1) :=
        (hS.hasProjectiveDimensionLT_X₃_iff n this).1 h3
      have hK := ih g.shortComplexKer.X₁ h1
      have hg' : Function.Surjective (g.baseChange B) := by
        rw [LinearMap.baseChange_eq_lTensor]
        exact LinearMap.lTensor_surjective B hg
      let i := (LinearMap.ker g).subtype.baseChange B
      have hi : Function.Injective i := by
        dsimp only [i]
        rw [LinearMap.baseChange_eq_lTensor]
        exact Module.Flat.lTensor_preserves_injective_linearMap (M := B) _ Subtype.val_injective
      have hig : Function.Exact i (g.baseChange B) := by
        dsimp only [i]
        rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
        exact Module.Flat.lTensor_exact B (N := LinearMap.ker g) (N' := N →₀ R) (N'' := N)
          (LinearMap.exact_subtype_ker_map g)
      let e : (B ⊗[R] LinearMap.ker g) ≃ₗ[B] LinearMap.ker (g.baseChange B) :=
        LinearEquiv.ofBijective (i.codRestrict _ fun x => hig.apply_apply_eq_zero x)
          ⟨fun x y h => hi (congrArg Subtype.val h), fun y =>
            have ⟨x, hx⟩ := (hig y.1).1 y.2
            ⟨x, Subtype.ext hx⟩⟩
      have hS' := (g.baseChange B).shortExact_shortComplexKer hg'
      have : Projective (g.baseChange B).shortComplexKer.X₂ :=
        (IsProjective.iff_projective (B ⊗[R] (N →₀ R))).1 inferInstance
      have h1' : HasProjectiveDimensionLT (g.baseChange B).shortComplexKer.X₁ (n + 1) :=
        hasProjectiveDimensionLT_of_iso e.toModuleIso (n + 1)
      exact (hS'.hasProjectiveDimensionLT_X₃_iff n this).2 h1'

theorem GlobalDimensionLT.of_surjective {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Flat R B] (hB : Function.Surjective (algebraMap R B)) {n : ℕ}
    (h : GlobalDimensionLT R n) : GlobalDimensionLT B n := by
  intro M
  let : Module R M := Module.compHom M (algebraMap R B)
  have : IsScalarTower R B M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g : B ⊗[R] M →ₗ[B] M := LinearMap.liftBaseChange B LinearMap.id
  let e : (B ⊗[R] M) ≃ₗ[B] M :=
    { g with
      invFun := fun m => 1 ⊗ₜ m
      left_inv := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul b m =>
          obtain ⟨r, rfl⟩ := hB b
          change (1 : B) ⊗ₜ[R] (algebraMap R B r • m) = algebraMap R B r ⊗ₜ m
          rw [algebraMap_smul, ← smul_tmul, Algebra.algebraMap_eq_smul_one]
        | add x y hx hy =>
          change (1 : B) ⊗ₜ[R] (g (x + y)) = x + y
          rw [map_add, tmul_add]
          exact congrArg₂ (· + ·) hx hy
      right_inv := fun m => one_smul B m }
  have := hasProjectiveDimensionLT_baseChange (B := B) n (ModuleCat.of R M) (h _)
  exact hasProjectiveDimensionLT_of_iso e.toModuleIso n

theorem GlobalDimensionLT.of_isLocalization {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (S : Submonoid R) [IsLocalization S B] {n : ℕ} (h : GlobalDimensionLT R n) :
    GlobalDimensionLT B n := by
  intro M
  let : Module R M := Module.compHom M (algebraMap R B)
  have : IsScalarTower R B M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat R B := IsLocalization.flat B S
  have := isLocalizedModule_id S M B
  have hM : IsBaseChange B (LinearMap.id : M →ₗ[R] M) := IsLocalizedModule.isBaseChange S B _
  have := hasProjectiveDimensionLT_baseChange (B := B) n (ModuleCat.of R M) (h _)
  exact hasProjectiveDimensionLT_of_iso hM.equiv.toModuleIso n

theorem GlobalDimensionLT.of_ringEquiv {R B : Type u} [CommRing R] [CommRing B] (e : R ≃+* B)
    {n : ℕ} (h : GlobalDimensionLT R n) : GlobalDimensionLT B n := by
  let : Algebra R B := e.toRingHom.toAlgebra
  have : Module.Flat R B :=
    Module.Flat.of_linearEquiv
      (LinearEquiv.ofBijective (Algebra.linearMap R B) e.bijective).symm
  exact h.of_surjective e.surjective

theorem GlobalDimensionLT.polynomial {R : Type u} [CommRing R] {n : ℕ}
    (h : GlobalDimensionLT R n) : GlobalDimensionLT R[X] (n + 1) := by
  intro M
  let : Module R M := Module.compHom M (C : R →+* R[X])
  have : IsScalarTower R R[X] M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let t : M →ₗ[R] M :=
    { toFun := fun m => (X : R[X]) • m
      map_add' := fun a b => smul_add _ a b
      map_smul' := fun r a => smul_comm (X : R[X]) r a }
  let g : R[X] ⊗[R] M →ₗ[R[X]] M := LinearMap.liftBaseChange R[X] LinearMap.id
  let f : R[X] ⊗[R] M →ₗ[R[X]] R[X] ⊗[R] M := (X : R[X]) • LinearMap.id - t.baseChange R[X]
  have hg (p : R[X]) (m : M) : g (p ⊗ₜ m) = p • m := rfl
  have hf (p : R[X]) (m : M) : f (p ⊗ₜ m) = (X * p) ⊗ₜ m - p ⊗ₜ ((X : R[X]) • m) := rfl
  have hgf : g ∘ₗ f = 0 := by
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul p m =>
      rw [LinearMap.comp_apply, hf, map_sub, hg, hg, smul_smul, mul_comm, sub_self,
        LinearMap.zero_apply]
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  have hpow (k : ℕ) (m : M) :
      (X ^ k : R[X]) ⊗ₜ[R] m - 1 ⊗ₜ ((X ^ k : R[X]) • m) ∈ LinearMap.range f := by
    induction k generalizing m with
    | zero => simp
    | succ k ih =>
      have : (X ^ (k + 1) : R[X]) ⊗ₜ[R] m - 1 ⊗ₜ ((X ^ (k + 1) : R[X]) • m) =
          f ((X ^ k) ⊗ₜ m) + ((X ^ k : R[X]) ⊗ₜ[R] ((X : R[X]) • m) -
            1 ⊗ₜ ((X ^ k : R[X]) • (X : R[X]) • m)) := by
        rw [hf, ← pow_succ', smul_smul, ← pow_succ]
        abel
      rw [this]
      exact add_mem (LinearMap.mem_range_self _ _) (ih _)
  have hsub (z : R[X] ⊗[R] M) : z - 1 ⊗ₜ g z ∈ LinearMap.range f := by
    induction z using TensorProduct.inductionOn with
    | tmul p m =>
      rw [hg]
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [add_tmul, add_smul, tmul_add, add_sub_add_comm]
        exact add_mem hp hq
      | monomial k r =>
        have h1 : (monomial k r) ⊗ₜ[R] m = (X ^ k : R[X]) ⊗ₜ (r • m) := by
          rw [← smul_tmul, smul_X_eq_monomial]
        have h2 : (monomial k r : R[X]) • m = (X ^ k : R[X]) • r • m := by
          rw [← smul_X_eq_monomial, smul_assoc, smul_comm]
        rw [h1, h2]
        exact hpow k _
    | add x y hx hy =>
      rw [map_add, tmul_add, add_sub_add_comm]
      exact add_mem hx hy
  let c := TensorProduct.equivFinsuppOfBasisLeft (N := M) (basisMonomials R)
  have hc (p : R[X]) (m : M) (i : ℕ) : c (p ⊗ₜ m) i = p.coeff i • m := by
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
    rfl
  have hcf (z : R[X] ⊗[R] M) (i : ℕ) : c (f z) (i + 1) = c z i - (X : R[X]) • c z (i + 1) := by
    induction z using TensorProduct.inductionOn with
    | tmul p m =>
      rw [hf, map_sub, Finsupp.sub_apply, hc, hc, hc, hc, coeff_X_mul,
        smul_comm (X : R[X]) (p.coeff (i + 1)) m]
    | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, hx, hy, smul_add]
      abel
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have step (i : ℕ) : c z i = (X : R[X]) • c z (i + 1) := by
      have := hcf z i
      rw [hz, map_zero, Finsupp.zero_apply] at this
      exact sub_eq_zero.1 this.symm
    obtain ⟨K, hK⟩ : ∃ K, ∀ i, K ≤ i → c z i = 0 := by
      refine ⟨(c z).support.sup id + 1, fun i hi => Finsupp.notMem_support_iff.1 fun h => ?_⟩
      have : i ≤ (c z).support.sup id := Finset.le_sup (f := id) h
      omega
    have down (d : ℕ) : ∀ i, K ≤ i + d → c z i = 0 := by
      induction d with
      | zero => exact fun i hi => hK i hi
      | succ d ih =>
        intro i hi
        rw [step, ih (i + 1) (by omega), smul_zero]
    refine c.injective (Finsupp.ext fun i => ?_)
    rw [map_zero, Finsupp.zero_apply]
    exact down K i (by omega)
  let S : ShortComplex (ModuleCat.{u} R[X]) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      ext1
      exact hgf)
  have hS : S.ShortExact := by
    refine ModuleCat.shortComplex_shortExact S (fun z => ⟨fun hz => ?_, ?_⟩) hinj
      fun m => ⟨1 ⊗ₜ m, one_smul R[X] m⟩
    · have := hsub z
      change g z = 0 at hz
      rwa [hz, tmul_zero, sub_zero] at this
    · rintro ⟨y, rfl⟩
      exact LinearMap.congr_fun hgf y
  have h1 : HasProjectiveDimensionLT S.X₁ n :=
    hasProjectiveDimensionLT_baseChange (B := R[X]) n (ModuleCat.of R M) (h _)
  have h2 : HasProjectiveDimensionLT S.X₂ (n + 1) :=
    have : HasProjectiveDimensionLT S.X₂ n := h1
    hasProjectiveDimensionLT_of_ge S.X₂ n (n + 1) (by omega)
  exact hS.hasProjectiveDimensionLT_X₃ n h1 h2

end Novikov
