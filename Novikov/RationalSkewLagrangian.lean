module

public import Novikov.AlternatingLagrangian
public import Novikov.MatrixProjectiveDual
public import Novikov.ProjectiveLSpectrum
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits
open LinearMap
open scoped Classical

namespace Novikov

open AdditiveAdjoint

abbrev rationalMatrixAdjoint := (singleObjAdjointData ℚ).matrixAdjointData

abbrev RationalMatrixProjective := Karoubi (Mat_ (SingleObj ℚ))

abbrev rationalMatrixModule (P : RationalMatrixProjective) :=
  (matrixProjectiveModuleFunctor ℚ).obj P

instance rationalMatrixModule_finite (P : RationalMatrixProjective) :
    FiniteDimensional ℚ (rationalMatrixModule P) := by
  change FiniteDimensional ℚ (LinearMap.range (moduleKaroubiIdempotent (matrixLeftModuleFunctor ℚ) P).hom)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
def rationalMatrixDualEquiv (P : RationalMatrixProjective) :
    rationalMatrixModule (projectiveDualObj rationalMatrixAdjoint P) ≃ₗ[ℚ]
      Module.Dual ℚ (rationalMatrixModule P) :=
  LinearEquiv.ofBijective {
    toFun := matrixProjectiveFunctional ℚ P
    map_add' := matrixProjectiveFunctional_add ℚ P
    map_smul' r x := by
      apply LinearMap.ext
      intro y
      calc
        _ = matrixProjectiveFunctional ℚ P x y * star r := matrixProjectiveFunctional_smul ℚ P r x y
        _ = _ := by change _ = r * _; rw [star_trivial,mul_comm]; rfl }
    ⟨matrixProjectiveFunctional_injective ℚ P,matrixProjectiveFunctional_surjective ℚ P⟩

set_option backward.isDefEq.respectTransparency false in
theorem rationalMatrixDualEquiv_adjoint {P Q : RationalMatrixProjective} (f : P ⟶ Q)
    (x : rationalMatrixModule (projectiveDualObj rationalMatrixAdjoint Q))
    (y : rationalMatrixModule P) :
    rationalMatrixDualEquiv P ((matrixProjectiveModuleFunctor ℚ).map (projectiveAdjoint rationalMatrixAdjoint f) x) y =
      rationalMatrixDualEquiv Q x ((matrixProjectiveModuleFunctor ℚ).map f y) :=
by
  change (matrixProjectiveFunctional ℚ P _ y) = matrixProjectiveFunctional ℚ Q x _
  exact matrixProjectiveFunctional_adjoint ℚ f x y

theorem rationalCoordinateFunctional_symm {I : Type} [Fintype I] (x y : I → ℚ) :
    matrixCoordinateFunctional x y=matrixCoordinateFunctional y x := by
  simp [matrixCoordinateFunctional,mul_comm]

set_option backward.isDefEq.respectTransparency false in
theorem rationalProjectivePairing_transpose (P : RationalMatrixProjective)
    (f : projectiveDualObj rationalMatrixAdjoint P ⟶ P)
    (x y : rationalMatrixModule (projectiveDualObj rationalMatrixAdjoint P)) :
    rationalMatrixDualEquiv P x ((matrixProjectiveModuleFunctor ℚ).map (pairingTranspose rationalMatrixAdjoint f) y) =
      rationalMatrixDualEquiv P y ((matrixProjectiveModuleFunctor ℚ).map f x) := by
  change matrixCoordinateFunctional x.val ((matrixProjectiveModuleFunctor ℚ).map
    (pairingTranspose rationalMatrixAdjoint f) y).val =
    matrixCoordinateFunctional y.val ((matrixProjectiveModuleFunctor ℚ).map f x).val
  rw [matrixProjectiveMap_val,matrixProjectiveMap_val]
  change matrixCoordinateFunctional x.val ((matrixLeftModuleFunctor ℚ).map (matrixConjugateTranspose f.f) y.val) =
    matrixCoordinateFunctional y.val ((matrixLeftModuleFunctor ℚ).map f.f x.val)
  rw [rationalCoordinateFunctional_symm x.val, matrixCoordinateFunctional_adjoint]
  rfl

set_option backward.isDefEq.respectTransparency false in
def rationalProjectiveAlternatingForm (P : RationalMatrixProjective)
    (f : projectiveDualObj rationalMatrixAdjoint P ⟶ P) :
    LinearMap.BilinForm ℚ (rationalMatrixModule (projectiveDualObj rationalMatrixAdjoint P)) :=
  {
    toFun := fun x => (rationalMatrixDualEquiv P x).comp ((matrixProjectiveModuleFunctor ℚ).map f).hom
    map_add' x y := by
      apply LinearMap.ext
      intro z
      simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
    map_smul' r x := by
      apply LinearMap.ext
      intro z
      simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply] }

set_option backward.isDefEq.respectTransparency false in
theorem rationalProjectiveAlternatingForm_isAlt (P : RationalMatrixProjective)
    (f : projectiveDualObj rationalMatrixAdjoint P ⟶ P)
    (hf : pairingTranspose rationalMatrixAdjoint f = -f) :
    (rationalProjectiveAlternatingForm P f).IsAlt := by
  intro x
  have h := rationalProjectivePairing_transpose P f x x
  rw [hf,Functor.map_neg] at h
  change rationalMatrixDualEquiv P x (-((matrixProjectiveModuleFunctor ℚ).map f x)) =
    rationalMatrixDualEquiv P x ((matrixProjectiveModuleFunctor ℚ).map f x) at h
  let φ := rationalMatrixDualEquiv P x
  let v := (matrixProjectiveModuleFunctor ℚ).map f x
  change φ (-v)=φ v at h
  have hneg := φ.map_neg v
  change φ v=0
  linarith

def rationalLagrangianEvaluation (P : RationalMatrixProjective)
    (L : Submodule ℚ (rationalMatrixModule (projectiveDualObj rationalMatrixAdjoint P))) :
    rationalMatrixModule P →ₗ[ℚ] Module.Dual ℚ L :=
  L.subtype.dualMap.comp ((rationalMatrixDualEquiv P).dualMap.toLinearMap.comp
    (Module.evalEquiv ℚ (rationalMatrixModule P)).toLinearMap)

theorem rationalLagrangianEvaluation_apply (P : RationalMatrixProjective)
    (L : Submodule ℚ (rationalMatrixModule (projectiveDualObj rationalMatrixAdjoint P)))
    (v : rationalMatrixModule P) (z : L) :
    rationalLagrangianEvaluation P L v z=rationalMatrixDualEquiv P z.val v := rfl

theorem rationalLagrangianEvaluation_surjective (P : RationalMatrixProjective)
    (L : Submodule ℚ (rationalMatrixModule (projectiveDualObj rationalMatrixAdjoint P))) :
    Function.Surjective (rationalLagrangianEvaluation P L) :=
  (LinearMap.dualMap_surjective_of_injective L.subtype_injective).comp
    ((rationalMatrixDualEquiv P).dualMap.surjective.comp (Module.evalEquiv ℚ _).surjective)

theorem rationalLagrangian_quotient_exists (P : RationalMatrixProjective)
    (L : Submodule ℚ (rationalMatrixModule (projectiveDualObj rationalMatrixAdjoint P))) :
    ∃ (Q : RationalMatrixProjective) (q : P ⟶ Q) (e : rationalMatrixModule Q ≃ₗ[ℚ] Module.Dual ℚ L),
      ∀ v, e ((matrixProjectiveModuleFunctor ℚ).map q v)=rationalLagrangianEvaluation P L v := by
  let Q₀ := ModuleCat.of ℚ (Module.Dual ℚ L)
  obtain ⟨Q,⟨e⟩⟩ := finiteProjective_matrixRealization ℚ Q₀
  let F := matrixProjectiveModuleFunctor ℚ
  let q := F.preimage (ModuleCat.ofHom (rationalLagrangianEvaluation P L) ≫ e.inv)
  refine ⟨Q,q,e.toLinearEquiv,?_⟩
  intro v
  have h := ConcreteCategory.congr_hom (F.map_preimage (ModuleCat.ofHom (rationalLagrangianEvaluation P L) ≫ e.inv)) v
  change F.map q v = e.inv (rationalLagrangianEvaluation P L v) at h
  rw [h]
  exact e.toLinearEquiv.apply_symm_apply _

theorem rationalLagrangian_quotient_surjective {P Q : RationalMatrixProjective}
    {L : Submodule ℚ (rationalMatrixModule (projectiveDualObj rationalMatrixAdjoint P))}
    (q : P ⟶ Q) (e : rationalMatrixModule Q ≃ₗ[ℚ] Module.Dual ℚ L)
    (hq : ∀ v, e ((matrixProjectiveModuleFunctor ℚ).map q v)=rationalLagrangianEvaluation P L v) :
    Function.Surjective ((matrixProjectiveModuleFunctor ℚ).map q).hom := by
  intro v
  obtain ⟨x,hx⟩ := rationalLagrangianEvaluation_surjective P L (e v)
  refine ⟨x,e.injective ?_⟩
  exact (hq x).trans hx

set_option backward.isDefEq.respectTransparency false in
theorem rationalLagrangian_adjoint_range {P Q : RationalMatrixProjective}
    {L : Submodule ℚ (rationalMatrixModule (projectiveDualObj rationalMatrixAdjoint P))}
    (q : P ⟶ Q) (e : rationalMatrixModule Q ≃ₗ[ℚ] Module.Dual ℚ L)
    (hq : ∀ v, e ((matrixProjectiveModuleFunctor ℚ).map q v)=rationalLagrangianEvaluation P L v) :
    LinearMap.range ((matrixProjectiveModuleFunctor ℚ).map (projectiveAdjoint rationalMatrixAdjoint q)).hom=L := by
  let F := matrixProjectiveModuleFunctor ℚ
  let a := (F.map (projectiveAdjoint rationalMatrixAdjoint q)).hom
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    let z := (Module.evalEquiv ℚ L).symm ((rationalMatrixDualEquiv Q y).comp e.symm.toLinearMap)
    suffices he : a y=z.val by rw [he]; exact z.property
    apply (rationalMatrixDualEquiv P).injective
    ext v
    change rationalMatrixDualEquiv P (F.map (projectiveAdjoint rationalMatrixAdjoint q) y) v =
      rationalMatrixDualEquiv P z.val v
    refine (rationalMatrixDualEquiv_adjoint q y v).trans ?_
    have hv : (rationalLagrangianEvaluation P L v) z=rationalMatrixDualEquiv P z.val v :=
      rationalLagrangianEvaluation_apply P L v z
    rw [←hv,←hq v]
    change rationalMatrixDualEquiv Q y (F.map q v)=Module.Dual.eval ℚ L z (e (F.map q v))
    have he : Module.Dual.eval ℚ L z=(rationalMatrixDualEquiv Q y).comp e.symm.toLinearMap :=
      (Module.evalEquiv ℚ L).apply_symm_apply _
    rw [he]
    exact congrArg (rationalMatrixDualEquiv Q y) (e.symm_apply_apply (F.map q v)).symm
  · intro hx
    let z : L := ⟨x,hx⟩
    obtain ⟨y,hy⟩ := (rationalMatrixDualEquiv Q).surjective ((Module.Dual.eval ℚ L z).comp e.toLinearMap)
    refine ⟨y,?_⟩
    apply (rationalMatrixDualEquiv P).injective
    ext v
    change rationalMatrixDualEquiv P (F.map (projectiveAdjoint rationalMatrixAdjoint q) y) v =
      rationalMatrixDualEquiv P z.val v
    calc
      _ = rationalMatrixDualEquiv Q y (F.map q v) := rationalMatrixDualEquiv_adjoint q y v
      _ = (e (F.map q v)) z := LinearMap.congr_fun hy _
      _ = _ := by rw [hq,rationalLagrangianEvaluation_apply]

set_option backward.isDefEq.respectTransparency false in
theorem rationalLagrangian_adjoint_injective {P Q : RationalMatrixProjective} (q : P ⟶ Q)
    (hq : Function.Surjective ((matrixProjectiveModuleFunctor ℚ).map q).hom) :
    Function.Injective ((matrixProjectiveModuleFunctor ℚ).map (projectiveAdjoint rationalMatrixAdjoint q)).hom := by
  intro x y h
  apply (rationalMatrixDualEquiv Q).injective
  ext v
  obtain ⟨w,rfl⟩ := hq v
  change rationalMatrixDualEquiv Q x ((matrixProjectiveModuleFunctor ℚ).map q w) =
    rationalMatrixDualEquiv Q y ((matrixProjectiveModuleFunctor ℚ).map q w)
  exact (rationalMatrixDualEquiv_adjoint q x w).symm.trans
    ((congrArg (fun z => rationalMatrixDualEquiv P z w) h).trans (rationalMatrixDualEquiv_adjoint q y w))

set_option backward.isDefEq.respectTransparency false in
theorem rationalSkewLagrangian_exists (P : RationalMatrixProjective)
    (b : projectiveDualObj rationalMatrixAdjoint P ≅ P)
    (hb : pairingTranspose rationalMatrixAdjoint b.hom = -b.hom) :
    ∃ (Q : RationalMatrixProjective) (q : P ⟶ Q),
      let k := projectiveAdjoint rationalMatrixAdjoint q ≫ b.hom
      Function.Surjective ((matrixProjectiveModuleFunctor ℚ).map q).hom ∧
      Function.Injective ((matrixProjectiveModuleFunctor ℚ).map k).hom ∧
      LinearMap.range ((matrixProjectiveModuleFunctor ℚ).map k).hom =
        LinearMap.ker ((matrixProjectiveModuleFunctor ℚ).map q).hom := by
  let F := matrixProjectiveModuleFunctor ℚ
  let B := rationalProjectiveAlternatingForm P b.hom
  obtain ⟨L,hL⟩ := alternating_lagrangian_exists B (rationalProjectiveAlternatingForm_isAlt P b.hom hb)
  obtain ⟨Q,q,e,hq⟩ := rationalLagrangian_quotient_exists P L
  let g := projectiveAdjoint rationalMatrixAdjoint q
  let E : rationalMatrixModule (projectiveDualObj rationalMatrixAdjoint P) ≃ₗ[ℚ] rationalMatrixModule P :=
    (F.mapIso b).toLinearEquiv
  have hqs := rationalLagrangian_quotient_surjective q e hq
  have hgi := rationalLagrangian_adjoint_injective q hqs
  have hgr := rationalLagrangian_adjoint_range q e hq
  refine ⟨Q,q,hqs,?_,?_⟩
  · rw [F.map_comp,ModuleCat.hom_comp]
    exact E.injective.comp hgi
  · have hker (x : rationalMatrixModule (projectiveDualObj rationalMatrixAdjoint P)) :
        (F.map q).hom (E x)=0 ↔ x∈L := by
      rw [←hL]
      constructor
      · intro hx
        apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
        intro y hy
        have h := hq (E x)
        rw [show F.map q (E x)=0 from hx,e.map_zero] at h
        have hh := LinearMap.congr_fun h.symm (⟨y,hy⟩ : L)
        rw [rationalLagrangianEvaluation_apply] at hh
        exact hh
      · intro hx
        apply e.injective
        rw [hq,e.map_zero]
        ext y
        rw [rationalLagrangianEvaluation_apply]
        exact LinearMap.BilinForm.mem_orthogonal_iff.mp hx y.val y.property
    ext v
    obtain ⟨x,rfl⟩ := E.surjective v
    rw [LinearMap.mem_ker]
    change E x ∈ LinearMap.range (F.map (g≫b.hom)).hom ↔ (F.map q).hom (E x)=0
    rw [hker,←hgr]
    change E x ∈ LinearMap.range (F.map (g≫b.hom)).hom ↔ x∈LinearMap.range (F.map g).hom
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨z,E.injective ?_⟩
      exact (show E ((F.map g).hom z)=E x from by rw [←hz,F.map_comp,ModuleCat.hom_comp]; rfl)
    · rintro ⟨z,hz⟩
      refine ⟨z,?_⟩
      rw [F.map_comp,ModuleCat.hom_comp,LinearMap.comp_apply]
      exact congrArg E hz


theorem rationalLinearSplitExact {U V W : Type} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (i : U →ₗ[ℚ] V) (q : V →ₗ[ℚ] W)
    (hi : Function.Injective i) (hq : Function.Surjective q) (h : LinearMap.range i=LinearMap.ker q) :
    ∃ (r : V →ₗ[ℚ] U) (s : W →ₗ[ℚ] V), r.comp i=LinearMap.id ∧ q.comp s=LinearMap.id ∧
      q.comp i=0 ∧ r.comp s=0 ∧ i.comp r+s.comp q=LinearMap.id := by
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have hsr : Function.RightInverse s q := fun x => LinearMap.congr_fun hs x
  have hqi (x : U) : q (i x)=0 :=
    LinearMap.mem_ker.mp (h ▸ LinearMap.mem_range_self i x)
  let e₀ := i.codRestrict (LinearMap.ker q) (fun x => LinearMap.mem_ker.mpr (hqi x))
  have he₀ : Function.Bijective e₀ := by
    constructor
    · intro x y hxy
      exact hi (congrArg Subtype.val hxy)
    · intro x
      have hx : x.val∈LinearMap.range i := by rw [h]; exact x.property
      obtain ⟨y,hy⟩ := hx
      exact ⟨y,Subtype.ext hy⟩
  let e := LinearEquiv.ofBijective e₀ he₀
  let t := LinearMap.id - s.comp q
  have ht (x : V) : t x∈LinearMap.ker q := by
    apply LinearMap.mem_ker.mpr
    change q (x-s (q x))=0
    rw [map_sub,hsr,sub_self]
  let r := e.symm.toLinearMap.comp (t.codRestrict _ ht)
  have hri (x : V) : i (r x)=x - s (q x) := by
    exact congrArg Subtype.val (e.apply_symm_apply ⟨t x,ht x⟩)
  refine ⟨r,s,?_,hs,?_,?_,?_⟩
  · ext x
    apply hi
    change i (r (i x))=i x
    rw [hri,hqi,map_zero,sub_zero]
  · ext x
    exact hqi x
  · ext x
    apply hi
    change i (r (s x))=i 0
    rw [hri,hsr,sub_self,map_zero]
  · ext x
    change i (r x)+s (q x)=x
    rw [hri,sub_add_cancel]

set_option backward.isDefEq.respectTransparency false in
theorem rationalSkewLagrangian_split (P : RationalMatrixProjective)
    (b : projectiveDualObj rationalMatrixAdjoint P ≅ P)
    (hb : pairingTranspose rationalMatrixAdjoint b.hom = -b.hom) :
    ∃ (Q : RationalMatrixProjective) (q : P ⟶ Q),
      let i := projectiveAdjoint rationalMatrixAdjoint q ≫ b.hom
      ∃ (r : P ⟶ projectiveDualObj rationalMatrixAdjoint Q) (s : Q ⟶ P),
        i≫r=𝟙 _ ∧ s≫q=𝟙 _ ∧ i≫q=0 ∧ s≫r=0 ∧ r≫i+q≫s=𝟙 _ := by
  obtain ⟨Q,q,hqs,hii,he⟩ := rationalSkewLagrangian_exists P b hb
  let F := matrixProjectiveModuleFunctor ℚ
  let i := projectiveAdjoint rationalMatrixAdjoint q ≫ b.hom
  obtain ⟨r₀,s₀,hri,hqs',hiq,hsr,hsum⟩ := rationalLinearSplitExact (F.map i).hom (F.map q).hom hii hqs he
  let r := F.preimage (ModuleCat.ofHom r₀)
  let s := F.preimage (ModuleCat.ofHom s₀)
  refine ⟨Q,q,r,s,?_,?_,?_,?_,?_⟩
  all_goals apply F.map_injective
  · change F.map (i≫r)=F.map (𝟙 _)
    rw [F.map_comp, F.map_id, show F.map r=ModuleCat.ofHom r₀ from F.map_preimage _]
    exact ModuleCat.hom_ext hri
  · change F.map (s≫q)=F.map (𝟙 _)
    rw [F.map_comp, F.map_id, show F.map s=ModuleCat.ofHom s₀ from F.map_preimage _]
    exact ModuleCat.hom_ext hqs'
  · change F.map (i≫q)=F.map 0
    rw [F.map_comp, F.map_zero]
    exact ModuleCat.hom_ext hiq
  · change F.map (s≫r)=F.map 0
    rw [F.map_comp, F.map_zero, show F.map r=ModuleCat.ofHom r₀ from F.map_preimage _,
      show F.map s=ModuleCat.ofHom s₀ from F.map_preimage _]
    exact ModuleCat.hom_ext hsr
  · change F.map (r≫i+q≫s)=F.map (𝟙 _)
    rw [F.map_add,F.map_comp r i,F.map_comp q s,F.map_id,
      show F.map r=ModuleCat.ofHom r₀ from F.map_preimage _,
      show F.map s=ModuleCat.ofHom s₀ from F.map_preimage _]
    exact ModuleCat.hom_ext hsum

end Novikov
