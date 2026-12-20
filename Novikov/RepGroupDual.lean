module

public import Novikov.GroupRingCapComplex
public import Mathlib.Algebra.Homology.Homotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Preadditive Opposite Representation HomologicalComplex
open scoped Classical Simplicial

namespace Novikov

universe u

variable {G : Type u} [Group G]

def repGroupDualAction (P : Rep.{u} ℚ G) : Representation ℚ G (P ⟶ Rep.leftRegular ℚ G) where
  toFun g :=
    { toFun := fun φ=>φ ≫ groupRingRightMul (MonoidAlgebra.single g⁻¹ 1)
      map_add' x y := Preadditive.add_comp _ _ _ x y _
      map_smul' r x := CategoryTheory.Linear.smul_comp _ _ _ r x _ }
  map_one' := by
    apply LinearMap.ext
    intro φ
    change φ ≫ groupRingRightMul (MonoidAlgebra.single (1:G)⁻¹ 1) = φ
    rw [inv_one,← MonoidAlgebra.one_def,groupRingRightMul_one,Category.comp_id]
  map_mul' g h := by
    apply LinearMap.ext
    intro φ
    change φ ≫ groupRingRightMul (MonoidAlgebra.single (g*h)⁻¹ 1) =
      (φ ≫ groupRingRightMul (MonoidAlgebra.single h⁻¹ 1)) ≫ groupRingRightMul (MonoidAlgebra.single g⁻¹ 1)
    rw [Category.assoc,groupRingRightMul_comp,MonoidAlgebra.single_mul_single,mul_inv_rev,one_mul]

abbrev repGroupDual (P : Rep.{u} ℚ G) := Rep.of (repGroupDualAction P)

def repGroupDualMap {P Q : Rep.{u} ℚ G} (f : P ⟶ Q) : repGroupDual Q ⟶ repGroupDual P := by
  let a : (Q ⟶ Rep.leftRegular ℚ G) →ₗ[ℚ] (P ⟶ Rep.leftRegular ℚ G) :=
    { toFun:=fun φ=>f ≫ φ
      map_add' x y := Preadditive.comp_add _ _ _ _ x y
      map_smul' r x := CategoryTheory.Linear.comp_smul _ _ _ f r x }
  refine Rep.ofHom ⟨a,?_⟩
  intro g
  apply LinearMap.ext
  intro φ
  change f ≫ (φ ≫ groupRingRightMul (MonoidAlgebra.single g⁻¹ 1)) =
    (f ≫ φ) ≫ groupRingRightMul (MonoidAlgebra.single g⁻¹ 1)
  exact (Category.assoc _ _ _).symm

@[simp] theorem repGroupDualMap_apply {P Q : Rep.{u} ℚ G} (f : P ⟶ Q) (φ : Q ⟶ Rep.leftRegular ℚ G) :
    (repGroupDualMap f).hom φ=f ≫ φ := rfl

def repGroupDualFunctor : (Rep.{u} ℚ G)ᵒᵖ ⥤ Rep.{u} ℚ G where
  obj P:=repGroupDual P.unop
  map f:=repGroupDualMap f.unop
  map_id P:=by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro φ
    change 𝟙 _ ≫ φ=φ
    exact Category.id_comp φ
  map_comp f g:=by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro φ
    change (g.unop ≫ f.unop) ≫ φ = g.unop ≫ f.unop ≫ φ
    exact Category.assoc _ _ _

instance repGroupDualFunctor_additive : (repGroupDualFunctor (G:=G)).Additive where
  map_add {P Q} f g := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro φ
    change (f.unop+g.unop) ≫ φ = f.unop ≫ φ+g.unop ≫ φ
    exact Preadditive.add_comp _ _ _ f.unop g.unop φ

@[simp] theorem repGroupDualMap_comp {P Q S : Rep.{u} ℚ G} (f : P ⟶ Q) (g : Q ⟶ S) :
    repGroupDualMap (f ≫ g)=repGroupDualMap g ≫ repGroupDualMap f := (repGroupDualFunctor (G:=G)).map_comp g.op f.op

@[simp] theorem repGroupDualMap_id (P : Rep.{u} ℚ G) :
    repGroupDualMap (𝟙 P)=𝟙 _ := (repGroupDualFunctor (G:=G)).map_id (op P)

@[simp] theorem repGroupDualMap_zero (P Q : Rep.{u} ℚ G) : repGroupDualMap (0:P ⟶ Q)=0 :=
  (repGroupDualFunctor (G:=G)).map_zero (op Q) (op P)

@[simp] theorem repGroupDualMap_smul {P Q : Rep.{u} ℚ G} (r : ℚ) (f : P ⟶ Q) :
    repGroupDualMap (r • f)=r • repGroupDualMap f := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro φ
  change (r • f) ≫ φ = r • (f ≫ φ)
  exact CategoryTheory.Linear.smul_comp _ _ _ r f φ

def repSignedDual (C : ChainComplex (Rep.{u} ℚ G) ℕ) : CochainComplex (Rep.{u} ℚ G) ℕ :=
  CochainComplex.of (fun p=>repGroupDual (C.X p))
    (fun p=>(-1:ℚ)^(p+1) • repGroupDualMap (C.d (p+1) p)) (by
      intro p
      rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,
        ← repGroupDualMap_comp,C.d_comp_d,repGroupDualMap_zero,smul_zero,smul_zero])

theorem repSignedDual_d (C : ChainComplex (Rep.{u} ℚ G) ℕ) (p : ℕ) :
    (repSignedDual C).d p (p+1)=(-1:ℚ)^(p+1) • repGroupDualMap (C.d (p+1) p) := by simp [repSignedDual]

set_option backward.isDefEq.respectTransparency false in
def repSignedDualMap {C D : ChainComplex (Rep.{u} ℚ G) ℕ} (f : C ⟶ D) :
    repSignedDual D ⟶ repSignedDual C :=
  CochainComplex.ofHom (fun p=>repGroupDualMap (f.f p)) (by
    intro p
    rw [repSignedDual_d,repSignedDual_d,CategoryTheory.Linear.comp_smul,CategoryTheory.Linear.smul_comp,
      ←repGroupDualMap_comp,←repGroupDualMap_comp,f.comm])

theorem repSignedDualMap_f {C D : ChainComplex (Rep.{u} ℚ G) ℕ} (f : C ⟶ D) (p : ℕ) :
    (repSignedDualMap f).f p=repGroupDualMap (f.f p) := rfl

@[simp] theorem repSignedDualMap_id (C : ChainComplex (Rep.{u} ℚ G) ℕ) :
    repSignedDualMap (𝟙 C)=𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext p
  exact repGroupDualMap_id _

theorem repSignedDualMap_comp {C D E : ChainComplex (Rep.{u} ℚ G) ℕ} (f : C ⟶ D) (g : D ⟶ E) :
    repSignedDualMap (f ≫ g)=repSignedDualMap g ≫ repSignedDualMap f := by
  apply HomologicalComplex.Hom.ext
  funext p
  exact repGroupDualMap_comp (f.f p) (g.f p)

set_option backward.isDefEq.respectTransparency false in
def repSignedDual_equivariantSingularIso {S : SSet.{u}} (A : SimplicialGroupAction G S) :
    repSignedDual (equivariantSimplicialComplex A) ≅ signedGroupRingDualComplex A :=
  HomologicalComplex.Hom.isoOfComponents (fun p=>Iso.refl (repGroupDual (equivariantChainDegree A p))) (by
    intro p q hpq
    have hq : q=p+1 := hpq.symm
    subst q
    rw [repSignedDual_d,signedGroupRingDualComplex_d,equivariantSimplicialComplex_d]
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.comp_id,Category.id_comp]
    rfl)

end Novikov
