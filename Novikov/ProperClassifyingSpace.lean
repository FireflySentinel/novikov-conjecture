module

public import NovikovDefinitions.FiniteSubgroup

public import Novikov.Assembly
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

@[expose] public section

noncomputable section

open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial Classical

namespace Novikov

universe u

variable (G : Type u) [Group G]

def ProperOrbitVertex := Σ H : FiniteSubgroup G, G ⧸ H.val

instance : MulAction G (ProperOrbitVertex G) where
  smul g v := ⟨v.1,g • v.2⟩
  one_smul v := Sigma.ext rfl (heq_of_eq (one_smul G v.2))
  mul_smul g h v := Sigma.ext rfl (heq_of_eq (mul_smul g h v.2))

def properClassifyingSSet : SSet.{u} := nerve (Codiscrete (ProperOrbitVertex G))

def properClassifyingAction (g : G) : properClassifyingSSet G ⟶ properClassifyingSSet G :=
  nerveMap (Codiscrete.functorOfFun (fun v : ProperOrbitVertex G => g • v))

variable {G}

def fixedProperVertices (K : Subgroup G) := {v : ProperOrbitVertex G // ∀ g : K, (g : G) • v=v}

def properFixedVertex (K : Subgroup G) [Finite K] : fixedProperVertices K := by
  refine ⟨⟨⟨K,inferInstance⟩,((1:G) : G ⧸ K)⟩,?_⟩
  intro g
  have hg : (g : G) ∈ MulAction.stabilizer G ((1:G):G ⧸ K) := (MulAction.stabilizer_quotient K).symm ▸ g.property
  change (⟨⟨K,inferInstance⟩,(g : G) • ((1:G) : G ⧸ K)⟩ : Σ H : FiniteSubgroup G, G ⧸ H.val) = ⟨⟨K,inferInstance⟩,((1:G) : G ⧸ K)⟩
  exact Sigma.ext rfl (heq_of_eq hg)

theorem fixedProperVertices_finite_of_nonempty (K : Subgroup G) (v : fixedProperVertices K) : Finite K := by
  let H := v.val.1.val
  let x : G ⧸ H := v.val.2
  let : Finite H := v.val.1.property
  let : Finite (MulAction.stabilizer G x) := finiteOrbitStabilizer G H x
  let f : K → MulAction.stabilizer G x := fun g => ⟨g.val,by
    have h := v.property g
    change @Sigma.mk (FiniteSubgroup G) (fun H => G ⧸ H.val) v.val.1 ((g : G) • x)=
      @Sigma.mk (FiniteSubgroup G) (fun H => G ⧸ H.val) v.val.1 x at h
    exact eq_of_heq (Sigma.mk.inj h).2⟩
  exact Finite.of_injective f (fun g h e => Subtype.ext (congrArg (fun z : MulAction.stabilizer G x => z.val) e))

theorem fixedProperVertices_isEmpty (K : Subgroup G) (h : ¬Finite K) : IsEmpty (fixedProperVertices K) :=
  ⟨fun v => h (fixedProperVertices_finite_of_nonempty K v)⟩

def fixedProperNerve (K : Subgroup G) : SSet.{u} := nerve (Codiscrete (fixedProperVertices K))

def fixedProperInclusion (K : Subgroup G) : fixedProperNerve K ⟶ properClassifyingSSet G :=
  nerveMap (Codiscrete.functorOfFun Subtype.val)

def fixedProperContraction (K : Subgroup G) [Finite K] :
    SSet.Homotopy (nerveMap (𝟭 (Codiscrete (fixedProperVertices K))))
      (nerveMap ((CategoryTheory.Functor.const _).obj (Codiscrete.mk (properFixedVertex K)))) :=
  nerveNaturalHomotopy (Codiscrete.natTrans)

theorem fixedProperNerve_isEmpty (K : Subgroup G) (h : ¬Finite K) (Δ : SimplexCategoryᵒᵖ) :
    IsEmpty ((fixedProperNerve K).obj Δ) :=
  ⟨fun p => (fixedProperVertices_isEmpty K h).false (p.obj 0).as⟩

theorem fixedProper_simplex_fixed (K : Subgroup G) (Δ : SimplexCategoryᵒᵖ)
    (p : (fixedProperNerve K).obj Δ) (g : K) :
    (properClassifyingAction G g).app Δ ((fixedProperInclusion K).app Δ p)=(fixedProperInclusion K).app Δ p := by
  fapply CategoryTheory.Functor.ext
  · intro i
    exact congrArg Codiscrete.mk ((p.obj i).as.property g)
  · intro i j f
    exact Subsingleton.elim _ _

def properFixedSubcomplex (K : Subgroup G) : (properClassifyingSSet G).Subcomplex where
  obj Δ := {p | ∀ i : Fin (Δ.unop.len+1), ∀ g : K, (g:G) • (p.obj i).as=(p.obj i).as}
  map f p hp := by
    intro i g
    exact hp ((SimplexCategory.toCat.map f.unop).toFunctor.obj i) g

def fixedNerveToSubcomplex (K : Subgroup G) : fixedProperNerve K ⟶ (properFixedSubcomplex K : SSet.{u}) where
  app Δ := TypeCat.ofHom fun p => ⟨(fixedProperInclusion K).app Δ p,fun i g => (p.obj i).as.property g⟩
  naturality Δ Γ f := by
    apply ConcreteCategory.hom_ext _ _
    intro p
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((fixedProperInclusion K).naturality f) p

theorem fixedNerveToSubcomplex_bijective (K : Subgroup G) (Δ : SimplexCategoryᵒᵖ) :
    Function.Bijective ((fixedNerveToSubcomplex K).app Δ) := by
  constructor
  · intro p q hp
    have hp' := congrArg Subtype.val hp
    fapply CategoryTheory.Functor.ext
    · intro i
      apply (codiscreteEquiv).injective
      apply Subtype.ext
      exact congrArg (fun x : ComposableArrows (Codiscrete (ProperOrbitVertex G)) Δ.unop.len => (x.obj i).as) hp'
    · intro i j f
      exact Subsingleton.elim _ _
  · intro p
    let q : ComposableArrows (Codiscrete (fixedProperVertices K)) Δ.unop.len :=
      Codiscrete.functor (fun i => ⟨(p.val.obj i).as,p.property i⟩)
    refine ⟨q,Subtype.ext ?_⟩
    fapply CategoryTheory.Functor.ext
    · intro i
      exact (Codiscrete.mk_as _).symm
    · intro i j f
      exact Subsingleton.elim _ _

def fixedNerveSubcomplexIso (K : Subgroup G) : fixedProperNerve K ≅ (properFixedSubcomplex K : SSet.{u}) :=
  NatIso.ofComponents (fun Δ => Equiv.toIso (Equiv.ofBijective ((fixedNerveToSubcomplex K).app Δ)
    (fixedNerveToSubcomplex_bijective K Δ))) (fun {_ _} f => (fixedNerveToSubcomplex K).naturality f)

end Novikov
