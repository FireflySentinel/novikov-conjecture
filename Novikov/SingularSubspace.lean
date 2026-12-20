module

public import Novikov.RelativeSmallChains

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity Topology
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u v

variable {X : TopCat.{u}}

def singularSubspaceIncl (B : Set X) : TopCat.of B ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def singularSubspaceMap (B : Set X) :
    TopCat.toSSet.obj (TopCat.of B) ⟶ TopCat.toSSet.obj X :=
  TopCat.toSSet.map (singularSubspaceIncl B)

lemma singularSubspaceMap_injective (B : Set X) (n : ℕ) :
    Function.Injective ((singularSubspaceMap B).app (op ⦋n⦌)) := by
  intro x y h
  have h' := congrArg (X.toSSetObjEquiv (op ⦋n⦌)) h
  apply ((TopCat.of B).toSSetObjEquiv (op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  exact ContinuousMap.congr_fun h' t

lemma singularSubspaceMap_inside_iff (A B : Set X) (n : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of B)) _⦋n⦌) :
    s ∈ singularInside ((Subtype.val : B → X) ⁻¹' A) n ↔
      (singularSubspaceMap B).app _ s ∈ singularInside A n := by
  constructor
  · intro h
    rintro _ ⟨t,rfl⟩
    exact h ⟨t,rfl⟩
  · intro h
    rintro _ ⟨t,rfl⟩
    exact h ⟨t,rfl⟩

lemma singularSubspaceMap_exists_lift (B : Set X) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (hs : s ∈ singularInside B n) :
    ∃ t : (TopCat.toSSet.obj (TopCat.of B)) _⦋n⦌, (singularSubspaceMap B).app _ t = s := by
  let f := X.toSSetObjEquiv (op ⦋n⦌) s
  let t : C(SimplexWeight ⦋n⦌,B) := ⟨fun x => ⟨f x,hs ⟨x,rfl⟩⟩,f.continuous.subtype_mk _⟩
  refine ⟨((TopCat.of B).toSSetObjEquiv (op ⦋n⦌)).symm t,?_⟩
  apply (X.toSSetObjEquiv (op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro x
  change (((TopCat.of B).toSSetObjEquiv (op ⦋n⦌)) (((TopCat.of B).toSSetObjEquiv (op ⦋n⦌)).symm t) x).1 = f x
  rw [Equiv.apply_symm_apply]
  rfl

lemma singularSubspaceMap_mem_inside (B : Set X) (n : ℕ) (s : (TopCat.toSSet.obj (TopCat.of B)) _⦋n⦌) :
    (singularSubspaceMap B).app _ s ∈ singularInside B n := by
  rintro _ ⟨t,rfl⟩
  exact ((TopCat.of B).toSSetObjEquiv (op ⦋n⦌) s t).2

lemma singularSubspaceChain_range (A : Set X) (n : ℕ) :
    LinearMap.range (freeSimplicialMap (singularSubspaceMap A) n) =
      Finsupp.supported ℚ ℚ (singularInside A n) := by
  ext c
  constructor
  · rintro ⟨b,rfl⟩
    rw [Finsupp.mem_supported]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := freeSimplicialMap_support _ _ _ _ hy
    exact singularSubspaceMap_mem_inside A n x
  · intro h
    let f := (singularSubspaceMap A).app (op ⦋n⦌)
    have hf := singularSubspaceMap_injective A n
    refine ⟨Finsupp.comapDomain f c hf.injOn,?_⟩
    rw [freeSimplicialMap_eq_mapDomain]
    apply Finsupp.mapDomain_comapDomain f hf
    intro s hs
    exact singularSubspaceMap_exists_lift A n s ((Finsupp.mem_supported ℚ c).mp h hs)

def relativeSingularDegreeQuotientEquiv (A : Set X) (n : ℕ) :
    (freeSimplicialChain (TopCat.toSSet.obj X) n ⧸
      LinearMap.range (freeSimplicialMap (singularSubspaceMap A) n)) ≃ₗ[ℚ] relativeSingularDegree A n :=
  (Submodule.quotEquivOfEq _ _ (singularSubspaceChain_range A n)).trans (basisQuotientEquiv (singularInside A n))

lemma singularSubspaceMap_small_iff (B : Set X) {ι : Type v} (U : ι → Set X) (n : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of B)) _⦋n⦌) :
    IsSmallSingularSimplex (fun i => (Subtype.val : B → X) ⁻¹' U i) n s ↔
      IsSmallSingularSimplex U n ((singularSubspaceMap B).app _ s) := by
  exact exists_congr (fun i => singularSubspaceMap_inside_iff (U i) B n s)

end Novikov
