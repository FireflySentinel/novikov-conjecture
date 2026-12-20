module

public import NovikovDefinitions.SemiSimplicialChains

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite HomologicalComplex
open scoped Classical Simplicial

namespace Novikov

universe u

def stableRationalFree : Type u ⥤ ModuleCat.{u} ℚ where
  obj X := ModuleCat.of ℚ (X →₀ ℚ)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ f)
  map_id X := by
    apply ModuleCat.hom_ext
    exact Finsupp.lmapDomain_id ℚ ℚ
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact Finsupp.lmapDomain_comp ℚ ℚ f g

structure RationalStableSemiSimplicialData where
  level : ℤ → SemiSimplexCategoryᵒᵖ ⥤ Type u
  isBase : ∀ k n, (level k).obj (op ⦋n⦌ₛ) → Prop
  isSuspension : ∀ k n, (level k).obj (op ⦋n⦌ₛ) → (level (k+1)).obj (op ⦋n+1⦌ₛ) → Prop

def stableLevelEmbedding (k : ℤ) :
    ComplexShape.Embedding (ComplexShape.down ℕ) (ComplexShape.down ℤ) :=
  ComplexShape.Embedding.mk' _ _ (fun n => (n:ℤ)-k)
    (fun a b h => by change (a:ℤ)-k=(b:ℤ)-k at h; omega)
    (fun a b => by change b+1=a ↔ (b:ℤ)-k+1=(a:ℤ)-k; omega)

namespace RationalStableSemiSimplicialData

variable (P : RationalStableSemiSimplicialData.{u})

def levelChains (k : ℤ) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  semiSimplicialModuleChains ((P.level k) ⋙ stableRationalFree.{u})

abbrev shiftedLevelChains (k : ℤ) : ChainComplex (ModuleCat.{u} ℚ) ℤ :=
  (P.levelChains k).extend (stableLevelEmbedding k)

abbrev rawChains : ChainComplex (ModuleCat.{u} ℚ) ℤ :=
  ∐ P.shiftedLevelChains

def rawGenerator (k : ℤ) (n : ℕ) (j : ℤ) (h : (n:ℤ)-k=j)
    (x : (P.level k).obj (op ⦋n⦌ₛ)) : P.rawChains.X j :=
  ((Sigma.ι P.shiftedLevelChains k).f j)
    (((P.levelChains k).extendXIso (stableLevelEmbedding k) h).inv (Finsupp.single x (1:ℚ)))

def relations (j : ℤ) : Set (P.rawChains.X j) :=
  {v | (∃ (k : ℤ) (n : ℕ) (x : (P.level k).obj (op ⦋n⦌ₛ)) (h : (n:ℤ)-k=j),
      P.isBase k n x ∧ v = P.rawGenerator k n j h x) ∨
    (∃ (k : ℤ) (n : ℕ) (x : (P.level k).obj (op ⦋n⦌ₛ))
      (y : (P.level (k+1)).obj (op ⦋n+1⦌ₛ)) (h : (n:ℤ)-k=j),
      P.isSuspension k n x y ∧ v = P.rawGenerator (k+1) (n+1) j (by omega) y -
        P.rawGenerator k n j h x)}

def relationSubmodule (j : ℤ) : Submodule ℚ (P.rawChains.X j) :=
  Submodule.span ℚ (P.relations j ∪ (P.rawChains.d (j+1) j).hom '' P.relations (j+1))

def stableD (n m : ℤ) :
    (P.rawChains.X n ⧸ P.relationSubmodule n) →ₗ[ℚ] (P.rawChains.X m ⧸ P.relationSubmodule m) :=
  (P.relationSubmodule n).mapQ (P.relationSubmodule m) (P.rawChains.d n m).hom
    (by
      by_cases h : n=m+1
      · subst n
        rw [relationSubmodule,Submodule.span_le]
        rintro x (hx | ⟨y,hy,rfl⟩)
        · exact Submodule.subset_span (Or.inr ⟨x,hx,rfl⟩)
        · have hz := ConcreteCategory.congr_hom (P.rawChains.d_comp_d (m+1+1) (m+1) m) y
          change (P.rawChains.d (m+1) m).hom ((P.rawChains.d (m+1+1) (m+1)).hom y) = 0 at hz
          change (P.rawChains.d (m+1) m).hom ((P.rawChains.d (m+1+1) (m+1)).hom y) ∈ P.relationSubmodule m
          rw [hz]
          exact Submodule.zero_mem _
      · have hz := P.rawChains.shape n m (fun hh => h hh.symm)
        rw [hz]
        intro x _
        change (0 : P.rawChains.X m) ∈ P.relationSubmodule m
        exact Submodule.zero_mem _)

def stableChains : ChainComplex (ModuleCat.{u} ℚ) ℤ where
  X j := ModuleCat.of ℚ (P.rawChains.X j ⧸ P.relationSubmodule j)
  d n m := ModuleCat.ofHom (P.stableD n m)
  shape n m h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := (P.relationSubmodule n).mkQ_surjective z
    change (P.relationSubmodule m).mkQ ((P.rawChains.d n m).hom x) = 0
    rw [P.rawChains.shape n m h]
    simp
  d_comp_d' n m k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := (P.relationSubmodule n).mkQ_surjective z
    change (P.relationSubmodule k).mkQ ((P.rawChains.d m k).hom ((P.rawChains.d n m).hom x)) = 0
    have h := ConcreteCategory.congr_hom (P.rawChains.d_comp_d n m k) x
    change (P.rawChains.d m k).hom ((P.rawChains.d n m).hom x) = 0 at h
    rw [h,map_zero]

end RationalStableSemiSimplicialData

end Novikov
