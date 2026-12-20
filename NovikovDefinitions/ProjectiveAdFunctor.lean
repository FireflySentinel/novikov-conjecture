module

public import NovikovDefinitions.ProjectiveCobordism
public import NovikovDefinitions.RelativeExtension

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open scoped Classical Simplicial

namespace Novikov

universe u v w

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))

def mapQuasiSymmetric (X : AdditiveAdjoint.ProjectiveChain (C:=Mat_ C)) (n : ℤ) :
    d.matrixAdjointData.QuasiSymmetricStructure X n →+
      d'.matrixAdjointData.QuasiSymmetricStructure ((projectiveChainMapFunctor F).obj X) n where
  toFun p := (mapGradedPairing F d d' h X n p.1,
    fun s => mapGradedPairing F d d' h X (n+(s+1 : ℕ)) (p.2 s))
  map_zero' := by
    apply Prod.ext
    · exact map_zero _
    · funext s
      exact map_zero _
  map_add' p q := by
    apply Prod.ext
    · exact map_add _ _ _
    · funext s
      exact map_add _ _ _

def mapProjectiveAdData {k : ℤ} {S : SemiSimplexCategory}
    (A : d.matrixAdjointData.ProjectiveAdData k S) :
    d'.matrixAdjointData.ProjectiveAdData k S where
  chain := A.chain ⋙ projectiveChainMapFunctor F
  pairing E := mapQuasiSymmetric F d d' h (A.chain.obj E) ((E.left.len : ℤ)-k) (A.pairing E)



def canonicalZeroMatrix (C : Type u) [Category.{v} C] [Preadditive C] : Mat_ C :=
  ⟨Empty,fun x => nomatch x⟩

def canonicalZeroProjective (C : Type u) [Category.{v} C] [Preadditive C] : Karoubi (Mat_ C) :=
  ⟨canonicalZeroMatrix C,0,zero_comp⟩

def canonicalZeroProjectiveChain (C : Type u) [Category.{v} C] [Preadditive C] :
    AdditiveAdjoint.ProjectiveChain (C:=Mat_ C) where
  X _ := canonicalZeroProjective C
  d _ _ := 0

end Novikov
