module

public import NovikovDefinitions.ProjectiveAdFunctor
public import NovikovDefinitions.ProjectiveStableChains
public import NovikovDefinitions.OrbitTransport

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open scoped Classical Simplicial

namespace Novikov

universe u v

open AdditiveAdjoint

variable {C D : Type u} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]

def canonicalProjectiveStableData (d : AdditiveAdjoint C) :=
  projectiveStableSemiSimplicialDataAt d.matrixAdjointData (canonicalZeroProjectiveChain C) (by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.Hom.ext
    funext i
    apply Karoubi.hom_ext
    apply Mat_.hom_ext
    intro j
    exact j.elim)

abbrev canonicalProjectiveStableChains (d : AdditiveAdjoint C) :=
  (canonicalProjectiveStableData d).stableChains

def canonicalProjectiveStableGenerator (d : AdditiveAdjoint C) (k : ℤ) (n : ℕ)
    (A : d.matrixAdjointData.ProjectiveAd k ⦋n⦌ₛ) :
    (canonicalProjectiveStableChains d).X ((n : ℤ)-k) :=
  ((canonicalProjectiveStableData d).relationSubmodule _).mkQ
    ((canonicalProjectiveStableData d).rawGenerator k n ((n : ℤ)-k) rfl A)

def IsCanonicalProjectiveStableMap (F : C ⥤ D) [F.Additive]
    (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))
    (L : canonicalProjectiveStableChains d ⟶ canonicalProjectiveStableChains d') : Prop :=
  ∀ (k : ℤ) (n : ℕ) (A : d.matrixAdjointData.ProjectiveAd k ⦋n⦌ₛ),
    ∃ B : d'.matrixAdjointData.ProjectiveAd k ⦋n⦌ₛ,
      B.val = mapProjectiveAdData F d d' h A.val ∧
      (L.f ((n : ℤ)-k)) (canonicalProjectiveStableGenerator d k n A) =
        canonicalProjectiveStableGenerator d' k n B

section Terminal

open Bost

variable (G : Type) [Group G]

abbrev TerminalTransport :=
  TransportCategory.Obj (AlgebraicTransport.trivialAction (G:=G)) (G ⧸ (⊤ : Subgroup G))

def terminalTransportPoint : TerminalTransport G := ⟨((1:G) : G ⧸ (⊤ : Subgroup G))⟩

def terminalTransportToRing : TerminalTransport G ⥤ SingleObj (L1GroupAlgebra G) where
  obj _ := SingleObj.star _
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

instance terminalTransportToRing_additive : (terminalTransportToRing G).Additive where
  map_add := rfl

abbrev TerminalAlgebraicTransport := AlgebraicTransport.Obj G (G ⧸ (⊤ : Subgroup G))

def terminalAlgebraicTransportToRing : TerminalAlgebraicTransport G ⥤ SingleObj (MonoidAlgebra ℂ G) where
  obj _ := SingleObj.star _
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

instance terminalAlgebraicTransportToRing_additive : (terminalAlgebraicTransportToRing G).Additive where
  map_add := rfl

end Terminal

end Novikov
