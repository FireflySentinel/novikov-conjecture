module

public import Novikov.TrivialOrbitClassifying
public import Mathlib.Algebra.Category.ModuleCat.Products

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex Opposite
open scoped Classical Simplicial DirectSum

namespace Novikov

universe u v

variable {C : Type u} [Category.{u} C] (R : ModuleCat.{max u v} ℚ)

set_option backward.isDefEq.respectTransparency false in
def constantNerveBarSimplicialIso :
    nerve C ⋙ sigmaConst.obj R ≅ simplicialModuleBar.{u,v} ((Functor.const C).obj R) :=
  NatIso.ofComponents (fun Δ => ModuleCat.coprodIsoDirectSum
    (fun _ : ModuleBarIndex (C:=C) Δ => R)) (by
      intro Δ Γ f
      apply Sigma.hom_ext
      intro x
      change Sigma.ι (fun _ : ModuleBarIndex (C:=C) Δ => R) x ≫
          (Sigma.map' ((nerve C).map f) (fun _ => 𝟙 R) ≫
            (ModuleCat.coprodIsoDirectSum (fun _ : ModuleBarIndex (C:=C) Γ => R)).hom) =
        Sigma.ι (fun _ : ModuleBarIndex (C:=C) Δ => R) x ≫
          ((ModuleCat.coprodIsoDirectSum (fun _ : ModuleBarIndex (C:=C) Δ => R)).hom ≫
            ModuleCat.ofHom (moduleBarMap.{u,v} ((Functor.const C).obj R) f))
      simp only [← Category.assoc, Sigma.ι_comp_map', Category.id_comp, ModuleCat.ι_coprodIsoDirectSum_hom]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      change DirectSum.lof ℚ (ModuleBarIndex (C:=C) Γ) (fun _ => (R : Type (max u v)))
          (((nerve C).map f) x) y =
        moduleBarMap.{u,v} ((Functor.const C).obj R) f
          (DirectSum.lof ℚ (ModuleBarIndex (C:=C) Δ) (fun _ => (R : Type (max u v))) x y)
      exact (moduleBarMap_lof.{u,v} ((Functor.const C).obj R) f x y).symm)

def constantNerveBarChainIso :
    (nerve C).chainComplex R ≅ moduleBarComplex.{u,v} ((Functor.const C).obj R) :=
  (alternatingFaceMapComplex _).mapIso (constantNerveBarSimplicialIso.{u,v} (C:=C) R)

def constantNerveBarHomologyIso (p : ℕ) :
    ((nerve C).chainComplex R).homology p ≅
      (moduleBarComplex.{u,v} ((Functor.const C).obj R)).homology p :=
  (homologyFunctor _ _ p).mapIso (constantNerveBarChainIso.{u,v} (C:=C) R)

variable (G : Type u) [Group G]

def trivialOrbitConstantBarHomologyIso (p : ℕ) (V : ModuleCat.{max u v} ℚ) :
    (moduleBarComplex.{u,v} ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).obj V)).homology p ≅
      ((nerve (SingleObj G)).chainComplex V).homology p :=
  (constantNerveBarHomologyIso.{u,v} V p).symm ≪≫ (trivialOrbitNerveHomologyIso G p V).symm

def trivialOrbitRationalBarHomologyIso (p : ℕ) :
    (moduleBarComplex.{u,u} ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).obj
      rationalCoefficient.{u})).homology p ≅ rationalHomology (classifyingSpace G) p :=
  trivialOrbitConstantBarHomologyIso.{u,u} G p rationalCoefficient.{u} ≪≫ classifyingSpaceHomologyComparison G p

end Novikov
