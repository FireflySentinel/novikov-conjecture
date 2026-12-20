module

public import Novikov.CompactMayerVietorisEndpoints

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

def relativeCocycleSetCongr {A B : Set X} (h : A = B) (n : ℕ) (φ : relativeCocycle A n) : relativeCocycle B n :=
  h ▸ φ

set_option backward.isDefEq.respectTransparency false in
lemma relativeCocycleSetCongr_inclusion {A B : Set X} (h : A = B) (n : ℕ) (φ : relativeCocycle A n) :
    relativeCocycleInclusion B n (relativeCocycleSetCongr h n φ) = relativeCocycleInclusion A n φ := by
  subst B
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma relativeCochainSetIso_cochainClass {A B : Set X} (h : A = B) (n : ℕ) (φ : relativeCocycle A n) :
    HomologicalComplex.homologyMap (relativeCochainSetIso h).hom n (cochainClass (relativeCochainComplex A) n φ) =
      cochainClass (relativeCochainComplex B) n (relativeCocycleSetCongr h n φ) := by
  subst B
  simp only [relativeCochainSetIso,eqToIso_refl,Iso.refl_hom,HomologicalComplex.homologyMap_id,ModuleCat.id_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma relativeCohomologySetIso_cochainClass {K L : Compacts X} (h : K = L) (n : ℕ) (φ : relativeCocycle ((K : Set X)ᶜ) n) :
    (eqToIso (congrArg (fun J : Compacts X => relativeCohomology ((J : Set X)ᶜ) n) h)).hom (cochainClass (relativeCochainComplex ((K : Set X)ᶜ)) n φ) =
      cochainClass (relativeCochainComplex ((L : Set X)ᶜ)) n (relativeCocycleSetCongr (congrArg (fun J : Compacts X => (J : Set X)ᶜ) h) n φ) := by
  subst L
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma relativeCohomologySetIso_cochainClass_set {A B : Set X} (h : A = B) (n : ℕ) (φ : relativeCocycle A n) :
    (eqToIso (congrArg (fun J : Set X => relativeCohomology J n) h)).hom (cochainClass (relativeCochainComplex A) n φ) =
      cochainClass (relativeCochainComplex B) n (relativeCocycleSetCongr h n φ) := by
  subst B
  rfl

end Novikov
