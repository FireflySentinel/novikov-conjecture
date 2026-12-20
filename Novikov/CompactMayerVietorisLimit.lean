module

public import Novikov.DirectedModuleFunctor
public import Novikov.MayerVietorisTransition
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Topology.Sets.Compacts

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u v

variable {X : TopCat.{u}} {ι : Type v} [Preorder ι]

def compactRelativeMayerVietoris (K L : ι → Compacts X) (hK : Monotone K) (hL : Monotone L) :
    ι ⥤ ShortComplex (CochainComplex (ModuleCat.{u} ℚ) ℕ) where
  obj i := relativeCohomologyMayerVietorisShortComplex ((K i : Set X)ᶜ) ((L i : Set X)ᶜ)
  map f := relativeMayerVietorisTransition (Set.compl_subset_compl.mpr (hK (leOfHom f))) (Set.compl_subset_compl.mpr (hL (leOfHom f)))
  map_id i := relativeMayerVietorisTransition_id ((K i : Set X)ᶜ) ((L i : Set X)ᶜ)
  map_comp f g := (relativeMayerVietorisTransition_comp
    (Set.compl_subset_compl.mpr (hK (leOfHom g))) (Set.compl_subset_compl.mpr (hL (leOfHom g)))
    (Set.compl_subset_compl.mpr (hK (leOfHom f))) (Set.compl_subset_compl.mpr (hL (leOfHom f)))).symm

variable (K L : ι → Compacts X) (hK : Monotone K) (hL : Monotone L)

abbrev compactMV₁ (n : ℕ) : ι ⥤ ModuleCat.{u} ℚ := compactRelativeMayerVietoris K L hK hL ⋙ ShortComplex.π₁ ⋙ homologyFunctor _ _ n
abbrev compactMV₂ (n : ℕ) : ι ⥤ ModuleCat.{u} ℚ := compactRelativeMayerVietoris K L hK hL ⋙ ShortComplex.π₂ ⋙ homologyFunctor _ _ n
abbrev compactMV₃ (n : ℕ) : ι ⥤ ModuleCat.{u} ℚ := compactRelativeMayerVietoris K L hK hL ⋙ ShortComplex.π₃ ⋙ homologyFunctor _ _ n

set_option backward.isDefEq.respectTransparency false in
def compactMVFirst (n : ℕ) : compactMV₁ K L hK hL n ⟶ compactMV₂ K L hK hL n :=
  Functor.whiskerLeft (compactRelativeMayerVietoris K L hK hL) (Functor.whiskerRight ShortComplex.π₁Toπ₂ (homologyFunctor _ _ n))

set_option backward.isDefEq.respectTransparency false in
def compactMVSecond (n : ℕ) : compactMV₂ K L hK hL n ⟶ compactMV₃ K L hK hL n :=
  Functor.whiskerLeft (compactRelativeMayerVietoris K L hK hL) (Functor.whiskerRight ShortComplex.π₂Toπ₃ (homologyFunctor _ _ n))

set_option backward.isDefEq.respectTransparency false in
def compactMVConnecting (n : ℕ) : compactMV₃ K L hK hL n ⟶ compactMV₁ K L hK hL (n+1) where
  app i := (relativeCohomologyMayerVietorisShortExact ((K i : Set X)ᶜ) ((L i : Set X)ᶜ)).δ n (n+1) (by simp)
  naturality {_ _} f := (relativeMayerVietorisConnecting_natural (Set.compl_subset_compl.mpr (hK (leOfHom f)))
    (Set.compl_subset_compl.mpr (hL (leOfHom f))) n).symm

set_option backward.isDefEq.respectTransparency false in
lemma compactMVConnectingMap_of (n : ℕ) (i : ι) (a : (compactMV₃ K L hK hL n).obj i) :
    moduleFunctorDirectLimitMap (compactMVConnecting K L hK hL n) (moduleFunctorDirectLimitOf (compactMV₃ K L hK hL n) i a) =
      moduleFunctorDirectLimitOf (compactMV₁ K L hK hL (n+1)) i
        ((relativeCohomologyMayerVietorisShortExact ((K i : Set X)ᶜ) ((L i : Set X)ᶜ)).δ n (n+1) (by simp) a) :=
  moduleFunctorDirectLimitMap_of' (compactMVConnecting K L hK hL n) i a

variable [IsDirectedOrder ι]

set_option backward.isDefEq.respectTransparency false in
theorem compactMVLimit_mono₀ : Function.Injective (moduleFunctorDirectLimitMap (compactMVFirst K L hK hL 0)) := by
  apply moduleFunctorDirectLimit_injective
  intro i
  let S := relativeCohomologyMayerVietorisShortComplex ((K i : Set X)ᶜ) ((L i : Set X)ᶜ)
  have h : S.ShortExact := relativeCohomologyMayerVietorisShortExact _ _
  have : Mono S.f := h.mono_f
  have : Epi S.g := h.epi_g
  have : Mono (S.f.f 0) := (h.map (eval (ModuleCat.{u} ℚ) (ComplexShape.up ℕ) 0)).mono_f
  have hi := mono_homologyMap_of_mono_of_not_rel S.f 0 (by intro j; simp)
  exact (ModuleCat.mono_iff_injective _).mp hi

set_option backward.isDefEq.respectTransparency false in
theorem compactMVLimit_exact₁ (n : ℕ) :
    Function.Exact (moduleFunctorDirectLimitMap (compactMVConnecting K L hK hL n)) (moduleFunctorDirectLimitMap (compactMVFirst K L hK hL (n+1))) := by
  apply moduleFunctorDirectLimit_exact
  intro i
  have he := (relativeCohomologyMayerVietorisShortExact ((K i : Set X)ᶜ) ((L i : Set X)ᶜ)).homology_exact₁ n (n+1) (by simp)
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he

set_option backward.isDefEq.respectTransparency false in
theorem compactMVLimit_exact₂ (n : ℕ) :
    Function.Exact (moduleFunctorDirectLimitMap (compactMVFirst K L hK hL n)) (moduleFunctorDirectLimitMap (compactMVSecond K L hK hL n)) := by
  apply moduleFunctorDirectLimit_exact
  intro i
  have he := (relativeCohomologyMayerVietorisShortExact ((K i : Set X)ᶜ) ((L i : Set X)ᶜ)).homology_exact₂ n
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he

set_option backward.isDefEq.respectTransparency false in
theorem compactMVLimit_exact₃ (n : ℕ) :
    Function.Exact (moduleFunctorDirectLimitMap (compactMVSecond K L hK hL n)) (moduleFunctorDirectLimitMap (compactMVConnecting K L hK hL n)) := by
  apply moduleFunctorDirectLimit_exact
  intro i
  have he := (relativeCohomologyMayerVietorisShortExact ((K i : Set X)ᶜ) ((L i : Set X)ᶜ)).homology_exact₃ n (n+1) (by simp)
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he

end Novikov
