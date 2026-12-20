module

public import Novikov.CompactMayerVietorisLimit
public import Novikov.CompactSupportCofinal
public import Novikov.MayerVietorisSupportComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u v

variable {X : TopCat.{u}} {ι : Type v} [Preorder ι]

abbrev relativeSetRestriction {A B : Set X} (h : A ⊆ B) : relativeCochainComplex B ⟶ relativeCochainComplex A :=
  dualRationalChainMap (relativePairComplexMap (𝟙 X) A B h)

def relativeCochainSetIso {A B : Set X} (h : A = B) : relativeCochainComplex A ≅ relativeCochainComplex B :=
  eqToIso (congrArg (relativeCochainComplex (X := X)) h)

set_option backward.isDefEq.respectTransparency false in
lemma relativeCochainSetIso_natural {A B A' B' : Set X} (eA : A = A') (eB : B = B') (h : A ⊆ B) (h' : A' ⊆ B') :
    relativeSetRestriction h ≫ (relativeCochainSetIso eA).hom = (relativeCochainSetIso eB).hom ≫ relativeSetRestriction h' := by
  subst A'
  subst B'
  simp [relativeCochainSetIso]

variable (K L : ι → Compacts X) (hK : Monotone K) (hL : Monotone L)

lemma compactMeet_compl [T2Space X] (K L : Compacts X) : ((K ⊓ L : Compacts X) : Set X)ᶜ = (K : Set X)ᶜ ∪ (L : Set X)ᶜ := by
  rw [Compacts.coe_inf,Set.compl_inter]

lemma compactJoin_compl (K L : Compacts X) : ((K ⊔ L : Compacts X) : Set X)ᶜ = (K : Set X)ᶜ ∩ (L : Set X)ᶜ := by
  rw [Compacts.coe_sup,Set.compl_union]

variable [T2Space X]

def compactMV₁Comparison (i : ι) : relativeCochainComplex (((K i ⊓ L i : Compacts X) : Set X)ᶜ) ⟶
    (relativeCohomologyMayerVietorisShortComplex ((K i : Set X)ᶜ) ((L i : Set X)ᶜ)).X₁ :=
  (relativeCochainSetIso (compactMeet_compl (K i) (L i))).hom ≫ relativeOpenUnionCochainMap ((K i : Set X)ᶜ) ((L i : Set X)ᶜ)

def compactMV₃Comparison (i : ι) : relativeCochainComplex (((K i ⊔ L i : Compacts X) : Set X)ᶜ) ⟶
    (relativeCohomologyMayerVietorisShortComplex ((K i : Set X)ᶜ) ((L i : Set X)ᶜ)).X₃ :=
  (relativeCochainSetIso (compactJoin_compl (K i) (L i))).hom ≫ relativeInterCochainComparison ((K i : Set X)ᶜ) ((L i : Set X)ᶜ)

set_option backward.isDefEq.respectTransparency false in
lemma compactMV₁Comparison_natural {i j : ι} (hij : i ≤ j) :
    relativeSupportCochainMap (X := X) (K i ⊓ L i : Compacts X) (K j ⊓ L j : Compacts X) (inf_le_inf (hK hij) (hL hij)) ≫ compactMV₁Comparison K L j =
      compactMV₁Comparison K L i ≫ (relativeMayerVietorisTransition (Set.compl_subset_compl.mpr (hK hij)) (Set.compl_subset_compl.mpr (hL hij))).τ₁ := by
  unfold compactMV₁Comparison
  have ha : (K j : Set X)ᶜ ⊆ (K i : Set X)ᶜ := Set.compl_subset_compl.mpr (hK hij)
  have hb : (L j : Set X)ᶜ ⊆ (L i : Set X)ᶜ := Set.compl_subset_compl.mpr (hL hij)
  have he := relativeCochainSetIso_natural (compactMeet_compl (K j) (L j)) (compactMeet_compl (K i) (L i))
    (Set.compl_subset_compl.mpr (show (K i ⊓ L i : Set X) ⊆ (K j ⊓ L j : Set X) from inf_le_inf (hK hij) (hL hij))) (Set.union_subset_union ha hb)
  change relativeSetRestriction _ ≫ _ ≫ _ = _
  rw [←Category.assoc,he,Category.assoc,relativeOpenUnionCochainMap_natural ha hb,←Category.assoc]

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma compactMV₃Comparison_natural {i j : ι} (hij : i ≤ j) :
    relativeSupportCochainMap (X := X) (K i ⊔ L i : Compacts X) (K j ⊔ L j : Compacts X) (sup_le_sup (hK hij) (hL hij)) ≫ compactMV₃Comparison K L j =
      compactMV₃Comparison K L i ≫ (relativeMayerVietorisTransition (Set.compl_subset_compl.mpr (hK hij)) (Set.compl_subset_compl.mpr (hL hij))).τ₃ := by
  unfold compactMV₃Comparison
  have ha : (K j : Set X)ᶜ ⊆ (K i : Set X)ᶜ := Set.compl_subset_compl.mpr (hK hij)
  have hb : (L j : Set X)ᶜ ⊆ (L i : Set X)ᶜ := Set.compl_subset_compl.mpr (hL hij)
  have he := relativeCochainSetIso_natural (compactJoin_compl (K j) (L j)) (compactJoin_compl (K i) (L i))
    (Set.compl_subset_compl.mpr (show (K i ⊔ L i : Set X) ⊆ (K j ⊔ L j : Set X) from sup_le_sup (hK hij) (hL hij))) (Set.inter_subset_inter ha hb)
  change relativeSetRestriction _ ≫ _ ≫ _ = _
  rw [←Category.assoc,he,Category.assoc,relativeInterCochainComparison_natural ha hb,←Category.assoc]

set_option backward.isDefEq.respectTransparency false in
def compactMV₁Iso (n : ℕ) : compactSupportCohomologyFunctor (fun i => K i ⊓ L i) (fun _ _ h => inf_le_inf (hK h) (hL h)) n ≅ compactMV₁ K L hK hL n :=
  NatIso.ofComponents (fun i => by
    let e := relativeCochainSetIso (compactMeet_compl (K i) (L i))
    have : QuasiIso (relativeOpenUnionCochainMap ((K i : Set X)ᶜ) ((L i : Set X)ᶜ)) :=
      relativeOpenUnionCochainMap_quasiIso _ _ (K i).isCompact.isClosed.isOpen_compl (L i).isCompact.isClosed.isOpen_compl
    have : QuasiIso (compactMV₁Comparison K L i) := by
      unfold compactMV₁Comparison
      exact (_root_.quasiIso_iff_comp_left e.hom (relativeOpenUnionCochainMap ((K i : Set X)ᶜ) ((L i : Set X)ᶜ))).mpr inferInstance
    exact asIso (HomologicalComplex.homologyMap (compactMV₁Comparison K L i) n)) (fun {i j} f => by
      have he := congrArg (fun α => HomologicalComplex.homologyMap α n) (compactMV₁Comparison_natural K L hK hL (leOfHom f))
      rw [HomologicalComplex.homologyMap_comp,HomologicalComplex.homologyMap_comp] at he
      exact he)

set_option backward.isDefEq.respectTransparency false in
def compactMV₃Iso (n : ℕ) : compactSupportCohomologyFunctor (fun i => K i ⊔ L i) (fun _ _ h => sup_le_sup (hK h) (hL h)) n ≅ compactMV₃ K L hK hL n :=
  NatIso.ofComponents (fun i => by
    let e := relativeCochainSetIso (compactJoin_compl (K i) (L i))
    have : QuasiIso (relativeInterCochainComparison ((K i : Set X)ᶜ) ((L i : Set X)ᶜ)) := relativeInterCochainComparison_quasiIso _ _
    have : QuasiIso (compactMV₃Comparison K L i) := by
      unfold compactMV₃Comparison
      exact (_root_.quasiIso_iff_comp_left e.hom (relativeInterCochainComparison ((K i : Set X)ᶜ) ((L i : Set X)ᶜ))).mpr inferInstance
    exact asIso (HomologicalComplex.homologyMap (compactMV₃Comparison K L i) n)) (fun {i j} f => by
      have he := congrArg (fun α => HomologicalComplex.homologyMap α n) (compactMV₃Comparison_natural K L hK hL (leOfHom f))
      rw [HomologicalComplex.homologyMap_comp,HomologicalComplex.homologyMap_comp] at he
      exact he)

end Novikov
