module

public import Novikov.RelativeHomologySequence

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {X : TopCat.{u}}

abbrev insideChainDegree (A : Set X) (n : ℕ) := Finsupp.supported ℚ ℚ (singularInside A n)

def insideChainBoundary (A : Set X) (n : ℕ) : insideChainDegree A (n+1) →ₗ[ℚ] insideChainDegree A n :=
  (freeSimplicialBoundary (TopCat.toSSet.obj X) n).restrict (singularBoundary_preserves_inside A n)

def insideChainComplex (A : Set X) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (insideChainDegree A n))
    (fun n => ModuleCat.ofHom (insideChainBoundary A n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply Subtype.ext
      exact freeSimplicialBoundary_sq_zero (TopCat.toSSet.obj X) n c.1)

@[simp] lemma insideChainComplex_d (A : Set X) (n : ℕ) :
    (insideChainComplex A).d (n+1) n = ModuleCat.ofHom (insideChainBoundary A n) := by simp [insideChainComplex]

def singularSubspaceInsideMap (A : Set X) (n : ℕ) :
    freeSimplicialChain (TopCat.toSSet.obj (TopCat.of A)) n →ₗ[ℚ] insideChainDegree A n :=
  (freeSimplicialMap (singularSubspaceMap A) n).codRestrict _ (fun c => by
    change freeSimplicialMap (singularSubspaceMap A) n c ∈ Finsupp.supported ℚ ℚ (singularInside A n)
    rw [←singularSubspaceChain_range A n]
    exact ⟨c,rfl⟩)

def singularSubspaceInsideEquiv (A : Set X) (n : ℕ) :
    freeSimplicialChain (TopCat.toSSet.obj (TopCat.of A)) n ≃ₗ[ℚ] insideChainDegree A n :=
  LinearEquiv.ofBijective (singularSubspaceInsideMap A n) (by
    constructor
    · intro c d h
      have he := congrArg Subtype.val h
      change freeSimplicialMap (singularSubspaceMap A) n c = freeSimplicialMap (singularSubspaceMap A) n d at he
      rw [freeSimplicialMap_eq_mapDomain,freeSimplicialMap_eq_mapDomain] at he
      exact Finsupp.mapDomain_injective (singularSubspaceMap_injective A n) he
    · intro c
      have h : c.1 ∈ Finsupp.supported ℚ ℚ (singularInside A n) := c.2
      rw [←singularSubspaceChain_range A n] at h
      obtain ⟨d,hd⟩ := h
      exact ⟨d,Subtype.ext hd⟩)

def singularSubspaceInsideIso (A : Set X) : freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of A)) ≅ insideChainComplex A :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (singularSubspaceInsideEquiv A n).toModuleIso) (by
    intro i j hij
    have hi : i=j+1 := hij.symm
    subst i
    rw [freeSimplicialComplex_d,insideChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change freeSimplicialBoundary (TopCat.toSSet.obj X) j (freeSimplicialMap (singularSubspaceMap A) (j+1) c) =
      freeSimplicialMap (singularSubspaceMap A) j (freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of A)) j c)
    exact freeSimplicialMap_boundary (singularSubspaceMap A) j c)

def twoOpenCover (A B : Set X) (b : Bool) : Set X := if b then A else B

lemma singularInside_inter (A B : Set X) (n : ℕ) :
    singularInside (A ∩ B) n = singularInside A n ∩ singularInside B n := by
  ext s
  exact Set.subset_inter_iff

lemma smallTwoOpenCover (A B : Set X) (n : ℕ) :
    smallSingularSubmodule (twoOpenCover A B) n = insideChainDegree A n ⊔ insideChainDegree B n := by
  change Finsupp.supported ℚ ℚ {s | IsSmallSingularSimplex (twoOpenCover A B) n s} =
    Finsupp.supported ℚ ℚ (singularInside A n) ⊔ Finsupp.supported ℚ ℚ (singularInside B n)
  rw [←Finsupp.supported_union]
  apply congrArg (Finsupp.supported ℚ ℚ)
  ext s
  change (∃ b : Bool, singularSimplexRange X n s ⊆ twoOpenCover A B b) ↔ _
  constructor
  · rintro ⟨b,hb⟩
    cases b with
    | false => exact Or.inr (by simpa [twoOpenCover,singularInside] using hb)
    | true => exact Or.inl (by simpa [twoOpenCover,singularInside] using hb)
  · rintro (h | h)
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩

lemma insideChainDegree_inter (A B : Set X) (n : ℕ) :
    insideChainDegree (A ∩ B) n = insideChainDegree A n ⊓ insideChainDegree B n := by
  change Finsupp.supported ℚ ℚ (singularInside (A ∩ B) n) =
    Finsupp.supported ℚ ℚ (singularInside A n) ⊓ Finsupp.supported ℚ ℚ (singularInside B n)
  rw [←Finsupp.supported_inter,singularInside_inter]

def pairInsideChainComplex (A B : Set X) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (insideChainDegree A n × insideChainDegree B n))
    (fun n => ModuleCat.ofHom ((insideChainBoundary A n).prodMap (insideChainBoundary B n))) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply Prod.ext <;> apply Subtype.ext <;> apply freeSimplicialBoundary_sq_zero)

@[simp] lemma pairInsideChainComplex_d (A B : Set X) (n : ℕ) :
    (pairInsideChainComplex A B).d (n+1) n = ModuleCat.ofHom ((insideChainBoundary A n).prodMap (insideChainBoundary B n)) := by
  simp [pairInsideChainComplex]

def insideInterMapDegree (A B : Set X) (n : ℕ) : insideChainDegree (A∩B) n →ₗ[ℚ] insideChainDegree A n × insideChainDegree B n :=
  (Submodule.inclusion (show insideChainDegree (A∩B) n ≤ insideChainDegree A n by rw [insideChainDegree_inter]; exact inf_le_left)).prod
    (-(Submodule.inclusion (show insideChainDegree (A∩B) n ≤ insideChainDegree B n by rw [insideChainDegree_inter]; exact inf_le_right)))

def insideUnionMapDegree (A B : Set X) (n : ℕ) : insideChainDegree A n × insideChainDegree B n →ₗ[ℚ]
    smallSingularSubmodule (twoOpenCover A B) n :=
  (Submodule.inclusion (show insideChainDegree A n ≤ smallSingularSubmodule (twoOpenCover A B) n by rw [smallTwoOpenCover]; exact le_sup_left)).coprod
    (Submodule.inclusion (show insideChainDegree B n ≤ smallSingularSubmodule (twoOpenCover A B) n by rw [smallTwoOpenCover]; exact le_sup_right))

def insideInterChainMap (A B : Set X) : insideChainComplex (A∩B) ⟶ pairInsideChainComplex A B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (insideInterMapDegree A B n)) (by
    intro n
    rw [pairInsideChainComplex_d,insideChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change freeSimplicialBoundary (TopCat.toSSet.obj X) n (-c.1) = -(freeSimplicialBoundary (TopCat.toSSet.obj X) n c.1)
      rw [map_neg])

def insideUnionChainMap (A B : Set X) : pairInsideChainComplex A B ⟶ smallSingularComplex (twoOpenCover A B) :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (insideUnionMapDegree A B n)) (by
    intro n
    rw [pairInsideChainComplex_d,smallSingularComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change freeSimplicialBoundary (TopCat.toSSet.obj X) n (c.1.1+c.2.1) = _
    exact map_add _ _ _)

lemma insideInterUnion_zero (A B : Set X) : insideInterChainMap A B ≫ insideUnionChainMap A B = 0 := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  change c.1 + -c.1 = 0
  exact add_neg_cancel _

def mayerVietorisShortComplex (A B : Set X) : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
  ShortComplex.mk (insideInterChainMap A B) (insideUnionChainMap A B) (insideInterUnion_zero A B)

set_option backward.isDefEq.respectTransparency false in
theorem mayerVietorisShortExact (A B : Set X) : (mayerVietorisShortComplex A B).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range (insideInterMapDegree A B n) = LinearMap.ker (insideUnionMapDegree A B n)
    ext c
    constructor
    · rintro ⟨d,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change d.1 + -d.1 = 0
      exact add_neg_cancel _
    · intro hc
      have he : c.1.1 + c.2.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hc)
      have hneg : c.2.1 = -c.1.1 := eq_neg_of_add_eq_zero_right he
      have hd : c.1.1 ∈ insideChainDegree (A∩B) n := by
        rw [insideChainDegree_inter]
        exact ⟨c.1.2,by rw [←neg_neg c.1.1,←hneg]; exact Submodule.neg_mem _ c.2.2⟩
      refine ⟨⟨c.1.1,hd⟩,?_⟩
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact hneg.symm
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro c d h
    apply Subtype.ext
    exact congrArg (fun z : insideChainDegree A n × insideChainDegree B n => z.1.1) h
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro c
    let d : freeSimplicialChain (TopCat.toSSet.obj X) n := c.1
    have hc : d ∈ smallSingularSubmodule (twoOpenCover A B) n := c.2
    rw [smallTwoOpenCover,Submodule.mem_sup] at hc
    obtain ⟨a,ha,b,hb,hab⟩ := hc
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext hab⟩

theorem mayerVietorisSmallComparison (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hcov : A∪B = Set.univ) :
    QuasiIso (smallSingularInclusion (twoOpenCover A B)) := by
  apply smallSingularInclusion_quasiIso
  · intro i
    cases i with
    | false => exact hB
    | true => exact hA
  · intro x _
    have hx : x ∈ A∪B := hcov ▸ Set.mem_univ x
    rcases hx with ha | hb
    · exact Set.mem_iUnion.mpr ⟨true,ha⟩
    · exact Set.mem_iUnion.mpr ⟨false,hb⟩

end Novikov
