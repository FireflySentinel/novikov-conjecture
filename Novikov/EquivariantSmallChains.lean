module

public import Novikov.GroupRingCapFinite
public import Novikov.SmallChainComparison
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Representation
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u v

variable {G : Type u} [Group G] {X Y : TopCat.{u}} (f : X ⟶ classifyingSpace G) {ι : Type v}
    (U : ι → Set X)

abbrev baseSmallSimplexSet (q : ℕ) : Set ((TopCat.toSSet.obj X) _⦋q⦌) :=
  {x | IsSmallSingularSimplex U q x}

theorem baseSmallSimplexSet_face (q : ℕ) (i : Fin (q+2))
    (s : (TopCat.toSSet.obj X) _⦋q+1⦌) (hs : s ∈ baseSmallSimplexSet U (q+1)) :
    (TopCat.toSSet.obj X).δ i s ∈ baseSmallSimplexSet U q := by
  obtain ⟨k,hk⟩ := hs
  exact ⟨k,(singularSimplex_face_range_subset X q s i).trans hk⟩

def coverSmallDegree (q : ℕ) : Rep.{u} ℚ G :=
  Rep.of (coverSupportedRep (classifyingCoverSingularFreeOrbit f) q (baseSmallSimplexSet U q)).toRepresentation

def coverSmallBoundary (q : ℕ) : coverSmallDegree f U (q+1) ⟶ coverSmallDegree f U q :=
  Rep.ofHom ⟨{
    toFun := fun c=>⟨freeSimplicialBoundary (classifyingCoverSingular f) q c.val,
      coverSupported_boundary q _ _ (fun i x hx=>baseSmallSimplexSet_face U q i x hx) c.val c.property⟩
    map_add' := fun x y=>Subtype.ext (map_add (freeSimplicialBoundary (classifyingCoverSingular f) q) x.val y.val)
    map_smul' := fun r x=>Subtype.ext (map_smul (freeSimplicialBoundary (classifyingCoverSingular f) q) r x.val) },by
    intro g
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact Rep.hom_comm_apply (equivariantChainBoundary (classifyingCoverSingularAction f) q) g c.val⟩

def coverSmallComplex : ChainComplex (Rep.{u} ℚ G) ℕ :=
  ChainComplex.of (coverSmallDegree f U) (coverSmallBoundary f U) (by
    intro q
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact freeSimplicialBoundary_sq_zero (classifyingCoverSingular f) q c.val)

def coverSmallInclusion : coverSmallComplex f U ⟶ equivariantSimplicialComplex (classifyingCoverSingularAction f) :=
  ChainComplex.ofHom (fun q=>Rep.ofHom ⟨(coverSupportedRep (classifyingCoverSingularFreeOrbit f) q
    (baseSmallSimplexSet U q)).toSubmodule.subtype,by intro g; rfl⟩) (by
      intro q
      rw [equivariantSimplicialComplex_d]
      simp only [coverSmallComplex,ChainComplex.of_d]
      apply Rep.hom_ext
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro c
      rfl)

theorem coverSmallComplex_projective (q : ℕ) : Projective ((coverSmallComplex f U).X q) := by
  change Projective (coverSmallDegree f U q)
  exact coverSupportedProjective (classifyingCoverSingularFreeOrbit f) q _

theorem smallSingularSimplex_comp (a : Y ⟶ X) (q : ℕ) (s : (TopCat.toSSet.obj Y) _⦋q⦌) :
    IsSmallSingularSimplex U q ((TopCat.toSSet.map a).app _ s) ↔
      IsSmallSingularSimplex (fun i=>a ⁻¹' U i) q s := by
  change (∃ i, Set.range (X.toSSetObjEquiv (op ⦋q⦌) ((TopCat.toSSet.map a).app _ s)) ⊆ U i) ↔
    (∃ i, Set.range (Y.toSSetObjEquiv (op ⦋q⦌) s) ⊆ a ⁻¹' U i)
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hi ⟨x,rfl⟩
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hi ⟨x,rfl⟩

theorem coverSmallSubmodule_eq (q : ℕ) :
    coverSupportedSubmodule (f:=classifyingCoverSingularProjection f) q (baseSmallSimplexSet U q) =
      smallSingularSubmodule (fun i=>classifyingCoverFirst f ⁻¹' U i) q := by
  unfold coverSupportedSubmodule smallSingularSubmodule
  congr 1
  ext s
  exact smallSingularSimplex_comp U (classifyingCoverFirst f) q s

def coverSmallForgetLinearEquiv (q : ℕ) :
    (coverSupportedRep (classifyingCoverSingularFreeOrbit f) q (baseSmallSimplexSet U q)).toSubmodule ≃ₗ[ℚ]
      smallSingularSubmodule (fun i=>classifyingCoverFirst f ⁻¹' U i) q where
  toFun c := ⟨c.val,(show c.val∈smallSingularSubmodule (fun i=>classifyingCoverFirst f ⁻¹' U i) q by
    rw [← coverSmallSubmodule_eq f U q]; exact c.property)⟩
  invFun c := ⟨c.val,(show c.val∈coverSupportedSubmodule (f:=classifyingCoverSingularProjection f) q
    (baseSmallSimplexSet U q) by rw [coverSmallSubmodule_eq f U q]; exact c.property)⟩
  left_inv c := Subtype.ext rfl
  right_inv c := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def coverSmallForgetIso :
    ((forget₂ (Rep.{u} ℚ G) (ModuleCat.{u} ℚ)).mapHomologicalComplex (.down ℕ)).obj (coverSmallComplex f U) ≅
      smallSingularComplex (fun i=>classifyingCoverFirst f ⁻¹' U i) :=
  HomologicalComplex.Hom.isoOfComponents (fun q=>
    (coverSmallForgetLinearEquiv f U q).toModuleIso) (by
      intro i j hij
      have h : i=j+1 := hij.symm
      subst i
      rw [smallSingularComplex_d]
      simp only [Functor.mapHomologicalComplex_obj_d,coverSmallComplex,ChainComplex.of_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply Subtype.ext
      rfl)

theorem coverSmallInclusion_quasiIso (hU : ∀ i, IsOpen (U i)) (hc : (Set.univ : Set X) ⊆ ⋃ i, U i) :
    QuasiIso (coverSmallInclusion f U) := by
  have hcov : (Set.univ : Set (classifyingCoverTop f)) ⊆ ⋃ i, classifyingCoverFirst f ⁻¹' U i := by
    intro c _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hc (Set.mem_univ (classifyingCoverFirst f c)))
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  have hsmall := smallSingularInclusion_quasiIso (fun i=>classifyingCoverFirst f ⁻¹' U i)
    (fun i=>(hU i).preimage (classifyingCoverFirst f).hom.continuous) hcov
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (forget₂ (Rep.{u} ℚ G) (ModuleCat.{u} ℚ))]
  rw [← quasiIso_iff_comp_right _ (equivariantForgetIso (classifyingCoverSingularAction f)).hom]
  have he :
      ((forget₂ (Rep.{u} ℚ G) (ModuleCat.{u} ℚ)).mapHomologicalComplex (.down ℕ)).map (coverSmallInclusion f U) ≫
        (equivariantForgetIso (classifyingCoverSingularAction f)).hom =
      (coverSmallForgetIso f U).hom ≫ smallSingularInclusion (fun i=>classifyingCoverFirst f ⁻¹' U i) := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change c.val = (coverSmallForgetLinearEquiv f U q c).val
    rfl
  rw [he,quasiIso_iff_comp_left]
  exact hsmall

theorem coverSmallInclusion_homotopyEquiv (hU : ∀ i, IsOpen (U i)) (hc : (Set.univ : Set X) ⊆ ⋃ i, U i) :
    ∃ e : HomotopyEquiv (coverSmallComplex f U) (equivariantSimplicialComplex (classifyingCoverSingularAction f)),
      e.hom=coverSmallInclusion f U := by
  let _ (q : ℕ) : Projective ((coverSmallComplex f U).X q) := coverSmallComplex_projective f U q
  let _ (q : ℕ) : Projective ((equivariantSimplicialComplex (classifyingCoverSingularAction f)).X q) := by
    change Projective (equivariantChainDegree (classifyingCoverSingularAction f) q)
    exact orbitChain_projective (classifyingCoverSingularFreeOrbit f) q
  exact (ChainComplex.quasiIso_iff_of_projective (coverSmallInclusion f U)).mp
    (coverSmallInclusion_quasiIso f U hU hc)

end Novikov
