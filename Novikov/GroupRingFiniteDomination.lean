module

public import Novikov.GroupRingCapFactor
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Representation HomologicalComplex DerivedCategory
open scoped Classical Simplicial

namespace Novikov

universe u v

theorem quasiIso_has_homotopy_section {D : Type u} [Category.{v} D] [Abelian D]
    {K L : CochainComplex D ℤ} [L.IsKProjective] (f : K ⟶ L) (hf : QuasiIso f) :
    ∃ g : L ⟶ K, Nonempty (Homotopy (g ≫ f) (𝟙 L)) := by
  let _ := HasDerivedCategory.standard D
  let _ : QuasiIso f := hf
  let Q₀ := HomotopyCategory.quotient D (.up ℤ)
  let g' := (quotientCompQhIso D).hom.app L ≫ inv (Q.map f) ≫ (quotientCompQhIso D).inv.app K
  obtain ⟨g,hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective L (Q₀.obj K)).surjective g'
  obtain ⟨k,hk⟩ := Q₀.map_surjective g
  refine ⟨k,⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  apply (CochainComplex.IsKProjective.Qh_map_bijective L (Q₀.obj L)).injective
  change Qh.map (Q₀.map (k ≫ f)) = Qh.map (Q₀.map (𝟙 L))
  rw [Q₀.map_comp,Qh.map_comp,Q₀.map_id,Qh.map_id,hk,hg]
  dsimp only [g']
  have hnat : (quotientCompQhIso D).inv.app K ≫ Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map f) =
      Q.map f ≫ (quotientCompQhIso D).inv.app L := (quotientCompQhIso_inv_naturality f).symm
  simp only [Category.assoc]
  calc
    _ = (quotientCompQhIso D).hom.app L ≫ inv (Q.map f) ≫
          (Q.map f ≫ (quotientCompQhIso D).inv.app L) :=
      congrArg (fun t => (quotientCompQhIso D).hom.app L ≫ inv (Q.map f) ≫ t) hnat
    _ = _ := by rw [IsIso.inv_hom_id_assoc]; exact (quotientCompQhIso D).hom_inv_id_app L

variable {G : Type u} [Group G] {S T : SSet.{u}} {A : SimplicialGroupAction G S} {f : S ⟶ T}
    (P : FreeSimplicialOrbit A f)

include P in
theorem groupRingCapTarget_isKProjective (n : ℕ) : (groupRingCapTarget A n).IsKProjective := by
  have hprojective (i : ℤ) : Projective ((groupRingCapTarget A n).X i) := by
    by_cases hi : i≤n
    · obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hi : 0≤(n:ℤ)-i)
      have h : (ComplexShape.embeddingUpIntLE n).f q=i := by
        change (n:ℤ)-q=i
        omega
      have hp : Projective ((equivariantSimplicialComplex A).X q) := by
        change Projective (equivariantChainDegree A q)
        exact orbitChain_projective P q
      let _ := hp
      exact Projective.of_iso ((equivariantSimplicialComplex A).extendXIso (ComplexShape.embeddingUpIntLE n) h).symm inferInstance
    · have h0 : IsZero ((groupRingCapTarget A n).X i) :=
        (equivariantSimplicialComplex A).isZero_extend_X (ComplexShape.embeddingUpIntLE n) i
          (fun q hq => by change (n:ℤ)-q=i at hq; omega)
      exact Projective.of_iso (h0.iso (isZero_zero _)).symm inferInstance
  let _ (i : ℤ) := hprojective i
  exact CochainComplex.isKProjective_of_projective _ n

theorem groupRingCapFiniteDomination (n : ℕ) (z : freeSimplicialChain T n)
    (hz : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T k (h ▸ z)=0)
    (hdual : QuasiIso (groupRingCapComplexMap P n z hz)) :
    ∃ g : groupRingCapTarget A n ⟶ groupRingCapFiniteTarget P n z,
      Nonempty (Homotopy (g ≫ groupRingCapFiniteInclusion P n z) (𝟙 _)) := by
  let _ := groupRingCapTarget_isKProjective P n
  obtain ⟨g,⟨hg⟩⟩ := quasiIso_has_homotopy_section (groupRingCapComplexMap P n z hz) hdual
  refine ⟨g ≫ groupRingCapFiniteMap P n z hz,⟨?_⟩⟩
  rw [Category.assoc,← groupRingCapComplexMap_factor P n z hz]
  exact hg

end Novikov
