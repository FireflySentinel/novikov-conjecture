module

public import Novikov.CompactDualityGluing
public import Novikov.ConvexOpenDuality
public import Novikov.CompactSupportNested

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

def HasCompactDuality (X : TopCat.{u}) (d : ℕ) : Prop :=
  ∀ z : CompactHomologyClasses X d, (∀ x : X, z.value ({x} : Compacts X) ≠ 0) → CompactDuality z

set_option backward.isDefEq.respectTransparency false in
lemma compactHomologyClasses_restrict_nonzero {X : TopCat.{u}} [T2Space X] {d : ℕ} (z : CompactHomologyClasses X d)
    (hz : ∀ x : X, z.value ({x} : Compacts X) ≠ 0) (U : Set X) (hU : IsOpen U) (x : U) :
    (z.restrict U hU).value ({x} : Compacts U) ≠ 0 := by
  intro h
  have he := ConcreteCategory.congr_hom (openCompactHomologyIso U hU ({x} : Compacts U) d).inv_hom_id (z.value (ambientCompact U {x}))
  change (openCompactHomologyIso U hU ({x} : Compacts U) d).hom ((z.restrict U hU).value {x}) = z.value (ambientCompact U {x}) at he
  rw [h,map_zero,ambientCompact_singleton] at he
  exact hz x he.symm

set_option backward.isDefEq.respectTransparency false in
lemma compactHomologyClasses_homeomorph_nonzero {X Y : TopCat.{u}} {d : ℕ} (z : CompactHomologyClasses Y d) (e : X ≃ₜ Y)
    (hz : ∀ x : Y, z.value ({x} : Compacts Y) ≠ 0) (x : X) :
    (z.homeomorphPullback e).value ({x} : Compacts X) ≠ 0 := by
  let K : Compacts X := {x}
  let E := supportedHomologyHomeomorphIso e K d
  have he : E.hom ((z.homeomorphPullback e).value K) = z.value (Compacts.equiv e K) := ConcreteCategory.congr_hom E.inv_hom_id _
  intro h
  change (z.homeomorphPullback e).value K = 0 at h
  rw [h,map_zero,show Compacts.equiv e K = ({e x} : Compacts Y) from Compacts.map_singleton e.continuous x] at he
  exact hz (e x) he.symm

set_option backward.isDefEq.respectTransparency false in
theorem hasCompactDuality_homeomorph {X Y : TopCat.{u}} {d : ℕ} (e : X ≃ₜ Y) (h : HasCompactDuality X d) : HasCompactDuality Y d := by
  intro z hz
  have hp := h (z.homeomorphPullback e) (compactHomologyClasses_homeomorph_nonzero z e hz)
  refine ⟨?_,?_,?_⟩
  · intro p q hpq
    let eH := rationalHomologyEquivOfHomotopy e.toHomotopyEquiv p
    let eC := compactSupportCohomologyHomeomorphEquiv e q
    have he : compactSupportCap z p q hpq = eH.toLinearMap.comp ((compactSupportCap (z.homeomorphPullback e) p q hpq).comp eC.toLinearMap) := by
      apply LinearMap.ext
      intro a
      exact (compactSupportCap_homeomorph_natural z e p q hpq a).symm
    rw [he]
    exact eH.bijective.comp ((hp.1 p q hpq).comp eC.bijective)
  · intro n hn
    let := hp.2.1 n hn
    exact (rationalHomologyEquivOfHomotopy e.toHomotopyEquiv n).symm.injective.subsingleton
  · intro n hn
    let := hp.2.2 n hn
    exact (compactSupportCohomologyHomeomorphEquiv e n).injective.subsingleton

set_option backward.isDefEq.respectTransparency false in
theorem hasCompactDuality_euclidean (d : ℕ) : HasCompactDuality (euclideanSpace d) d := by
  intro z hz
  refine ⟨fun p q hpq => euclideanCompactSupportCap_bijective d z (hz 0) p q hpq,?_,?_⟩
  · intro n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact ModuleCat.isZero_iff_subsingleton.mp (contractibleHomologySuccIsZero (euclideanSpace d) n)
  · intro n hn
    exact ModuleCat.isZero_iff_subsingleton.mp (euclideanCompactCohomologyOffTop d n (by omega))

set_option backward.isDefEq.respectTransparency false in
lemma empty_singularSimplex (X : TopCat.{u}) [IsEmpty X] (n : ℕ) : IsEmpty ((TopCat.toSSet.obj X) _⦋n⦌) :=
  ⟨fun s => isEmptyElim (X.toSSetObjEquiv (op ⦋n⦌) s (Classical.choice inferInstance))⟩

set_option backward.isDefEq.respectTransparency false in
lemma empty_freeSingularHomology (X : TopCat.{u}) [IsEmpty X] (n : ℕ) : Subsingleton ((freeSimplicialComplex (TopCat.toSSet.obj X)).homology n) := by
  let := empty_singularSimplex X n
  refine ⟨fun a b => ?_⟩
  obtain ⟨x,rfl⟩ := chainClass_surjective (freeSimplicialComplex (TopCat.toSSet.obj X)) n a
  obtain ⟨y,rfl⟩ := chainClass_surjective (freeSimplicialComplex (TopCat.toSSet.obj X)) n b
  congr 1
  apply Subtype.ext
  apply Finsupp.ext
  intro s
  exact isEmptyElim s

set_option backward.isDefEq.respectTransparency false in
lemma empty_relativeHomology (X : TopCat.{u}) [IsEmpty X] (A : Set X) (n : ℕ) : Subsingleton ((relativeSingularComplex A).homology n) := by
  let := empty_singularSimplex X n
  refine ⟨fun a b => ?_⟩
  obtain ⟨x,rfl⟩ := relativeHomologyClass_surjective A n a
  obtain ⟨y,rfl⟩ := relativeHomologyClass_surjective A n b
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  apply Finsupp.ext
  intro s
  exact isEmptyElim s

set_option backward.isDefEq.respectTransparency false in
lemma empty_compactCohomology (X : TopCat.{u}) [IsEmpty X] (n : ℕ) : Subsingleton (compactlySupportedCohomology X n) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨K,hK,x,rfl⟩ := compactlySupportedCohomology_relative_surjective X n a
  obtain ⟨L,hL,y,rfl⟩ := compactlySupportedCohomology_relative_surjective X n b
  let := empty_relativeHomology X Kᶜ n
  have hx : x=0 := by
    apply (relativeCohomologyDualEquiv Kᶜ n).injective
    apply LinearMap.ext
    intro v
    rw [Subsingleton.elim v 0,map_zero,map_zero]
  let := empty_relativeHomology X Lᶜ n
  have hy : y=0 := by
    apply (relativeCohomologyDualEquiv Lᶜ n).injective
    apply LinearMap.ext
    intro v
    rw [Subsingleton.elim v 0,map_zero,map_zero]
  rw [hx,hy,map_zero,map_zero]

set_option backward.isDefEq.respectTransparency false in
theorem hasCompactDuality_empty (X : TopCat.{u}) [IsEmpty X] (d : ℕ) : HasCompactDuality X d := by
  have hH (n : ℕ) : Subsingleton (rationalHomology X n) := by
    let := empty_freeSingularHomology X n
    exact (freeSingularHomologyIso X n).toLinearEquiv.symm.injective.subsingleton
  intro z _
  refine ⟨?_,fun n _ => hH n,fun n _ => empty_compactCohomology X n⟩
  intro p q _
  let := empty_compactCohomology X q
  let := hH p
  exact ⟨fun a b _ => Subsingleton.elim a b,fun b => ⟨0,Subsingleton.elim _ _⟩⟩

end Novikov
