module

public import Novikov.PuncturedProduct
public import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

abbrev puncturedHomologySpace := TopCat.of (puncturedSpace E)

omit [T2Space E] in
lemma puncturedCoverHomologySumZero (n : ℕ) :
    IsZero (rationalHomology (TopCat.of (puncturedProductCover E 1)) (n+1) ⊞
      rationalHomology (TopCat.of (puncturedProductCover E (-1))) (n+1)) := by
  have hA : ContractibleSpace (puncturedProductCover E 1) := puncturedProductCover_contractible E 1 one_ne_zero
  have hB : ContractibleSpace (puncturedProductCover E (-1)) := puncturedProductCover_contractible E (-1) (by norm_num)
  exact (biprod_isZero_iff _ _).mpr ⟨contractibleHomologySuccIsZero (TopCat.of (puncturedProductCover E 1)) n,
    contractibleHomologySuccIsZero (TopCat.of (puncturedProductCover E (-1))) n⟩

def puncturedProductConnecting (n : ℕ) :
    rationalHomology (TopCat.of (puncturedSpace (ℝ × E))) (n+1) ⟶
    rationalHomology (TopCat.of (puncturedProductCover E 1 ∩ puncturedProductCover E (-1) : Set (puncturedSpace (ℝ × E)))) n :=
  mayerVietorisConnecting (X := TopCat.of (puncturedSpace (ℝ × E))) (puncturedProductCover E 1) (puncturedProductCover E (-1))
    (puncturedProductCover_open E 1) (puncturedProductCover_open E (-1)) (puncturedProductCover_union E) n

lemma puncturedProductConnecting_mono (n : ℕ) : Mono (puncturedProductConnecting E (n+1)) := by
  let A := puncturedProductCover E 1
  let B := puncturedProductCover E (-1)
  have hA := puncturedProductCover_open E 1
  have hB := puncturedProductCover_open E (-1)
  have hc := puncturedProductCover_union E
  have h := mayerVietorisHomologyExactThird (X := TopCat.of (puncturedSpace (ℝ × E))) A B hA hB hc (n+1)
  exact h.mono_g ((puncturedCoverHomologySumZero E (n+1)).eq_of_src _ _)

lemma puncturedProductConnecting_epi (n : ℕ) : Epi (puncturedProductConnecting E (n+1)) := by
  let A := puncturedProductCover E 1
  let B := puncturedProductCover E (-1)
  have hA := puncturedProductCover_open E 1
  have hB := puncturedProductCover_open E (-1)
  have hc := puncturedProductCover_union E
  have h := mayerVietorisHomologyExactFirst (X := TopCat.of (puncturedSpace (ℝ × E))) A B hA hB hc (n+1)
  exact h.epi_f ((puncturedCoverHomologySumZero E n).eq_of_tgt _ _)

def puncturedProductHomologyShift (n : ℕ) :
    rationalHomology (TopCat.of (puncturedSpace (ℝ × E))) (n+2) ≃ₗ[ℚ] rationalHomology (TopCat.of (puncturedSpace E)) (n+1) := by
  have : Mono (puncturedProductConnecting E (n+1)) := puncturedProductConnecting_mono E n
  have : Epi (puncturedProductConnecting E (n+1)) := puncturedProductConnecting_epi E n
  have : IsIso (puncturedProductConnecting E (n+1)) := isIso_of_mono_of_epi _
  let e : rationalHomology (TopCat.of (puncturedSpace (ℝ × E))) (n+2) ≃ₗ[ℚ]
      rationalHomology (TopCat.of (puncturedProductCover E 1 ∩ puncturedProductCover E (-1) : Set (puncturedSpace (ℝ × E)))) (n+1) :=
    (asIso (puncturedProductConnecting E (n+1))).toLinearEquiv
  let e' : rationalHomology (TopCat.of (puncturedProductCover E 1 ∩ puncturedProductCover E (-1) : Set (puncturedSpace (ℝ × E)))) (n+1) ≃ₗ[ℚ]
      rationalHomology (TopCat.of (puncturedSpace E)) (n+1) :=
    rationalHomologyEquivOfHomotopy (X := TopCat.of (puncturedProductCover E 1 ∩ puncturedProductCover E (-1) : Set (puncturedSpace (ℝ × E))))
      (Y := TopCat.of (puncturedSpace E)) (puncturedProductIntersectionHomotopyEquiv E) (n+1)
  exact e.trans e'

omit [T2Space E] in
theorem puncturedProductPathConnected (hE : ∃ x : E, x ≠ 0) : PathConnectedSpace (puncturedSpace (ℝ × E)) := by
  have hA : ContractibleSpace (puncturedProductCover E 1) := puncturedProductCover_contractible E 1 one_ne_zero
  have hB : ContractibleSpace (puncturedProductCover E (-1)) := puncturedProductCover_contractible E (-1) (by norm_num)
  have ha : IsPathConnected (puncturedProductCover E 1) := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hb : IsPathConnected (puncturedProductCover E (-1)) := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  obtain ⟨x,hx⟩ := hE
  have hi : (puncturedProductCover E 1 ∩ puncturedProductCover E (-1)).Nonempty :=
    ⟨⟨(0,x),fun h => hx (congrArg Prod.snd h)⟩,Or.inr hx,Or.inr hx⟩
  rw [pathConnectedSpace_iff_univ,←puncturedProductCover_union E]
  exact ha.union hb hi

def puncturedProductHomologyZeroEquiv (hE : ∃ x : E, x ≠ 0) :
    rationalHomology (TopCat.of (puncturedSpace (ℝ × E))) 0 ≃ₗ[ℚ] ℚ := by
  have : PathConnectedSpace (puncturedSpace (ℝ × E)) := puncturedProductPathConnected E hE
  exact (asIso ((TopCat.toSSet.obj (TopCat.of (puncturedSpace (ℝ × E)))).homology₀ε rationalCoefficient)).toLinearEquiv.trans ULift.moduleEquiv

end Novikov
