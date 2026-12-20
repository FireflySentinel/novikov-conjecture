module

public import Novikov.StableHurewiczCycles
public import Novikov.ProjectiveAdKanFilling

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents HomologicalComplex
open scoped Classical Simplicial TensorProduct nonZeroDivisors

namespace Novikov

open AdditiveAdjoint

variable {C : Type} [Category.{0} C] [Preadditive C]
    (d : AdditiveAdjoint C) (H : ProjectiveHomUniqueHalf (C := Mat_ C))
    (J : d.matrixAdjointData.ProjectiveImaginary) (j : ℤ)

theorem stableHurewicz_kernel_vertex
    (x : ℚ ⊗[ℤ] d.matrixAdjointData.ProjectiveSymmetricL (-j))
    (hx : canonicalStableRationalHurewicz d H J j x = 0) :
    ∃ (s : ℤ⁰) (A : stageAd d j 0),
      (s:ℤ) • x = 1 ⊗ₜ[ℤ] projectiveAdVertexClass d.matrixAdjointData j A ∧
      (canonicalProjectiveStableData d).stableVertexHurewicz j A = 0 := by
  let : IsLocalization ℤ⁰ ℚ := Rat.isFractionRing
  let L := d.matrixAdjointData.ProjectiveSymmetricL (-j)
  let ι := TensorProduct.mk ℤ ℚ L 1
  have : IsLocalizedModule ℤ⁰ ι := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  obtain ⟨⟨w,s⟩,hs⟩ := IsLocalizedModule.surj ℤ⁰ ι x
  change (s:ℤ) • x = (1:ℚ) ⊗ₜ[ℤ] w at hs
  obtain ⟨q,rfl⟩ := projectiveCobordismPiZeroToL_surj d.matrixAdjointData j w
  obtain ⟨A,rfl⟩ := Quot.exists_rep q
  refine ⟨s,A,hs,?_⟩
  let F := canonicalStableRationalHurewicz d H J j
  have he : F (1 ⊗ₜ[ℤ] projectiveAdVertexClass d.matrixAdjointData j A) =
      (canonicalProjectiveStableData d).stableVertexHurewicz j A :=
    (canonicalStableRationalHurewicz_tmul_vertex d H J j 1 A).trans (one_smul ℚ _)
  refine he.symm.trans ((congrArg F hs.symm).trans ?_)
  rw [map_zsmul]
  exact (congrArg (fun u => (s:ℤ) • u) hx).trans (smul_zero _)

theorem stableHurewicz_injective_iff_vertex :
    Function.Injective (canonicalStableRationalHurewicz d H J j) ↔
      ∀ A : stageAd d j 0, (canonicalProjectiveStableData d).stableVertexHurewicz j A = 0 →
        (1:ℚ) ⊗ₜ[ℤ] projectiveAdVertexClass d.matrixAdjointData j A = 0 := by
  constructor
  · intro h A ha
    apply h
    exact (canonicalStableRationalHurewicz_tmul_vertex d H J j 1 A).trans
      ((one_smul ℚ _).trans (ha.trans (map_zero _).symm))
  · intro h
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨s,A,hs,ha⟩ := stableHurewicz_kernel_vertex d H J j x hx
    let : IsLocalization ℤ⁰ ℚ := Rat.isFractionRing
    let ι := TensorProduct.mk ℤ ℚ (d.matrixAdjointData.ProjectiveSymmetricL (-j)) 1
    have : IsLocalizedModule ℤ⁰ ι := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
    exact IsLocalizedModule.smul_injective ι s ((hs.trans (h A ha)).trans (smul_zero (s:ℤ)).symm)

theorem stableHurewicz_injective :
    Function.Injective (canonicalStableRationalHurewicz d H J j) := by
  apply (stableHurewicz_injective_iff_vertex d H J j).mpr
  intro A ha
  obtain ⟨k,_,n,r,hn,hr,B,hB,hc,_,y,hy,ey⟩ := stableVertex_boundary_stage d j 0 A ha
  have h₀ := stageBottomClass_eq_zero_of_boundary d k (stageKan d k) n r hr B hB y hy ey
  have transport {a b : ℤ} (e : a = b) (x : d.matrixAdjointData.ProjectiveSymmetricL a)
      (z : d.matrixAdjointData.ProjectiveSymmetricL b) (hxz : HEq x z)
      (hx : (1:ℚ) ⊗ₜ[ℤ] x = 0) : (1:ℚ) ⊗ₜ[ℤ] z = 0 := by
    subst b
    cases hxz
    exact hx
  exact transport hn _ _ hc h₀

end Novikov
