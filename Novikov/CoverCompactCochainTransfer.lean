module

public import Novikov.CoverCompactAction
public import Novikov.GroupRingDualComplex

@[expose] public section

noncomputable section

open CategoryTheory Opposite Representation
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {G : Type u} [Group G] {X : TopCat.{u}} (f : X ⟶ classifyingSpace G)

abbrev coverCompactCochain (q : ℕ) := compactlySupportedCochainDegree (classifyingCoverTop f) q

def coverCompactCochainGroupRingValue (q : ℕ) (φ : coverCompactCochain f q) (s : classifyingCoverSingular f _⦋q⦌) :
    MonoidAlgebra ℚ G :=
  MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (fun g=>simplicialCochainValues _ q φ.val
    (@SMul.smul G _ ((classifyingCoverSingularAction f).action q).toSMul g⁻¹ s)) (by
      exact (classifyingCoverCompactCochain_support_finite f q φ s).preimage (Equiv.inv G).injective.injOn))

@[simp] theorem coverCompactCochainGroupRingValue_coeff (q : ℕ) (φ : coverCompactCochain f q)
    (s : classifyingCoverSingular f _⦋q⦌) (g : G) :
    (coverCompactCochainGroupRingValue f q φ s).coeff g =
      simplicialCochainValues _ q φ.val
        (@SMul.smul G _ ((classifyingCoverSingularAction f).action q).toSMul g⁻¹ s) := rfl

theorem coverCompactCochainGroupRingValue_equivariant (q : ℕ) (φ : coverCompactCochain f q)
    (s : classifyingCoverSingular f _⦋q⦌) (g : G) :
    coverCompactCochainGroupRingValue f q φ (@SMul.smul G _ ((classifyingCoverSingularAction f).action q).toSMul g s) =
      (Representation.leftRegular ℚ G) g (coverCompactCochainGroupRingValue f q φ s) := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro h
  simp only [Representation.coeff_ofMulAction,coverCompactCochainGroupRingValue_coeff]
  have he : (g⁻¹ • h)⁻¹=h⁻¹*g := by change (g⁻¹*h)⁻¹=h⁻¹*g; simp
  rw [he]
  let := (classifyingCoverSingularAction f).action q
  change simplicialCochainValues _ q φ.val (h⁻¹ • g • s) =
    simplicialCochainValues _ q φ.val ((h⁻¹*g) • s)
  rw [mul_smul]

def coverCompactCochainTransfer (q : ℕ) (φ : coverCompactCochain f q) :
    groupRingCochain (classifyingCoverSingularAction f) q :=
  Rep.ofHom ⟨Finsupp.lsum (R:=ℚ) ℚ (fun s=>LinearMap.toSpanSingleton ℚ _
      (coverCompactCochainGroupRingValue f q φ s)), by
    intro g
    apply Finsupp.lhom_ext
    intro s a
    simp only [LinearMap.comp_apply,equivariantChainRep_single,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply,
      map_smul,coverCompactCochainGroupRingValue_equivariant]⟩

@[simp] theorem coverCompactCochainTransfer_value (q : ℕ) (φ : coverCompactCochain f q)
    (s : classifyingCoverSingular f _⦋q⦌) :
    groupRingCochainValue (classifyingCoverSingularAction f) q (coverCompactCochainTransfer f q φ) s =
      coverCompactCochainGroupRingValue f q φ s := by
  simp [groupRingCochainValue,coverCompactCochainTransfer]

theorem coverCompactCochainTransfer_comm (q : ℕ) (φ : coverCompactCochain f q) :
    coverCompactCochainTransfer f (q+1) (compactlySupportedCochainDifferential (classifyingCoverTop f) q φ) =
      groupRingCoboundary (classifyingCoverSingularAction f) q (coverCompactCochainTransfer f q φ) := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply Finsupp.lhom_ext
  intro s a
  have he : Finsupp.single s a = a • Finsupp.single s (1:ℚ) := by ext j; by_cases h : s=j <;> simp [h]
  rw [he,map_smul,map_smul]
  congr 1
  change groupRingCochainValue _ (q+1) (coverCompactCochainTransfer f (q+1) _) s =
    groupRingCochainValue _ (q+1) (groupRingCoboundary _ q (coverCompactCochainTransfer f q φ)) s
  rw [coverCompactCochainTransfer_value,groupRingCochainValue_coboundary]
  simp only [coverCompactCochainTransfer_value]
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  change simplicialCochainValues _ (q+1)
    ((((TopCat.toSSet.obj (classifyingCoverTop f)).chainComplex rationalCoefficient).d (q+1) q).hom.dualMap φ.val)
    (@SMul.smul G _ ((classifyingCoverSingularAction f).action (q+1)).toSMul g⁻¹ s) = _
  refine (congrFun (simplicialCochainValues_coboundary (classifyingCoverSingular f) q φ.val) _).trans ?_
  unfold simplicialCoboundary
  change _ = (∑ x, (-1 : ℚ)^x.val • coverCompactCochainGroupRingValue f q φ ((classifyingCoverSingular f).δ x s)).coeff g
  rw [MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.coeff_smul,Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul,coverCompactCochainGroupRingValue_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (classifyingCoverSingularAction f).faceEquivariant]

end Novikov
