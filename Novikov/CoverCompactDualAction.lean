module

public import Novikov.CoverCompactCochainTransfer
public import Novikov.CoverCompactLift
public import Novikov.CupNaturality
public import Novikov.GroupRingCapComplex

@[expose] public section

noncomputable section

open CategoryTheory Opposite Representation
open scoped Classical Simplicial

namespace Novikov

universe u

variable {G : Type u} [Group G] {X : TopCat.{u}} (f : X ⟶ classifyingSpace G)

def coverCompactCochainActionMap (q : ℕ) (g : G) : coverCompactCochain f q →ₗ[ℚ] coverCompactCochain f q :=
  (((rationalCochainPullback (TopCat.ofHom (classifyingCoverTranslate f g⁻¹))).f q).hom).restrict (by
    intro φ hφ
    obtain ⟨K,hK,hφ⟩ := hφ
    refine ⟨classifyingCoverTranslate f g '' K,hK.image (classifyingCoverTranslate f g).continuous,?_⟩
    intro s hs
    have hl := congrFun (simplicialCochainValues_pullback (TopCat.ofHom (classifyingCoverTranslate f g⁻¹)) q φ) s
    refine hl.trans (hφ _ ?_)
    change singularSimplexRange (classifyingCoverTop f) q
      (@SMul.smul G _ ((classifyingCoverSingularAction f).action q).toSMul g⁻¹ s) ⊆ Kᶜ
    rw [classifyingCoverSimplexTranslate_range]
    rintro y ⟨x,hx,rfl⟩ hk
    apply hs hx
    refine ⟨classifyingCoverTranslate f g⁻¹ x,hk,?_⟩
    rw [← ContinuousMap.comp_apply,← classifyingCoverTranslate_mul,mul_inv_cancel,classifyingCoverTranslate_one]
    rfl)

theorem coverCompactCochainActionValue (q : ℕ) (g : G) (φ : coverCompactCochain f q) (s : coverSimplex f q) :
    simplicialCochainValues _ q (coverCompactCochainActionMap f q g φ).val s =
      simplicialCochainValues _ q φ.val
        (@SMul.smul G _ ((classifyingCoverSingularAction f).action q).toSMul g⁻¹ s) :=
  congrFun (simplicialCochainValues_pullback (TopCat.ofHom (classifyingCoverTranslate f g⁻¹)) q φ.val) s

def coverCompactCochainRep (q : ℕ) : Representation ℚ G (coverCompactCochain f q) where
  toFun:=coverCompactCochainActionMap f q
  map_one' := by
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    apply simplicialCochainValues_injective (classifyingCoverSingular f) q
    funext s
    rw [coverCompactCochainActionValue,inv_one]
    exact congrArg (simplicialCochainValues _ q φ.val) (((classifyingCoverSingularAction f).action q).one_smul s)
  map_mul' g h := by
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    apply simplicialCochainValues_injective (classifyingCoverSingular f) q
    funext s
    change simplicialCochainValues _ q (coverCompactCochainActionMap f q (g*h) φ).val s =
      simplicialCochainValues _ q (coverCompactCochainActionMap f q g (coverCompactCochainActionMap f q h φ)).val s
    rw [coverCompactCochainActionValue,coverCompactCochainActionValue,coverCompactCochainActionValue,mul_inv_rev]
    exact congrArg (simplicialCochainValues _ q φ.val) (((classifyingCoverSingularAction f).action q).mul_smul h⁻¹ g⁻¹ s)

theorem cochainMap_comm_apply {K L : CochainComplex (ModuleCat.{u} ℚ) ℕ}
    (g : K ⟶ L) (q : ℕ) (φ : K.X q) :
    L.d q (q+1) (g.f q φ)=g.f (q+1) (K.d q (q+1) φ) :=
  ConcreteCategory.congr_hom (g.comm q (q+1)) φ

theorem coverCompactCochainAction_comm (q : ℕ) (g : G) (φ : coverCompactCochain f q) :
    compactlySupportedCochainDifferential (classifyingCoverTop f) q (coverCompactCochainActionMap f q g φ) =
      coverCompactCochainActionMap f (q+1) g (compactlySupportedCochainDifferential (classifyingCoverTop f) q φ) := by
  apply Subtype.ext
  exact cochainMap_comm_apply (rationalCochainPullback (TopCat.ofHom (classifyingCoverTranslate f g⁻¹))) q φ.val

def coverCompactCochainRepDifferential (q : ℕ) :
    Rep.of (coverCompactCochainRep f q) ⟶ Rep.of (coverCompactCochainRep f (q+1)) :=
  Rep.ofHom ⟨compactlySupportedCochainDifferential (classifyingCoverTop f) q,by
    intro g
    apply LinearMap.ext
    intro φ
    exact coverCompactCochainAction_comm f q g φ⟩


def coverCompactSignedComplex : CochainComplex (Rep.{u} ℚ G) ℕ :=
  CochainComplex.of (fun q=>Rep.of (coverCompactCochainRep f q))
    (fun q=>(-1:ℚ)^(q+1) • coverCompactCochainRepDifferential f q) (by
      intro q
      rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul]
      have h : coverCompactCochainRepDifferential f q ≫ coverCompactCochainRepDifferential f (q+1)=0 := by
        apply Rep.hom_ext
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro φ
        apply Subtype.ext
        exact ConcreteCategory.congr_hom ((rationalCochainComplex (classifyingCoverTop f)).d_comp_d q (q+1) (q+2)) φ.val
      rw [h,smul_zero,smul_zero])

theorem coverCompactCochainTransfer_add (q : ℕ) (φ ψ : coverCompactCochain f q) :
    coverCompactCochainTransfer f q (φ+ψ)=coverCompactCochainTransfer f q φ+coverCompactCochainTransfer f q ψ := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply Finsupp.lhom_ext
  intro x r
  have h : Finsupp.single x r=r • Finsupp.single x (1:ℚ) := by rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [h,map_smul,map_smul]
  congr 1
  change groupRingCochainValue _ q (coverCompactCochainTransfer f q (φ+ψ)) x =
    groupRingCochainValue _ q (coverCompactCochainTransfer f q φ+coverCompactCochainTransfer f q ψ) x
  have had : groupRingCochainValue _ q (coverCompactCochainTransfer f q φ+coverCompactCochainTransfer f q ψ) x =
    groupRingCochainValue _ q (coverCompactCochainTransfer f q φ) x +
      groupRingCochainValue _ q (coverCompactCochainTransfer f q ψ) x := rfl
  rw [had,coverCompactCochainTransfer_value,coverCompactCochainTransfer_value,coverCompactCochainTransfer_value]
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  rfl

theorem coverCompactCochainTransfer_smul (q : ℕ) (r : ℚ) (φ : coverCompactCochain f q) :
    coverCompactCochainTransfer f q (r • φ)=r • coverCompactCochainTransfer f q φ := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply Finsupp.lhom_ext
  intro x t
  have h : Finsupp.single x t=t • Finsupp.single x (1:ℚ) := by rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [h,map_smul,map_smul]
  congr 1
  change groupRingCochainValue _ q (coverCompactCochainTransfer f q (r • φ)) x =
    groupRingCochainValue _ q (r • coverCompactCochainTransfer f q φ) x
  have hsm : groupRingCochainValue _ q (r • coverCompactCochainTransfer f q φ) x =
    r • groupRingCochainValue _ q (coverCompactCochainTransfer f q φ) x := rfl
  rw [hsm,coverCompactCochainTransfer_value,coverCompactCochainTransfer_value]
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  rfl

theorem coverCompactCochainTransfer_action (q : ℕ) (g : G) (φ : coverCompactCochain f q) :
    coverCompactCochainTransfer f q (coverCompactCochainRep f q g φ) =
      groupRingDualAction (classifyingCoverSingularAction f) q g (coverCompactCochainTransfer f q φ) := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply Finsupp.lhom_ext
  intro x r
  have h : Finsupp.single x r=r • Finsupp.single x (1:ℚ) := by rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [h,map_smul,map_smul]
  congr 1
  change groupRingCochainValue _ q _ x= groupRingCochainValue _ q _ x
  rw [groupRingCochainValue_action,coverCompactCochainTransfer_value,coverCompactCochainTransfer_value]
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [MonoidAlgebra.coeff_mul_single_apply,coverCompactCochainGroupRingValue_coeff,mul_one]
  rw [coverCompactCochainGroupRingValue_coeff]
  change simplicialCochainValues _ q (coverCompactCochainActionMap f q g φ).val
    (@SMul.smul G _ ((classifyingCoverSingularAction f).action q).toSMul k⁻¹ x) =
      simplicialCochainValues _ q φ.val
        (@SMul.smul G _ ((classifyingCoverSingularAction f).action q).toSMul (k*g⁻¹⁻¹)⁻¹ x)
  rw [coverCompactCochainActionValue,inv_inv,mul_inv_rev]
  exact congrArg (simplicialCochainValues _ q φ.val)
    (((classifyingCoverSingularAction f).action q).mul_smul g⁻¹ k⁻¹ x).symm

def coverCompactCochainTransferMap (q : ℕ) :
    Rep.of (coverCompactCochainRep f q) ⟶ Rep.of (groupRingDualAction (classifyingCoverSingularAction f) q) :=
  Rep.ofHom ⟨{
    toFun:=coverCompactCochainTransfer f q
    map_add':=coverCompactCochainTransfer_add f q
    map_smul':=coverCompactCochainTransfer_smul f q },by
      intro g
      apply LinearMap.ext
      intro φ
      exact coverCompactCochainTransfer_action f q g φ⟩

def coverCompactCochainTransferComplex : coverCompactSignedComplex f ⟶ signedGroupRingDualComplex (classifyingCoverSingularAction f) :=
  CochainComplex.ofHom (coverCompactCochainTransferMap f) (by
    intro q
    simp only [coverCompactSignedComplex,signedGroupRingDualComplex,CochainComplex.of_d]
    rw [CategoryTheory.Linear.comp_smul,CategoryTheory.Linear.smul_comp]
    congr 1
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro φ
    exact (coverCompactCochainTransfer_comm f q φ).symm)

end Novikov
