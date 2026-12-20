module

public import Novikov.LFormationBalancedNullClutch
public import Novikov.LFormationBalancedRegularClutch
public import Novikov.LFormationProjectiveClutchWittCayley
public import Novikov.LFormationCircleWittMap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical TensorProduct unitInterval nonZeroDivisors

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint AdditiveAdjoint.SplitFormation BottIndex BottPeriodicity HermitianFormData

variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]

local notation "d" => ringAdjoint R
local notation "Hyp" => formationHyperbolicObject d
local notation "LoopKernel" => LinearMap.ker (RationalWitt.map (evaluationStar LoopCircle R 0))

def formationUnitaryPower {P : Karoubi (RingFree R)} (U : Hyp P≅Hyp P) : ℕ→(Hyp P≅Hyp P)
  | 0 => Iso.refl _
  | n+1 => formationUnitaryPower U n≪≫U

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] in
theorem formationUnitaryPower_isometry {P : Karoubi (RingFree R)} (U : Hyp P≅Hyp P)
    (hU : IsFormationIsometry d U) (n : ℕ) :
    IsFormationIsometry d (formationUnitaryPower U n) := by
  induction n with
  | zero => exact formationIsometry_refl P
  | succ n ih => exact formationIsometry_comp d (formationUnitaryPower U n) U ih hU

omit [NormedAlgebra ℝ R] [StarModule ℝ R] in
theorem formationUnitaryPower_class {P : Karoubi (RingFree R)} (U : Hyp P≅Hyp P)
    (hU : IsFormationIsometry d U) (H : ProjectiveHomUniqueHalf (C:=RingFree R)) (n : ℕ) :
    (ofUnitary (formationUnitaryPower U n) (formationUnitaryPower_isometry U hU n)).lClass=
      n•(ofUnitary U hU).lClass := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    exact ofUnitary_identity_class P
  | succ n ih =>
    let A := formationUnitaryPower U n
    let hA := formationUnitaryPower_isometry U hU n
    calc
      _ = (ofUnitary A hA).lClass+(ofUnitary U hU).lClass :=
        ofUnitary_comp_class P A U hA hU H
      _ = _ := by rw [show (ofUnitary A hA).lClass=n•(ofUnitary U hU).lClass from ih,succ_nsmul]

omit [NormedAlgebra ℂ R] [CompleteSpace R] [StarModule ℂ R] in
theorem formationUnitaryPower_clutch {P : Karoubi (RingFree R)} (U : Hyp P≅Hyp P)
    (hU : IsFormationIsometry d U) (n : ℕ) :
    formationHyperbolicClutch P (formationUnitaryPower U n) (formationUnitaryPower_isometry U hU n)=
      n•formationHyperbolicClutch P U hU := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    exact formationHyperbolicClutch_refl P
  | succ n ih =>
    let A := formationUnitaryPower U n
    let hA := formationUnitaryPower_isometry U hU n
    calc
      _ = formationHyperbolicClutch P A hA+formationHyperbolicClutch P U hU :=
        formationHyperbolicClutch_comp A U hA hU (formationIsometry_comp d A U hA hU)
      _ = _ := by
        rw [show formationHyperbolicClutch P A hA=n•formationHyperbolicClutch P U hU from ih,succ_nsmul]

theorem automorphismClutchWitt_rational_zero_of_torus {ι : Type} [Fintype ι]
    (a : HermitianFormData R ι) (U : a.Isometry a)
    (H : ProjectiveHomUniqueHalf (C:=RingFree R))
    (hz : (1:ℚ)⊗ₜ[ℤ]hermitianTorusClass a U H=0) :
    (1:ℚ)⊗ₜ[ℤ]automorphismClutchWitt a U=0 := by
  let T := hermitianProjective a
  let J := hermitianDegreeZeroIso a
  let E := hermitianProjectiveIso U
  let V := cayleyTorusUnitary T J E
  let hV := cayleyTorusUnitary_isometry T J E (hermitianTorus_symmetric a) (hermitianTorus_unitary a U)
  have hL : hermitianTorusClass a U H=(ofUnitary V hV).lClass :=
    torusFormation_class_cayley T J E H (hermitianTorus_symmetric a) (hermitianTorus_unitary a U)
  let : IsLocalization ℤ⁰ ℚ := Rat.isFractionRing
  let mL := TensorProduct.mk ℤ ℚ (RingL R 1) 1
  have : IsLocalizedModule ℤ⁰ mL := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  have hm : mL ((ofUnitary V hV).lClass)=0 := by
    change (1:ℚ)⊗ₜ[ℤ](ofUnitary V hV).lClass=0
    rw [←hL]
    exact hz
  obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_zero_iff ℤ⁰ (f:=mL)).mp hm
  let n := (s:ℤ).natAbs
  have hn : n•(ofUnitary V hV).lClass=0 := natAbs_nsmul_eq_zero.mpr hs
  let W := formationUnitaryPower V n
  let hW := formationUnitaryPower_isometry V hV n
  let b := ofUnitary W hW
  have hb : b.lClass=0 := (formationUnitaryPower_class V hV H n).trans hn
  obtain ⟨_,c,r,hr,hc⟩ := exists_balancedFormationClutch_regular_of_zero b H hb
  have hbClutch : balancedFormationClutch b H=n•formationHyperbolicClutch T V hV :=
    (balancedFormationClutch_ofUnitary W hW H).trans (formationUnitaryPower_clutch V hV n)
  have hzero := balancedFormationClutch_regular_rational_zero c H r hr
  rw [hc,hbClutch] at hzero
  let mW := TensorProduct.mk ℤ ℚ (Witt C(LoopCircle,R)) 1
  have : IsLocalizedModule ℤ⁰ mW := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  rw [hermitianAutomorphismClutch_cayley]
  apply IsLocalizedModule.smul_injective mW s
  change (s:ℤ)•((1:ℚ)⊗ₜ[ℤ]formationHyperbolicClutch T V hV)=(s:ℤ)•0
  rw [smul_zero,←natAbs_nsmul_eq_zero]
  change n•((1:ℚ)⊗ₜ[ℤ]formationHyperbolicClutch T V hV)=0
  rw [←natCast_zsmul,←TensorProduct.tmul_smul,natCast_zsmul]
  exact hzero

theorem rationalReducedLoopMonodromy_injective (H : ProjectiveHomUniqueHalf (C:=RingFree R))
    (H' : ProjectiveHomUniqueHalf (C:=RingFree C(I,R))) :
    Function.Injective (fun z : LoopKernel => rationalCircleWittMonodromy H H' z.val) := by
  let F : LoopKernel →+ (ℚ⊗[ℤ] RingL R 1) :=
    { toFun := fun z => rationalCircleWittMonodromy H H' z.val
      map_zero' := map_zero _
      map_add' x y := map_add _ x.val y.val }
  change Function.Injective F
  apply (injective_iff_map_eq_zero F).mpr
  intro x hx
  apply Subtype.ext
  change x.val=0
  let : IsLocalization ℤ⁰ ℚ := Rat.isFractionRing
  let m := TensorProduct.mk ℤ ℚ (Witt C(LoopCircle,R)) 1
  have : IsLocalizedModule ℤ⁰ m := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  obtain ⟨⟨w,s⟩,hs⟩ := IsLocalizedModule.surj ℤ⁰ m x.val
  change (s:ℤ)•x.val=(1:ℚ)⊗ₜ[ℤ]w at hs
  obtain ⟨a,ha⟩ := Witt.exists_form w
  rw [←ha,←Witt.ofData_fin] at hs
  let ev := evaluationStar LoopCircle R 0
  have hxL : rationalCircleWittMonodromy H H' x.val=0 := hx
  have hxB : RationalWitt.map ev x.val=0 := x.property
  let b := circleBaseForm a.data
  have hb : (1:ℚ)⊗ₜ[ℤ]Witt.ofData b=0 := by
    have he := congrArg (RationalWitt.map ev) hs
    rw [map_smul,hxB,smul_zero,RationalWitt.map_tmul,Witt.map_ofData] at he
    exact he.symm
  have hL : (1:ℚ)⊗ₜ[ℤ]actualCircleMonodromy H a.data=0 := by
    have he := congrArg (rationalCircleWittMonodromy H H') hs
    rw [map_smul,hxL,smul_zero] at he
    change 0=(1:ℚ)⊗ₜ[ℤ]circleWittMonodromy H H' (Witt.ofData a.data) at he
    rw [circleWittMonodromy_ofData] at he
    exact he.symm
  let T := Classical.choice (exists_circleFormTransport a.data)
  let D : CircleClutchDatum b T.endpoint :=
    ⟨Fin a.size,inferInstance,a.data,T,Isometry.refl b,
      T.endpoint.projection_forward.trans T.endpoint.forward_projection.symm⟩
  have hz : (1:ℚ)⊗ₜ[ℤ]automorphismClutchWitt b T.endpoint=0 :=
    automorphismClutchWitt_rational_zero_of_torus b T.endpoint H (by
      rw [actualCircleMonodromy_transport H H' T] at hL
      exact hL)
  rw [automorphismClutchWitt_eq D] at hz
  change (1:ℚ)⊗ₜ[ℤ](Witt.ofData a.data-Witt.ofData (b.map (constantStar LoopCircle R)))=0 at hz
  have hm : (1:ℚ)⊗ₜ[ℤ]Witt.ofData (b.map (constantStar LoopCircle R))=0 := by
    have he := congrArg (RationalWitt.map (constantStar LoopCircle R)) hb
    rw [RationalWitt.map_tmul,Witt.map_ofData,map_zero] at he
    exact he
  apply IsLocalizedModule.smul_injective m s
  change (s:ℤ)•x.val=(s:ℤ)•0
  rw [smul_zero,hs]
  rwa [TensorProduct.tmul_sub,hm,sub_zero] at hz

end Novikov
