module

public import Bost.LocallyCompact.HaarAssociativity

@[expose] public section

noncomputable section
open scoped ENNReal
open Filter MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

variable {α : IsometricAction 𝕜 G A} {μ : Measure G}

def HaarCrossedProduct (_α : IsometricAction 𝕜 G A) (μ : Measure G) : Type _ := Lp A 1 μ

namespace HaarCrossedProduct

instance : NormedAddCommGroup (HaarCrossedProduct α μ) :=
  inferInstanceAs (NormedAddCommGroup (Lp A 1 μ))
instance : CompleteSpace (HaarCrossedProduct α μ) :=
  inferInstanceAs (CompleteSpace (Lp A 1 μ))
instance : NormedSpace 𝕜 (HaarCrossedProduct α μ) :=
  inferInstanceAs (NormedSpace 𝕜 (Lp A 1 μ))

instance : CoeFun (HaarCrossedProduct α μ) (fun _ => G → A) :=
  ⟨fun a => (show Lp A 1 μ from a)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem integrable (a : HaarCrossedProduct α μ) : Integrable a μ :=
  L1.integrable_coeFn (show Lp A 1 μ from a)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
@[ext] theorem ext {a b : HaarCrossedProduct α μ} (h : a =ᵐ[μ] b) : a = b :=
  Lp.ext h

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem norm_eq (a : HaarCrossedProduct α μ) : ‖a‖ = ∫ g, ‖a g‖ ∂μ :=
  L1.norm_eq_integral_norm (show Lp A 1 μ from a)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem coe_add (a b : HaarCrossedProduct α μ) : (a + b : HaarCrossedProduct α μ) =ᵐ[μ] a + b :=
  Lp.coeFn_add (show Lp A 1 μ from a) (show Lp A 1 μ from b)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem coe_zero : (0 : HaarCrossedProduct α μ) =ᵐ[μ] (0 : G → A) :=
  Lp.coeFn_zero A 1 μ

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem coe_smul (c : 𝕜) (a : HaarCrossedProduct α μ) :
    (c • a : HaarCrossedProduct α μ) =ᵐ[μ] c • (a : G → A) :=
  Lp.coeFn_smul c (show Lp A 1 μ from a)

def ofIntegrable (f : G → A) (hf : Integrable f μ) : HaarCrossedProduct α μ :=
  (memLp_one_iff_integrable.mpr hf).toLp f

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem coe_ofIntegrable (f : G → A) (hf : Integrable f μ) :
    ofIntegrable (α := α) f hf =ᵐ[μ] f :=
  MemLp.coeFn_toLp _

variable [α.StronglyContinuous] [IsMulLeftInvariant μ] [SFinite μ]

instance : Mul (HaarCrossedProduct α μ) where
  mul a b := ofIntegrable (twistedConvolution α μ a b)
    (integrable_twistedConvolution α μ a.integrable b.integrable)

omit [CompleteSpace A] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem coe_mul (a b : HaarCrossedProduct α μ) :
    (a * b : HaarCrossedProduct α μ) =ᵐ[μ] twistedConvolution α μ a b :=
  coe_ofIntegrable _ _

omit [CompleteSpace A] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem norm_mul_le (a b : HaarCrossedProduct α μ) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_eq, norm_eq a, norm_eq b]
  have he : (fun g => ‖(a * b : HaarCrossedProduct α μ) g‖) =ᵐ[μ]
      fun g => ‖twistedConvolution α μ a b g‖ :=
    (coe_mul a b).mono fun _ h => congrArg norm h
  rw [integral_congr_ae he]
  exact norm_twistedConvolution_le α μ a.integrable b.integrable

omit [IsScalarTower ℝ 𝕜 A] in
theorem mul_assoc' (a b c : HaarCrossedProduct α μ) : (a * b) * c = a * (b * c) := by
  apply ext
  calc
    ((a * b) * c : HaarCrossedProduct α μ) =ᵐ[μ] twistedConvolution α μ (twistedConvolution α μ a b) c :=
      (coe_mul _ _).trans (twistedConvolution_congr α μ (coe_mul _ _) Filter.EventuallyEq.rfl)
    _ =ᵐ[μ] twistedConvolution α μ a (twistedConvolution α μ b c) :=
      twistedConvolution_assoc α μ a.integrable b.integrable c.integrable
    _ =ᵐ[μ] (a * (b * c) : HaarCrossedProduct α μ) :=
      ((coe_mul a (b * c)).trans (twistedConvolution_congr α μ Filter.EventuallyEq.rfl
        (coe_mul b c))).symm

omit [CompleteSpace A] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem mul_add' (a b c : HaarCrossedProduct α μ) : a * (b + c) = a * b + a * c := by
  apply ext
  calc
    (a * (b + c) : HaarCrossedProduct α μ) =ᵐ[μ] twistedConvolution α μ a ((b : G → A) + c) :=
      (coe_mul _ _).trans (twistedConvolution_congr α μ Filter.EventuallyEq.rfl (coe_add _ _))
    _ =ᵐ[μ] twistedConvolution α μ a b + twistedConvolution α μ a c :=
      twistedConvolution_add_right α μ a.integrable b.integrable c.integrable
    _ =ᵐ[μ] (a * b + a * c : HaarCrossedProduct α μ) :=
      ((coe_add (a * b) (a * c)).trans ((coe_mul a b).add (coe_mul a c))).symm

omit [CompleteSpace A] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem add_mul' (a b c : HaarCrossedProduct α μ) : (a + b) * c = a * c + b * c := by
  apply ext
  calc
    ((a + b) * c : HaarCrossedProduct α μ) =ᵐ[μ] twistedConvolution α μ ((a : G → A) + b) c :=
      (coe_mul _ _).trans (twistedConvolution_congr α μ (coe_add _ _) Filter.EventuallyEq.rfl)
    _ =ᵐ[μ] twistedConvolution α μ a c + twistedConvolution α μ b c :=
      twistedConvolution_add_left α μ a.integrable c.integrable b.integrable
    _ =ᵐ[μ] (a * c + b * c : HaarCrossedProduct α μ) :=
      ((coe_add (a * c) (b * c)).trans ((coe_mul a c).add (coe_mul b c))).symm

instance : NonUnitalNormedRing (HaarCrossedProduct α μ) :=
  { (inferInstance : NormedAddCommGroup (HaarCrossedProduct α μ)),
    (inferInstance : Mul (HaarCrossedProduct α μ)) with
    mul_assoc := mul_assoc'
    left_distrib := mul_add'
    right_distrib := add_mul'
    zero_mul := fun b => ext (by
      have h := (coe_mul 0 b).trans (twistedConvolution_congr α μ coe_zero Filter.EventuallyEq.rfl)
      rw [twistedConvolution_zero_left] at h
      exact h.trans coe_zero.symm)
    mul_zero := fun a => ext (by
      have h := (coe_mul a 0).trans (twistedConvolution_congr α μ Filter.EventuallyEq.rfl coe_zero)
      rw [twistedConvolution_zero_right] at h
      exact h.trans coe_zero.symm)
    norm_mul_le := HaarCrossedProduct.norm_mul_le }

instance [IsScalarTower 𝕜 A A] : IsScalarTower 𝕜 (HaarCrossedProduct α μ) (HaarCrossedProduct α μ) where
  smul_assoc c a b := by
    apply ext
    calc
      ((c • a) * b : HaarCrossedProduct α μ) =ᵐ[μ]
          twistedConvolution α μ (c • (a : G → A)) b :=
        (coe_mul _ _).trans (twistedConvolution_congr α μ (coe_smul c a) Filter.EventuallyEq.rfl)
      _ =ᵐ[μ] c • twistedConvolution α μ a b := by
        filter_upwards [(integrable_convolutionKernel α μ a.integrable b.integrable).prod_left_ae]
          with g hg
        simp only [twistedConvolution, convolutionKernel, productKernel, Pi.smul_apply, smul_mul_assoc]
        exact integral_smul c _
      _ =ᵐ[μ] (c • (a * b) : HaarCrossedProduct α μ) :=
        ((coe_smul c (a * b)).trans ((coe_mul a b).const_smul c)).symm

instance [SMulCommClass 𝕜 A A] : SMulCommClass 𝕜 (HaarCrossedProduct α μ) (HaarCrossedProduct α μ) where
  smul_comm c a b := by
    apply ext
    have h : (a * (c • b) : HaarCrossedProduct α μ) =ᵐ[μ] c • twistedConvolution α μ a b := calc
      (a * (c • b) : HaarCrossedProduct α μ) =ᵐ[μ] twistedConvolution α μ a (c • (b : G → A)) :=
        (coe_mul _ _).trans (twistedConvolution_congr α μ Filter.EventuallyEq.rfl (coe_smul c b))
      _ =ᵐ[μ] c • twistedConvolution α μ a b := by
        filter_upwards [(integrable_convolutionKernel α μ a.integrable b.integrable).prod_left_ae]
          with g hg
        simp only [twistedConvolution, convolutionKernel, productKernel, Pi.smul_apply, α.map_smul,
          mul_smul_comm]
        exact integral_smul c _
    exact ((coe_smul c (a * b)).trans ((coe_mul a b).const_smul c)).trans h.symm

end HaarCrossedProduct
end Bost.LocallyCompact
