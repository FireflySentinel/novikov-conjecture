module

public import NovikovDefinitions.CrossedProduct
public import Novikov.Ell1

@[expose] public section

open scoped ENNReal NNReal

noncomputable section

namespace Bost

namespace IsometricAction

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

@[simp] theorem one_apply (α : IsometricAction 𝕜 G A) (a : A) : α 1 a = a := by
  change α.toMonoidHom 1 a = a
  rw [map_one]
  rfl

theorem mul_apply (α : IsometricAction 𝕜 G A) (g h : G) (a : A) :
    α (g * h) a = α g (α h a) := by
  change α.toMonoidHom (g * h) a = _
  rw [map_mul]
  rfl

@[simp] theorem norm_apply (α : IsometricAction 𝕜 G A) (g : G) (a : A) :
    ‖α g a‖ = ‖a‖ := α.norm_toMonoidHom g a

@[simp] theorem map_smul (α : IsometricAction 𝕜 G A) (g : G) (c : 𝕜) (a : A) :
    α g (c • a) = c • α g a := α.smul_toMonoidHom g c a

theorem isometry (α : IsometricAction 𝕜 G A) (g : G) : Isometry (α g) :=
  AddMonoidHomClass.isometry_of_norm (α g) (α.norm_apply g)

theorem continuous (α : IsometricAction 𝕜 G A) (g : G) : Continuous (α g) :=
  (α.isometry g).continuous

@[simp] theorem trivial_apply (g : G) (a : A) : (trivial : IsometricAction 𝕜 G A) g a = a :=
  rfl

end IsometricAction

namespace CrossedProduct

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G]

section NonUnital

variable [NonUnitalNormedRing A] [NormedSpace 𝕜 A] {α : IsometricAction 𝕜 G A}

@[ext] theorem ext {a b : CrossedProduct α} (h : ∀ g, a g = b g) : a = b :=
  lp.ext (funext h)

theorem summable_norm (a : CrossedProduct α) : Summable fun g => ‖a g‖ := by
  have h := (lp.memℓp (E := fun _ : G => A) a).summable
    (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_one, Real.rpow_one] at h
  exact h

theorem norm_eq_tsum (a : CrossedProduct α) : ‖a‖ = ∑' g, ‖a g‖ := by
  have h := lp.norm_eq_tsum_rpow (p := 1) (by norm_num) (show lp (fun _ : G => A) 1 from a)
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one] at h
  exact h

theorem norm_apply_le (a : CrossedProduct α) (g : G) : ‖a g‖ ≤ ‖a‖ := by
  rw [norm_eq_tsum]
  exact a.summable_norm.le_tsum g fun _ _ => norm_nonneg _

@[simp] theorem mk_apply (f : G → A) (hf) (g : G) : mk (α := α) f hf g = f g := rfl

@[simp] theorem zero_apply (g : G) : (0 : CrossedProduct α) g = 0 := rfl
@[simp] theorem add_apply (a b : CrossedProduct α) (g : G) : (a + b) g = a g + b g := rfl
@[simp] theorem neg_apply (a : CrossedProduct α) (g : G) : (-a) g = -a g := rfl
@[simp] theorem sub_apply (a b : CrossedProduct α) (g : G) : (a - b) g = a g - b g := rfl
@[simp] theorem smul_apply (c : 𝕜) (a : CrossedProduct α) (g : G) :
    (c • a) g = c • a g := rfl

@[simp] theorem eval_apply (g : G) (a : CrossedProduct α) : eval g a = a g := rfl

theorem continuous_eval (g : G) : Continuous fun a : CrossedProduct α => a g :=
  (eval g).continuous

@[simp] theorem single_apply_self (g : G) (a : A) : single (α := α) g a g = a := by
  classical
  exact lp.single_apply_self (E := fun _ : G => A) 1 g a

theorem single_apply_of_ne {g h : G} (hh : h ≠ g) (a : A) :
    single (α := α) g a h = 0 := by
  classical
  exact lp.single_apply_ne (E := fun _ : G => A) 1 g a hh

theorem single_apply [DecidableEq G] (g h : G) (a : A) :
    single (α := α) g a h = if h = g then a else 0 := by
  split_ifs with hh
  · subst h
    exact single_apply_self g a
  · exact single_apply_of_ne hh a

@[simp] theorem single_zero (g : G) : single (α := α) g (0 : A) = 0 :=
  (singleₗ (α := α) g).map_zero

theorem single_add (g : G) (a b : A) :
    single (α := α) g (a + b) = single g a + single g b :=
  (singleₗ (α := α) g).map_add a b

theorem single_smul (g : G) (c : 𝕜) (a : A) :
    single (α := α) g (c • a) = c • single g a :=
  (singleₗ (α := α) g).map_smul c a

@[simp] theorem norm_single (g : G) (a : A) : ‖single (α := α) g a‖ = ‖a‖ :=
  (singleₗ (α := α) g).norm_map a

@[simp] theorem singleₗ_apply (g : G) (a : A) : singleₗ g a = single (α := α) g a := rfl

theorem hasSum_single (a : CrossedProduct α) : HasSum (fun g => single (α := α) g (a g)) a := by
  classical
  exact lp.hasSum_single (E := fun _ : G => A) (p := 1) (by simp) a

private theorem summable_norm_majorant (a b : CrossedProduct α) (k : G) :
    Summable fun g => ‖a g‖ * ‖b (g⁻¹ * k)‖ :=
  Ell1.summable_conv_left a.summable_norm b.summable_norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) k

theorem summable_majorants (a b : CrossedProduct α) :
    Summable fun k => ∑' g, ‖a g‖ * ‖b (g⁻¹ * k)‖ :=
  Ell1.summable_conv (u := fun g => ‖a g‖) (v := fun g => ‖b g‖) a.summable_norm b.summable_norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private theorem norm_term_le (a b : CrossedProduct α) (g k : G) :
    ‖a g * α g (b (g⁻¹ * k))‖ ≤ ‖a g‖ * ‖b (g⁻¹ * k)‖ := by
  simpa only [α.norm_apply] using norm_mul_le (a g) (α g (b (g⁻¹ * k)))

theorem norm_conv_le (a b : CrossedProduct α) (k : G) :
    ‖∑' g, a g * α g (b (g⁻¹ * k))‖ ≤ ∑' g, ‖a g‖ * ‖b (g⁻¹ * k)‖ :=
  tsum_of_norm_bounded (summable_norm_majorant a b k).hasSum fun g => norm_term_le a b g k

theorem mul_apply (a b : CrossedProduct α) (k : G) :
    (a * b) k = ∑' g, a g * α g (b (g⁻¹ * k)) := rfl

protected theorem norm_mul_le (a b : CrossedProduct α) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_eq_tsum a, norm_eq_tsum b, ← Ell1.tsum_conv a.summable_norm b.summable_norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _), norm_eq_tsum]
  exact (a * b).summable_norm.tsum_le_tsum (norm_conv_le a b) (summable_majorants a b)

theorem single_mul_apply (g : G) (a : A) (b : CrossedProduct α) (k : G) :
    (single (α := α) g a * b) k = a * α g (b (g⁻¹ * k)) := by
  rw [mul_apply, tsum_eq_single g (fun h hh => by simp [single_apply_of_ne hh])]
  simp

theorem mul_single_apply (a : CrossedProduct α) (g : G) (b : A) (k : G) :
    (a * single (α := α) g b) k = a (k * g⁻¹) * α (k * g⁻¹) b := by
  rw [mul_apply, tsum_eq_single (k * g⁻¹)]
  · simp
  · intro h hh
    have h' : h⁻¹ * k ≠ g := by
      intro he
      apply hh
      calc
        h = h * g * g⁻¹ := by simp
        _ = k * g⁻¹ := by rw [← he, mul_inv_cancel_left]
    simp [single_apply_of_ne h']

@[simp] theorem single_mul_single (g h : G) (a b : A) :
    single (α := α) g a * single h b = single (g * h) (a * α g b) := by
  ext k
  rw [single_mul_apply]
  by_cases hk : k = g * h
  · subst k
    simp
  · have hne : g⁻¹ * k ≠ h := by
      intro he
      apply hk
      rw [← he, mul_inv_cancel_left]
    simp [single_apply_of_ne hk, single_apply_of_ne hne]

variable [CompleteSpace A]

theorem summable_mul_conv (a b : CrossedProduct α) (k : G) :
    Summable fun g => a g * α g (b (g⁻¹ * k)) :=
  Summable.of_norm_bounded (summable_norm_majorant a b k) fun g => norm_term_le a b g k

theorem mul_assoc' (a b c : CrossedProduct α) : a * b * c = a * (b * c) :=
  mul_assoc a b c

theorem mul_add' (a b c : CrossedProduct α) : a * (b + c) = a * b + a * c :=
  mul_add a b c

theorem add_mul' (a b c : CrossedProduct α) : (a + b) * c = a * c + b * c :=
  add_mul a b c

theorem smul_mul' [IsScalarTower 𝕜 A A] (c : 𝕜) (a b : CrossedProduct α) :
    (c • a) * b = c • (a * b) :=
  smul_mul_assoc c a b

theorem mul_smul' [SMulCommClass 𝕜 A A] (c : 𝕜) (a b : CrossedProduct α) :
    a * (c • b) = c • (a * b) :=
  mul_smul_comm c a b

end NonUnital

section Unital

variable [NormedRing A] [NormedSpace 𝕜 A] {α : IsometricAction 𝕜 G A}

theorem one_def : (1 : CrossedProduct α) = single 1 1 := rfl

theorem one_apply [DecidableEq G] (g : G) : (1 : CrossedProduct α) g = if g = 1 then 1 else 0 :=
  single_apply 1 g 1

end Unital

section Algebra

variable [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}

theorem algebraMap_eq_single (c : 𝕜) :
    algebraMap 𝕜 (CrossedProduct α) c = single 1 (algebraMap 𝕜 A c) := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, ← single_smul, Algebra.algebraMap_eq_smul_one]

end Algebra

end CrossedProduct

end Bost
