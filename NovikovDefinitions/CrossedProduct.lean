module

public import Mathlib

@[expose] public section

open scoped ENNReal NNReal

noncomputable section

namespace Bost

structure IsometricAction (𝕜 G A : Type*) [NormedField 𝕜] [Group G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] where
  toMonoidHom : G →* (A ≃+* A)
  norm_toMonoidHom (g : G) (a : A) : ‖toMonoidHom g a‖ = ‖a‖
  smul_toMonoidHom (g : G) (c : 𝕜) (a : A) : toMonoidHom g (c • a) = c • toMonoidHom g a

namespace IsometricAction

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

instance : CoeFun (IsometricAction 𝕜 G A) (fun _ => G → A ≃+* A) :=
  ⟨fun α g => α.toMonoidHom g⟩

def trivial : IsometricAction 𝕜 G A where
  toMonoidHom := 1
  norm_toMonoidHom _ _ := rfl
  smul_toMonoidHom _ _ _ := rfl

end IsometricAction

def CrossedProduct {𝕜 G A : Type*} [NormedField 𝕜] [Group G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] (_α : IsometricAction 𝕜 G A) : Type _ :=
  lp (fun _ : G => A) 1

namespace CrossedProduct

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G]

section NonUnital

variable [NonUnitalNormedRing A] [NormedSpace 𝕜 A] {α : IsometricAction 𝕜 G A}

instance : NormedAddCommGroup (CrossedProduct α) :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : G => A) 1))

instance [CompleteSpace A] : CompleteSpace (CrossedProduct α) :=
  inferInstanceAs (CompleteSpace (lp (fun _ : G => A) 1))

instance : NormedSpace 𝕜 (CrossedProduct α) :=
  inferInstanceAs (NormedSpace 𝕜 (lp (fun _ : G => A) 1))

def toFun (a : CrossedProduct α) : G → A := (a : lp (fun _ : G => A) 1).1

instance : CoeFun (CrossedProduct α) (fun _ => G → A) := ⟨toFun⟩

def mk (f : G → A) (hf : Summable fun g => ‖f g‖) : CrossedProduct α :=
  ⟨f, memℓp_gen (by simpa using hf)⟩

def eval (g : G) : CrossedProduct α →L[𝕜] A :=
  LinearMap.mkContinuous
    { toFun := fun a => a g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun a => by
      change ‖a g‖ ≤ 1 * ‖a‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num) (show lp (fun _ : G => A) 1 from a) g)

def single (g : G) (a : A) : CrossedProduct α := by
  classical
  exact lp.single 1 g a

def singleₗ (g : G) : A →ₗᵢ[𝕜] CrossedProduct α where
  toFun := single g
  map_add' a b := by
    classical
    exact lp.single_add (E := fun _ : G => A) 1 g a b
  map_smul' c a := by
    classical
    exact lp.single_smul (E := fun _ : G => A) 1 g c a
  norm_map' a := by
    classical
    exact lp.norm_single (E := fun _ : G => A) (by norm_num : (0 : ℝ≥0∞) < 1) g a

def convolutionMajorant (a b : CrossedProduct α) :
    lp (fun _ : G × G => ℝ) 1 :=
  ⟨fun p => ‖a p.1‖ * ‖b (p.1⁻¹ * p.2)‖, by
    have ha : Summable fun g => ‖a g‖ := by
      have h := (lp.memℓp (E := fun _ : G => A) a).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_one, Real.rpow_one] at h
      exact h
    have hb : Summable fun g => ‖b g‖ := by
      have h := (lp.memℓp (E := fun _ : G => A) b).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_one, Real.rpow_one] at h
      exact h
    let e : G × G ≃ G × G := Equiv.prodShear (Equiv.refl G) fun g => Equiv.mulLeft g⁻¹
    have hs : Summable fun p : G × G => ‖a p.1‖ * ‖b (p.1⁻¹ * p.2)‖ :=
      e.summable_iff.2 (ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    apply memℓp_gen
    simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hs⟩

def convolutionTerms (a b : CrossedProduct α) (k : G) :
    lp (fun _ : G => A) 1 :=
  ⟨fun g => a g * α g (b (g⁻¹ * k)), by
    have hm : Summable fun p : G × G => ‖a p.1‖ * ‖b (p.1⁻¹ * p.2)‖ := by
      have h := (lp.memℓp (convolutionMajorant a b)).summable
        (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_one, Real.rpow_one] at h
      exact h.of_norm
    have hs : Summable fun g => ‖a g‖ * ‖b (g⁻¹ * k)‖ :=
      hm.comp_injective (i := fun g => (g, k)) fun _ _ h => congrArg Prod.fst h
    apply memℓp_gen
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun g => by
        simpa only [α.norm_toMonoidHom] using norm_mul_le (a g) (α g (b (g⁻¹ * k))))⟩

instance : Mul (CrossedProduct α) where
  mul a b := mk (fun k => ∑' g, a g * α g (b (g⁻¹ * k))) (by
    have hm : Summable fun p : G × G => ‖a p.1‖ * ‖b (p.1⁻¹ * p.2)‖ := by
      have h := (lp.memℓp (convolutionMajorant a b)).summable
        (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_one, Real.rpow_one] at h
      exact h.of_norm
    have hs := ((Equiv.prodComm G G).summable_iff.2 hm)
    apply hs.prod.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    have hcol : Summable fun g => ‖a g‖ * ‖b (g⁻¹ * k)‖ :=
      hm.comp_injective (i := fun g => (g, k)) fun _ _ h => congrArg Prod.fst h
    apply tsum_of_norm_bounded hcol.hasSum
    intro g
    simpa only [α.norm_toMonoidHom] using norm_mul_le (a g) (α g (b (g⁻¹ * k))))

variable [CompleteSpace A]

instance : NonUnitalNormedRing (CrossedProduct α) := by
  have hmul (a b : CrossedProduct α) (k : G) :
      (a * b) k = ∑' g, a g * α g (b (g⁻¹ * k)) := rfl
  have hnorm (a : CrossedProduct α) : ‖a‖ = ∑' g, ‖a g‖ := by
    have h := lp.norm_eq_tsum_rpow (p := 1) (by norm_num) (show lp (fun _ : G => A) 1 from a)
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one] at h
    exact h
  have hsum (a : CrossedProduct α) : Summable fun g => ‖a g‖ := by
    have h := (lp.memℓp (E := fun _ : G => A) a).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    exact h
  have hmajor (a b : CrossedProduct α) :
      Summable fun p : G × G => ‖a p.1‖ * ‖b (p.1⁻¹ * p.2)‖ := by
    have h := (lp.memℓp (convolutionMajorant a b)).summable
      (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    exact h.of_norm
  have hconv (a b : CrossedProduct α) (k : G) :
      Summable fun g => a g * α g (b (g⁻¹ * k)) := by
    have h := (lp.memℓp (convolutionTerms a b k)).summable
      (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    exact h.of_norm
  have haction (g h : G) (x : A) : α (g * h) x = α g (α h x) := by
    change α.toMonoidHom (g * h) x = _
    rw [map_mul]
    rfl
  have hcont (g : G) : Continuous (α g) :=
    (AddMonoidHomClass.isometry_of_norm (α g) (α.norm_toMonoidHom g)).continuous
  have hterm (a b : CrossedProduct α) (g k : G) :
      ‖a g * α g (b (g⁻¹ * k))‖ ≤ ‖a g‖ * ‖b (g⁻¹ * k)‖ := by
    simpa only [α.norm_toMonoidHom] using norm_mul_le (a g) (α g (b (g⁻¹ * k)))
  exact { (inferInstance : NormedAddCommGroup (CrossedProduct α)),
    (inferInstance : Mul (CrossedProduct α)) with
    mul_assoc := by
      intro a b c
      apply lp.ext
      funext k
      change (a * b * c) k = (a * (b * c)) k
      have hs : Summable fun p : G × G =>
          (a p.1 * α p.1 (b (p.1⁻¹ * p.2))) * α p.2 (c (p.2⁻¹ * k)) := by
        refine Summable.of_norm_bounded ((hmajor a b).mul_right ‖c‖) fun p => ?_
        refine (norm_mul_le _ _).trans ?_
        rw [α.norm_toMonoidHom]
        exact mul_le_mul (hterm a b p.1 p.2)
          (lp.norm_apply_le_norm (by norm_num) (show lp (fun _ : G => A) 1 from c) _) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      calc
        (a * b * c) k = ∑' j, ∑' g,
            (a g * α g (b (g⁻¹ * j))) * α j (c (j⁻¹ * k)) := by
          rw [hmul]
          refine tsum_congr fun j => ?_
          rw [hmul, (hconv a b j).tsum_mul_right]
        _ = ∑' g, ∑' j, (a g * α g (b (g⁻¹ * j))) * α j (c (j⁻¹ * k)) :=
          Summable.tsum_comm (f := fun g j =>
            (a g * α g (b (g⁻¹ * j))) * α j (c (j⁻¹ * k))) hs
        _ = (a * (b * c)) k := by
          rw [hmul]
          refine tsum_congr fun g => ?_
          rw [hmul, (hconv b c (g⁻¹ * k)).map_tsum (α g) (hcont g)]
          have hm : Summable fun j => α g (b j * α j (c (j⁻¹ * (g⁻¹ * k)))) :=
            (hconv b c (g⁻¹ * k)).map (α g) (hcont g)
          rw [← hm.tsum_mul_left,
            ← (Equiv.mulLeft g⁻¹).tsum_eq
              (fun j => a g * α g (b j * α j (c (j⁻¹ * (g⁻¹ * k)))))]
          refine tsum_congr fun j => ?_
          have hk : (g⁻¹ * j)⁻¹ * (g⁻¹ * k) = j⁻¹ * k := by simp [mul_assoc]
          change (a g * α g (b (g⁻¹ * j))) * α j (c (j⁻¹ * k)) =
            a g * α g (b (g⁻¹ * j) * α (g⁻¹ * j) (c ((g⁻¹ * j)⁻¹ * (g⁻¹ * k))))
          rw [hk, map_mul, ← haction, mul_inv_cancel_left, mul_assoc]
    left_distrib := by
      intro a b c
      apply lp.ext
      funext k
      change (∑' g, a g * α g (b (g⁻¹ * k) + c (g⁻¹ * k))) =
        (∑' g, a g * α g (b (g⁻¹ * k))) + (∑' g, a g * α g (c (g⁻¹ * k)))
      simp only [map_add, mul_add]
      exact (hconv a b k).tsum_add (hconv a c k)
    right_distrib := by
      intro a b c
      apply lp.ext
      funext k
      change (∑' g, (a g + b g) * α g (c (g⁻¹ * k))) =
        (∑' g, a g * α g (c (g⁻¹ * k))) + (∑' g, b g * α g (c (g⁻¹ * k)))
      simp only [add_mul]
      exact (hconv a c k).tsum_add (hconv b c k)
    zero_mul := by
      intro a
      apply lp.ext
      funext k
      change (∑' g : G, (0 : A) * α g (a (g⁻¹ * k))) = 0
      simp
    mul_zero := by
      intro a
      apply lp.ext
      funext k
      change (∑' g : G, a g * α g (0 : A)) = 0
      simp
    norm_mul_le := by
      intro a b
      have hbound (k : G) : ‖(a * b) k‖ ≤ ∑' g, ‖a g‖ * ‖b (g⁻¹ * k)‖ := by
        rw [hmul]
        have hs : Summable fun g => ‖a g‖ * ‖b (g⁻¹ * k)‖ :=
          (hmajor a b).comp_injective (i := fun g => (g, k)) fun _ _ h => congrArg Prod.fst h
        exact tsum_of_norm_bounded hs.hasSum (hterm a b · k)
      have hprod : Summable fun k => ∑' g, ‖a g‖ * ‖b (g⁻¹ * k)‖ :=
        ((Equiv.prodComm G G).summable_iff.2 (hmajor a b)).prod
      rw [hnorm a, hnorm b, hnorm (a * b)]
      calc
        ∑' k, ‖(a * b) k‖ ≤ ∑' k, ∑' g, ‖a g‖ * ‖b (g⁻¹ * k)‖ :=
          (hsum (a * b)).tsum_le_tsum hbound hprod
        _ = (∑' g, ‖a g‖) * ∑' g, ‖b g‖ := by
          rw [Summable.tsum_comm (f := fun g k => ‖a g‖ * ‖b (g⁻¹ * k)‖) (hmajor a b),
            ← tsum_mul_right]
          refine tsum_congr fun g => ?_
          rw [tsum_mul_left]
          congr 1
          exact (Equiv.mulLeft g⁻¹).tsum_eq (fun k => ‖b k‖) }

instance [IsScalarTower 𝕜 A A] : IsScalarTower 𝕜 (CrossedProduct α) (CrossedProduct α) where
  smul_assoc c a b := by
    apply lp.ext
    funext k
    change (∑' g, (c • a g) * α g (b (g⁻¹ * k))) =
      c • (∑' g, a g * α g (b (g⁻¹ * k)))
    have hs : Summable fun g => a g * α g (b (g⁻¹ * k)) := by
      have h := (lp.memℓp (convolutionTerms a b k)).summable
        (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_one, Real.rpow_one] at h
      exact h.of_norm
    simp only [smul_mul_assoc]
    exact hs.tsum_const_smul c

instance [SMulCommClass 𝕜 A A] : SMulCommClass 𝕜 (CrossedProduct α) (CrossedProduct α) where
  smul_comm c a b := by
    apply lp.ext
    funext k
    change c • (∑' g, a g * α g (b (g⁻¹ * k))) =
      (∑' g, a g * α g (c • b (g⁻¹ * k)))
    have hs : Summable fun g => a g * α g (b (g⁻¹ * k)) := by
      have h := (lp.memℓp (convolutionTerms a b k)).summable
        (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_one, Real.rpow_one] at h
      exact h.of_norm
    simp only [α.smul_toMonoidHom, mul_smul_comm]
    exact (hs.tsum_const_smul c).symm

end NonUnital

section Unital

variable [NormedRing A] [NormedSpace 𝕜 A] {α : IsometricAction 𝕜 G A}

instance : One (CrossedProduct α) := ⟨single 1 1⟩

instance [NormOneClass A] : NormOneClass (CrossedProduct α) where
  norm_one := by
    change ‖single (α := α) 1 1‖ = 1
    rw [show ‖single (α := α) 1 1‖ = ‖(1 : A)‖ from (singleₗ (α := α) 1).norm_map 1, norm_one]

variable [CompleteSpace A]

instance : NormedRing (CrossedProduct α) := by
  classical
  have hsingle (g h : G) (a : A) : single (α := α) g a h = if h = g then a else 0 := by
    change lp.single (E := fun _ : G => A) 1 g a h = _
    simp [Pi.single_apply]
  refine { (inferInstance : NonUnitalNormedRing (CrossedProduct α)),
    (inferInstance : One (CrossedProduct α)) with
    one_mul := ?_, mul_one := ?_ }
  · intro a
    apply lp.ext
    funext k
    change (∑' g, single (α := α) 1 1 g * α g (a (g⁻¹ * k))) = a k
    rw [tsum_eq_single (1 : G)]
    · simp [hsingle]
    · intro g hg
      simp [hsingle, hg]
  · intro a
    apply lp.ext
    funext k
    change (∑' g, a g * α g (single (α := α) 1 1 (g⁻¹ * k))) = a k
    rw [tsum_eq_single k]
    · simp [hsingle]
    · intro g hg
      have h : g⁻¹ * k ≠ 1 := by
        intro h
        exact hg (inv_mul_eq_one.mp h)
      simp [hsingle, h]

end Unital

section Algebra

variable [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}

instance : Algebra 𝕜 (CrossedProduct α) :=
  Algebra.ofModule (fun c a b => smul_mul_assoc c a b) (fun c a b => mul_smul_comm c a b)

instance : NormedAlgebra 𝕜 (CrossedProduct α) where
  norm_smul_le := norm_smul_le

end Algebra

end CrossedProduct

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]

class IsometricAction.PreservesStar (α : IsometricAction 𝕜 G A) : Prop where
  map_star (g : G) (a : A) : α g (star a) = star (α g a)

namespace CrossedProduct

variable (α : IsometricAction 𝕜 G A)

def invertLabels : G ≃ G := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩

def involution (a : CrossedProduct α) : CrossedProduct α :=
  mk (fun g => α g (star (a g⁻¹))) (by
    have hs : Summable fun g => ‖a g‖ := by
      have h := (lp.memℓp (E := fun _ : G => A) a).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_one, Real.rpow_one] at h
      exact h
    have h := (invertLabels (G := G)).summable_iff.mpr hs
    simpa only [Function.comp_def, invertLabels, Equiv.coe_fn_mk, α.norm_toMonoidHom, norm_star] using h)

def involutionAdd : CrossedProduct α →+ CrossedProduct α where
  toFun := involution α
  map_zero' := by
    apply lp.ext
    funext g
    change α g (star (0 : A)) = 0
    simp
  map_add' a b := by
    apply lp.ext
    funext g
    change α g (star (a g⁻¹ + b g⁻¹)) = α g (star (a g⁻¹)) + α g (star (b g⁻¹))
    rw [star_add, map_add]

variable [α.PreservesStar] [CompleteSpace A]

instance [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] : StarRing (CrossedProduct α) := by
  have haction (g h : G) (x : A) : α (g * h) x = α g (α h x) := by
    change α.toMonoidHom (g * h) x = _
    rw [map_mul]
    rfl
  have hone (a : A) : α 1 a = a := by
    change α.toMonoidHom 1 a = a
    rw [map_one]
    rfl
  refine { star := involution α, star_involutive := ?_, star_mul := ?_, star_add := (involutionAdd α).map_add }
  · intro a
    apply lp.ext
    funext g
    change α g (star (α g⁻¹ (star (a g⁻¹⁻¹)))) = a g
    rw [inv_inv, ← IsometricAction.PreservesStar.map_star, star_star, ← haction, mul_inv_cancel, hone]
  · intro a b
    apply lp.ext
    funext k
    change α k (star (∑' g, a g * α g (b (g⁻¹ * k⁻¹)))) =
      ∑' h, α h (star (b h⁻¹)) * α h (α (h⁻¹ * k) (star (a (h⁻¹ * k)⁻¹)))
    have hs : Summable fun g => a g * α g (b (g⁻¹ * k⁻¹)) := by
      have h := (lp.memℓp (convolutionTerms a b k⁻¹)).summable
        (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_one, Real.rpow_one] at h
      exact h.of_norm
    have hcont : Continuous (α k) :=
      (AddMonoidHomClass.isometry_of_norm (α k) (α.norm_toMonoidHom k)).continuous
    rw [tsum_star, hs.star.map_tsum (α k) hcont]
    rw [← (Equiv.mulLeft k).tsum_eq
      (fun h => α h (star (b h⁻¹)) * α h (α (h⁻¹ * k) (star (a (h⁻¹ * k)⁻¹))))]
    refine tsum_congr fun g => ?_
    change α k (star (a g * α g (b (g⁻¹ * k⁻¹)))) =
      α (k * g) (star (b (k * g)⁻¹)) *
        α (k * g) (α ((k * g)⁻¹ * k) (star (a ((k * g)⁻¹ * k)⁻¹)))
    rw [star_mul, ← IsometricAction.PreservesStar.map_star, map_mul, ← haction, ← haction,
      mul_inv_rev, inv_mul_cancel_right, inv_inv, mul_inv_cancel_right]

variable [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

instance : NormedStarGroup (CrossedProduct α) where
  norm_star_le a := by
    have hnorm (b : CrossedProduct α) : ‖b‖ = ∑' g, ‖b g‖ := by
      have h := lp.norm_eq_tsum_rpow (p := 1) (by norm_num) (show lp (fun _ : G => A) 1 from b)
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one] at h
      exact h
    rw [hnorm, hnorm]
    change (∑' g, ‖α g (star (a g⁻¹))‖) ≤ ∑' g, ‖a g‖
    simp only [α.norm_toMonoidHom, norm_star]
    exact ((invertLabels (G := G)).tsum_eq (fun g => ‖a g‖)).le

instance [StarModule 𝕜 A] : StarModule 𝕜 (CrossedProduct α) where
  star_smul c a := by
    apply lp.ext
    funext g
    change α g (star (c • a g⁻¹)) = star c • α g (star (a g⁻¹))
    rw [star_smul, α.smul_toMonoidHom]

end CrossedProduct

end Bost
