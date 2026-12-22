module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Order.Monotone.Union

@[expose] public section

noncomputable section

open Set Filter Topology Matrix

namespace Novikov

section General

variable {E : Type*} [TopologicalSpace E]

def somewhereIdentityHomeomorphs (E : Type*) [TopologicalSpace E] : Set (E ≃ₜ E) :=
  {g | ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ EqOn g id U}

def stableHomeomorphs (E : Type*) [TopologicalSpace E] : Subgroup (E ≃ₜ E) :=
  Subgroup.closure (somewhereIdentityHomeomorphs E)

def IsStableHomeomorph (g : E ≃ₜ E) : Prop :=
  g ∈ stableHomeomorphs E

theorem isStableHomeomorph_of_eqOn_id {g : E ≃ₜ E} {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) (h : EqOn g id U) : IsStableHomeomorph g :=
  Subgroup.subset_closure ⟨U, hU, hne, h⟩

theorem mem_of_eqOn_of_somewhereIdentity_subset {S : Subgroup (E ≃ₜ E)}
    (hS : somewhereIdentityHomeomorphs E ⊆ S) {g h : E ≃ₜ E} (hg : g ∈ S) {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty) (heq : EqOn h g U) : h ∈ S := by
  have h1 : g⁻¹ * h ∈ S := by
    refine hS ⟨U, hU, hne, fun x hx => ?_⟩
    change g.symm (h x) = x
    rw [heq hx, g.symm_apply_apply]
  have h2 := S.mul_mem hg h1
  rwa [mul_inv_cancel_left] at h2

theorem IsStableHomeomorph.of_eqOn {g h : E ≃ₜ E} (hg : IsStableHomeomorph g) {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty) (heq : EqOn h g U) : IsStableHomeomorph h :=
  mem_of_eqOn_of_somewhereIdentity_subset Subgroup.subset_closure hg hU hne heq

theorem conj_mem_somewhereIdentityHomeomorphs {F : Type*} [TopologicalSpace F] (φ : E ≃ₜ F)
    {g : E ≃ₜ E} (hg : g ∈ somewhereIdentityHomeomorphs E) :
    (φ.symm.trans g).trans φ ∈ somewhereIdentityHomeomorphs F := by
  obtain ⟨U, hU, hne, h⟩ := hg
  refine ⟨φ '' U, φ.isOpenMap U hU, hne.image φ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change φ (g (φ.symm (φ x))) = φ x
  rw [φ.symm_apply_apply, h hx]
  rfl

theorem IsStableHomeomorph.conj {F : Type*} [TopologicalSpace F] (φ : E ≃ₜ F) {g : E ≃ₜ E}
    (hg : IsStableHomeomorph g) : IsStableHomeomorph ((φ.symm.trans g).trans φ) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact Subgroup.subset_closure (conj_mem_somewhereIdentityHomeomorphs φ hg)
  | one =>
    have h : (φ.symm.trans (1 : E ≃ₜ E)).trans φ = 1 :=
      Homeomorph.ext fun x => φ.apply_symm_apply x
    rw [h]
    exact one_mem _
  | mul a b _ _ ha hb =>
    have h : (φ.symm.trans (a * b)).trans φ =
        ((φ.symm.trans a).trans φ) * ((φ.symm.trans b).trans φ) := by
      refine Homeomorph.ext fun x => ?_
      change φ (a (b (φ.symm x))) = φ (a (φ.symm (φ (b (φ.symm x)))))
      rw [φ.symm_apply_apply]
    rw [h]
    exact mul_mem ha hb
  | inv a _ ha =>
    have h : (φ.symm.trans a⁻¹).trans φ = ((φ.symm.trans a).trans φ)⁻¹ :=
      Homeomorph.ext fun _ => rfl
    rw [h]
    exact inv_mem ha

instance : (stableHomeomorphs E).Normal where
  conj_mem g hg φ := by
    have h : φ * g * φ⁻¹ = (φ.symm.trans g).trans φ := Homeomorph.ext fun _ => rfl
    rw [h]
    exact IsStableHomeomorph.conj φ hg

end General

section Euclidean

variable {n : ℕ}

def coordinateHomeomorph (i : Fin n) (g : ℝ ≃ₜ ℝ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  Homeomorph.piCongrRight (Function.update (fun _ => Homeomorph.refl ℝ) i g)

theorem coordinateHomeomorph_apply (i : Fin n) (g : ℝ ≃ₜ ℝ) (x : Fin n → ℝ) :
    coordinateHomeomorph i g x = Function.update x i (g (x i)) := by
  funext j
  change Function.update (fun _ => Homeomorph.refl ℝ) i g j (x j) = _
  obtain rfl | hj := eq_or_ne j i
  · simp
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    rfl

theorem isStableHomeomorph_coordinate_of_eqOn_id (i : Fin n) (g : ℝ ≃ₜ ℝ) {U : Set ℝ}
    (hU : IsOpen U) (hne : U.Nonempty) (h : EqOn g id U) :
    IsStableHomeomorph (coordinateHomeomorph i g) := by
  refine isStableHomeomorph_of_eqOn_id (U := (fun x : Fin n → ℝ => x i) ⁻¹' U)
    (hU.preimage (continuous_apply i)) ?_ fun x hx => ?_
  · obtain ⟨t, ht⟩ := hne
    exact ⟨fun _ => t, ht⟩
  · rw [coordinateHomeomorph_apply, h hx]
    exact Function.update_eq_self i x

theorem isStableHomeomorph_coordinate_of_strictMono (i : Fin n) (g : ℝ ≃ₜ ℝ)
    (hg : StrictMono g) : IsStableHomeomorph (coordinateHomeomorph i g) := by
  set b : ℝ := max (g.symm 1) 1 with hbdef
  have hb0 : 0 < b := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hgb : 0 < g b := by
    have h1 : g (g.symm 1) ≤ g b := hg.monotone (le_max_left _ _)
    rw [g.apply_symm_apply] at h1
    exact lt_of_lt_of_le one_pos h1
  set c : ℝ := g b / b with hcdef
  have hc : 0 < c := div_pos hgb hb0
  have hcb : b * c = g b := by rw [hcdef]; field_simp
  set f : ℝ → ℝ := fun s => if s ≤ 0 then s else if s ≤ b then s * c else g s with hf
  have hf1 : ∀ s ≤ 0, f s = s := fun s hs => ite_eq_left hs
  have hf2 : ∀ s, 0 ≤ s → s ≤ b → f s = s * c := by
    intro s hs hsb
    rcases eq_or_lt_of_le hs with rfl | hs
    · rw [hf1 0 le_rfl, zero_mul]
    · change (if s ≤ 0 then s else if s ≤ b then s * c else g s) = _
      rw [ite_eq_right hs.not_ge, ite_eq_left hsb]
  have hf3 : ∀ s, b ≤ s → f s = g s := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hs
    · rw [hf2 b hb0.le le_rfl, hcb]
    · change (if s ≤ 0 then s else if s ≤ b then s * c else g s) = _
      rw [ite_eq_right (hb0.trans hs).not_ge, ite_eq_right hs.not_ge]
  have hcont : Continuous f := by
    refine Continuous.if_le continuous_id (Continuous.if_le (continuous_id.mul continuous_const)
      g.continuous continuous_id continuous_const fun s hs => ?_) continuous_id continuous_const
      fun s hs => ?_
    · subst hs
      exact hcb
    · subst hs
      simp [hb0.le]
  have hmono : StrictMono f := by
    have h1 : StrictMonoOn f (Iic 0) := by
      intro x hx y hy hxy
      rw [hf1 x hx, hf1 y hy]
      exact hxy
    have h2 : StrictMonoOn f (Icc 0 b) := by
      intro x hx y hy hxy
      rw [hf2 x hx.1 hx.2, hf2 y hy.1 hy.2]
      exact mul_lt_mul_of_pos_right hxy hc
    have h3 : StrictMonoOn f (Ici b) := by
      intro x hx y hy hxy
      rw [hf3 x hx, hf3 y hy]
      exact hg hxy
    have h4 : StrictMonoOn f (Iic b) := by
      rw [← Iic_union_Icc_eq_Iic hb0.le]
      exact h1.union h2 isGreatest_Iic (isLeast_Icc hb0.le)
    exact h4.Iic_union_Ici h3
  have hsurj : Function.Surjective f := by
    refine hcont.surjective ?_ ?_
    · have hgtop : Tendsto g atTop atTop := by
        refine hg.monotone.tendsto_atTop_atTop fun y => ⟨g.symm y, ?_⟩
        rw [g.apply_symm_apply]
      refine hgtop.congr' ?_
      filter_upwards [eventually_ge_atTop b] with s hs
      exact (hf3 s hs).symm
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
      exact (hf1 s hs).symm
  let e : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective f hsurj).toHomeomorph
  have he : ∀ s, e s = f s := fun _ => rfl
  have h1 : IsStableHomeomorph (coordinateHomeomorph i e) :=
    isStableHomeomorph_coordinate_of_eqOn_id i e isOpen_Iio ⟨-1, show (-1 : ℝ) < 0 by norm_num⟩
      fun s hs => (he s).trans (hf1 s hs.le)
  have h2 : IsStableHomeomorph (coordinateHomeomorph i (g.trans e.symm)) := by
    refine isStableHomeomorph_coordinate_of_eqOn_id i _ isOpen_Ioi (nonempty_Ioi (a := b))
      fun s hs => ?_
    change e.symm (g s) = s
    rw [e.symm_apply_eq, he, hf3 s hs.le]
  have h : coordinateHomeomorph i g =
      coordinateHomeomorph i e * coordinateHomeomorph i (g.trans e.symm) := by
    refine Homeomorph.ext fun x => ?_
    change _ = coordinateHomeomorph i e (coordinateHomeomorph i (g.trans e.symm) x)
    simp only [coordinateHomeomorph_apply, Function.update_self, Function.update_idem,
      Homeomorph.trans_apply, e.apply_symm_apply]
  rw [h]
  exact mul_mem h1 h2

def shearHomeomorph (i j : Fin n) (hij : i ≠ j) (f : C(ℝ, ℝ)) :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun x := Function.update x i (x i + f (x j))
  invFun x := Function.update x i (x i - f (x j))
  left_inv x := by simp [Function.update_of_ne hij.symm]
  right_inv x := by simp [Function.update_of_ne hij.symm]
  continuous_toFun := continuous_id.update i (by fun_prop)
  continuous_invFun := continuous_id.update i (by fun_prop)

theorem shearHomeomorph_apply (i j : Fin n) (hij : i ≠ j) (f : C(ℝ, ℝ)) (x : Fin n → ℝ) :
    shearHomeomorph i j hij f x = Function.update x i (x i + f (x j)) := rfl

theorem isStableHomeomorph_shear (i j : Fin n) (hij : i ≠ j) (f : C(ℝ, ℝ)) :
    IsStableHomeomorph (shearHomeomorph i j hij f) := by
  let φ : C(ℝ, ℝ) := ⟨fun s => max 0 (min 1 s), by fun_prop⟩
  have key : ∀ (g : C(ℝ, ℝ)) (U : Set ℝ), IsOpen U → U.Nonempty → (∀ s ∈ U, g s = 0) →
      IsStableHomeomorph (shearHomeomorph i j hij g) := by
    intro g U hU hne hg
    refine isStableHomeomorph_of_eqOn_id (U := (fun x : Fin n → ℝ => x j) ⁻¹' U)
      (hU.preimage (continuous_apply j)) ?_ fun x hx => ?_
    · obtain ⟨t, ht⟩ := hne
      exact ⟨fun _ => t, ht⟩
    · rw [shearHomeomorph_apply, hg _ hx, add_zero]
      exact Function.update_eq_self i x
  have h1 : IsStableHomeomorph (shearHomeomorph i j hij (f * φ)) := by
    refine key _ (Iio 0) isOpen_Iio ⟨-1, show (-1 : ℝ) < 0 by norm_num⟩ fun s (hs : s < 0) => ?_
    change f s * max 0 (min 1 s) = 0
    rw [max_eq_left ((min_le_right _ _).trans hs.le), mul_zero]
  have h2 : IsStableHomeomorph (shearHomeomorph i j hij (f * (1 - φ))) := by
    refine key _ (Ioi 1) isOpen_Ioi (nonempty_Ioi (a := (1 : ℝ))) fun s (hs : 1 < s) => ?_
    change f s * (1 - max 0 (min 1 s)) = 0
    rw [min_eq_left hs.le, max_eq_right zero_le_one, sub_self, mul_zero]
  have h : shearHomeomorph i j hij f =
      shearHomeomorph i j hij (f * φ) * shearHomeomorph i j hij (f * (1 - φ)) := by
    refine Homeomorph.ext fun x => ?_
    change _ = shearHomeomorph i j hij (f * φ) (shearHomeomorph i j hij (f * (1 - φ)) x)
    simp only [shearHomeomorph_apply, Function.update_self, Function.update_idem,
      Function.update_of_ne hij.symm]
    congr 1
    change x i + f (x j) = x i + f (x j) * (1 - φ (x j)) + f (x j) * φ (x j)
    ring
  rw [h]
  exact mul_mem h1 h2

def coordinateReflection (i : Fin n) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  coordinateHomeomorph i (Homeomorph.neg ℝ)

theorem coordinateReflection_apply (i : Fin n) (x : Fin n → ℝ) :
    coordinateReflection i x = Function.update x i (-x i) :=
  coordinateHomeomorph_apply i _ x

theorem coordinateReflection_mul_self (i : Fin n) :
    coordinateReflection i * coordinateReflection i = 1 := by
  refine Homeomorph.ext fun x => ?_
  change coordinateReflection i (coordinateReflection i x) = x
  simp [coordinateReflection_apply]

theorem isStableHomeomorph_reflection_mul_reflection (i j : Fin n) (hij : i ≠ j) :
    IsStableHomeomorph (coordinateReflection i * coordinateReflection j) := by
  let p : C(ℝ, ℝ) := ContinuousMap.id ℝ
  let m : C(ℝ, ℝ) := -ContinuousMap.id ℝ
  set R := shearHomeomorph i j hij m * shearHomeomorph j i hij.symm p *
    shearHomeomorph i j hij m with hR
  have hRs : IsStableHomeomorph R :=
    mul_mem (mul_mem (isStableHomeomorph_shear i j hij m)
      (isStableHomeomorph_shear j i hij.symm p)) (isStableHomeomorph_shear i j hij m)
  have hRa : ∀ x : Fin n → ℝ, R x = Function.update (Function.update x i (-x j)) j (x i) := by
    intro x
    change shearHomeomorph i j hij m (shearHomeomorph j i hij.symm p
      (shearHomeomorph i j hij m x)) = _
    funext k
    obtain rfl | hki := eq_or_ne k i
    · simp [shearHomeomorph_apply, p, m, hij, hij.symm]
    obtain rfl | hkj := eq_or_ne k j
    · simp [shearHomeomorph_apply, p, m, hij, hij.symm]
    simp [shearHomeomorph_apply, hki, hkj]
  have h : coordinateReflection i * coordinateReflection j = R * R := by
    refine Homeomorph.ext fun x => ?_
    change coordinateReflection i (coordinateReflection j x) = R (R x)
    rw [hRa, hRa]
    funext k
    obtain rfl | hki := eq_or_ne k i
    · simp [coordinateReflection_apply, hij]
    obtain rfl | hkj := eq_or_ne k j
    · simp [coordinateReflection_apply, hij, hij.symm]
    simp [coordinateReflection_apply, hki, hkj]
  rw [h]
  exact mul_mem hRs hRs

variable [NeZero n]

def stableOrReflectedHomeomorphs (n : ℕ) [NeZero n] : Subgroup ((Fin n → ℝ) ≃ₜ (Fin n → ℝ)) :=
  stableHomeomorphs (Fin n → ℝ) ⊔ Subgroup.zpowers (coordinateReflection 0)

theorem mem_stableOrReflectedHomeomorphs_iff (g : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) :
    g ∈ stableOrReflectedHomeomorphs n ↔
      IsStableHomeomorph g ∨ IsStableHomeomorph (g * coordinateReflection 0) := by
  set r := coordinateReflection (0 : Fin n) with hr
  have hrr : r * r = 1 := coordinateReflection_mul_self 0
  have hle : stableHomeomorphs (Fin n → ℝ) ≤ stableOrReflectedHomeomorphs n := le_sup_left
  have hrm : r ∈ stableOrReflectedHomeomorphs n :=
    (le_sup_right : Subgroup.zpowers r ≤ _) (Subgroup.mem_zpowers r)
  constructor
  · intro hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    have h2 : r ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hrr
    obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' k
    · left
      rw [← hr, _root_.zpow_mul, h2, _root_.one_zpow, _root_.mul_one]
      exact ha
    · right
      rw [← hr, zpow_add, _root_.zpow_mul, h2, _root_.one_zpow, _root_.one_mul, zpow_one,
        _root_.mul_assoc, hrr, _root_.mul_one]
      exact ha
  · rintro (h | h)
    · exact hle h
    · have h' := mul_mem (hle h) hrm
      rwa [_root_.mul_assoc, hrr, _root_.mul_one] at h'

theorem coordinateReflection_mem_stableOrReflected (i : Fin n) :
    coordinateReflection i ∈ stableOrReflectedHomeomorphs n := by
  have h0 : coordinateReflection (0 : Fin n) ∈ stableOrReflectedHomeomorphs n :=
    (le_sup_right : Subgroup.zpowers (coordinateReflection (0 : Fin n)) ≤ _)
      (Subgroup.mem_zpowers _)
  obtain rfl | hi := eq_or_ne i 0
  · exact h0
  have h := mul_mem ((le_sup_left : stableHomeomorphs (Fin n → ℝ) ≤
    stableOrReflectedHomeomorphs n) (isStableHomeomorph_reflection_mul_reflection i 0 hi)) h0
  rwa [_root_.mul_assoc, coordinateReflection_mul_self, _root_.mul_one] at h

theorem piCongrRight_mem_stableOrReflected (g : Fin n → ℝ ≃ₜ ℝ)
    (hg : ∀ i, coordinateHomeomorph i (g i) ∈ stableOrReflectedHomeomorphs n) :
    Homeomorph.piCongrRight g ∈ stableOrReflectedHomeomorphs n := by
  have key : ∀ s : Finset (Fin n), Homeomorph.piCongrRight
      (fun i => if i ∈ s then g i else Homeomorph.refl ℝ) ∈ stableOrReflectedHomeomorphs n := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h : Homeomorph.piCongrRight (fun i : Fin n =>
          if i ∈ (∅ : Finset (Fin n)) then g i else Homeomorph.refl ℝ) = 1 :=
        Homeomorph.ext fun x => funext fun i => by simp
      rw [h]
      exact one_mem _
    | insert a s ha ih =>
      have h : Homeomorph.piCongrRight
          (fun i => if i ∈ insert a s then g i else Homeomorph.refl ℝ) =
          coordinateHomeomorph a (g a) * Homeomorph.piCongrRight
            (fun i => if i ∈ s then g i else Homeomorph.refl ℝ) := by
        refine Homeomorph.ext fun x => ?_
        change _ = coordinateHomeomorph a (g a) (Homeomorph.piCongrRight
          (fun i => if i ∈ s then g i else Homeomorph.refl ℝ) x)
        rw [coordinateHomeomorph_apply]
        funext i
        obtain rfl | hi := eq_or_ne i a
        · simp [ha]
        · simp [hi]
      rw [h]
      exact mul_mem (hg a) ih
  simpa using key Finset.univ

theorem exists_mem_stableOrReflected_mulVec (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    ∃ g ∈ stableOrReflectedHomeomorphs n, ∀ x, g x = M *ᵥ x := by
  have hle : stableHomeomorphs (Fin n → ℝ) ≤ stableOrReflectedHomeomorphs n := le_sup_left
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun N => ∃ g ∈ stableOrReflectedHomeomorphs n, ∀ x, g x = N *ᵥ x) M hM ?_ ?_ ?_
  · intro D hD
    have hD' : ∀ i, D i ≠ 0 := by
      intro i hi
      exact hD (by rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
    refine ⟨Homeomorph.piCongrRight fun i => Homeomorph.mulLeft₀ (D i) (hD' i),
      piCongrRight_mem_stableOrReflected _ fun i => ?_, fun x => ?_⟩
    · have pos : ∀ (c : ℝ) (hc : 0 < c), coordinateHomeomorph i
          (Homeomorph.mulLeft₀ c hc.ne') ∈ stableOrReflectedHomeomorphs n := fun c hc =>
        hle (isStableHomeomorph_coordinate_of_strictMono i _ (strictMono_mul_left_of_pos hc))
      rcases lt_or_gt_of_ne (hD' i) with h | h
      · have e : coordinateHomeomorph i (Homeomorph.mulLeft₀ (D i) (hD' i)) =
            coordinateReflection i * coordinateHomeomorph i
              (Homeomorph.mulLeft₀ (-D i) (neg_pos.mpr h).ne') := by
          refine Homeomorph.ext fun x => ?_
          change _ = coordinateReflection i (coordinateHomeomorph i
            (Homeomorph.mulLeft₀ (-D i) (neg_pos.mpr h).ne') x)
          simp [coordinateReflection_apply, coordinateHomeomorph_apply]
        rw [e]
        exact mul_mem (coordinateReflection_mem_stableOrReflected i)
          (pos _ (neg_pos.mpr h))
      · exact pos _ h
    · funext i
      rw [mulVec_diagonal]
      rfl
  · rintro ⟨i, j, hij, c⟩
    refine ⟨shearHomeomorph i j hij (c • ContinuousMap.id ℝ),
      hle (isStableHomeomorph_shear i j hij _), fun x => ?_⟩
    rw [TransvectionStruct.toMatrix_mk, transvection, add_mulVec, one_mulVec, single_mulVec,
      shearHomeomorph_apply]
    funext k
    obtain rfl | hk := eq_or_ne k i
    · simp
    · simp [hk]
  · rintro A B - - ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩
    refine ⟨a * b, mul_mem ha hb, fun x => ?_⟩
    change a (b x) = _
    rw [hax, hbx, mulVec_mulVec]

theorem mem_stableOrReflected_of_eqOn_affine {h : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)}
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) (v : Fin n → ℝ) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) (heq : ∀ x ∈ U, h x = M *ᵥ x + v) :
    h ∈ stableOrReflectedHomeomorphs n := by
  have hle : stableHomeomorphs (Fin n → ℝ) ≤ stableOrReflectedHomeomorphs n := le_sup_left
  obtain ⟨g, hg, hgx⟩ := exists_mem_stableOrReflected_mulVec M hM
  have ht : Homeomorph.piCongrRight (fun i => Homeomorph.addRight (v i)) ∈
      stableOrReflectedHomeomorphs n :=
    piCongrRight_mem_stableOrReflected _ fun i =>
      hle (isStableHomeomorph_coordinate_of_strictMono i _
        fun _ _ hab => add_lt_add_left hab (v i))
  refine mem_of_eqOn_of_somewhereIdentity_subset (fun k hk => hle (Subgroup.subset_closure hk))
    (mul_mem ht hg) hU hne fun x hx => ?_
  change h x = Homeomorph.piCongrRight (fun i => Homeomorph.addRight (v i)) (g x)
  rw [heq x hx, hgx]
  rfl

end Euclidean

end Novikov
