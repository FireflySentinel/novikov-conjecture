module

public import Novikov.WallSurgery.Odd.HandleMayerVietoris
public import Novikov.WallSurgery.Odd.LocalClass
public import Novikov.SerreClass.Sphere.SphereHomology

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
namespace Novikov.WallSurgery.Odd

universe w

abbrev FingerSpace (k : ℕ) := EuclideanSpace ℝ (Fin k) × ℝ × EuclideanSpace ℝ (Fin k)

variable {k : ℕ}

def planeX (k : ℕ) : Set (FingerSpace k) := {v | v.2.1 = 0 ∧ v.2.2 = 0}

def planeZ (k : ℕ) : Set (FingerSpace k) := {v | v.1 = 0 ∧ v.2.1 = 3}

def graphX (h : EuclideanSpace ℝ (Fin k) → ℝ) : Set (FingerSpace k) :=
  {v | v.2.1 = h v.1 ∧ v.2.2 = 0}

def fingerBox (k : ℕ) : Set (FingerSpace k) := {v | ‖v.1‖ ≤ 10 ∧ |v.2.1| ≤ 10 ∧ ‖v.2.2‖ ≤ 10}

structure IsFingerHeight (h : EuclideanSpace ℝ (Fin k) → ℝ) : Prop where
  continuous : Continuous h
  eq_zero : ∀ x, 1 ≤ ‖x‖ → h x = 0
  nonneg : ∀ x, 0 ≤ h x
  le_four : ∀ x, h x ≤ 4
  zero_ne : h 0 ≠ 3

theorem bijective_homology_homotopyEquiv {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : ContinuousMap.HomotopyEquiv Y Z) (n : ℕ) : Bijective (Homology.map ℤ e.toFun n) :=
  Homology.quasiIso_of_homotopy_inverse ℤ e.toFun e.invFun e.left_inv e.right_inv n

theorem bijective_homology_of_comp {Y Y' Z : Type} [TopologicalSpace Y] [TopologicalSpace Y']
    [TopologicalSpace Z] (e : ContinuousMap.HomotopyEquiv Y Z)
    (e' : ContinuousMap.HomotopyEquiv Y' Z) (i : C(Y', Y)) (h : e.toFun.comp i = e'.toFun)
    (n : ℕ) : Bijective (Homology.map ℤ i n) := by
  have h' := bijective_homology_homotopyEquiv e' n
  rw [← h, Homology.map_comp, LinearMap.coe_comp] at h'
  exact (Bijective.of_comp_iff' (bijective_homology_homotopyEquiv e n) _).1 h'

theorem subsingleton_homology_of_sphereEquiv {Y : Type} [TopologicalSpace Y] {m j : ℕ}
    (e : ContinuousMap.HomotopyEquiv Y (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1))
    (hj : j + 1 ≠ m + 1) : Subsingleton (Homology ℤ Y (j + 1)) :=
  have := Serre.subsingleton_homology_sphere ℤ m j hj
  (bijective_homology_homotopyEquiv e (j + 1)).injective.subsingleton

def radialHomotopyEquiv {Y W : Type} [TopologicalSpace Y] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {m : ℕ} (e : W ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (π : C(Y, W))
    (h0 : ∀ y, π y ≠ 0) (s : C(sphere (0 : W) 20, Y)) (hs : ∀ w, π (s w) = w.1) (ρ : C(Y, Y))
    (hρ : ∀ y, ∃ w : sphere (0 : W) 20, w.1 = (20 / ‖π y‖) • π y ∧ s w = ρ y)
    (H : ρ.Homotopic (ContinuousMap.id Y)) :
    ContinuousMap.HomotopyEquiv Y (sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
  have he : ∀ y, ‖e (π y)‖ ≠ 0 := fun y =>
    norm_ne_zero_iff.2 ((map_ne_zero_iff e e.injective).2 (h0 y))
  have hu : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ‖e.symm u.1‖ ≠ 0 := fun u =>
    norm_ne_zero_iff.2 ((map_ne_zero_iff e.symm e.symm.injective).2
      (ne_zero_of_mem_unit_sphere u))
  let p : C(Y, sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    ⟨fun y => ⟨‖e (π y)‖⁻¹ • e (π y), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (he y)]⟩,
      (((e.continuous.comp π.continuous).norm.inv₀ he).smul
        (e.continuous.comp π.continuous)).subtype_mk _⟩
  let q : C(sphere (0 : EuclideanSpace ℝ (Fin m)) 1, sphere (0 : W) 20) :=
    ⟨fun u => ⟨(20 / ‖e.symm u.1‖) • e.symm u.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (hu u)]⟩,
      ((continuous_const.div (e.symm.continuous.comp continuous_subtype_val).norm hu).smul
        (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  { toFun := p
    invFun := s.comp q
    left_inv := by
      have h : (s.comp q).comp p = ρ := by
        ext y
        obtain ⟨w, hw, h⟩ := hρ y
        rw [← h]
        refine congrArg s (Subtype.ext ?_)
        change (20 / ‖e.symm (‖e (π y)‖⁻¹ • e (π y))‖) • e.symm (‖e (π y)‖⁻¹ • e (π y)) = w.1
        have hy : ‖π y‖ ≠ 0 := norm_ne_zero_iff.2 (h0 y)
        have hey := he y
        rw [hw, map_smul, e.symm_apply_apply, norm_smul, norm_inv, norm_norm, smul_smul]
        congr 1
        field_simp
      rw [h]
      exact H
    right_inv := by
      have h : p.comp (s.comp q) = ContinuousMap.id _ := by
        ext1 u
        refine Subtype.ext ?_
        change ‖e (π (s (q u)))‖⁻¹ • e (π (s (q u))) = u.1
        have hc : 0 < 20 / ‖e.symm u.1‖ :=
          div_pos (by norm_num) ((norm_nonneg _).lt_of_ne' (hu u))
        have h : e (π (s (q u))) = (20 / ‖e.symm u.1‖) • u.1 := by
          rw [hs]
          change e ((20 / ‖e.symm u.1‖) • e.symm u.1) = _
          rw [map_smul, e.apply_symm_apply]
        rw [h, norm_smul, Real.norm_of_nonneg hc.le, norm_eq_of_mem_sphere u, mul_one,
          inv_smul_smul₀ hc.ne']
      rw [h] }

theorem notMem_fingerBox_of_far {g : EuclideanSpace ℝ (Fin k) → ℝ} (h0 : ∀ x, 0 ≤ g x)
    (h4 : ∀ x, g x ≤ 4) (x : EuclideanSpace ℝ (Fin k)) (w : ℝ × EuclideanSpace ℝ (Fin k))
    (hw : ‖w‖ = 20) : (x, g x + w.1, w.2) ∉ fingerBox k := by
  rintro ⟨-, ht, hz⟩
  have ht' := abs_le.1 ht
  have h : ‖w‖ ≤ 14 := by
    refine max_le ?_ (hz.trans (by norm_num))
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h0 x, h4 x, ht'.1, ht'.2]
  linarith

theorem mem_fingerBox_of_le {g : EuclideanSpace ℝ (Fin k) → ℝ} (h0 : ∀ x, 0 ≤ g x)
    (h4 : ∀ x, g x ≤ 4) (x : EuclideanSpace ℝ (Fin k)) (w : ℝ × EuclideanSpace ℝ (Fin k))
    {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (h : (x, g x + c * w.1, c • w.2) ∈ fingerBox k) :
    (x, g x + a * w.1, a • w.2) ∈ fingerBox k := by
  obtain ⟨hx, ht, hz⟩ := h
  have ht' := abs_le.1 ht
  dsimp only at ht'
  refine ⟨hx, abs_le.2 ?_, ?_⟩
  · change -10 ≤ g x + a * w.1 ∧ g x + a * w.1 ≤ 10
    rcases le_total 0 w.1 with hw | hw
    · have h₁ := mul_le_mul_of_nonneg_right hac hw
      have h₂ := mul_nonneg ha hw
      constructor <;> linarith [h0 x, ht'.2]
    · have h₁ := mul_le_mul_of_nonpos_right hac hw
      have h₂ := mul_nonpos_of_nonneg_of_nonpos ha hw
      constructor <;> linarith [h4 x, ht'.1]
  · change ‖a • w.2‖ ≤ 10
    change ‖c • w.2‖ ≤ 10 at hz
    rw [norm_smul, Real.norm_of_nonneg ha]
    rw [norm_smul, Real.norm_of_nonneg (ha.trans hac)] at hz
    exact (mul_le_mul_of_nonneg_right hac (norm_nonneg _)).trans hz

def graphSphereEquiv (g : EuclideanSpace ℝ (Fin k) → ℝ) (hg : Continuous g) (h0 : ∀ x, 0 ≤ g x)
    (h4 : ∀ x, g x ≤ 4) (O : Set (FingerSpace k)) (hO : O = univ ∨ O = (fingerBox k)ᶜ) :
    ContinuousMap.HomotopyEquiv (((graphX g)ᶜ ∩ O : Set (FingerSpace k)))
      (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  have far : ∀ x (w : ℝ × EuclideanSpace ℝ (Fin k)), ‖w‖ = 20 → (x, g x + w.1, w.2) ∈ O := by
    intro x w hw
    rcases hO with rfl | rfl
    · trivial
    · exact notMem_fingerBox_of_far h0 h4 x w hw
  have notMem : ∀ x (w : ℝ × EuclideanSpace ℝ (Fin k)) (c : ℝ), w ≠ 0 → c ≠ 0 →
      (x, g x + c * w.1, c • w.2) ∉ graphX g := by
    rintro x w c hw hc ⟨h₁, h₂⟩
    refine hw (Prod.ext ?_ ((smul_eq_zero.1 h₂).resolve_left hc))
    exact (mul_eq_zero.1 (add_eq_left.1 h₁)).resolve_left hc
  let π : C((((graphX g)ᶜ ∩ O : Set (FingerSpace k))), ℝ × EuclideanSpace ℝ (Fin k)) :=
    ⟨fun v => (v.1.2.1 - g v.1.1, v.1.2.2), by fun_prop⟩
  have π0 : ∀ v, π v ≠ 0 := fun v h => v.2.1
    ⟨sub_eq_zero.1 (congrArg Prod.fst h), congrArg Prod.snd h⟩
  have πn : ∀ v, ‖π v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (π0 v)
  have πv : ∀ v : ((graphX g)ᶜ ∩ O : Set (FingerSpace k)),
      (v.1.1, g v.1.1 + (π v).1, (π v).2) = v.1 := fun v =>
    Prod.ext rfl (Prod.ext (add_sub_cancel _ _) rfl)
  have scaled : ∀ (v : ((graphX g)ᶜ ∩ O : Set (FingerSpace k))) (c : ℝ),
      min 1 (20 / ‖π v‖) ≤ c → (v.1.1, g v.1.1 + c * (π v).1, c • (π v).2) ∈ O := by
    intro v c hc
    have hm : 0 < min 1 (20 / ‖π v‖) :=
      lt_min one_pos (div_pos (by norm_num) ((norm_nonneg _).lt_of_ne' (πn v)))
    have base : (v.1.1, g v.1.1 + min 1 (20 / ‖π v‖) * (π v).1,
        min 1 (20 / ‖π v‖) • (π v).2) ∈ O := by
      rcases min_choice 1 (20 / ‖π v‖) with h | h
      · rw [h, one_mul, one_smul, πv]
        exact v.2.2
      · rw [h]
        refine far _ ((20 / ‖π v‖) • π v) ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (πn v)]
    rcases hO with rfl | rfl
    · trivial
    · exact fun h => base (mem_fingerBox_of_le h0 h4 _ _ hm.le hc h)
  let r : C((((graphX g)ᶜ ∩ O : Set (FingerSpace k))), ℝ) :=
    ⟨fun v => 20 / ‖π v‖, continuous_const.div π.continuous.norm πn⟩
  have r0 : ∀ v, 0 < r v := fun v =>
    div_pos (by norm_num) ((norm_nonneg _).lt_of_ne' (πn v))
  have rn : ∀ v, ‖r v • π v‖ = 20 := fun v => by
    rw [norm_smul, Real.norm_of_nonneg (r0 v).le]
    exact div_mul_cancel₀ _ (πn v)
  let c : unitInterval × ((graphX g)ᶜ ∩ O : Set (FingerSpace k)) → ℝ := fun p =>
    (1 - (p.1 : ℝ)) + (p.1 : ℝ) * r p.2
  have c_ge : ∀ p, min 1 (r p.2) ≤ c p := fun p => by
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left 1 (r p.2)) (sub_nonneg.2 p.1.2.2)
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right 1 (r p.2)) p.1.2.1
    change _ ≤ (1 - (p.1 : ℝ)) + (p.1 : ℝ) * r p.2
    linarith
  have c0 : ∀ p, 0 < c p := fun p => (lt_min one_pos (r0 p.2)).trans_le (c_ge p)
  have cc : Continuous c := by fun_prop
  let ρ₁ : C((((graphX g)ᶜ ∩ O : Set (FingerSpace k))),
      (((graphX g)ᶜ ∩ O : Set (FingerSpace k)))) :=
    ⟨fun v => ⟨(v.1.1, g v.1.1 + r v * (π v).1, r v • (π v).2),
      notMem _ _ _ (π0 v) (r0 v).ne', scaled v _ (min_le_right _ _)⟩, by fun_prop⟩
  let ρ : C((((graphX g)ᶜ ∩ O : Set (FingerSpace k))),
      (((graphX g)ᶜ ∩ O : Set (FingerSpace k)))) :=
    ⟨fun v => ⟨(0, g 0 + r v * (π v).1, r v • (π v).2),
      notMem _ _ _ (π0 v) (r0 v).ne', far _ (r v • π v) (rn v)⟩, by fun_prop⟩
  have H₁ : (ContinuousMap.id _).Homotopic ρ₁ := ⟨{
    toFun := fun p => ⟨(p.2.1.1, g p.2.1.1 + c p * (π p.2).1, c p • (π p.2).2),
      notMem _ _ _ (π0 p.2) (c0 p).ne', scaled p.2 _ (c_ge p)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun v => Subtype.ext (by
      have h : c (0, v) = 1 := by simp [c]
      change (v.1.1, g v.1.1 + c (0, v) * (π v).1, c (0, v) • (π v).2) = v.1
      rw [h, one_mul, one_smul, πv])
    map_one_left := fun v => Subtype.ext (by
      have h : c (1, v) = r v := by simp [c]
      change (v.1.1, g v.1.1 + c (1, v) * (π v).1, c (1, v) • (π v).2) = _
      rw [h]
      rfl) }⟩
  have H₂ : ρ₁.Homotopic ρ := ⟨{
    toFun := fun p => ⟨((1 - (p.1 : ℝ)) • p.2.1.1,
      g ((1 - (p.1 : ℝ)) • p.2.1.1) + r p.2 * (π p.2).1, r p.2 • (π p.2).2),
      notMem _ _ _ (π0 p.2) (r0 p.2).ne', far _ (r p.2 • π p.2) (rn p.2)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun v => Subtype.ext (by
      change ((1 - ((0 : unitInterval) : ℝ)) • v.1.1,
        g ((1 - ((0 : unitInterval) : ℝ)) • v.1.1) + r v * (π v).1, r v • (π v).2) = _
      rw [Icc.coe_zero, sub_zero, one_smul]
      rfl)
    map_one_left := fun v => Subtype.ext (by
      change ((1 - ((1 : unitInterval) : ℝ)) • v.1.1,
        g ((1 - ((1 : unitInterval) : ℝ)) • v.1.1) + r v * (π v).1, r v • (π v).2) = _
      rw [Icc.coe_one, sub_self, zero_smul]
      rfl) }⟩
  let s : C(sphere (0 : ℝ × EuclideanSpace ℝ (Fin k)) 20,
      (((graphX g)ᶜ ∩ O : Set (FingerSpace k)))) :=
    ⟨fun w => ⟨(0, g 0 + w.1.1, w.1.2), fun h => ne_of_mem_sphere w.2 (by norm_num)
        (Prod.ext (add_eq_left.1 h.1) h.2), far _ w.1 (mem_sphere_zero_iff_norm.1 w.2)⟩,
      by fun_prop⟩
  radialHomotopyEquiv
    (ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin, add_comm]))
    π π0 s (fun w => Prod.ext (by
      change g 0 + w.1.1 - g 0 = w.1.1
      rw [add_sub_cancel_left]) rfl)
    ρ (fun v => ⟨⟨r v • π v, mem_sphere_zero_iff_norm.2 (rn v)⟩, rfl, rfl⟩)
    (H₁.trans H₂).symm

theorem mem_fingerBox_iff (v : FingerSpace k) : v ∈ fingerBox k ↔ ‖v‖ ≤ 10 := by
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  rfl

def fingerBoxSphereEquiv (k : ℕ) :
    ContinuousMap.HomotopyEquiv ((fingerBox k)ᶜ : Set (FingerSpace k))
      (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) :=
  have far : ∀ v : FingerSpace k, ‖v‖ = 20 → v ∈ (fingerBox k)ᶜ := fun v hv h => by
    rw [mem_fingerBox_iff, hv] at h
    norm_num at h
  have big : ∀ v : ((fingerBox k)ᶜ : Set (FingerSpace k)), 10 < ‖v.1‖ := fun v =>
    not_le.1 fun h => v.2 ((mem_fingerBox_iff _).2 h)
  let π : C(((fingerBox k)ᶜ : Set (FingerSpace k)), FingerSpace k) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have πn : ∀ v, ‖π v‖ ≠ 0 := fun v => ((by norm_num : (0 : ℝ) < 10).trans (big v)).ne'
  have π0 : ∀ v, π v ≠ 0 := fun v => norm_ne_zero_iff.1 (πn v)
  let r : C(((fingerBox k)ᶜ : Set (FingerSpace k)), ℝ) :=
    ⟨fun v => 20 / ‖π v‖, continuous_const.div π.continuous.norm πn⟩
  have r0 : ∀ v, 0 < r v := fun v =>
    div_pos (by norm_num) ((norm_nonneg _).lt_of_ne' (πn v))
  have rn : ∀ v, ‖r v • π v‖ = 20 := fun v => by
    rw [norm_smul, Real.norm_of_nonneg (r0 v).le]
    exact div_mul_cancel₀ _ (πn v)
  let c : unitInterval × ((fingerBox k)ᶜ : Set (FingerSpace k)) → ℝ := fun p =>
    (1 - (p.1 : ℝ)) + (p.1 : ℝ) * r p.2
  have c0 : ∀ p, 0 ≤ c p := fun p =>
    add_nonneg (sub_nonneg.2 p.1.2.2) (mul_nonneg p.1.2.1 (r0 p.2).le)
  have cc : Continuous c := by fun_prop
  have mem : ∀ p, c p • π p.2 ∈ (fingerBox k)ᶜ := fun p h => by
    rw [mem_fingerBox_iff, norm_smul, Real.norm_of_nonneg (c0 p)] at h
    refine h.not_gt ?_
    have e : c p * ‖π p.2‖ = (1 - (p.1 : ℝ)) * ‖π p.2‖ + (p.1 : ℝ) * 20 := by
      have h₁ : r p.2 * ‖π p.2‖ = 20 := div_mul_cancel₀ _ (πn p.2)
      change ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * r p.2) * ‖π p.2‖ = _
      rw [add_mul, mul_assoc, h₁]
    have hb : 10 < ‖π p.2‖ := big p.2
    rcases p.1.2.1.eq_or_lt with h | h
    · rw [e, ← h, sub_zero, one_mul, zero_mul, add_zero]
      exact hb
    · have h₂ := mul_le_mul_of_nonneg_left hb.le (sub_nonneg.2 p.1.2.2)
      linarith
  let ρ : C(((fingerBox k)ᶜ : Set (FingerSpace k)), ((fingerBox k)ᶜ : Set (FingerSpace k))) :=
    ⟨fun v => ⟨r v • π v, far _ (rn v)⟩, by fun_prop⟩
  have H : (ContinuousMap.id _).Homotopic ρ := ⟨{
    toFun := fun p => ⟨c p • π p.2, mem p⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun v => Subtype.ext (by
      have h : c (0, v) = 1 := by simp [c]
      change c (0, v) • π v = v.1
      rw [h, one_smul]
      rfl)
    map_one_left := fun v => Subtype.ext (by
      have h : c (1, v) = r v := by simp [c]
      change c (1, v) • π v = r v • π v
      rw [h]) }⟩
  let s : C(sphere (0 : FingerSpace k) 20, ((fingerBox k)ᶜ : Set (FingerSpace k))) :=
    ⟨fun w => ⟨w.1, far _ (mem_sphere_zero_iff_norm.1 w.2)⟩, by fun_prop⟩
  radialHomotopyEquiv
    (ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
        finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      omega))
    π π0 s (fun _ => rfl) ρ
    (fun v => ⟨⟨r v • π v, mem_sphere_zero_iff_norm.2 (rn v)⟩, rfl, rfl⟩) H.symm

def preimageValHomeomorph {E : Type*} [TopologicalSpace E] (O P : Set E) :
    (Subtype.val ⁻¹' P : Set O) ≃ₜ (P ∩ O : Set E) where
  toFun y := ⟨y.1.1, y.2, y.1.2⟩
  invFun v := ⟨⟨v.1, v.2.2⟩, v.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def swapPlaneZ (O : Set (FingerSpace k)) (hO : O = univ ∨ O = (fingerBox k)ᶜ) :
    ((planeZ k)ᶜ ∩ O : Set (FingerSpace k)) ≃ₜ
      ((graphX fun _ : EuclideanSpace ℝ (Fin k) => (3 : ℝ))ᶜ ∩ O : Set (FingerSpace k)) :=
  have hs : ∀ v : FingerSpace k, v ∈ O → (v.2.2, v.2.1, v.1) ∈ O := by
    intro v hv
    rcases hO with rfl | rfl
    · trivial
    · exact fun h => hv ⟨h.2.2, h.2.1, h.1⟩
  { toFun := fun v => ⟨(v.1.2.2, v.1.2.1, v.1.1), fun h => v.2.1 ⟨h.2, h.1⟩, hs _ v.2.2⟩
    invFun := fun v => ⟨(v.1.2.2, v.1.2.1, v.1.1), fun h => v.2.1 ⟨h.2, h.1⟩, hs _ v.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

theorem subsingleton_relativeHomology_of_val {Y : Type*} [TopologicalSpace Y] (A : Set Y) (n : ℕ)
    (hs : Surjective (Homology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Y)) (n + 1)))
    (hi : Injective (Homology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Y)) n)) :
    Subsingleton (Relative.Homology ℤ A (n + 1)) := by
  have zero : ∀ a : Relative.Homology ℤ A (n + 1), a = 0 := by
    intro a
    have h : (supportedComplex ℤ A).shortExact.connecting n a = 0 := by
      obtain ⟨b, hb⟩ := (Relative.subspaceEquiv ℤ A n).surjective
        ((supportedComplex ℤ A).shortExact.connecting n a)
      have hb' : Homology.map ℤ (inclusion A) n b = 0 := by
        rw [← Relative.inclusion_subspaceEquiv, hb]
        exact ((supportedComplex ℤ A).shortExact.exact_left n).apply_apply_eq_zero a
      rw [← hb, hi (hb'.trans (map_zero _).symm), map_zero]
    obtain ⟨y, rfl⟩ := ((supportedComplex ℤ A).shortExact.exact_right n a).1 h
    obtain ⟨x, hx⟩ := hs y
    have hx' : (supportedComplex ℤ A).inclusion.homologyMap (n + 1)
        (Relative.subspaceEquiv ℤ A (n + 1) x) = y :=
      (Relative.inclusion_subspaceEquiv ℤ A (n + 1) x).trans hx
    rw [← hx']
    exact ((supportedComplex ℤ A).shortExact.exact_middle (n + 1)).apply_apply_eq_zero _
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

theorem subsingleton_relativeHomology_discrete_prod {D M : Type*} [TopologicalSpace D]
    [DiscreteTopology D] [TopologicalSpace M] (A : Set M) (n : ℕ)
    (h : Subsingleton (Relative.Homology ℤ A (n + 1))) :
    Subsingleton (Relative.Homology ℤ (univ ×ˢ A : Set (D × M)) (n + 1)) := by
  classical
  have zero : ∀ a : Relative.Homology ℤ (univ ×ˢ A : Set (D × M)) (n + 1), a = 0 := by
    intro a
    obtain ⟨z, hz, rfl⟩ := exists_setClass _ a
    rw [setClass_eq_zero_iff]
    let pr : C(D × M, M) := ⟨Prod.snd, continuous_snd⟩
    let inc : D → C(M, D × M) := fun d => (ContinuousMap.const M d).prodMk (ContinuousMap.id M)
    have const : ∀ (m : ℕ) (σ : SingularSimplex (D × M) m) (a b : Simplex m),
        (σ a).1 = (σ b).1 := fun m σ a b =>
      PreconnectedSpace.constant inferInstance (continuous_fst.comp σ.continuous)
    let p : D → (m : ℕ) → Chains ℤ (D × M) m →ₗ[ℤ] Chains ℤ (D × M) m := fun d m =>
      linearExtend fun σ => if (σ (vertex 0)).1 = d then generator σ else 0
    have pgen : ∀ d m (σ : SingularSimplex (D × M) m),
        p d m (generator σ) = if (σ (vertex 0)).1 = d then generator σ else 0 :=
      fun d m σ => linearExtend_generator _ _
    have comm : ∀ d m (c : Chains ℤ (D × M) (m + 1)),
        p d m (boundary ℤ m c) = boundary ℤ m (p d (m + 1) c) := by
      intro d m c
      refine DFunLike.congr_fun (show (p d m).comp (boundary ℤ m) =
        (boundary ℤ m).comp (p d (m + 1)) from Chains.hom_ext fun σ => ?_) c
      rw [LinearMap.comp_apply, LinearMap.comp_apply, boundary_generator, map_sum, pgen]
      have e : ∀ i : Fin (m + 2), ((σ.comp (facet i)) (vertex 0)).1 = (σ (vertex 0)).1 :=
        fun i => const _ σ _ _
      simp only [map_smul, pgen, e]
      split_ifs
      · rw [boundary_generator]
      · simp
    have dec : ∀ (m : ℕ) (c : Chains ℤ (D × M) m) (S : Finset D),
        (∀ σ ∈ c.support, (σ (vertex 0)).1 ∈ S) → ∑ d ∈ S, p d m c = c := by
      intro m c S hS
      have gen : ∀ σ : SingularSimplex (D × M) m, (σ (vertex 0)).1 ∈ S →
          ∑ d ∈ S, p d m (generator σ) = generator σ := by
        intro σ hσ
        simp only [pgen]
        rw [Finset.sum_ite_eq, ite_eq_left hσ]
      have hc : c = ∑ σ ∈ c.support, c σ • generator σ := by
        conv_lhs => rw [← Finsupp.sum_single c]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [generator, Finsupp.smul_single, smul_eq_mul, mul_one]
      conv_rhs => rw [hc]
      conv_lhs => rw [hc]
      simp only [map_sum, map_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [← Finset.smul_sum, gen σ (hS σ hσ)]
    have supp : ∀ d m (c : Chains ℤ (D × M) m), c ∈ supportedIn ℤ (univ ×ˢ A) m →
        push ℤ pr m (p d m c) ∈ supportedIn ℤ A m := by
      intro d m c hc
      refine push_supportedIn ℤ pr (A := univ ×ˢ A) (fun q hq => hq.2) m ?_
      have hp : p d m c = Finsupp.filter (fun σ => (σ (vertex 0)).1 = d) c := by
        refine DFunLike.congr_fun (show p d m = Finsupp.lsum ℤ (fun σ =>
          if (σ (vertex 0)).1 = d then Finsupp.lsingle σ else 0) from
          Chains.hom_ext fun σ => ?_) c |>.trans ?_
        · rw [pgen, generator, Finsupp.lsum_single]
          split_ifs <;> rfl
        · rw [Finsupp.lsum_apply, Finsupp.filter_eq_sum, Finsupp.sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ _ => ?_
          split_ifs <;> rfl
      rw [hp, mem_supportedIn]
      refine Subset.trans (iUnion₂_subset fun σ hσ => ?_) ((mem_supportedIn ..).1 hc)
      rw [Finsupp.support_filter, Finset.mem_filter] at hσ
      exact subset_iUnion₂ (s := fun f (_ : f ∈ c.support) => range f) σ hσ.1
    have back : ∀ d m (c : Chains ℤ (D × M) m),
        push ℤ (inc d) m (push ℤ pr m (p d m c)) = p d m c := by
      intro d m c
      refine DFunLike.congr_fun (show (push ℤ (inc d) m).comp ((push ℤ pr m).comp (p d m)) = p d m
        from Chains.hom_ext fun σ => ?_) c
      rw [LinearMap.comp_apply, LinearMap.comp_apply, pgen]
      split_ifs with hd
      · rw [push_generator, push_generator]
        exact congrArg _ (ContinuousMap.ext fun x =>
          Prod.ext (hd.symm.trans (const _ σ _ _)) rfl)
      · rw [map_zero, map_zero]
    rw [← dec _ z _ fun σ hσ => Finset.mem_image_of_mem (fun σ => (σ (vertex 0)).1) hσ]
    refine Submodule.sum_mem _ fun d _ => ?_
    set w := push ℤ pr (n + 1) (p d (n + 1) z) with hw
    have hw' : boundary ℤ n w ∈ supportedIn ℤ A n := by
      rw [hw, ← push_boundary, ← comm]
      exact supp d n _ hz
    have h0 := (setClass_eq_zero_iff A w hw').1 (h.elim _ _)
    obtain ⟨_, ⟨b, rfl⟩, s, hs, e⟩ := Submodule.mem_sup.1 h0
    have e' : p d (n + 1) z =
        boundary ℤ (n + 1) (push ℤ (inc d) (n + 1 + 1) b) + push ℤ (inc d) (n + 1) s := by
      rw [← back d (n + 1) z, ← hw, ← e, map_add, push_boundary]
    rw [e']
    exact Submodule.add_mem_sup ⟨_, rfl⟩
      (push_supportedIn ℤ (inc d) (U := univ ×ˢ A) (fun x hx => ⟨trivial, hx⟩) (n + 1) hs)
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

theorem surjective_of_mayerVietoris {X : Type} [TopologicalSpace X] (U V : Set X) (hU : IsOpen U)
    (hV : IsOpen V) (hcov : U ∪ V = univ) (n : ℕ) [Subsingleton (Homology ℤ X n)]
    (a : Homology ℤ (↥U) n) (b : Homology ℤ (↥V) n) :
    ∃ w : Homology ℤ (↥(U ∩ V)) n,
      Homology.map ℤ (handleCoverInterInclusionLeft U V) n w = a ∧
        Homology.map ℤ (handleCoverInterInclusionRight U V) n w = b := by
  let s := Subcomplex.shortExact_sum (Chains.supportedComplex ℤ U) (Chains.supportedComplex ℤ V)
  set y := (oaiCoverSumEquiv ℤ U V n).symm (a, -b) with hy
  have h₁ : (Subcomplex.sumMap (Chains.supportedComplex ℤ U)
      (Chains.supportedComplex ℤ V)).homologyMap n y = 0 := by
    have : Subsingleton (Homology ℤ X n) := inferInstance
    exact (Excision.coverEquiv ℤ hU hV hcov n).injective.eq_iff.1 (Subsingleton.elim _ _)
  obtain ⟨v, hv⟩ := (s.exact_middle n y).1 h₁
  refine ⟨(oaiCoverInterEquiv ℤ U V n).symm v, ?_, ?_⟩
  · have h := oaiMayerVietoris_coverLeft ℤ U V n ((oaiCoverInterEquiv ℤ U V n).symm v)
    rw [LinearEquiv.apply_symm_apply, hv, hy, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  · have h := oaiMayerVietoris_coverRight ℤ U V n ((oaiCoverInterEquiv ℤ U V n).symm v)
    rw [LinearEquiv.apply_symm_apply, hv, hy, LinearEquiv.apply_symm_apply] at h
    exact (neg_inj.1 h).symm

theorem subsingleton_relativeHomology_finger (n : ℕ) {h : EuclideanSpace ℝ (Fin (n + 2)) → ℝ}
    (hh : IsFingerHeight h) :
    let A : Set ((graphX h ∪ planeZ (n + 2))ᶜ : Set (FingerSpace (n + 2))) :=
      {v | v.1 ∉ fingerBox (n + 2)}
    Subsingleton (Relative.Homology ℤ A (n + 2)) ∧
      Subsingleton (Relative.Homology ℤ A (n + 3)) := by
  intro A
  let O₀ : Set (FingerSpace (n + 2)) := univ
  let O₁ : Set (FingerSpace (n + 2)) := (fingerBox (n + 2))ᶜ
  let U : ∀ O : Set (FingerSpace (n + 2)), Set O := fun _ => Subtype.val ⁻¹' (graphX h)ᶜ
  let V : ∀ O : Set (FingerSpace (n + 2)), Set O := fun _ => Subtype.val ⁻¹' (planeZ (n + 2))ᶜ
  have hgraph : IsClosed (graphX h) :=
    (isClosed_eq (by fun_prop) (hh.continuous.comp continuous_fst)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hplane : IsClosed (planeZ (n + 2)) :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hU : ∀ O, IsOpen (U O) := fun O => hgraph.isOpen_compl.preimage continuous_subtype_val
  have hV : ∀ O, IsOpen (V O) := fun O => hplane.isOpen_compl.preimage continuous_subtype_val
  have cov : ∀ O, U O ∪ V O = univ := by
    refine fun O => eq_univ_of_forall fun v => ?_
    by_cases hv : v.1 ∈ graphX h
    · refine Or.inr fun hz => hh.zero_ne ?_
      have h₁ := hv.1
      rw [hz.1, hz.2] at h₁
      exact h₁.symm
    · exact Or.inl hv
  have h3 : ∀ x : EuclideanSpace ℝ (Fin (n + 2)), (0 : ℝ) ≤ 3 ∧ (3 : ℝ) ≤ 4 := fun _ => by
    norm_num
  let eU : ∀ (O : Set (FingerSpace (n + 2))), O = univ ∨ O = (fingerBox (n + 2))ᶜ →
      ContinuousMap.HomotopyEquiv (U O) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 2))) 1) :=
    fun O hO => (preimageValHomeomorph O _).toHomotopyEquiv.trans
      (graphSphereEquiv h hh.continuous hh.nonneg hh.le_four O hO)
  let eV : ∀ (O : Set (FingerSpace (n + 2))), O = univ ∨ O = (fingerBox (n + 2))ᶜ →
      ContinuousMap.HomotopyEquiv (V O) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 2))) 1) :=
    fun O hO => ((preimageValHomeomorph O _).trans (swapPlaneZ O hO)).toHomotopyEquiv.trans
      (graphSphereEquiv (fun _ => 3) continuous_const (fun x => (h3 x).1) (fun x => (h3 x).2) O hO)
  have h₀ : O₀ = univ ∨ O₀ = (fingerBox (n + 2))ᶜ := Or.inl rfl
  have h₁ : O₁ = univ ∨ O₁ = (fingerBox (n + 2))ᶜ := Or.inr rfl
  have hX₀ : ∀ j, Subsingleton (Homology ℤ O₀ (j + 1)) := fun j => by
    have : ContractibleSpace O₀ := (Homeomorph.Set.univ _).contractibleSpace
    exact Chains.subsingleton_of_contractible ℤ j
  have hX₁ : ∀ j, j + 1 ≠ 2 * n + 4 → Subsingleton (Homology ℤ O₁ (j + 1)) := fun j hj =>
    subsingleton_homology_of_sphereEquiv (m := 2 * n + 3) (fingerBoxSphereEquiv (n + 2)) hj
  have hUV : ∀ O (hO : O = univ ∨ O = (fingerBox (n + 2))ᶜ) (j : ℕ), j + 1 ≠ n + 2 →
      Subsingleton (Homology ℤ (U O) (j + 1)) ∧ Subsingleton (Homology ℤ (V O) (j + 1)) :=
    fun O hO j hj => ⟨subsingleton_homology_of_sphereEquiv (eU O hO) hj,
      subsingleton_homology_of_sphereEquiv (eV O hO) hj⟩
  have vanish : ∀ O (hO : O = univ ∨ O = (fingerBox (n + 2))ᶜ) (j : ℕ), j + 1 ≠ n + 2 →
      Subsingleton (Homology ℤ O (j + 1 + 1)) →
        Subsingleton (Homology ℤ (U O ∩ V O : Set O) (j + 1)) := by
    intro O hO j hj hX
    have := hUV O hO j hj
    have zero : ∀ z : Homology ℤ (U O ∩ V O : Set O) (j + 1), z = 0 := fun z =>
      eq_zero_of_mayerVietoris (U O) (V O) (hU O) (hV O) (cov O) (j + 1) z
        (this.1.elim _ _) (this.2.elim _ _)
    exact ⟨fun a b => (zero a).trans (zero b).symm⟩
  let f : C((U O₁ ∩ V O₁ : Set O₁), (U O₀ ∩ V O₀ : Set O₀)) :=
    ⟨fun y => ⟨⟨y.1.1, trivial⟩, y.2⟩, by fun_prop⟩
  let i : C(U O₁, U O₀) := ⟨fun y => ⟨⟨y.1.1, trivial⟩, y.2⟩, by fun_prop⟩
  let j : C(V O₁, V O₀) := ⟨fun y => ⟨⟨y.1.1, trivial⟩, y.2⟩, by fun_prop⟩
  have hi : Bijective (Homology.map ℤ i (n + 2)) :=
    bijective_homology_of_comp (eU O₀ h₀) (eU O₁ h₁) i rfl _
  have hj : Bijective (Homology.map ℤ j (n + 2)) :=
    bijective_homology_of_comp (eV O₀ h₀) (eV O₁ h₁) j rfl _
  have left : ∀ z, Homology.map ℤ (handleCoverInterInclusionLeft (U O₀) (V O₀)) (n + 2)
      (Homology.map ℤ f (n + 2) z) = Homology.map ℤ i (n + 2)
        (Homology.map ℤ (handleCoverInterInclusionLeft (U O₁) (V O₁)) (n + 2) z) := fun z => by
    rw [← LinearMap.comp_apply, ← Homology.map_comp, ← LinearMap.comp_apply, ← Homology.map_comp]
    rfl
  have right : ∀ z, Homology.map ℤ (handleCoverInterInclusionRight (U O₀) (V O₀)) (n + 2)
      (Homology.map ℤ f (n + 2) z) = Homology.map ℤ j (n + 2)
        (Homology.map ℤ (handleCoverInterInclusionRight (U O₁) (V O₁)) (n + 2) z) := fun z => by
    rw [← LinearMap.comp_apply, ← Homology.map_comp, ← LinearMap.comp_apply, ← Homology.map_comp]
    rfl
  have hf : Bijective (Homology.map ℤ f (n + 2)) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      have := hX₁ (n + 2) (by omega)
      refine eq_zero_of_mayerVietoris (U O₁) (V O₁) (hU O₁) (hV O₁) (cov O₁) (n + 2) z
        (hi.injective ?_) (hj.injective ?_)
      · rw [← left, hz, map_zero, map_zero]
      · rw [← right, hz, map_zero, map_zero]
    · intro y
      have := hX₁ (n + 1) (by omega)
      obtain ⟨a, ha⟩ := hi.surjective
        (Homology.map ℤ (handleCoverInterInclusionLeft (U O₀) (V O₀)) (n + 2) y)
      obtain ⟨b, hb⟩ := hj.surjective
        (Homology.map ℤ (handleCoverInterInclusionRight (U O₀) (V O₀)) (n + 2) y)
      obtain ⟨z, hz₁, hz₂⟩ := surjective_of_mayerVietoris (U O₁) (V O₁) (hU O₁) (hV O₁)
        (cov O₁) (n + 2) a b
      refine ⟨z, ?_⟩
      have := hX₀ (n + 2)
      refine sub_eq_zero.1 (eq_zero_of_mayerVietoris (U O₀) (V O₀) (hU O₀) (hV O₀) (cov O₀)
        (n + 2) _ ?_ ?_)
      · rw [map_sub, left, hz₁, ha, sub_self]
      · rw [map_sub, right, hz₂, hb, sub_self]
  let eM : (U O₀ ∩ V O₀ : Set O₀) ≃ₜ ((graphX h ∪ planeZ (n + 2))ᶜ : Set (FingerSpace (n + 2))) :=
    { toFun := fun y => ⟨y.1.1, fun hy => hy.elim y.2.1 y.2.2⟩
      invFun := fun v => ⟨⟨v.1, trivial⟩, fun hv => v.2 (Or.inl hv), fun hv => v.2 (Or.inr hv)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eA : (U O₁ ∩ V O₁ : Set O₁) ≃ₜ A :=
    { toFun := fun y => ⟨⟨y.1.1, fun hy => hy.elim y.2.1 y.2.2⟩, y.1.2⟩
      invFun := fun v => ⟨⟨v.1.1, v.2⟩, fun hv => v.1.2 (Or.inl hv), fun hv => v.1.2 (Or.inr hv)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let val : C(A, ((graphX h ∪ planeZ (n + 2))ᶜ : Set (FingerSpace (n + 2)))) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have square : ∀ m, (Homology.map ℤ val m).comp (Homology.map ℤ eA.toHomotopyEquiv.toFun m) =
      (Homology.map ℤ eM.toHomotopyEquiv.toFun m).comp (Homology.map ℤ f m) := fun m => by
    rw [← Homology.map_comp, ← Homology.map_comp]
    rfl
  have hA := bijective_homology_homotopyEquiv eA.toHomotopyEquiv
  have hM := bijective_homology_homotopyEquiv eM.toHomotopyEquiv
  have val2 : Bijective (Homology.map ℤ val (n + 2)) := by
    refine (Bijective.of_comp_iff _ (hA (n + 2))).1 ?_
    rw [← LinearMap.coe_comp, square, LinearMap.coe_comp]
    exact (hM (n + 2)).comp hf
  have val1 : Injective (Homology.map ℤ val (n + 1)) := by
    have := vanish O₁ h₁ n (by omega) (hX₁ (n + 1) (by omega))
    have := (hA (n + 1)).surjective.subsingleton
    exact injective_of_subsingleton _
  have val3 : Surjective (Homology.map ℤ val (n + 3)) := by
    have := vanish O₀ h₀ (n + 2) (by omega) (hX₀ (n + 3))
    have := (hM (n + 3)).surjective.subsingleton
    exact fun y => ⟨0, Subsingleton.elim _ _⟩
  exact ⟨subsingleton_relativeHomology_of_val A (n + 1) val2.surjective val1,
    subsingleton_relativeHomology_of_val A (n + 2) val3 val2.injective⟩

theorem bijective_homology_finger_graph (hk : 2 ≤ k) {D X : Type w} [TopologicalSpace D]
    [DiscreteTopology D] [TopologicalSpace X] {h : EuclideanSpace ℝ (Fin k) → ℝ}
    (hh : IsFingerHeight h) (W : Set X) (hW : IsOpen W)
    (Φ : C(D × ((graphX h ∪ planeZ k)ᶜ : Set (FingerSpace k)), X)) (hΦ : IsOpenEmbedding Φ)
    (hc : range Φ ∪ W = univ) (hp : ∀ p, Φ p ∈ W ↔ (p.2 : FingerSpace k) ∉ fingerBox k)
    (j : C(W, X)) (hj : ∀ x, j x = x.1) : Bijective (Homology.map ℤ j k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have rel := subsingleton_relativeHomology_finger n hh
  have pre : Φ ⁻¹' W = univ ×ˢ {v | v.1 ∉ fingerBox (n + 2)} := by
    ext p
    exact (hp p).trans (by simp)
  have vanish : ∀ m, Subsingleton (Relative.Homology ℤ
      {v : ((graphX h ∪ planeZ (n + 2))ᶜ : Set (FingerSpace (n + 2))) | v.1 ∉ fingerBox (n + 2)}
      (m + 1)) → Subsingleton (Relative.Homology ℤ W (m + 1)) := by
    intro m hm
    have q := Relative.excision ℤ Φ hW hΦ hc (m + 1)
    have : Subsingleton (Relative.Homology ℤ (Φ ⁻¹' W) (m + 1)) := by
      rw [pre]
      exact subsingleton_relativeHomology_discrete_prod _ m hm
    exact q.surjective.subsingleton
  have h₁ := vanish (n + 1) rel.1
  have h₂ := vanish (n + 2) rel.2
  have hj' : j = inclusion W := ContinuousMap.ext hj
  rw [hj']
  let s := (supportedComplex ℤ W).shortExact
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    refine (Relative.subspaceEquiv ℤ W (n + 2)).injective ?_
    rw [map_zero]
    obtain ⟨b, hb⟩ := (s.exact_left (n + 2) _).1
      ((Relative.inclusion_subspaceEquiv ℤ W (n + 2) a).trans ha)
    rw [← hb, h₂.elim b 0, map_zero]
  · intro y
    obtain ⟨b, hb⟩ := (s.exact_middle (n + 2) y).1 (h₁.elim _ _)
    obtain ⟨a, rfl⟩ := (Relative.subspaceEquiv ℤ W (n + 2)).surjective b
    exact ⟨a, (Relative.inclusion_subspaceEquiv ℤ W (n + 2) a).symm.trans hb⟩

theorem bijective_homology_finger_flat (hk : 2 ≤ k) {D X : Type w} [TopologicalSpace D]
    [DiscreteTopology D] [TopologicalSpace X] (W : Set X) (hW : IsOpen W)
    (Φ : C(D × ((planeX k ∪ planeZ k)ᶜ : Set (FingerSpace k)), X)) (hΦ : IsOpenEmbedding Φ)
    (hc : range Φ ∪ W = univ) (hp : ∀ p, Φ p ∈ W ↔ (p.2 : FingerSpace k) ∉ fingerBox k)
    (j : C(W, X)) (hj : ∀ x, j x = x.1) : Bijective (Homology.map ℤ j k) :=
  bijective_homology_finger_graph hk (h := fun _ => 0)
    ⟨continuous_const, fun _ _ => rfl, fun _ => le_rfl, fun _ => by norm_num, by norm_num⟩
    W hW Φ hΦ hc hp j hj

end Novikov.WallSurgery.Odd
