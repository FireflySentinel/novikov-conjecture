module

public import NovikovDefinitions.Induced
public import Novikov.CrossedProduct.StarSubgroup
public import Novikov.CrossedProduct.CoefficientMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Order.Filter.Cofinite

@[expose] public section

noncomputable section

open Bost Filter
open scoped ZeroAtInfty Topology

namespace Novikov

universe u v

variable {G : Type u} [Group G] (H : Subgroup G)

local instance : DecidableEq (DiscreteCosets H) := Classical.decEq _

theorem coset_smul (g k : G) : g • coset H k = coset H (g*k) := rfl

theorem coset_representative (q : DiscreteCosets H) : coset H (representative H q) = q := by
  classical
  unfold representative
  split_ifs with h
  · exact h.symm
  · exact QuotientGroup.out_eq' (show G ⧸ H from q)

theorem representative_one : representative H (coset H 1) = 1 := by
  classical
  simp [representative]

@[simp] theorem cocycle_one (q : DiscreteCosets H) : cocycle H 1 q = 1 := by
  apply Subtype.ext
  change (representative H (1 • q))⁻¹ * 1 * representative H q = 1
  rw [one_smul, mul_one, inv_mul_cancel]

theorem cocycle_mul (g k : G) (q : DiscreteCosets H) :
    cocycle H (g*k) q = cocycle H g (k • q) * cocycle H k q := by
  apply Subtype.ext
  change (representative H ((g*k) • q))⁻¹ * (g*k) * representative H q =
    ((representative H (g • (k • q)))⁻¹ * g * representative H (k • q)) *
      ((representative H (k • q))⁻¹ * k * representative H q)
  rw [mul_smul]
  group

@[simp] theorem cocycle_identityCoset (h : H) :
    cocycle H (h : G) (coset H 1) = h := by
  have hq : (h : G) • coset H 1 = coset H 1 := by
    change (h : G) ∈ MulAction.stabilizer G ((1 : G) : G ⧸ H)
    rw [MulAction.stabilizer_quotient]
    exact h.property
  apply Subtype.ext
  change (representative H ((h : G) • coset H 1))⁻¹ * (h : G) * representative H (coset H 1) = h
  rw [hq, representative_one, inv_one, one_mul, mul_one]

variable {A : Type v} [NonUnitalCStarAlgebra A]

variable (β : IsometricAction ℂ H A)

@[simp] theorem translateInduced_apply (g : G) (f : InducedAlgebra H (A := A))
    (q : DiscreteCosets H) :
    translateInduced H β g f q = β (cocycle H g (g⁻¹ • q)) (f (g⁻¹ • q)) := rfl

@[simp] theorem translateInduced_one (f : InducedAlgebra H (A := A)) :
    translateInduced H β 1 f = f := by
  ext q
  simp

theorem translateInduced_mul (g k : G) (f : InducedAlgebra H (A := A)) :
    translateInduced H β (g*k) f = translateInduced H β g (translateInduced H β k f) := by
  ext q
  simp only [translateInduced_apply, mul_inv_rev, mul_smul, cocycle_mul, β.mul_apply, smul_inv_smul]

theorem norm_translateInduced_le (g : G) (f : InducedAlgebra H (A := A)) :
    ‖translateInduced H β g f‖ ≤ ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (f := (translateInduced H β g f).toBCF) (norm_nonneg f)).2
  intro q
  change ‖β (cocycle H g (g⁻¹ • q)) (f (g⁻¹ • q))‖ ≤ ‖f‖
  rw [β.norm_apply]
  exact f.toBCF.norm_coe_le_norm _

theorem norm_translateInduced (g : G) (f : InducedAlgebra H (A := A)) :
    ‖translateInduced H β g f‖ = ‖f‖ := by
  apply le_antisymm (norm_translateInduced_le H β g f)
  have h := norm_translateInduced_le H β g⁻¹ (translateInduced H β g f)
  rwa [← translateInduced_mul, inv_mul_cancel, translateInduced_one] at h

def singletonCoefficient (q : DiscreteCosets H) (a : A) : InducedAlgebra H (A := A) where
  toFun x := by classical exact if x = q then a else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    classical
    rw [cocompact_eq_cofinite]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cofinite_ne q] with x hx
    simp [hx]

@[simp] theorem singletonCoefficient_apply (q x : DiscreteCosets H) (a : A) :
    singletonCoefficient H q a x = if x = q then a else 0 := by
  classical
  rfl

theorem norm_singletonCoefficient (q : DiscreteCosets H) (a : A) :
    ‖singletonCoefficient H q a‖ = ‖a‖ := by
  classical
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (f := (singletonCoefficient H q a).toBCF) (norm_nonneg a)).2
    intro x
    change ‖singletonCoefficient H q a x‖ ≤ ‖a‖
    rw [singletonCoefficient_apply]
    split_ifs <;> simp
  · exact (le_of_eq (show ‖a‖ = ‖singletonCoefficient H q a q‖ by simp)).trans
      ((singletonCoefficient H q a).toBCF.norm_coe_le_norm q)

def truncateCoefficient (K : Finset (DiscreteCosets H)) (f : InducedAlgebra H (A := A)) :
    InducedAlgebra H (A := A) where
  toFun q := if q ∈ K then f q else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [K.eventually_cofinite_notMem] with q hq
    simp [hq]

@[simp] theorem truncateCoefficient_apply (K : Finset (DiscreteCosets H)) (f : InducedAlgebra H (A := A))
    (q : DiscreteCosets H) :
    truncateCoefficient H K f q = if q ∈ K then f q else 0 := rfl

theorem exists_truncateCoefficient (f : InducedAlgebra H (A := A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Finset (DiscreteCosets H), ‖f - truncateCoefficient H K f‖ < ε := by
  have h := tendsto_zero_iff_norm_tendsto_zero.mp f.zero_at_infty'
  rw [cocompact_eq_cofinite] at h
  have hb := h.eventually (gt_mem_nhds (half_pos hε))
  change (∀ᶠ q : DiscreteCosets H in cofinite, ‖f q‖ < ε / 2) at hb
  let K := (Filter.eventually_cofinite.mp hb).toFinset
  refine ⟨K, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply (BoundedContinuousFunction.norm_le (f := (f - truncateCoefficient H K f).toBCF)
    (le_of_lt (half_pos hε))).2
  intro q
  change ‖f q - truncateCoefficient H K f q‖ ≤ ε / 2
  rw [truncateCoefficient_apply]
  split_ifs with hq
  · simp [le_of_lt (half_pos hε)]
  · rw [sub_zero]
    have hh : q ∉ {q : DiscreteCosets H | ¬‖f q‖ < ε / 2} := by
      simpa [K] using hq
    exact le_of_lt (not_not.mp hh)

theorem norm_sub_truncateCoefficient_mono {K L : Finset (DiscreteCosets H)} (hKL : K ⊆ L)
    (f : InducedAlgebra H (A := A)) :
    ‖f - truncateCoefficient H L f‖ ≤ ‖f - truncateCoefficient H K f‖ := by
  classical
  apply (BoundedContinuousFunction.norm_le (f := (f - truncateCoefficient H L f).toBCF)
    (norm_nonneg (f - truncateCoefficient H K f))).2
  intro q
  change ‖f q - truncateCoefficient H L f q‖ ≤ ‖f - truncateCoefficient H K f‖
  by_cases hq : q ∈ L
  · rw [truncateCoefficient_apply, ite_eq_left hq, sub_self, norm_zero]
    positivity
  · have hh : q ∉ K := fun h => hq (hKL h)
    rw [truncateCoefficient_apply, ite_eq_right hq, sub_zero]
    have h := (f - truncateCoefficient H K f).toBCF.norm_coe_le_norm q
    change ‖f q - truncateCoefficient H K f q‖ ≤ _ at h
    rw [truncateCoefficient_apply, ite_eq_right hh, sub_zero] at h
    exact h

theorem exists_finite_arrow_coset_approx (a : CrossedProduct (inducedAction H β)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ b : CrossedProduct (inducedAction H β), ∃ K : Finset G, ∃ L : Finset (DiscreteCosets H),
      ‖a - b‖ < ε ∧
      (∀ g q, g ∉ K ∨ q ∉ L → b g q = 0) ∧
      ∀ g q, a g q = 0 → b g q = 0 := by
  classical
  have h := a.hasSum_single
  have he := (Metric.tendsto_nhds.mp h) (ε/2) (half_pos hε)
  obtain ⟨K, hK⟩ := he.exists
  let aK : CrossedProduct (inducedAction H β) := ∑ g ∈ K, CrossedProduct.single g (a g)
  have haK : ‖a - aK‖ < ε/2 := by
    rw [← dist_eq_norm, dist_comm]
    exact hK
  let δ : ℝ := ε / (2 * ((K.card : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  choose L hL using fun g : G => exists_truncateCoefficient H (a g) hδ
  let L' := K.biUnion L
  let b : CrossedProduct (inducedAction H β) :=
    ∑ g ∈ K, CrossedProduct.single g (truncateCoefficient H L' (a g))
  have hb : aK - b = ∑ g ∈ K, CrossedProduct.single g (a g - truncateCoefficient H L' (a g)) := by
    dsimp [aK, b]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro g _
    exact ((CrossedProduct.singleₗ (α := inducedAction H β) g).toLinearMap.map_sub _ _).symm
  have hab : ‖aK - b‖ ≤ (K.card : ℝ) * δ := by
    rw [hb]
    apply (norm_sum_le _ _).trans
    calc
      ∑ g ∈ K, ‖CrossedProduct.single (α := inducedAction H β) g (a g - truncateCoefficient H L' (a g))‖
        = ∑ g ∈ K, ‖a g - truncateCoefficient H L' (a g)‖ := by simp
      _ ≤ ∑ g ∈ K, δ := Finset.sum_le_sum (fun g hg =>
        (norm_sub_truncateCoefficient_mono H (Finset.subset_biUnion_of_mem L hg) (a g)).trans (hL g).le)
      _ = (K.card : ℝ) * δ := by simp
  have hd : (K.card : ℝ) * δ < ε/2 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * ((K.card : ℝ) + 1))).2
    ring_nf
    linarith
  have hnorm : ‖a-b‖ < ε := by
    have heq : a-b = (a-aK)+(aK-b) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans_lt (by linarith [hab.trans_lt hd])
  have hcoeff (g : G) : b g = if g ∈ K then truncateCoefficient H L' (a g) else 0 := by
    change (CrossedProduct.eval g) (∑ k ∈ K, CrossedProduct.single k (truncateCoefficient H L' (a k))) = _
    rw [map_sum]
    simp [CrossedProduct.single_apply]
  refine ⟨b, K, L', hnorm, ?_, ?_⟩
  · intro g q hn
    rw [hcoeff]
    by_cases hg : g ∈ K
    · rw [ite_eq_left hg, truncateCoefficient_apply, ite_eq_right (hn.resolve_left (fun h => h hg))]
    · rw [ite_eq_right hg]
      rfl
  · intro g q he
    rw [hcoeff]
    by_cases hg : g ∈ K
    · rw [ite_eq_left hg, truncateCoefficient_apply, he]
      simp
    · rw [ite_eq_right hg]
      rfl

def baseCorner : A →ₙₐ[ℂ] InducedAlgebra H (A := A) where
  toFun := singletonCoefficient H (coset H 1)
  map_zero' := by
    ext q
    change singletonCoefficient H (coset H 1) (0 : A) q = 0
    simp
  map_add' a b := by
    classical
    ext q
    change singletonCoefficient H (coset H 1) (a + b) q =
      singletonCoefficient H (coset H 1) a q + singletonCoefficient H (coset H 1) b q
    simp only [singletonCoefficient_apply]
    split_ifs <;> simp
  map_mul' a b := by
    classical
    ext q
    change singletonCoefficient H (coset H 1) (a * b) q =
      singletonCoefficient H (coset H 1) a q * singletonCoefficient H (coset H 1) b q
    simp only [singletonCoefficient_apply]
    split_ifs <;> simp
  map_smul' c a := by
    classical
    ext q
    change singletonCoefficient H (coset H 1) (c • a) q = c • singletonCoefficient H (coset H 1) a q
    simp only [singletonCoefficient_apply]
    split_ifs <;> simp

theorem baseCorner_equivariant (h : H) (a : A) :
    baseCorner H (β h a) = inducedAction H β (h : G) (baseCorner H a) := by
  classical
  ext q
  have hq : (h : G) • coset H 1 = coset H 1 := by
    change (h : G) ∈ MulAction.stabilizer G ((1 : G) : G ⧸ H)
    rw [MulAction.stabilizer_quotient]
    exact h.property
  have hhq : (h : G)⁻¹ • q = coset H 1 ↔ q = coset H 1 := by
    rw [inv_smul_eq_iff, hq]
  change singletonCoefficient H (coset H 1) (β h a) q =
    β (cocycle H (h : G) ((h : G)⁻¹ • q)) (singletonCoefficient H (coset H 1) a ((h : G)⁻¹ • q))
  rw [singletonCoefficient_apply, singletonCoefficient_apply]
  by_cases h' : q = coset H 1
  · rw [ite_eq_left h', ite_eq_left (hhq.mpr h'), hhq.mpr h', cocycle_identityCoset]
  · rw [ite_eq_right h', ite_eq_right (hhq.not.mpr h'), map_zero]

def coefficientAtCoset (g : G) : H :=
  ⟨(representative H (coset H g))⁻¹ * g,
    QuotientGroup.eq.mp (coset_representative H (coset H g))⟩

theorem coset_mul_subgroup (g : G) (h : H) : coset H (g * h) = coset H g := by
  symm
  apply QuotientGroup.eq.mpr
  rw [inv_mul_cancel_left]
  exact h.property

theorem coefficientAtCoset_mul (g : G) (h : H) :
    coefficientAtCoset H (g * h) = coefficientAtCoset H g * h := by
  apply Subtype.ext
  change (representative H (coset H (g * h)))⁻¹ * (g * h) =
    (representative H (coset H g))⁻¹ * g * h
  rw [coset_mul_subgroup, mul_assoc]

def inducedFunction (f : InducedAlgebra H (A := A)) (g : G) : A :=
  β (coefficientAtCoset H g)⁻¹ (f (coset H g))

theorem inducedFunction_covariant (f : InducedAlgebra H (A := A)) (g : G) (h : H) :
    inducedFunction H β f (g * h) = β h⁻¹ (inducedFunction H β f g) := by
  simp [inducedFunction, coefficientAtCoset_mul, coset_mul_subgroup, mul_inv_rev]

@[simp] theorem inducedFunction_representative (f : InducedAlgebra H (A := A)) (q : DiscreteCosets H) :
    inducedFunction H β f (representative H q) = f q := by
  have h : coefficientAtCoset H (representative H q) = 1 := by
    apply Subtype.ext
    change (representative H (coset H (representative H q)))⁻¹ * representative H q = 1
    rw [coset_representative, inv_mul_cancel]
  simp [inducedFunction, h, coset_representative]

theorem inducedFunction_injective : Function.Injective (inducedFunction H β) := by
  intro f k h
  ext q
  have he := congrFun h (representative H q)
  simpa only [inducedFunction_representative] using he

theorem norm_inducedFunction (f : InducedAlgebra H (A := A)) (g : G) :
    ‖inducedFunction H β f g‖ = ‖f (coset H g)‖ := β.norm_apply _ _

def CovariantFunctions :=
  {a : G → A // (∀ (g : G) (h : H), a (g * h) = β h⁻¹ (a g)) ∧
    Tendsto (fun q : DiscreteCosets H => ‖a (representative H q)‖) cofinite (𝓝 0)}

def inducedFunctionEquiv : InducedAlgebra H (A := A) ≃ CovariantFunctions H β where
  toFun f := ⟨inducedFunction H β f, inducedFunction_covariant H β f, by
    have h := tendsto_zero_iff_norm_tendsto_zero.mp f.zero_at_infty'
    rw [cocompact_eq_cofinite] at h
    change Tendsto (fun q : DiscreteCosets H => ‖f q‖) cofinite (𝓝 0) at h
    simpa only [inducedFunction_representative] using h⟩
  invFun a :=
    { toFun := fun q => a.val (representative H q)
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [tendsto_zero_iff_norm_tendsto_zero, cocompact_eq_cofinite]
        exact a.property.2 }
  left_inv f := by
    ext q
    exact inducedFunction_representative H β f q
  right_inv a := by
    apply Subtype.ext
    funext g
    let q := coset H g
    let h := coefficientAtCoset H g
    have he : representative H q * (h : G) = g := by
      dsimp [h, coefficientAtCoset, q]
      group
    change β h⁻¹ (a.val (representative H q)) = a.val g
    exact (a.property.1 _ h).symm.trans (congrArg a.val he)

theorem coefficientAtCoset_translate (g k : G) :
    coefficientAtCoset H (g⁻¹ * k) =
      (cocycle H g (g⁻¹ • coset H k))⁻¹ * coefficientAtCoset H k := by
  apply Subtype.ext
  change (representative H (coset H (g⁻¹*k)))⁻¹ * (g⁻¹*k) =
    ((representative H (g • (g⁻¹ • coset H k)))⁻¹ * g *
      representative H (g⁻¹ • coset H k))⁻¹ *
      ((representative H (coset H k))⁻¹ * k)
  rw [← coset_smul, smul_inv_smul]
  group

theorem inducedFunction_translate (f : InducedAlgebra H (A := A)) (g k : G) :
    inducedFunction H β (translateInduced H β g f) k = inducedFunction H β f (g⁻¹ * k) := by
  simp only [inducedFunction, translateInduced_apply, coefficientAtCoset_translate, mul_inv_rev,
    inv_inv, ← β.mul_apply, coset_smul]

def baseCoefficientMap :
    CrossedProduct β →ₙₐ[ℂ] CrossedProduct ((inducedAction H β).restrict H.subtype) :=
  CrossedProduct.mapCoefficients (baseCorner H)
    (fun a => (norm_singletonCoefficient H (coset H 1) a).le)
    (baseCorner_equivariant H β)

def cornerCrossedMap : CrossedProduct β →ₙ+* CrossedProduct (inducedAction H β) :=
  (CrossedProduct.mapDomainNonUnital H.subtype Subtype.val_injective).comp
    ((baseCoefficientMap H β) : _ →ₙ+* _)

@[simp] theorem cornerCrossedMap_apply_in (a : CrossedProduct β) (h : H) :
    cornerCrossedMap H β a (h : G) = baseCorner H (a h) :=
  CrossedProduct.extend_apply H.subtype Subtype.val_injective _ h

theorem cornerCrossedMap_apply_out (a : CrossedProduct β) {g : G} (hg : g ∉ H) :
    cornerCrossedMap H β a g = 0 :=
  CrossedProduct.extend_apply_of_notMem H.subtype Subtype.val_injective _ (by
    rintro ⟨h, hh⟩
    exact hg (hh ▸ h.property))

theorem cornerCrossedMap_smul (c : ℂ) (a : CrossedProduct β) :
    cornerCrossedMap H β (c • a) = c • cornerCrossedMap H β a := by
  change CrossedProduct.extend H.subtype Subtype.val_injective (baseCoefficientMap H β (c • a)) =
    c • CrossedProduct.extend H.subtype Subtype.val_injective (baseCoefficientMap H β a)
  rw [map_smul]
  exact CrossedProduct.extend_smul H.subtype Subtype.val_injective _ _

theorem norm_cornerCrossedMap (a : CrossedProduct β) :
    ‖cornerCrossedMap H β a‖ = ‖a‖ := by
  calc
    ‖cornerCrossedMap H β a‖ = ‖baseCoefficientMap H β a‖ :=
      CrossedProduct.norm_extend (α := inducedAction H β) H.subtype Subtype.val_injective _
    _ = ‖a‖ := by
      rw [CrossedProduct.norm_eq_tsum, CrossedProduct.norm_eq_tsum]
      exact tsum_congr fun h => norm_singletonCoefficient H (coset H 1) (a h)

theorem cornerCrossedMap_injective : Function.Injective (cornerCrossedMap H β) := by
  intro a b h
  ext g
  have hh := congrArg (fun p : CrossedProduct (inducedAction H β) => p (g : G) (coset H 1)) h
  rw [cornerCrossedMap_apply_in, cornerCrossedMap_apply_in] at hh
  change singletonCoefficient H (coset H 1) (a g) (coset H 1) =
    singletonCoefficient H (coset H 1) (b g) (coset H 1) at hh
  simpa [singletonCoefficient_apply] using hh

theorem baseCoefficientMap_star [β.PreservesStar] (a : CrossedProduct β) :
    baseCoefficientMap H β (star a) = star (baseCoefficientMap H β a) := by
  apply CrossedProduct.ext
  intro h
  calc
    _ = baseCorner H (β h (star (a h⁻¹))) := rfl
    _ = inducedAction H β (h : G) (baseCorner H (star (a h⁻¹))) :=
      baseCorner_equivariant H β h _
    _ = inducedAction H β (h : G) (star (baseCorner H (a h⁻¹))) := by
      congr 1
      classical
      ext q
      change singletonCoefficient H (coset H 1) (star (a h⁻¹)) q =
        star (singletonCoefficient H (coset H 1) (a h⁻¹) q)
      simp only [singletonCoefficient_apply]
      split_ifs <;> simp
    _ = _ := rfl

theorem cornerCrossedMap_star [β.PreservesStar] (a : CrossedProduct β) :
    cornerCrossedMap H β (star a) = star (cornerCrossedMap H β a) := by
  change CrossedProduct.extend H.subtype Subtype.val_injective (baseCoefficientMap H β (star a)) =
    star (CrossedProduct.extend H.subtype Subtype.val_injective (baseCoefficientMap H β a))
  rw [baseCoefficientMap_star]
  exact CrossedProduct.extend_star (inducedAction H β) H.subtype Subtype.val_injective _

def cornerCrossedStarAlgMap [β.PreservesStar] :
    CrossedProduct β →⋆ₙₐ[ℂ] CrossedProduct (inducedAction H β) where
  __ := cornerCrossedMap H β
  map_smul' := cornerCrossedMap_smul H β
  map_star' := cornerCrossedMap_star H β

def IsBaseCorner (b : CrossedProduct (inducedAction H β)) : Prop :=
  (∀ g, g ∉ H → b g = 0) ∧ (∀ g q, q ≠ coset H 1 → b g q = 0)

theorem cornerCrossedMap_range {b : CrossedProduct (inducedAction H β)} :
    b ∈ Set.range (cornerCrossedMap H β) ↔ IsBaseCorner H β b := by
  classical
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun g hg => cornerCrossedMap_apply_out H β a hg, ?_⟩
    intro g q hq
    by_cases hg : g ∈ H
    · let h : H := ⟨g, hg⟩
      change cornerCrossedMap H β a (h : G) q = 0
      rw [cornerCrossedMap_apply_in]
      change singletonCoefficient H (coset H 1) (a h) q = 0
      simp [singletonCoefficient_apply, hq]
    · rw [cornerCrossedMap_apply_out H β a hg]
      rfl
  · rintro ⟨h1, h2⟩
    let a : CrossedProduct β := CrossedProduct.mk (fun h : H => b h (coset H 1))
      (by
        have hs := b.summable_norm.comp_injective (Subtype.val_injective (p := fun g : G => g ∈ H))
        exact hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h =>
          (b h).toBCF.norm_coe_le_norm _))
    refine ⟨a, ?_⟩
    apply CrossedProduct.ext
    intro g
    by_cases hg : g ∈ H
    · let h : H := ⟨g, hg⟩
      change cornerCrossedMap H β a (h : G) = b (h : G)
      rw [cornerCrossedMap_apply_in]
      ext q
      change singletonCoefficient H (coset H 1) (b (h : G) (coset H 1)) q = b (h : G) q
      rw [singletonCoefficient_apply]
      split_ifs with hq
      · rw [hq]
      · exact (h2 _ _ hq).symm
    · rw [cornerCrossedMap_apply_out H β a hg, h1 g hg]

end Novikov
