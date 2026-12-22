module

public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.Slide.Presentation
public import Novikov.SmoothCobordism.LevelGroup.Complement
public import OAI.Topology.SingularHomology.Excision
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Novikov.SmoothCobordism.Slide.LevelMarking
import Novikov.SmoothCobordism.Slide.Inverse
import Novikov.SmoothCobordism.Slide.Needs
import Novikov.SmoothCobordism.Slide.Remove
import Novikov.SmoothCobordism.Slide.Orbit
import Novikov.SmoothCobordism.HandleSlide.Transvection
import Novikov.SmoothCobordism.HandleSlide.Birth
import Novikov.SmoothCobordism.HandleSlide.Reposition
import Novikov.SmoothCobordism.Fundamental.BirthData
import Novikov.SmoothCobordism.Fundamental.Level
import Novikov.SmoothCobordism.Fundamental.Lowest
import Novikov.SmoothCobordism.Cancel.Boundary
import Novikov.SmoothCobordism.Rearrange.Order
import Novikov.SmoothCobordism.Rearrange.Values

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

universe u

open Whitney RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange LevelGroup

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s α β : ℕ}
  {x : c.total}

def IsSlid {f₀ : c.MorseFunction} {ξ₀ : f₀.GradientLikeField} (m₀ : Marking ξ₀ q s α β x)
    (A : Fin α → Fin β → MonoidAlgebra ℤ (FundamentalGroup c.total x)) : Prop :=
  ∃ (g : c.MorseFunction) (η : g.GradientLikeField) (m : Marking η q s α β x),
    g.criticalPoints = f₀.criticalPoints ∧
    (∀ᶠ y in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g y = f₀ y) ∧
    (∀ l, η.criticalOfIndex l = ξ₀.criticalOfIndex l) ∧ η.IsOrdered ∧
    m.low = m₀.low ∧ m.high = m₀.high ∧
    (∀ p ∈ g.criticalPoints, g p < m.value ↔ p ∈ η.criticalOfIndex (q + 2)) ∧
    (∀ p ∈ g.criticalPoints, g p ≠ m.value) ∧ ∀ a b, m.entry a b = A a b

section Slide

variable [PathConnectedSpace V] {f₀ : c.MorseFunction} {ξ₀ : f₀.GradientLikeField}
  {m₀ : Marking ξ₀ q s α β x} {A : Fin α → Fin β → MonoidAlgebra ℤ (FundamentalGroup c.total x)}

theorem IsSlid.add_unit
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v))
    (hmin : ∀ p ∈ f₀.criticalPoints, ∀ l, p ∈ ξ₀.criticalOfIndex l → q + 2 ≤ l)
    (h : IsSlid m₀ A) {i w : Fin α} (hiw : i ≠ w) (γ : FundamentalGroup c.total x) (ε : ℤˣ) :
    IsSlid m₀ (update A i fun b => A i b + MonoidAlgebra.single γ (ε : ℤ) * A w b) := by
  obtain ⟨g, η, m, hcrit, hbd, hidx, hord, hlow, hhigh, hsep, hreg, hA⟩ := h
  obtain ⟨m₁, hv₁, hlow₁, hhigh₁, h₁⟩ := m.exists_smul_row w ε γ
  obtain ⟨g', η', m₂, hcrit', hbd', hidx', hord', hlow₂, hhigh₂, hsep', hreg', h₂, -⟩ :=
    HandleSlide.exists_handle_slide hlr hls m₁ hord
      (fun p hp l hl => hmin p (hcrit ▸ hp) l (hidx l ▸ hl)) (hv₁ ▸ hsep) (hv₁ ▸ hreg) hiw
  obtain ⟨m₃, hv₃, hlow₃, hhigh₃, h₃⟩ := m₂.exists_smul_row w ε γ⁻¹
  refine ⟨g', η', m₃, hcrit'.trans hcrit, ?_, fun l => (hidx' l).trans (hidx l), hord',
    hlow₃.trans (hlow₂.trans (hlow₁.trans hlow)),
    hhigh₃.trans (hhigh₂.trans (hhigh₁.trans hhigh)), hv₃ ▸ hsep', hv₃ ▸ hreg', fun a b => ?_⟩
  · filter_upwards [hbd', hbd] with y h₁ h₂ using h₁.trans h₂
  have hwi : w ≠ i := hiw.symm
  have hcancel : ∀ z : MonoidAlgebra ℤ (FundamentalGroup c.total x),
      MonoidAlgebra.single γ⁻¹ (ε : ℤ) * (MonoidAlgebra.single γ (ε : ℤ) * z) = z := fun z => by
    rw [← mul_assoc, MonoidAlgebra.single_mul_single, inv_mul_cancel, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, ← MonoidAlgebra.one_def, one_mul]
  rw [h₃]
  rcases eq_or_ne a i with rfl | ha
  · rw [ite_eq_right hiw, h₂, ite_eq_left rfl, h₁, ite_eq_right hiw, h₁, ite_eq_left rfl,
      update_self, hA, hA]
  rw [update_of_ne ha]
  rcases eq_or_ne a w with rfl | haw
  · rw [ite_eq_left rfl, h₂, ite_eq_right hwi, h₁, ite_eq_left rfl, hcancel, hA]
  · rw [ite_eq_right haw, h₂, ite_eq_right ha, h₁, ite_eq_right haw, hA]

theorem IsSlid.add_mul
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v))
    (hmin : ∀ p ∈ f₀.criticalPoints, ∀ l, p ∈ ξ₀.criticalOfIndex l → q + 2 ≤ l)
    {i w : Fin α} (hiw : i ≠ w) (z : MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (h : IsSlid m₀ A) : IsSlid m₀ (update A i fun b => A i b + z * A w b) := by
  have comp : ∀ (z z' : MonoidAlgebra ℤ (FundamentalGroup c.total x))
      (A : Fin α → Fin β → MonoidAlgebra ℤ (FundamentalGroup c.total x)),
      update (update A i fun b => A i b + z * A w b) i
        (fun b => (update A i fun b => A i b + z * A w b) i b +
          z' * (update A i fun b => A i b + z * A w b) w b) =
      update A i fun b => A i b + (z + z') * A w b := by
    intro z z' A
    rw [update_idem]
    refine congrArg (update A i) (funext fun b => ?_)
    rw [update_self, update_of_ne hiw.symm, _root_.add_mul, add_assoc]
  have zero : ∀ A : Fin α → Fin β → MonoidAlgebra ℤ (FundamentalGroup c.total x),
      (update A i fun b => A i b + 0 * A w b) = A := by
    intro A
    simp only [zero_mul, add_zero]
    exact update_eq_self i A
  have step : ∀ z z' : MonoidAlgebra ℤ (FundamentalGroup c.total x),
      (∀ A, IsSlid m₀ A → IsSlid m₀ (update A i fun b => A i b + z * A w b)) →
      (∀ A, IsSlid m₀ A → IsSlid m₀ (update A i fun b => A i b + z' * A w b)) →
      ∀ A, IsSlid m₀ A → IsSlid m₀ (update A i fun b => A i b + (z + z') * A w b) :=
    fun z z' hz hz' A h => comp z z' A ▸ hz' _ (hz A h)
  have key : ∀ A, IsSlid m₀ A → IsSlid m₀ (update A i fun b => A i b + z * A w b) := by
    induction z using MonoidAlgebra.induction_linear with
    | zero => exact fun A h => (zero A).symm ▸ h
    | add z z' hz hz' => exact step z z' hz hz'
    | single γ n =>
      have unit : ∀ ε : ℤˣ, ∀ A, IsSlid m₀ A →
          IsSlid m₀ (update A i fun b => A i b + MonoidAlgebra.single γ (ε : ℤ) * A w b) :=
        fun ε A h => h.add_unit hlr hls hmin hiw γ ε
      induction n using Int.induction_on with
      | zero =>
        rw [MonoidAlgebra.single_zero]
        exact fun A h => (zero A).symm ▸ h
      | succ n ih =>
        rw [MonoidAlgebra.single_add]
        exact step _ _ ih (unit 1)
      | pred n ih =>
        rw [sub_eq_add_neg, MonoidAlgebra.single_add]
        exact step _ _ ih (unit (-1))
  exact key A h

theorem IsSlid.add_sum
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v))
    (hmin : ∀ p ∈ f₀.criticalPoints, ∀ l, p ∈ ξ₀.criticalOfIndex l → q + 2 ≤ l)
    (h : IsSlid m₀ A) {i : Fin α} (a : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (S : Finset (Fin α)) (hS : i ∉ S) :
    IsSlid m₀ (update A i fun b => A i b + ∑ w ∈ S, a w * A w b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    exact (update_eq_self i A).symm ▸ h
  | insert w S hw ih =>
    rw [Finset.mem_insert, not_or] at hS
    have h' := (ih hS.2).add_mul hlr hls hmin hS.1 (a w)
    have e : (update A i fun b => A i b + ∑ w ∈ insert w S, a w * A w b) =
        update (update A i fun b => A i b + ∑ w ∈ S, a w * A w b) i fun b =>
          (update A i fun b => A i b + ∑ w ∈ S, a w * A w b) i b +
            a w * (update A i fun b => A i b + ∑ w ∈ S, a w * A w b) w b := by
      rw [update_idem]
      refine congrArg (update A i) (funext fun b => ?_)
      rw [update_self, update_of_ne (Ne.symm hS.1), Finset.sum_insert hw, add_assoc,
        add_comm (a w * A w b)]
    exact e ▸ h'

end Slide

theorem Marking.exists_cancel {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ q s α β x) (i : Fin α) (j : Fin β)
    (hone : ∃! y, m.sphere i y ∈ range (m.belt j)) {b₀ b₁ : ℝ} (hb₀ : 0 < b₀)
    (hp : b₀ < f (m.low j)) (hq : f (m.high i) < b₁) (hb₁ : b₁ < 1)
    (honly : ∀ r ∈ f.criticalPoints, f r ∈ Icc b₀ b₁ → r = m.low j ∨ r = m.high i) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField),
      g.criticalPoints = f.criticalPoints \ {m.low j, m.high i} ∧
      (∀ n, η.criticalOfIndex n = ξ.criticalOfIndex n \ {m.low j, m.high i}) ∧
      EqOn g.toFun f.toFun (f ⁻¹' Ioo b₀ b₁)ᶜ ∧
      EqOn (fun y => (η.toFun y : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
        (fun y => ξ.toFun y) (range c.side) := by
  have hlow : m.low j ∈ ξ.criticalOfIndex (q + 2) := m.range_low ▸ mem_range_self j
  have hhigh : m.high i ∈ ξ.criticalOfIndex (q + 2 + 1) := m.range_high ▸ mem_range_self i
  have key : ∀ d, d = k + 2 - (q + 2) → ∀ S : HandleSphere d → m.level.manifold,
      Manifold.IsSmoothEmbedding (𝓡 (d - 1)) (manifoldModel (k + 1)) ∞ S →
      range S = m.level.incl ⁻¹' ξ.rightHandSet (m.low j) →
      (∃! y, m.sphere i y ∈ range S) →
      Whitney.IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
        (EuclideanSpace ℝ (Fin (d - 1))) (manifoldModel (k + 1)) (m.sphere i) S →
      ∃ (g : c.MorseFunction) (η : g.GradientLikeField),
        g.criticalPoints = f.criticalPoints \ {m.low j, m.high i} ∧
        (∀ n, η.criticalOfIndex n = ξ.criticalOfIndex n \ {m.low j, m.high i}) ∧
        EqOn g.toFun f.toFun (f ⁻¹' Ioo b₀ b₁)ᶜ ∧
        EqOn (fun y => (η.toFun y : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
          (fun y => ξ.toFun y) (range c.side) := by
    rintro d rfl S hS hSr h₁ h₂
    obtain ⟨g, η, hg, hη, hgf, hηf⟩ := ξ.exists_cancel (l := q + 2) hlow hhigh m.level hb₀
      ⟨hp, m.apply_low_lt j⟩ ⟨m.lt_apply_high i, hq⟩ hb₁ honly S (m.sphere i) hS
      (m.isSmoothEmbedding_sphere i) hSr (m.range_sphere i) h₁ h₂
      (isCompact_range c.side_isSmoothEmbedding.contMDiff.continuous).isClosed.isOpen_compl
      (fun y hy => ξ.notMem_side_of_mem_trajectory hlow.1 hhigh.1 hy)
    exact ⟨g, η, hg, hη, hgf, fun y hy => hηf (not_not.2 hy)⟩
  have hd := m.dim_eq
  exact key (s + 4) (by omega) (m.belt j) (m.isSmoothEmbedding_belt j) (m.range_belt j) hone
    (m.isTransverse i j)

theorem disjoint_rightHandSet_leftHandSet_of_birth {f g : c.MorseFunction}
    {ξ : f.GradientLikeField} {η : g.GradientLikeField} {C : Set c.total}
    (hint : ∀ y ∈ C, (cobordismModel (k + 1)).IsInteriorPoint y) (heq : EqOn g f Cᶜ)
    (hηξ : ∀ y ∉ C, η.toFun y = ξ.toFun y) {Q r : c.total} (hQC : Q ∈ C)
    (hQg : Q ∈ g.criticalPoints) (hQf : Q ∉ f.criticalPoints) (hrg : r ∈ g.criticalPoints)
    (hr : η.rightHandSet r = ξ.rightHandSet r) (hrC : Disjoint (ξ.rightHandSet r) C) :
    Disjoint (η.rightHandSet r) (η.leftHandSet Q) := by
  refine disjoint_left.2 fun y hyr hyQ => ?_
  have hyg : g y ∈ Ioo (0 : ℝ) 1 :=
    ⟨(mem_Ioo_of_mem_criticalPoints hrg).1.trans_le (le_apply_of_mem_rightHandSet' η hyr),
      (apply_le_of_mem_leftHandSet' η hyQ).trans_lt (mem_Ioo_of_mem_criticalPoints hQg).2⟩
  have hout : ∀ t, flow η t y ∉ C := fun t => by
    have h := (flow_mem_rightHandSet_iff hyg hrg t).2 hyr
    rw [hr] at h
    exact disjoint_left.1 hrC h
  have hy : y ∉ C := by
    have h := hout 0
    rwa [flow_zero] at h
  have hyf : f y ∈ Ioo (0 : ℝ) 1 := heq hy ▸ hyg
  have hfield : ∀ t, field η (flow η t y) = field ξ (flow η t y) := fun t => by
    change speed (g (flow η t y)) • η.toFun (flow η t y) =
      speed (f (flow η t y)) • ξ.toFun (flow η t y)
    rw [show g (flow η t y) = f (flow η t y) from heq (hout t), hηξ _ (hout t)]
  have hflow : ∀ t, 0 ≤ t → flow ξ t y = flow η t y := by
    intro t ht
    have hderiv : ∀ τ ∈ Icc (0 : ℝ) t, HasMFDerivWithinAt 𝓘(ℝ) (cobordismModel (k + 1))
        (fun τ => flow η τ y) (Icc 0 t) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ) • field ξ (flow η τ y))) := by
      intro τ _
      rw [one_smul, ← hfield]
      exact (isMIntegralCurve_flow η y τ).hasMFDerivWithinAt
    have h := flow_eq_of_isMIntegralCurveOn_smul ξ (α := fun τ => flow η τ y)
      (h := fun _ => 1) continuous_const ht hderiv
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, flow_zero] at h
    exact h.symm
  have hlim : Tendsto (fun t => flow ξ t y) atTop (𝓝 Q) :=
    ((mem_leftHandSet_iff η hyg hQg).1 hyQ).congr' <|
      (eventually_ge_atTop 0).mono fun t ht => (hflow t ht).symm
  rcases tendsto_criticalPoint_or_tendsto_one ξ hyf with ⟨p, hp, h⟩ | h
  · exact hQf (tendsto_nhds_unique h hlim ▸ hp)
  have hQ : f Q = 1 :=
    tendsto_nhds_unique ((f.contMDiff.continuous.tendsto Q).comp hlim) h
  refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint Q hQC) ?_
  change Q ∈ (cobordismModel (k + 1)).boundary c.total
  rw [c.boundary_total]
  exact Or.inr ((f.eq_one_iff Q).1 hQ)

theorem exists_eliminate_high_step [ConnectedSpace c.total] {r s : ℕ} (hs : r + s + 4 = k)
    (hπ : ∀ x : V, Bijective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.contMDiff.continuous⟩ x))
    {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E] {π : Type u} [Group π]
    [MulAction π E] [ContinuousConstSMul π E] (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π)
    {f : c.MorseFunction} (ξ : f.GradientLikeField) (hξ : ξ.IsOrdered)
    (htop : ξ.criticalOfIndex (k + 2) = ∅) (hlow : ∀ l < r + 2, ξ.criticalOfIndex l = ∅)
    (hH : Subsingleton (Relative.Homology ℤ (p ⁻¹' range c.lower) (r + 2)))
    {z : c.total} (hz : z ∈ ξ.criticalOfIndex (r + 2)) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField), η.IsOrdered ∧
      (η.criticalOfIndex (r + 2)).ncard < (ξ.criticalOfIndex (r + 2)).ncard ∧
      (∀ l, l ≠ r + 4 → η.criticalOfIndex l ⊆ ξ.criticalOfIndex l) ∧
      ∀ᶠ y in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g y = f y := by
  classical
  obtain ⟨f₁, ξ₁, -, -, hi₁, hn₁, ho₁, hb₁⟩ := ξ.exists_nice hξ
  have h0 : ξ₁.criticalOfIndex 0 = ∅ := (hi₁ 0).trans (hlow 0 (by omega))
  have htop₁ : ξ₁.criticalOfIndex (k + 2) = ∅ := (hi₁ _).trans htop
  obtain ⟨ha, hreg, x₀, Z, hx₀, hint, hZ, hx₀Z, hhand⟩ :=
    ξ₁.exists_birth_data hn₁ h0 htop₁ (j := r + 3) (by omega)
  obtain ⟨g₂, η₂, P, Q, C, hC, hCint, -, hQC, heq₂, hηξ₂, hc₂, hPf, hQf, -, -, hi₂, hold, ho₂,
      -⟩ := HandleSlide.exists_birth (p := r + 3) (m := s + 2) (by omega) (by omega) f₁ ξ₁ ha hreg x₀ hx₀
    hint Z hZ hx₀Z hhand
  have hQg : Q ∈ g₂.criticalPoints := by
    rw [hc₂]
    exact Or.inr (Or.inr rfl)
  have hb₂ : ∀ᶠ y in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g₂ y = f₁ y := by
    have h : Cᶜ ∈ 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total) :=
      hC.isOpen_compl.mem_nhdsSet.2 fun y hy h =>
        (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hCint y h) hy
    filter_upwards [h] with y hy using heq₂ hy
  have hz₁ : z ∈ ξ₁.criticalOfIndex (r + 2) := (hi₁ _).symm ▸ hz
  have hQfree : ∀ p' ∈ ξ₁.criticalOfIndex (r + 2),
      Disjoint (η₂.rightHandSet p') (η₂.leftHandSet Q) := fun p' hp' => by
    obtain ⟨-, -, hr, -, hrC⟩ := hold p' hp'.1
    exact disjoint_rightHandSet_leftHandSet_of_birth hCint heq₂ hηξ₂ hQC hQg hQf
      (hc₂ ▸ Or.inl hp'.1) hr hrC
  obtain ⟨f₃, ξ₃, hc₃, ht₃, hi₃, hn₃, -, hb₃⟩ := η₂.exists_nice (ho₂ ho₁)
  have hlow₃ : ∀ l < r + 2, ξ₃.criticalOfIndex l = ∅ := by
    intro l hl
    refine eq_empty_of_forall_notMem fun y hy => ?_
    rw [hi₃, hi₂] at hy
    rcases hy with hy | ⟨-, h⟩ | ⟨-, h⟩
    · rw [hi₁, hlow l hl] at hy
      exact hy
    all_goals omega
  have hidx₃ : ∀ y, y ∈ ξ₃.criticalOfIndex (r + 2) ↔ y ∈ ξ₁.criticalOfIndex (r + 2) := by
    intro y
    rw [hi₃, hi₂]
    refine ⟨fun h => ?_, Or.inl⟩
    rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    all_goals omega
  have hQ₃ : Q ∈ ξ₃.criticalOfIndex (r + 3) := by
    rw [hi₃, hi₂]
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hz₃ : z ∈ ξ₃.criticalOfIndex (r + 2) := (hidx₃ z).2 hz₁
  obtain ⟨x⟩ : Nonempty c.total := inferInstance
  obtain ⟨α, β, ζ₄, m₄, hi₄, hv₄, hzero⟩ := exists_marking_of_nice ξ₃ hn₃ hs x (fun y => y = Q)
    fun y _ hy p' hp' => by
      subst hy
      rw [rightHandSet_congr ht₃, leftHandSet_congr ht₃]
      exact hQfree p' ((hidx₃ p').1 hp')
  have hn₄ : ζ₄.IsNice := fun n y hy => hn₃ n y (hi₄ n ▸ hy)
  obtain ⟨i₀, hi₀⟩ : Q ∈ range m₄.high := by
    rw [m₄.range_high, hi₄]
    exact hQ₃
  obtain ⟨j₀, hj₀⟩ : z ∈ range m₄.low := by
    rw [m₄.range_low, hi₄]
    exact hz₃
  have hlow₄ : ∀ l < r + 2, ζ₄.criticalOfIndex l = ∅ := fun l hl => (hi₄ l).trans (hlow₃ l hl)
  obtain ⟨N, hN⟩ := m₄.exists_leftInverse hn₄.isOrdered hlow₄ p hp hH
  have : PathConnectedSpace V :=
    pathConnectedSpace_lower_of_nice hn₄ (fun l hl => hlow₄ l (by omega)) p hp
  have hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ := by
    intro v γ hγ
    have h := (injective_iff_map_eq_one _).1 (hπ v).1
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hγ))
    exact Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath h)
  have hmin : ∀ y ∈ f₃.criticalPoints, ∀ l, y ∈ ζ₄.criticalOfIndex l → r + 2 ≤ l := by
    intro y _ l hy
    refine not_lt.1 fun h => ?_
    rw [hlow₄ l h] at hy
    exact hy
  have hindex : ∀ y ∈ f₃.criticalPoints, ∃ n, y ∈ ζ₄.criticalOfIndex n := fun y hy =>
    ⟨ζ₄.index y hy, hy, rfl⟩
  have hsep₄ : ∀ y ∈ f₃.criticalPoints, f₃ y < m₄.value ↔ y ∈ ζ₄.criticalOfIndex (r + 2) := by
    intro y hy
    obtain ⟨n, hn⟩ := hindex y hy
    have hrn := hmin y hy n hn
    rw [hv₄, hn₄ n y hn]
    constructor
    · intro h
      rcases hrn.eq_or_lt with e | e
      · exact e ▸ hn
      refine absurd h (not_lt.2 ((niceLevel_lt_niceValue (r + 3)).le.trans ?_))
      unfold niceValue
      gcongr
      omega
    · intro h
      obtain ⟨_, e⟩ := hn
      obtain ⟨_, e'⟩ := h
      rw [show n = r + 2 from e.symm.trans e']
      exact niceValue_lt_niceLevel _
  have hreg₄ : ∀ y ∈ f₃.criticalPoints, f₃ y ≠ m₄.value := fun y hy =>
    hv₄ ▸ hn₃.ne_niceLevel hy _
  have start : IsSlid m₄ fun a b => m₄.entry a b :=
    ⟨f₃, ζ₄, m₄, rfl, Eventually.of_forall fun _ => rfl, fun _ => rfl, hn₄.isOrdered, rfl, rfl,
      hsep₄, hreg₄, fun _ _ => rfl⟩
  have hslid := start.add_sum hlr (fun v => (hπ v).2) hmin (N j₀) (Finset.univ.erase i₀)
    (Finset.notMem_erase _ _)
  obtain ⟨g₅, η₅, m₅, -, hb₅, hi₅, ho₅, hl₅, hh₅, hsep₅, hreg₅, hA₅⟩ := hslid
  have hrow₅ : ∀ b, m₅.entry i₀ b = if b = j₀ then 1 else 0 := by
    intro b
    rw [hA₅, update_self, hzero i₀ hi₀, zero_add,
      Finset.sum_erase (f := fun w => N j₀ w * m₄.entry w b) (a := i₀) _
        (by rw [hzero i₀ hi₀, mul_zero])]
    change (N * Matrix.of m₄.entry) j₀ b = _
    rw [hN, Matrix.one_apply]
    exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
  obtain ⟨f₆, ξ₆, hc₆, ht₆, hi₆, hn₆, -, hb₆⟩ := η₅.exists_nice ho₅
  set v := niceLevel k (r + 3) with hv
  have hv0 : niceValue k (r + 2) < v := niceValue_lt_niceLevel (r + 2)
  have hv1 : v < niceValue k (r + 3) := niceLevel_lt_niceValue (r + 3)
  have htop₃ : niceValue k (r + 3) < niceLevel k (r + 4) := niceValue_lt_niceLevel (r + 3)
  have hle₄ : niceLevel k (r + 4) ≤ 1 := niceLevel_le_one (by omega)
  have hpos : 0 < niceValue k (r + 2) := by
    unfold niceValue
    positivity
  have hvI : v ∈ Ioo (0 : ℝ) 1 := ⟨hpos.trans hv0, hv1.trans (htop₃.trans_le hle₄)⟩
  have hmono : ∀ {a b : ℕ}, a ≤ b → niceValue k a ≤ niceValue k b := fun h => by
    unfold niceValue
    gcongr
  have hlow₅ : ∀ l < r + 2, η₅.criticalOfIndex l = ∅ := fun l hl => (hi₅ l).trans (hlow₄ l hl)
  have hlow₆ : ∀ l < r + 2, ξ₆.criticalOfIndex l = ∅ := fun l hl => (hi₆ l).trans (hlow₅ l hl)
  have hmin₆ : ∀ y n, y ∈ ξ₆.criticalOfIndex n → r + 2 ≤ n := fun y n hy => by
    refine not_lt.1 fun h => ?_
    rw [hlow₆ n h] at hy
    exact hy
  have : Nonempty m₅.level.manifold := ⟨m₅.sphere i₀ m₅.spherePoint⟩
  have hsep₆ : ∀ y ∈ g₅.criticalPoints,
      g₅ y < m₅.value ∧ f₆ y < v ∨ m₅.value < g₅ y ∧ v < f₆ y := by
    intro y hy
    have hy₆ : y ∈ f₆.criticalPoints := hc₆ ▸ hy
    have hn : y ∈ ξ₆.criticalOfIndex (ξ₆.index y hy₆) := ⟨hy₆, rfl⟩
    have hval := hn₆ _ y hn
    rcases (hmin₆ y _ hn).eq_or_lt with e | e
    · rw [← e] at hn hval
      exact Or.inl ⟨(hsep₅ y hy).2 (hi₆ (r + 2) ▸ hn), hval ▸ hv0⟩
    refine Or.inr ⟨lt_of_le_of_ne (not_lt.1 fun h => ?_) (hreg₅ y hy).symm,
      hv1.trans_le (hval ▸ hmono e)⟩
    have h2 := (hsep₅ y hy).1 h
    rw [← hi₆] at h2
    obtain ⟨_, h3⟩ := h2
    exact e.ne' h3
  obtain ⟨m₆, hv₆, hl₆, hh₆, he₆, -⟩ :=
    HandleSlide.exists_marking_transport m₅ ht₆ hi₆ hvI hsep₆
  have hrow₆ : ∀ b, m₆.entry i₀ b = if b = j₀ then 1 else 0 := fun b =>
    (he₆ i₀ b).trans (hrow₅ b)
  set b₁ := niceLevel k 1 with hb₁def
  have hb0 : 0 < b₁ := (niceLevel_nonneg (k := k) 0).trans_lt (niceLevel_strictMono (by omega))
  have hba : b₁ < m₆.value := hv₆ ▸ niceLevel_strictMono (show 1 < r + 3 by omega)
  have hlow2 : ∀ l < 2, ξ₆.criticalOfIndex l = ∅ := fun l hl => hlow₆ l (by omega)
  have hbc : ∀ y ∈ f₆.criticalPoints, b₁ < f₆ y := niceLevel_one_lt ξ₆ hn₆ hlow2
  have hbase : IsGoodLevel ξ₆ b₁ b₁ :=
    isGoodLevel_base ξ₆ hπ hb0 (hba.trans m₆.value_lt_one) hbc
  have hgood : IsGoodLevel ξ₆ b₁ m₆.value :=
    hv₆ ▸ isGoodLevel_nice ξ₆ hn₆ hlow2 hbase (n := r + 2) (by omega) (by omega) (by omega)
  have hreg₆ : IsRegularLevel f₆ m₆.value := fun y hy => hv₆ ▸ hn₆.ne_niceLevel hy _
  have hbelow : ∀ y ∈ f₆.criticalPoints, f₆ y < m₆.value → ∃ j, m₆.low j = y := by
    intro y hy h
    have hn : y ∈ ξ₆.criticalOfIndex (ξ₆.index y hy) := ⟨hy, rfl⟩
    rcases (hmin₆ y _ hn).eq_or_lt with e | e
    · rw [← e, ← m₆.range_low] at hn
      exact hn
    rw [hv₆, hn₆ _ y hn] at h
    exact absurd h (not_lt.2 (hv1.le.trans (hmono e)))
  have := m₆.pathConnectedSpace_of_good hreg₆ hgood
  obtain ⟨F, Φ, hF, hF0, hFs, hF1, -, htr, hone, -⟩ :=
    m₆.exists_isolate (m₆.injective_interiorInclusion_of_good hreg₆ hgood)
      (fun _ => m₆.injective_compl_belt_of_good hreg₆ hgood hb0 hba hbc hbelow) i₀ j₀ hrow₆
  set t : ℝ := (m₆.value + niceValue k (r + 3)) / 2 with ht
  have hat : m₆.value < t := by linarith
  have htv : t < niceValue k (r + 3) := by linarith
  have ht1 : t < 1 := htv.trans (htop₃.trans_le hle₄)
  have hcrit : ∀ y ∈ f₆.criticalPoints, f₆ y ∉ Icc m₆.value t := by
    intro y hy h
    have hn : y ∈ ξ₆.criticalOfIndex (ξ₆.index y hy) := ⟨hy, rfl⟩
    rw [hn₆ _ y hn, hv₆] at h
    rcases le_or_gt (ξ₆.index y hy) (r + 2) with e | e
    · exact absurd h.1 (not_le.2 ((hmono e).trans_lt hv0))
    · exact absurd h.2 (not_le.2 (htv.trans_le (hmono e)))
  obtain ⟨ζ₇, m₇, -, hi₇, hv₇, hl₇, hh₇, Ψ, hΨ, hS₇, hT₇, -⟩ :=
    m₆.exists_of_isotopy hat ht1 hcrit F hF hF0 hFs Φ hF1 htr
  have hzlow : m₇.low j₀ = z := by rw [hl₇, hl₆, hl₅, hj₀]
  have hQhigh : m₇.high i₀ = Q := by rw [hh₇, hh₆, hh₅, hi₀]
  have hz₇ : z ∈ ζ₇.criticalOfIndex (r + 2) := hzlow ▸ m₇.range_low ▸ mem_range_self j₀
  have hQ₇ : Q ∈ ζ₇.criticalOfIndex (r + 3) := hQhigh ▸ m₇.range_high ▸ mem_range_self i₀
  have hzQ : z ≠ Q := fun h => by
    obtain ⟨_, h₁⟩ := hz₇
    obtain ⟨_, h₂⟩ := hQ₇
    subst h
    exact absurd (h₁.symm.trans h₂) (by omega)
  set vz : ℝ := (niceValue k (r + 2) + v) / 2 with hvz
  set vQ : ℝ := (v + niceValue k (r + 3)) / 2 with hvQ
  set a' : c.total → ℝ := fun y => if y = z then vz else if y = Q then vQ else f₆ y with ha'
  have ha'z : a' z = vz := ite_eq_left rfl
  have ha'Q : a' Q = vQ := (ite_eq_right hzQ.symm).trans (ite_eq_left rfl)
  have hslab : ∀ y n, y ∈ ζ₇.criticalOfIndex n →
      niceLevel k n < a' y ∧ a' y < niceLevel k (n + 1) := by
    intro y n hy
    have hidx : ∀ m, y ∈ ζ₇.criticalOfIndex m → n = m := fun m hm => by
      obtain ⟨_, h₁⟩ := hy
      obtain ⟨_, h₂⟩ := hm
      exact h₁.symm.trans h₂
    rcases eq_or_ne y z with rfl | hyz
    · rw [ha'z, hidx _ hz₇]
      have h : niceLevel k (r + 2) < niceValue k (r + 2) := niceLevel_lt_niceValue _
      change niceLevel k (r + 2) < vz ∧ vz < v
      constructor <;> linarith
    rcases eq_or_ne y Q with rfl | hyQ
    · rw [ha'Q, hidx _ hQ₇]
      change v < vQ ∧ vQ < niceLevel k (r + 4)
      constructor <;> linarith
    have e : a' y = niceValue k n := by
      rw [show a' y = f₆ y from (ite_eq_right hyz).trans (ite_eq_right hyQ)]
      exact hn₆ n y (hi₇ n ▸ hy)
    exact e ▸ ⟨niceLevel_lt_niceValue n, niceValue_lt_niceLevel n⟩
  have hcrit₇ : ∀ y ∈ f₆.criticalPoints, ∃ n, y ∈ ζ₇.criticalOfIndex n ∧ n ≤ k + 2 :=
    fun y hy => ⟨ζ₇.index y hy, ⟨hy, rfl⟩, ζ₇.index_le y hy⟩
  have ha'I : ∀ y ∈ f₆.criticalPoints, a' y ∈ Ioo (0 : ℝ) 1 := by
    intro y hy
    obtain ⟨n, hn, hnk⟩ := hcrit₇ y hy
    obtain ⟨h₁, h₂⟩ := hslab y n hn
    exact ⟨(niceLevel_nonneg n).trans_lt h₁, h₂.trans_le (niceLevel_le_one (by omega))⟩
  have hn₇ : ζ₇.IsNice := fun n y hy => hn₆ n y (hi₇ n ▸ hy)
  have ha'mono : ∀ y ∈ f₆.criticalPoints, ∀ y' ∈ f₆.criticalPoints, y ≠ y' →
      (ζ₇.rightHandSet y ∩ ζ₇.leftHandSet y').Nonempty → a' y < a' y' := by
    intro y hy y' hy' hne htraj
    obtain ⟨n, hn, -⟩ := hcrit₇ y hy
    obtain ⟨n', hn', -⟩ := hcrit₇ y' hy'
    have h := hn₇.isOrdered n n' y y' hn hn' hne htraj
    exact ((hslab y n hn).2.trans_le (niceLevel_strictMono.monotone h)).trans
      (hslab y' n' hn').1
  obtain ⟨g₈, η₈, hc₈, ht₈, hi₈, hval₈, hb₈⟩ := ζ₇.exists_values_fixing a' ha'I ha'mono
  have : Nonempty m₇.level.manifold := ⟨m₇.sphere i₀ m₇.spherePoint⟩
  have hsep₈ : ∀ y ∈ f₆.criticalPoints,
      f₆ y < m₇.value ∧ g₈ y < v ∨ m₇.value < f₆ y ∧ v < g₈ y := by
    intro y hy
    have hn : y ∈ ζ₇.criticalOfIndex (ζ₇.index y hy) := ⟨hy, rfl⟩
    have hval := hn₇ _ y hn
    obtain ⟨h₁, h₂⟩ := hslab y _ hn
    rw [hv₇, hv₆, hval, hval₈ y hy]
    rcases le_or_gt (ζ₇.index y hy) (r + 2) with e | e
    · exact Or.inl ⟨(hmono e).trans_lt hv0,
        h₂.trans_le (niceLevel_strictMono.monotone (by omega))⟩
    · exact Or.inr ⟨hv1.trans_le (hmono e), (niceLevel_strictMono.monotone e).trans_lt h₁⟩
  obtain ⟨m₈, hv₈, hl₈, hh₈, -, Φ', hΦ', hS₈, hT₈⟩ :=
    HandleSlide.exists_marking_transport m₇ ht₈ hi₈ hvI hsep₈
  have hzlow₈ : m₈.low j₀ = z := by rw [hl₈, hzlow]
  have hQhigh₈ : m₈.high i₀ = Q := by rw [hh₈, hQhigh]
  have hone₈ : ∃! y, m₈.sphere i₀ y ∈ range (m₈.belt j₀) := by
    refine (existsUnique_congr fun y => ?_).1 hone
    rw [hS₈, hS₇, hT₈, hT₇, ← comp_assoc, range_comp]
    exact (Injective.mem_set_image (hΦ'.comp hΨ)).symm
  have hgz : g₈ z = vz := (hval₈ z (hc₈ ▸ (hi₈ (r + 2) ▸ hz₇ : z ∈ η₈.criticalOfIndex (r + 2)).1
    :)).trans ha'z
  have hgQ : g₈ Q = vQ := (hval₈ Q (hc₈ ▸ (hi₈ (r + 3) ▸ hQ₇ : Q ∈ η₈.criticalOfIndex (r + 3)).1
    :)).trans ha'Q
  set lo : ℝ := (niceValue k (r + 2) + vz) / 2 with hlo
  set up : ℝ := (vQ + niceValue k (r + 3)) / 2 with hup
  have hlo0 : 0 < lo := by linarith
  have hup1 : up < 1 := by linarith
  obtain ⟨g₉, η₉, -, hi₉, hgf, hηf⟩ := m₈.exists_cancel i₀ j₀ hone₈ (b₀ := lo) (b₁ := up) hlo0
    (by rw [hzlow₈, hgz]; linarith) (by rw [hQhigh₈, hgQ]; linarith) hup1 (fun y hy h => by
      rw [hzlow₈, hQhigh₈]
      by_contra hcon
      rw [not_or] at hcon
      have hy₆ : y ∈ f₆.criticalPoints := hc₈ ▸ hy
      have e : g₈ y = niceValue k (ζ₇.index y hy₆) := by
        rw [hval₈ y hy₆,
          show a' y = f₆ y from (ite_eq_right hcon.1).trans (ite_eq_right hcon.2)]
        exact hn₇ _ y ⟨hy₆, rfl⟩
      rw [e] at h
      rcases le_or_gt (ζ₇.index y hy₆) (r + 2) with e' | e'
      · have := hmono e'
        linarith [h.1]
      · have := hmono (show r + 3 ≤ ζ₇.index y hy₆ from e')
        linarith [h.2])
  obtain ⟨g', η', -, -, hi', hbd'⟩ :=
    Cancel.exists_agree_nhds_boundary η₈ η₉ hlo0 hup1 hgf hηf
  obtain ⟨η'', hi'', ho''⟩ := η'.exists_field_transverse_order
  have hfinal : ∀ n, η''.criticalOfIndex n = η₂.criticalOfIndex n \ {z, Q} := fun n => by
    rw [hi'', hi', hi₉, hzlow₈, hQhigh₈, hi₈, hi₇, hi₆, hi₅, hi₄, hi₃]
  have hsub : ∀ l, l ≠ r + 4 → η''.criticalOfIndex l ⊆ ξ.criticalOfIndex l := by
    intro l hl y hy
    rw [hfinal] at hy
    obtain ⟨hy, hn⟩ := hy
    rcases (hi₂ y l).1 hy with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact hi₁ l ▸ h
    · exact (hl h).elim
    · exact (hn (Or.inr h)).elim
  refine ⟨g', η'', ho'', ?_, hsub, ?_⟩
  · have hfin : (ξ.criticalOfIndex (r + 2)).Finite :=
      ξ.finite_criticalPoints.subset fun y hy => hy.1
    refine ncard_lt_ncard ⟨hsub _ (by omega), fun h => ?_⟩ hfin
    have h' := h hz
    rw [hfinal] at h'
    exact h'.2 (Or.inl rfl)
  · filter_upwards [hbd', hb₈, hb₆, hb₅, hb₃, hb₂, hb₁] with y h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans (h₆.trans h₇)))))

end Novikov.SmoothCobordism.Slide

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem exists_eliminate_high [ConnectedSpace c.total] (hk : 4 ≤ k)
    (hπ : ∀ x : V, Bijective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.contMDiff.continuous⟩ x))
    {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E] {π : Type u} [Group π]
    [MulAction π E] [ContinuousConstSMul π E] (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π)
    (ξ : f.GradientLikeField) (hξ : ξ.IsOrdered) (htop : ξ.criticalOfIndex (k + 2) = ∅)
    {q : ℕ} (hq₂ : 2 ≤ q) (hq : q ≤ k - 2) (hlow : ∀ l < q, ξ.criticalOfIndex l = ∅)
    (hH : Subsingleton (Relative.Homology ℤ (p ⁻¹' range c.lower) q)) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField), η.IsOrdered ∧
      (∀ l ≤ q, η.criticalOfIndex l = ∅) ∧
      (∀ l, l ≠ q + 2 → ξ.criticalOfIndex l = ∅ → η.criticalOfIndex l = ∅) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, r + s + 4 = k := ⟨k - r - 4, by omega⟩
  induction hn : (ξ.criticalOfIndex (r + 2)).ncard using Nat.strong_induction_on
    generalizing f with
  | _ n ih =>
    rcases eq_empty_or_nonempty (ξ.criticalOfIndex (r + 2)) with h | ⟨z, hz⟩
    · refine ⟨f, ξ, hξ, fun l hl => ?_, fun _ _ h => h, Eventually.of_forall fun _ => rfl⟩
      rcases hl.lt_or_eq with hl | rfl
      · exact hlow l hl
      · exact h
    obtain ⟨g, η, hη, hlt, hsub, hbd⟩ :=
      Slide.exists_eliminate_high_step hs hπ p hp ξ hξ htop hlow hH hz
    have hkeep : ∀ l, l ≠ r + 4 → ξ.criticalOfIndex l = ∅ → η.criticalOfIndex l = ∅ :=
      fun l hl h => subset_empty_iff.1 (h ▸ hsub l hl)
    obtain ⟨g', η', hη', h0, hkeep', hbd'⟩ := ih _ (hn ▸ hlt) η hη (hkeep _ (by omega) htop)
      (fun l hl => hkeep l (by omega) (hlow l hl)) rfl
    refine ⟨g', η', hη', h0, fun l hl h => hkeep' l hl (hkeep l hl h), ?_⟩
    filter_upwards [hbd', hbd] with x h₁ h₂ using h₁.trans h₂

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
