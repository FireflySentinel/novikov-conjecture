module

public import Novikov.SmoothStructure.Handle.TorusDomain
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Metric Filter Complex
open scoped Manifold ContDiff Real

namespace Novikov.HandleDomain

variable {k n q : ℕ} (h : k + n = q + 1)

def torusGood : Set (TorusDomain h) :=
  {p | ‖first (torusConstraint h) p‖ < 1 ∧
    (n = 0 ∨ ∃ i, -(Real.sqrt 2 / 2) < (second (torusConstraint h) p i).re)}

theorem isOpen_torusGood : IsOpen (torusGood h) := by
  refine (isOpen_lt (continuous_first (torusConstraint h)).norm continuous_const).inter ?_
  change IsOpen {p : TorusDomain h | n = 0 ∨
    ∃ i, -(Real.sqrt 2 / 2) < (second (torusConstraint h) p i).re}
  by_cases hn : n = 0
  · have e : {p : TorusDomain h | n = 0 ∨
        ∃ i, -(Real.sqrt 2 / 2) < (second (torusConstraint h) p i).re} = univ :=
      eq_univ_of_forall fun _ => Or.inl hn
    rw [e]
    exact isOpen_univ
  have e : {p : TorusDomain h | n = 0 ∨
      ∃ i, -(Real.sqrt 2 / 2) < (second (torusConstraint h) p i).re}
      = ⋃ i, {p | -(Real.sqrt 2 / 2) < (second (torusConstraint h) p i).re} := by
    ext p
    simp [hn]
  rw [e]
  exact isOpen_iUnion fun i => isOpen_lt continuous_const (continuous_re.comp
    ((continuous_apply i).comp (continuous_second (torusConstraint h))))

theorem re_angle_gt_iff (y : ℝ) :
    -(Real.sqrt 2 / 2) < (angle y).re ↔ |y - 8 * (round (y / 8) : ℝ)| < 3 := by
  set r := y - 8 * (round (y / 8) : ℝ) with hr
  have p := Real.pi_pos
  have r4 : |r| ≤ 4 := by
    have a := abs_sub_round (y / 8)
    have e : r = 8 * (y / 8 - (round (y / 8) : ℝ)) := by
      rw [hr]
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  have e : (angle y).re = Real.cos (|r| * (π / 4)) := by
    rw [angle, exp_ofReal_mul_I_re]
    have s : y * (π / 4) = r * (π / 4) + (round (y / 8) : ℤ) * (2 * π) := by
      rw [hr]
      ring
    rw [s, Real.cos_add_int_mul_two_pi, ← Real.cos_abs, abs_mul,
      abs_of_pos (by positivity : 0 < π / 4)]
  have c : -(Real.sqrt 2 / 2) = Real.cos (3 * π / 4) := by
    have a : 3 * π / 4 = π - π / 4 := by ring
    rw [a, Real.cos_pi_sub, Real.cos_pi_div_four]
  have m1 : |r| * (π / 4) ∈ Icc 0 π :=
    ⟨mul_nonneg (abs_nonneg _) (by positivity), by nlinarith⟩
  have m2 : 3 * π / 4 ∈ Icc 0 π := ⟨by positivity, by linarith⟩
  rw [e, c, Real.strictAntiOn_cos.lt_iff_gt m2 m1]
  constructor
  · intro a
    by_contra b
    nlinarith [not_lt.1 b]
  · intro a
    nlinarith

theorem mem_torusGood_cover {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)}
    (hz : ‖z.1‖ ≤ 2) :
    cover h z ∈ torusGood h ↔
      ‖z.1‖ < 2 ∧ (n = 0 ∨ ∃ i, |z.2 i - 8 * (round (z.2 i / 8) : ℝ)| < 3) := by
  have f : ‖first (torusConstraint h) (cover h z)‖ < 1 ↔ ‖z.1‖ < 2 := by
    rw [first_cover h hz, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    constructor <;> intro a <;> linarith
  refine and_congr f (or_congr Iff.rfl (exists_congr fun i => ?_))
  rw [second_cover]
  exact re_angle_gt_iff _

theorem exists_torus_map (α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (αs : ContDiff ℝ ∞ α)
    (αp : ∀ (y : EuclideanSpace ℝ (Fin n)) (v : Fin n → ℤ),
      α (y + WithLp.toLp 2 (fun i => 8 * (v i : ℝ))) = α y)
    (αi : ∀ y : EuclideanSpace ℝ (Fin n),
      (n = 0 ∨ ∃ i, |y i - 8 * (round (y i / 8) : ℝ)| < 3) → Injective (fderiv ℝ α y)) :
    ∃ β : TorusDomain h → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n), Continuous β ∧
      (∀ z, ‖z.1‖ ≤ 2 → β (cover h z) = (z.1, α z.2)) ∧
      ContMDiffOn (manifoldModel (q + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) ∞ β
        {p | ‖first (torusConstraint h) p‖ < 1} ∧
      (∀ p ∈ torusGood h, ∃ e : OpenPartialHomeomorph (TorusDomain h)
          (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)),
        p ∈ e.source ∧ e.source ⊆ torusGood h ∧ ⇑e = β ∧
          ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
            (manifoldModel (q + 1)) ∞ e.symm e.target) ∧
      IsCompact (range α) ∧
        ∀ p, (β p).1 = (2 : ℝ) • first (torusConstraint h) p ∧ (β p).2 ∈ range α := by
  set lift : TorusDomain h → EuclideanSpace ℝ (Fin n) := fun p =>
    WithLp.toLp 2 fun i => 4 / π * arg (second (torusConstraint h) p i) with hlift
  set β : TorusDomain h → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) := fun p =>
    ((2 : ℝ) • first (torusConstraint h) p, α (lift p)) with hβ
  have per : ∀ y y' : EuclideanSpace ℝ (Fin n), (∀ i, angle (y i) = angle (y' i)) →
      α y = α y' := by
    intro y y' e
    choose m hm using fun i => (angle_eq_iff _ _).1 (e i)
    have a : y = y' + WithLp.toLp 2 (fun i => 8 * (m i : ℝ)) := PiLp.ext fun i => hm i
    rw [a, αp]
  have ang : ∀ p i, angle (lift p i) = second (torusConstraint h) p i := by
    intro p i
    have c : 4 / π * arg (second (torusConstraint h) p i) * (π / 4)
        = arg (second (torusConstraint h) p i) := by
      field_simp
    change angle (4 / π * arg (second (torusConstraint h) p i)) = _
    rw [angle, c]
    have := norm_mul_exp_arg_mul_I (second (torusConstraint h) p i)
    rwa [norm_second h, ofReal_one, one_mul] at this
  have βc : ∀ z, ‖z.1‖ ≤ 2 → β (cover h z) = (z.1, α z.2) := by
    intro z hz
    refine Prod.ext ?_ (per _ _ fun i => ?_)
    · change (2 : ℝ) • first (torusConstraint h) (cover h z) = z.1
      rw [first_cover h hz, smul_inv_smul₀ two_ne_zero]
    · rw [ang, second_cover]
  have sheetEq : ∀ s p, β p = ((sheet h s p).1, α (sheet h s p).2) := by
    intro s p
    refine Prod.ext rfl (per _ _ fun i => ?_)
    rw [ang]
    change _ = angle (s i + 4 / π * arg (second (torusConstraint h) p i * (angle (s i))⁻¹))
    set w := second (torusConstraint h) p i * (angle (s i))⁻¹ with hw
    have n1 : ‖w‖ = 1 := by
      rw [hw, norm_mul, norm_inv, norm_second h, angle, norm_exp_ofReal_mul_I, inv_one, mul_one]
    have e : angle (4 / π * arg w) = w := by
      have c : 4 / π * arg w * (π / 4) = arg w := by
        field_simp
      rw [angle, c]
      have := norm_mul_exp_arg_mul_I w
      rwa [n1, ofReal_one, one_mul] at this
    rw [angle_add, e, hw]
    have a0 : angle (s i) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have slit : ∀ p i,
      second (torusConstraint h) p i * (angle (lift p i))⁻¹ ∈ slitPlane := by
    intro p i
    have a0 : angle (lift p i) ≠ 0 := Complex.exp_ne_zero _
    rw [← ang p i, mul_inv_cancel₀ a0]
    exact one_mem_slitPlane
  have cont : Continuous β := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    set O : Set (TorusDomain h) :=
      {v | ∀ i, second (torusConstraint h) v i * (angle (lift p i))⁻¹ ∈ slitPlane} with hO
    have Oo : IsOpen O := by
      have e : O = ⋂ i,
          {v | second (torusConstraint h) v i * (angle (lift p i))⁻¹ ∈ slitPlane} := by
        ext v
        simp [hO]
      rw [e]
      exact isOpen_iInter_of_finite fun i => isOpen_slitPlane.preimage
        (((continuous_apply i).comp (continuous_second (torusConstraint h))).mul continuous_const)
    have c : ContinuousOn (fun v => (sheet h (lift p) v).2) O := by
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn
        (continuousOn_pi.2 fun i => continuousOn_const.add (continuousOn_const.mul ?_))
      have m : Continuous fun v : TorusDomain h =>
          second (torusConstraint h) v i * (angle (lift p i))⁻¹ :=
        ((continuous_apply i).comp (continuous_second (torusConstraint h))).mul continuous_const
      intro v hv
      exact ((continuousAt_arg (hv i)).comp (f := fun v : TorusDomain h =>
        second (torusConstraint h) v i * (angle (lift p i))⁻¹) m.continuousAt).continuousWithinAt
    have c' : ContinuousOn β O := by
      have d : ContinuousOn
          (fun v => ((sheet h (lift p) v).1, α (sheet h (lift p) v).2)) O :=
        (((continuous_first (torusConstraint h)).const_smul (2 : ℝ)).continuousOn).prodMk
          (αs.continuous.comp_continuousOn c)
      exact d.congr fun v _ => sheetEq _ v
    exact c'.continuousAt (Oo.mem_nhds (slit p))
  have smooth : ContMDiffOn (manifoldModel (q + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) ∞ β
      {p | ‖first (torusConstraint h) p‖ < 1} := by
    intro p hp
    have m : p ∈ sheetDomain h (lift p) := ⟨hp, slit p⟩
    have a := (contMDiffOn_sheet h (lift p)).contMDiffAt ((isOpen_sheetDomain h _).mem_nhds m)
    have g : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) =>
        (z.1, α z.2) := contDiff_fst.prodMk (αs.comp contDiff_snd)
    refine ((g.contMDiff.contMDiffAt).comp p a |>.congr_of_eventuallyEq ?_).contMDiffWithinAt
    exact Eventually.of_forall fun v => sheetEq _ v
  have inv : ∀ p ∈ torusGood h, ∃ e : OpenPartialHomeomorph (TorusDomain h)
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)),
      p ∈ e.source ∧ e.source ⊆ torusGood h ∧ ⇑e = β ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
          (manifoldModel (q + 1)) ∞ e.symm e.target := by
    intro p hp
    set z0 := sheet h (lift p) p with hz0
    have m : p ∈ sheetDomain h (lift p) := ⟨hp.1, slit p⟩
    obtain ⟨z2, zc⟩ := cover_sheet h (lift p) m
    set γ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) := fun z => (z.1, α z.2) with hγ
    have γs : ContDiff ℝ ∞ γ := contDiff_fst.prodMk (αs.comp contDiff_snd)
    have z0g := (mem_torusGood_cover h z2.le).1 (zc.symm ▸ hp)
    have dγ : ∀ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n),
        fderiv ℝ γ z = (ContinuousLinearMap.fst ℝ _ _).prod
          ((fderiv ℝ α z.2).comp (ContinuousLinearMap.snd ℝ _ _)) := by
      intro z
      have a : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) => α z.2)
          ((fderiv ℝ α z.2).comp (ContinuousLinearMap.snd ℝ _ _)) z :=
        (αs.differentiable (by simp) z.2).hasFDerivAt.comp z
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k))
            (EuclideanSpace ℝ (Fin n))).hasFDerivAt
      exact ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k))
        (EuclideanSpace ℝ (Fin n))).hasFDerivAt.prodMk a).fderiv
    have equiv : ∀ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n),
        Injective (fderiv ℝ α z.2) →
        ∃ L : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
          (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)),
          HasFDerivAt γ (L : _ →L[ℝ] _) z := by
      intro z hz
      have i : Injective (fderiv ℝ γ z) := by
        rw [dγ]
        intro a b e
        have e1 : a.1 = b.1 := (Prod.ext_iff.1 e).1
        have e2 : fderiv ℝ α z.2 a.2 = fderiv ℝ α z.2 b.2 := (Prod.ext_iff.1 e).2
        exact Prod.ext e1 (hz e2)
      refine ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ γ z).toLinearMap i).toContinuousLinearEquiv,
        ?_⟩
      have d := (γs.differentiable (by simp) z).hasFDerivAt
      exact d
    set D : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) :=
      {z | Injective (fderiv ℝ α z.2)} with hD
    have Do : IsOpen D := by
      have c : Continuous fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) =>
          fderiv ℝ α z.2 := (αs.continuous_fderiv (by simp)).comp continuous_snd
      exact ContinuousLinearMap.isOpen_injective.preimage c
    have z0D : z0 ∈ D := αi _ z0g.2
    obtain ⟨L, hL⟩ := equiv z0 z0D
    set e1 := (γs.contDiffAt (x := z0)).toOpenPartialHomeomorph γ hL (by simp) with he1
    set e2 := e1.restrOpen D Do with he2
    have e2c : ⇑e2 = γ := by
      rw [he2]
      rfl
    have z0s : z0 ∈ e2.source :=
      ⟨(γs.contDiffAt (x := z0)).mem_toOpenPartialHomeomorph_source hL (by simp), z0D⟩
    have e2i : ContDiffOn ℝ ∞ e2.symm e2.target := by
      intro w hw
      have s : e2.symm w ∈ e2.source := e2.map_target hw
      obtain ⟨L', hL'⟩ := equiv _ s.2
      refine (e2.contDiffAt_symm hw (f₀' := L') ?_ ?_).contDiffWithinAt
      · rw [e2c]
        exact hL'
      · rw [e2c]
        exact γs.contDiffAt
    obtain ⟨ec, zs, ecc, esub, ecs⟩ := exists_local_cover h z0 z2
    have pt : p ∈ ec.target := by
      have := ec.map_source zs
      rwa [ecc, zc] at this
    have back : ec.symm p = z0 := by
      rw [← zc, ← ecc]
      exact ec.left_inv zs
    have key : ∀ v ∈ ec.target, v = cover h (ec.symm v) ∧ ‖(ec.symm v).1‖ < 2 := by
      intro v hv
      refine ⟨?_, esub (ec.map_target hv)⟩
      have := ec.right_inv hv
      rw [ecc] at this
      exact this.symm
    have βγ : ∀ v ∈ ec.target, β v = γ (ec.symm v) := by
      intro v hv
      have a := βc _ (key v hv).2.le
      rwa [← (key v hv).1] at a
    set e3 := ec.symm.trans e2 with he3
    set e4 := e3.restrOpen (torusGood h) (isOpen_torusGood h) with he4
    have src : e4.source ⊆ ec.target := fun v hv => hv.1.1
    refine ⟨{ toFun := β
              invFun := e4.symm
              source := e4.source
              target := e4.target
              map_source' := fun v hv => by
                have a : β v = e4 v := by
                  rw [βγ v (src hv), ← e2c]
                  rfl
                rw [a]
                exact e4.map_source hv
              map_target' := fun w hw => e4.map_target hw
              left_inv' := fun v hv => by
                have a : β v = e4 v := by
                  rw [βγ v (src hv), ← e2c]
                  rfl
                rw [a]
                exact e4.left_inv hv
              right_inv' := fun w hw => by
                have a : β (e4.symm w) = e4 (e4.symm w) := by
                  rw [βγ _ (src (e4.map_target hw)), ← e2c]
                  rfl
                rw [a]
                exact e4.right_inv hw
              open_source := e4.open_source
              open_target := e4.open_target
              continuousOn_toFun := cont.continuousOn
              continuousOn_invFun := e4.continuousOn_symm }, ?_, fun v hv => hv.2, rfl, ?_⟩
    · refine ⟨⟨pt, ?_⟩, hp⟩
      change ec.symm p ∈ e2.source
      rw [back]
      exact z0s
    · change ContMDiffOn _ _ ∞ (fun w => ec (e2.symm w)) e4.target
      have a : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
          (manifoldModel (q + 1)) ∞ (cover h) {z | ‖z.1‖ < 2} := contMDiff_cover_on h
      rw [ecc]
      refine a.comp (e2i.contMDiffOn.mono fun w hw => hw.1.1) fun w hw => ?_
      exact esub hw.1.2
  refine ⟨β, cont, βc, smooth, inv, ?_⟩
  have cpt : IsCompact (range α) := by
    have c : IsCompact (WithLp.toLp 2 '' (univ.pi fun _ : Fin n => Icc (-4 : ℝ) 4)) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
    have e : range α = α '' (WithLp.toLp 2 '' (univ.pi fun _ : Fin n => Icc (-4 : ℝ) 4)) := by
      refine (image_subset_range α _).antisymm' ?_
      rintro _ ⟨y, rfl⟩
      set y' : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i => y i - 8 * (round (y i / 8) : ℝ) with hy'
      have e : α y = α y' := by
        refine per _ _ fun i => (angle_eq_iff _ _).2 ⟨round (y i / 8), ?_⟩
        change y i = y i - 8 * (round (y i / 8) : ℝ) + 8 * (round (y i / 8) : ℝ)
        ring
      rw [e]
      refine ⟨y', ⟨fun i => y i - 8 * (round (y i / 8) : ℝ), fun i _ => ?_, rfl⟩, rfl⟩
      have a := abs_sub_round (y i / 8)
      have b : y i - 8 * (round (y i / 8) : ℝ) = 8 * (y i / 8 - (round (y i / 8) : ℝ)) := by ring
      change y i - 8 * (round (y i / 8) : ℝ) ∈ Icc (-4 : ℝ) 4
      rw [b]
      rw [abs_le] at a
      constructor <;> linarith [a.1, a.2]
    rw [e]
    exact c.image αs.continuous
  exact ⟨cpt, fun p => ⟨rfl, mem_range_self _⟩⟩

end Novikov.HandleDomain
