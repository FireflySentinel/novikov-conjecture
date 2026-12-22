module

public import Novikov.WallSurgery.Tori.Normal.SphereTorsionBasic

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval Matrix Novikov.PontryaginDef Novikov.HomotopySphere
open scoped Topology Topology.Homotopy

namespace Novikov.WallSurgery.Tori

theorem cube_norm_eq_one_iff {N : ℕ} {t : Fin N → I} :
    ‖fun i => 2 * (t i : ℝ) - 1‖ = 1 ↔ t ∈ Cube.boundary (Fin N) := by
  have le : ∀ i, ‖2 * (t i : ℝ) - 1‖ ≤ 1 := fun i => by
    have h0 := (t i).2.1
    have h1 := (t i).2.2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  constructor
  · intro h
    by_contra c
    have lt : ‖fun i => 2 * (t i : ℝ) - 1‖ < 1 := by
      refine (pi_norm_lt_iff one_pos).2 fun i => ?_
      have h0 : (0 : ℝ) < t i := lt_of_le_of_ne (t i).2.1 fun e =>
        c ⟨i, Or.inl (Subtype.ext e.symm)⟩
      have h1 : (t i : ℝ) < 1 := lt_of_le_of_ne (t i).2.2 fun e => c ⟨i, Or.inr (Subtype.ext e)⟩
      rw [Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    exact lt.ne h
  · rintro ⟨i, hi⟩
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 le) ?_
    have e : ‖2 * (t i : ℝ) - 1‖ = 1 := by
      rcases hi with h | h <;> rw [h] <;> norm_num
    calc (1 : ℝ) = ‖2 * (t i : ℝ) - 1‖ := e.symm
      _ ≤ _ := norm_le_pi_norm (fun i => 2 * (t i : ℝ) - 1) i

theorem loopClass_eq_one_of_free_null {s : ℕ} {Y : Type} [TopologicalSpace Y] {y z : Y}
    (p : Ω^ (Fin (s + 1)) Y y) (H : C(I × (Fin (s + 1) → I), Y)) (γ : C(I, Y))
    (h0 : ∀ t, H (0, t) = p t) (h1 : ∀ t, H (1, t) = z)
    (hb : ∀ τ, ∀ t ∈ Cube.boundary (Fin (s + 1)), H (τ, t) = γ τ) : loopClass p = 1 := by
  have corner : (0 : Fin (s + 1) → I) ∈ Cube.boundary (Fin (s + 1)) := ⟨0, Or.inl rfl⟩
  have γ0 : γ 0 = y := by
    rw [← hb 0 0 corner, h0]
    exact p.2 0 corner
  have γ1 : γ 1 = z := by rw [← hb 1 0 corner, h1]
  let ρ : (Fin (s + 1) → I) → ℝ := fun t => ‖fun i => 2 * (t i : ℝ) - 1‖
  have ρc : Continuous ρ := (continuous_pi fun i =>
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
      continuous_const).norm
  have ρ1 : ∀ t, ρ t ≤ 1 := fun t => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    have a := (t i).2.1
    have b := (t i).2.2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have den : ∀ τ : I, (0 : ℝ) < 1 - τ / 2 := fun τ => by linarith [τ.2.2]
  let u : I × (Fin (s + 1) → I) → (Fin (s + 1) → I) := fun w i =>
    projIcc 0 1 zero_le_one (1 / 2 + ((w.2 i : ℝ) - 1 / 2) / (1 - w.1 / 2))
  have uc : Continuous u := continuous_pi fun i => continuous_projIcc.comp
    (continuous_const.add (Continuous.div
      ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).sub
        continuous_const)
      (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2))
      fun w => (den w.1).ne'))
  have edge : ∀ (τ : I) t, ρ t = 1 - (τ : ℝ) / 2 → u (τ, t) ∈ Cube.boundary (Fin (s + 1)) := by
    intro τ t e
    have d := den τ
    have big : ∃ i, ‖2 * (t i : ℝ) - 1‖ = 1 - τ / 2 := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        fun i => ‖2 * (t i : ℝ) - 1‖₊
      exact ⟨i, by
        rw [← e]
        change _ = ((Finset.univ.sup fun i => ‖2 * (t i : ℝ) - 1‖₊ : NNReal) : ℝ)
        rw [hi, coe_nnnorm]⟩
    obtain ⟨i, hi⟩ := big
    refine ⟨i, ?_⟩
    rw [Real.norm_eq_abs] at hi
    rcases (abs_eq d.le).1 hi with h | h
    · refine Or.inr ?_
      change projIcc 0 1 zero_le_one (1 / 2 + ((t i : ℝ) - 1 / 2) / (1 - τ / 2)) = 1
      have v : (1 / 2 + ((t i : ℝ) - 1 / 2) / (1 - τ / 2)) = 1 := by
        have a : (t i : ℝ) - 1 / 2 = (1 - τ / 2) / 2 := by linarith
        rw [a, div_div_cancel_left' d.ne']
        norm_num
      rw [v]
      exact projIcc_right _
    · refine Or.inl ?_
      change projIcc 0 1 zero_le_one (1 / 2 + ((t i : ℝ) - 1 / 2) / (1 - τ / 2)) = 0
      have v : (1 / 2 + ((t i : ℝ) - 1 / 2) / (1 - τ / 2)) = 0 := by
        have a : (t i : ℝ) - 1 / 2 = -((1 - τ / 2) / 2) := by linarith
        rw [a, neg_div, div_div_cancel_left' d.ne']
        norm_num
      rw [v]
      exact projIcc_left _
  let L : I × (Fin (s + 1) → I) → Y := fun w =>
    if ρ w.2 ≤ 1 - (w.1 : ℝ) / 2 then H (w.1, u w) else γ (projIcc 0 1 zero_le_one (2 * (1 - ρ w.2)))
  have Lc : Continuous L := by
    refine continuous_if_le (ρc.comp continuous_snd)
      (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2))
      (H.continuous.comp (continuous_fst.prodMk uc)).continuousOn
      (γ.continuous.comp (continuous_projIcc.comp (continuous_const.mul
        (continuous_const.sub (ρc.comp continuous_snd))))).continuousOn ?_
    intro w e
    rw [hb w.1 _ (edge w.1 w.2 e)]
    have v : 2 * (1 - ρ w.2) = w.1 := by linarith
    rw [v, projIcc_val]
  have L0 : ∀ t, L (0, t) = p t := by
    intro t
    have c : ρ t ≤ 1 - ((0 : I) : ℝ) / 2 := by
      rw [Icc.coe_zero, zero_div, sub_zero]
      exact ρ1 t
    have e : u (0, t) = t := funext fun i => by
      change projIcc 0 1 zero_le_one (1 / 2 + ((t i : ℝ) - 1 / 2) / (1 - ((0 : I) : ℝ) / 2)) = t i
      rw [Icc.coe_zero, zero_div, sub_zero, div_one, add_sub_cancel, projIcc_val]
    exact (ite_eq_left c).trans (by rw [e, h0])
  have Lb : ∀ τ, ∀ t ∈ Cube.boundary (Fin (s + 1)), L (τ, t) = y := by
    intro τ t ht
    have r : ρ t = 1 := cube_norm_eq_one_iff.2 ht
    change (if ρ t ≤ 1 - (τ : ℝ) / 2 then H (τ, u (τ, t))
      else γ (projIcc 0 1 zero_le_one (2 * (1 - ρ t)))) = y
    split_ifs with c
    · have z : τ = 0 := Subtype.ext (by
        change (τ : ℝ) = 0
        linarith [τ.2.1])
      subst z
      have h := L0 t
      change (if ρ t ≤ 1 - ((0 : I) : ℝ) / 2 then H (0, u (0, t))
        else γ (projIcc 0 1 zero_le_one (2 * (1 - ρ t)))) = p t at h
      rw [ite_eq_left c] at h
      rw [h]
      exact p.2 t ht
    · rw [r, sub_self, mul_zero, projIcc_left]
      exact γ0
  let M : I × (Fin (s + 1) → I) → Y := fun w =>
    γ (projIcc 0 1 zero_le_one (min (2 * (1 - ρ w.2)) (1 - w.1)))
  have Mc : Continuous M := γ.continuous.comp (continuous_projIcc.comp
    ((continuous_const.mul (continuous_const.sub (ρc.comp continuous_snd))).min
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))))
  have join : ∀ t, L (1, t) = M (0, t) := by
    intro t
    change (if ρ t ≤ 1 - ((1 : I) : ℝ) / 2 then H (1, u (1, t))
      else γ (projIcc 0 1 zero_le_one (2 * (1 - ρ t)))) =
        γ (projIcc 0 1 zero_le_one (min (2 * (1 - ρ t)) (1 - ((0 : I) : ℝ))))
    rw [Icc.coe_one, Icc.coe_zero, sub_zero]
    split_ifs with c
    · rw [h1, min_eq_right (by linarith), projIcc_right]
      exact γ1.symm
    · rw [min_eq_left (by linarith)]
  have M1 : ∀ t, M (1, t) = y := by
    intro t
    change γ (projIcc 0 1 zero_le_one (min (2 * (1 - ρ t)) (1 - ((1 : I) : ℝ)))) = y
    rw [Icc.coe_one, sub_self, min_eq_right (by linarith [ρ1 t]), projIcc_left]
    exact γ0
  have Mb : ∀ τ, ∀ t ∈ Cube.boundary (Fin (s + 1)), M (τ, t) = y := by
    intro τ t ht
    have r : ρ t = 1 := cube_norm_eq_one_iff.2 ht
    change γ (projIcc 0 1 zero_le_one (min (2 * (1 - ρ t)) (1 - τ))) = y
    rw [r, sub_self, mul_zero, min_eq_left (by linarith [τ.2.2]), projIcc_left]
    exact γ0
  let q : C(Fin (s + 1) → I, Y) := ⟨fun t => L (1, t), Lc.comp (by fun_prop)⟩
  have first : p.1.HomotopicRel q (Cube.boundary (Fin (s + 1))) :=
    ⟨{ toFun := L
       continuous_toFun := Lc
       map_zero_left := L0
       map_one_left := fun _ => rfl
       prop' := fun τ t ht => (Lb τ t ht).trans (p.2 t ht).symm }⟩
  have second : q.HomotopicRel (GenLoop.const : Ω^ (Fin (s + 1)) Y y).1
      (Cube.boundary (Fin (s + 1))) :=
    ⟨{ toFun := M
       continuous_toFun := Mc
       map_zero_left := fun t => (join t).symm
       map_one_left := M1
       prop' := fun τ t ht => (Mb τ t ht).trans (Lb 1 t ht).symm }⟩
  rw [HomotopyGroup.one_def]
  exact Quotient.sound (first.trans second)

theorem isOfFinOrder_of_free_homotopy {s : ℕ} {Y : Type} [TopologicalSpace Y] {y y' : Y}
    (P : C(I × Torus (s + 1), Y)) (γ : C(I, Y))
    (hb : ∀ τ w, (∃ j, w j = 0) → P (τ, w) = γ τ) (φ ψ : C(Torus (s + 1), Y))
    (hφ : ∀ w, (∃ j, w j = 0) → φ w = y) (hψ : ∀ w, (∃ j, w j = 0) → ψ w = y')
    (h0 : ∀ w, P (0, w) = φ w) (h1 : ∀ w, P (1, w) = ψ w)
    (hfin : IsOfFinOrder (loopClass (torusLoop ψ hψ))) :
    IsOfFinOrder (loopClass (torusLoop φ hφ)) := by
  set M := orderOf (loopClass (torusLoop ψ hψ)) with hM
  have Mpos : 0 < M := hfin.orderOf_pos
  have scaled := class_torusLoop_scale φ hφ Finset.univ M
  have scaled' := class_torusLoop_scale ψ hψ Finset.univ M
  rw [Finset.card_univ, Fintype.card_fin] at scaled scaled'
  have one : loopClass (torusLoop ψ hψ) ^ M ^ (s + 1) = 1 :=
    orderOf_dvd_iff_pow_eq_one.1 (dvd_pow_self _ (Nat.succ_ne_zero s))
  rw [one, HomotopyGroup.one_def] at scaled'
  obtain ⟨H⟩ := Quotient.exact (s := GenLoop.Homotopic.setoid _ _) scaled'
  have zero : loopClass (torusLoop (φ.comp (torusScale Finset.univ M))
      (torusScale_vanishes hφ Finset.univ M)) = 1 := by
    set S : C(Fin (s + 1) → I, Torus (s + 1)) :=
      (torusScale Finset.univ M).comp (cubeTorus (s + 1)) with hS
    have wedge : ∀ t ∈ Cube.boundary (Fin (s + 1)), ∃ j, S t j = 0 := by
      rintro t ⟨j, hj⟩
      refine ⟨j, ?_⟩
      have c : cubeTorus (s + 1) t j = 0 := by
        change ((t j : ℝ) : AddCircle (1 : ℝ)) = 0
        rcases hj with h | h <;> rw [h]
        · rfl
        · exact AddCircle.coe_period 1
      change (if j ∈ Finset.univ then M • cubeTorus (s + 1) t j else cubeTorus (s + 1) t j) = 0
      rw [ite_eq_left (Finset.mem_univ j), c, nsmul_zero]
    let F : I × (Fin (s + 1) → I) → Y := fun w =>
      if (w.1 : ℝ) ≤ 1 / 2 then P (projIcc 0 1 zero_le_one (2 * w.1), S w.2)
      else H (projIcc 0 1 zero_le_one (2 * w.1 - 1), w.2)
    let δ : I → Y := fun τ =>
      if (τ : ℝ) ≤ 1 / 2 then γ (projIcc 0 1 zero_le_one (2 * τ)) else y'
    have mid : ∀ t, P (1, S t) = H (0, t) := fun t => by
      rw [H.apply_zero, h1]
      rfl
    have γ1 : γ 1 = y' := by
      have w : ∃ j, (0 : Torus (s + 1)) j = 0 := ⟨0, rfl⟩
      rw [← hb 1 0 w, h1, hψ 0 w]
    have Fc : Continuous F := by
      refine continuous_if_le (continuous_subtype_val.comp continuous_fst) continuous_const
        (P.continuous.comp ((continuous_projIcc.comp (continuous_const.mul
          (continuous_subtype_val.comp continuous_fst))).prodMk
          (S.continuous.comp continuous_snd))).continuousOn
        (H.continuous.comp ((continuous_projIcc.comp ((continuous_const.mul
          (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk
          continuous_snd)).continuousOn fun w e => ?_
      have a : 2 * (w.1 : ℝ) = 1 := by linarith
      rw [a, sub_self, projIcc_right, projIcc_left]
      exact mid w.2
    have δc : Continuous δ := by
      refine continuous_if_le continuous_subtype_val continuous_const
        (γ.continuous.comp (continuous_projIcc.comp
          (continuous_const.mul continuous_subtype_val))).continuousOn
        continuous_const.continuousOn fun τ e => ?_
      have a : 2 * (τ : ℝ) = 1 := by linarith
      rw [a, projIcc_right]
      exact γ1
    refine loopClass_eq_one_of_free_null _ ⟨F, Fc⟩ ⟨δ, δc⟩ (z := y') (fun t => ?_) (fun t => ?_)
      fun τ t ht => ?_
    · change (if ((0 : I) : ℝ) ≤ 1 / 2 then P (projIcc 0 1 zero_le_one (2 * ((0 : I) : ℝ)), S t)
        else H (projIcc 0 1 zero_le_one (2 * ((0 : I) : ℝ) - 1), t)) = φ (S t)
      rw [ite_eq_left (by norm_num), Icc.coe_zero, mul_zero, projIcc_left]
      exact h0 _
    · change (if ((1 : I) : ℝ) ≤ 1 / 2 then P (projIcc 0 1 zero_le_one (2 * ((1 : I) : ℝ)), S t)
        else H (projIcc 0 1 zero_le_one (2 * ((1 : I) : ℝ) - 1), t)) = y'
      rw [ite_eq_right (by norm_num), Icc.coe_one, mul_one,
        show (2 : ℝ) - 1 = 1 by norm_num, projIcc_right]
      exact H.apply_one t
    · change (if (τ : ℝ) ≤ 1 / 2 then P (projIcc 0 1 zero_le_one (2 * τ), S t)
        else H (projIcc 0 1 zero_le_one (2 * τ - 1), t)) = δ τ
      change _ = if (τ : ℝ) ≤ 1 / 2 then γ (projIcc 0 1 zero_le_one (2 * τ)) else y'
      split_ifs
      · exact hb _ _ (wedge t ht)
      · exact (H.eq_fst _ ht).trans (hψ _ (wedge t ht))
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨M ^ (s + 1), pow_pos Mpos _, ?_⟩
  exact scaled.symm.trans zero

end Novikov.WallSurgery.Tori
