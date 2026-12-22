module

public import Novikov.WallSurgery.Normal.Germ

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module unitInterval
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel CompactManifold HandleSphere)

structure IsFibreFrame {a r : ℕ} (P : (Fin a → ℝ) →L[ℝ] (Fin a → ℝ))
    (e : (Fin r → ℝ) →L[ℝ] (Fin a → ℝ)) (p : (Fin a → ℝ) →L[ℝ] (Fin r → ℝ)) : Prop where
  left_inv : p ∘L e = ContinuousLinearMap.id ℝ (Fin r → ℝ)
  right_inv : e ∘L p = P

section Trivialization

variable {Z : Type*} [TopologicalSpace Z] {a r : ℕ}

theorem exists_fibreFrame_extension [CompactSpace Z]
    (P : C(I × Z, (Fin a → ℝ) →L[ℝ] (Fin a → ℝ))) (hP : ∀ w, P w ∘L P w = P w)
    (e₀ : C(Z, (Fin r → ℝ) →L[ℝ] (Fin a → ℝ))) (p₀ : C(Z, (Fin a → ℝ) →L[ℝ] (Fin r → ℝ)))
    (h : ∀ z, IsFibreFrame (P (0, z)) (e₀ z) (p₀ z)) :
    ∃ (e : C(I × Z, (Fin r → ℝ) →L[ℝ] (Fin a → ℝ)))
      (p : C(I × Z, (Fin a → ℝ) →L[ℝ] (Fin r → ℝ))),
      (∀ w, IsFibreFrame (P w) (e w) (p w)) ∧ (∀ z, e (0, z) = e₀ z) ∧ ∀ z, p (0, z) = p₀ z := by
  have : CompactSpace (I × Z) := inferInstance
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (by fun_prop : Continuous fun w => (2 : ℝ) • P w - 1).continuousOn
  set δ : ℝ := 1 / (max B 0 + 1) with hδ
  have hB1 : 0 < max B 0 + 1 := by positivity
  have hδ0 : 0 < δ := div_pos one_pos hB1
  have hclose : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ t t' : I, ∀ z : Z, |(t : ℝ) - t'| ≤ d →
      ‖P (t, z) - P (t', z)‖ < δ := by
    set C : Set ((I × I) × Z) := {w | δ ≤ ‖P (w.1.1, w.2) - P (w.1.2, w.2)‖} with hC
    have hCc : IsCompact C := by
      refine (isClosed_le continuous_const ?_).isCompact
      exact ((P.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
        (P.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).norm
    have hf : Continuous fun w : (I × I) × Z => |(w.1.1 : ℝ) - w.1.2| :=
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).abs
    rcases C.eq_empty_or_nonempty with h | h
    · refine Filter.Eventually.of_forall fun d t t' z _ => lt_of_not_ge fun hc => ?_
      have : ((t, t'), z) ∈ C := hc
      rw [h] at this
      exact this
    · obtain ⟨w₀, hw₀, hmin⟩ := hCc.exists_isMinOn h hf.continuousOn
      have hpos : 0 < |(w₀.1.1 : ℝ) - w₀.1.2| := by
        refine abs_pos.2 (sub_ne_zero.2 fun he => ?_)
        have h1 : w₀.1.1 = w₀.1.2 := Subtype.ext he
        have h2 : δ ≤ ‖P (w₀.1.1, w₀.2) - P (w₀.1.2, w₀.2)‖ := hw₀
        rw [h1, sub_self, norm_zero] at h2
        exact absurd h2 (not_le.2 hδ0)
      filter_upwards [Iio_mem_nhds hpos] with d hd t t' z htt
      refine lt_of_not_ge fun hc => ?_
      have h1 := hmin (show ((t, t'), z) ∈ C from hc)
      exact absurd (le_trans h1 htt) (not_le.2 hd)
  obtain ⟨d, hd, hclose⟩ := Metric.eventually_nhds_iff.1 hclose
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hd
  set K : ℕ := N + 1 with hK
  have hK0 : (0 : ℝ) < K := by positivity
  have hKd : dist (1 / (K : ℝ)) 0 < d := by
    rw [Real.dist_0_eq_abs, abs_of_pos (by positivity), hK]
    push_cast
    exact hN
  have hstep : ∀ (t t' : I) (z : Z), |(t : ℝ) - t'| ≤ 1 / K → ‖P (t, z) - P (t', z)‖ < δ :=
    fun t t' z h => hclose hKd t t' z h
  set U : I → I → Z → (Fin a → ℝ) →L[ℝ] (Fin a → ℝ) := fun t t' z =>
    P (t, z) * P (t', z) + (1 - P (t, z)) * (1 - P (t', z)) with hU
  have hPP : ∀ w, P w * P w = P w := hP
  have hUP : ∀ (t t' : I) (z : Z), U t t' z * P (t', z) = P (t, z) * U t t' z := by
    intro t t' z
    have h1 : U t t' z * P (t', z) = P (t, z) * P (t', z) := by
      simp only [hU, add_mul, mul_assoc, sub_mul, one_mul, hPP, sub_self, mul_zero, add_zero]
    have h2 : P (t, z) * U t t' z = P (t, z) * P (t', z) := by
      simp only [hU, mul_add, ← mul_assoc, mul_sub, mul_one, hPP, sub_self, zero_mul, add_zero]
    rw [h1, h2]
  have hUu : ∀ (t t' : I) (z : Z), |(t : ℝ) - t'| ≤ 1 / K → IsUnit (U t t' z) := by
    intro t t' z h
    have h1 : U t t' z = 1 - -((P (t, z) - P (t', z)) * ((2 : ℝ) • P (t', z) - 1)) := by
      have h2 : (P (t, z) - P (t', z)) * ((2 : ℝ) • P (t', z) - 1) =
          (2 : ℝ) • (P (t, z) * P (t', z)) - P (t, z) - (2 : ℝ) • P (t', z) + P (t', z) := by
        simp only [sub_mul, mul_sub, mul_one, mul_smul_comm, hPP]
        module
      have h3 : U t t' z = (2 : ℝ) • (P (t, z) * P (t', z)) - P (t, z) - P (t', z) + 1 := by
        simp only [hU, sub_mul, mul_sub, one_mul, mul_one, two_smul]
        abel
      rw [h2, h3, two_smul ℝ (P (t', z))]
      abel
    rw [h1]
    refine isUnit_one_sub_of_norm_lt_one ?_
    rw [norm_neg]
    refine (norm_mul_le _ _).trans_lt ?_
    have h4 : ‖(2 : ℝ) • P (t', z) - 1‖ ≤ max B 0 :=
      (hB (t', z) (mem_univ _)).trans (le_max_left _ _)
    have h5 := hstep t t' z h
    calc ‖P (t, z) - P (t', z)‖ * ‖(2 : ℝ) • P (t', z) - 1‖
        ≤ δ * max B 0 := mul_le_mul h5.le h4 (norm_nonneg _) hδ0.le
      _ < 1 := by
          rw [hδ, div_mul_eq_mul_div, one_mul, div_lt_one hB1]
          linarith
  have hUc : Continuous fun w : (I × I) × Z => U w.1.1 w.1.2 w.2 := by
    have h1 : Continuous fun w : (I × I) × Z => P (w.1.1, w.2) :=
      P.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h2 : Continuous fun w : (I × I) × Z => P (w.1.2, w.2) :=
      P.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact (h1.mul h2).add ((continuous_const.sub h1).mul (continuous_const.sub h2))
  have hUself : ∀ (t : I) (z : Z), U t t z = 1 := by
    intro t z
    have h1 : (1 - P (t, z)) * (1 - P (t, z)) = 1 - P (t, z) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hPP, sub_self, sub_zero]
    simp only [hU, h1, hPP, add_sub_cancel]
  set s : ℕ → I := fun k => projIcc 0 1 zero_le_one ((k : ℝ) / K) with hs
  have hsv : ∀ k ≤ K, (s k : ℝ) = (k : ℝ) / K := fun k hk => by
    rw [hs]
    dsimp only
    rw [projIcc_of_mem]
    exact ⟨by positivity, (div_le_one hK0).2 (Nat.cast_le.2 hk)⟩
  have key : ∀ k ≤ K, ∃ (e : C(I × Z, (Fin r → ℝ) →L[ℝ] (Fin a → ℝ)))
      (p : C(I × Z, (Fin a → ℝ) →L[ℝ] (Fin r → ℝ))),
      (∀ t z, t ≤ s k → IsFibreFrame (P (t, z)) (e (t, z)) (p (t, z))) ∧
        (∀ z, e (0, z) = e₀ z) ∧ ∀ z, p (0, z) = p₀ z := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨e₀.comp ⟨Prod.snd, continuous_snd⟩, p₀.comp ⟨Prod.snd, continuous_snd⟩,
        fun t z ht => ?_, fun _ => rfl, fun _ => rfl⟩
      have h1 : s 0 = 0 := by
        rw [hs]
        dsimp only
        rw [Nat.cast_zero, zero_div, projIcc_left]
        rfl
      rw [h1] at ht
      have h2 : t = 0 := le_antisymm ht t.2.1
      rw [h2]
      exact h z
    | succ k ih =>
      intro hk
      have hk' : k ≤ K := by omega
      obtain ⟨e, p, hf, he0, hp0⟩ := ih hk'
      set τ : I → I := fun t => max (s k) (min t (s (k + 1))) with hτ
      have hτc : Continuous τ := continuous_const.max (continuous_id.min continuous_const)
      have hss : s k ≤ s (k + 1) := by
        change (s k : ℝ) ≤ (s (k + 1) : ℝ)
        rw [hsv k hk', hsv (k + 1) hk]
        gcongr
        omega
      have hτb : ∀ t, |(τ t : ℝ) - s k| ≤ 1 / K := by
        intro t
        have h1 : s k ≤ τ t := le_max_left _ _
        have h2 : τ t ≤ s (k + 1) := max_le hss (min_le_right _ _)
        have h3 : (s (k + 1) : ℝ) = s k + 1 / K := by
          rw [hsv k hk', hsv (k + 1) hk]
          push_cast
          ring
        rw [abs_of_nonneg (sub_nonneg.2 (show (s k : ℝ) ≤ τ t from h1))]
        have h4 : (τ t : ℝ) ≤ s (k + 1) := h2
        linarith
      set V : I × Z → (Fin a → ℝ) →L[ℝ] (Fin a → ℝ) := fun w => U (τ w.1) (s k) w.2 with hV
      have hVc : Continuous V := hUc.comp (f := fun w : I × Z => ((τ w.1, s k), w.2))
        (((hτc.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd)
      have hVu : ∀ w, IsUnit (V w) := fun w => hUu _ _ _ (hτb _)
      have hVi : Continuous fun w => Ring.inverse (V w) := by
        refine continuous_iff_continuousAt.2 fun w => ?_
        obtain ⟨u, hu⟩ := hVu w
        have h1 := NormedRing.inverse_continuousAt u
        rw [hu] at h1
        exact h1.comp hVc.continuousAt
      set e' : I × Z → (Fin r → ℝ) →L[ℝ] (Fin a → ℝ) := fun w =>
        if w.1 ≤ s k then e w else V w ∘L e (s k, w.2) with he'
      set p' : I × Z → (Fin a → ℝ) →L[ℝ] (Fin r → ℝ) := fun w =>
        if w.1 ≤ s k then p w else p (s k, w.2) ∘L Ring.inverse (V w) with hp'
      have hbd : ∀ w : I × Z, w.1 = s k → V w = 1 := by
        intro w hw
        have h1 : τ w.1 = s k := by
          rw [hτ, hw]
          exact max_eq_left (min_le_left _ _)
        rw [hV]
        dsimp only
        rw [h1, hUself]
      have hsnd : Continuous fun w : I × Z => (s k, w.2) := continuous_const.prodMk continuous_snd
      have he'c : Continuous e' := by
        refine Continuous.if_le e.continuous (hVc.clm_comp (e.continuous.comp hsnd))
          continuous_fst continuous_const fun w hw => ?_
        rw [hbd w hw]
        change e w = e (s k, w.2)
        rw [← hw]
      have hp'c : Continuous p' := by
        refine Continuous.if_le p.continuous ((p.continuous.comp hsnd).clm_comp hVi)
          continuous_fst continuous_const fun w hw => ?_
        rw [hbd w hw, Ring.inverse_one]
        change p w = p (s k, w.2)
        rw [← hw]
      have h0s : (0 : I) ≤ s k := (s k).2.1
      refine ⟨⟨e', he'c⟩, ⟨p', hp'c⟩, fun t z ht => ?_, fun z => ?_, fun z => ?_⟩
      · change IsFibreFrame (P (t, z)) (e' (t, z)) (p' (t, z))
        by_cases hts : t ≤ s k
        · simp only [he', hp', ite_eq_left hts]
          exact hf t z hts
        · simp only [he', hp', ite_eq_right hts]
          have h1 : τ t = t := by
            rw [hτ]
            dsimp only
            rw [min_eq_left ht, max_eq_right (le_of_lt (not_le.1 hts))]
          have h2 : V (t, z) = U t (s k) z := by
            rw [hV]
            dsimp only
            rw [h1]
          have h3 := hf (s k) z le_rfl
          have h4 := hVu (t, z)
          have h5 : Ring.inverse (V (t, z)) * V (t, z) = 1 := Ring.inverse_mul_cancel _ h4
          have h6 : V (t, z) * Ring.inverse (V (t, z)) = 1 := Ring.mul_inverse_cancel _ h4
          refine ⟨?_, ?_⟩
          · ext1 x
            have h7 := DFunLike.congr_fun h5 (e (s k, z) x)
            have h8 := DFunLike.congr_fun h3.left_inv x
            change Ring.inverse (V (t, z)) (V (t, z) (e (s k, z) x)) = e (s k, z) x at h7
            change p (s k, z) (Ring.inverse (V (t, z)) (V (t, z) (e (s k, z) x))) = x
            rw [h7]
            exact h8
          · have h7 : e (s k, z) ∘L p (s k, z) = P (s k, z) := h3.right_inv
            have h8 : V (t, z) ∘L e (s k, z) ∘L (p (s k, z) ∘L Ring.inverse (V (t, z))) =
                V (t, z) * P (s k, z) * Ring.inverse (V (t, z)) := by
              rw [← h7]
              rfl
            change (V (t, z) ∘L e (s k, z)) ∘L (p (s k, z) ∘L Ring.inverse (V (t, z))) = P (t, z)
            rw [ContinuousLinearMap.comp_assoc, h8, h2, hUP, mul_assoc, ← h2, h6, mul_one]
      · change e' (0, z) = e₀ z
        simp only [he', ite_eq_left h0s, he0]
      · change p' (0, z) = p₀ z
        simp only [hp', ite_eq_left h0s, hp0]
  obtain ⟨e, p, hf, he0, hp0⟩ := key K le_rfl
  refine ⟨e, p, fun w => hf w.1 w.2 ?_, he0, hp0⟩
  have h1 : s K = 1 := by
    refine Subtype.ext ?_
    rw [hsv K le_rfl, div_self hK0.ne']
    rfl
  rw [h1]
  exact w.1.2.2

theorem exists_fibreFrame_contractible [CompactSpace Z] (K : C(I × Z, Z)) (z₀ : Z)
    (K0 : ∀ z, K (0, z) = z₀) (K1 : ∀ z, K (1, z) = z)
    (P : C(Z, (Fin a → ℝ) →L[ℝ] (Fin a → ℝ))) (hP : ∀ z, P z ∘L P z = P z)
    (hr : ∀ z, finrank ℝ (LinearMap.range (P z).toLinearMap) = r) :
    ∃ (e : C(Z, (Fin r → ℝ) →L[ℝ] (Fin a → ℝ))) (p : C(Z, (Fin a → ℝ) →L[ℝ] (Fin r → ℝ))),
      ∀ z, IsFibreFrame (P z) (e z) (p z) := by
  set R := LinearMap.range (P z₀).toLinearMap with hR
  have hR' : finrank ℝ R = r := hr z₀
  set b : (Fin r → ℝ) ≃L[ℝ] R := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_fin_fun, hR']) with hb
  set e₀ : (Fin r → ℝ) →L[ℝ] (Fin a → ℝ) := R.subtypeL ∘L b.toContinuousLinearMap with he₀
  set p₀ : (Fin a → ℝ) →L[ℝ] (Fin r → ℝ) := b.symm.toContinuousLinearMap ∘L
    (P z₀).codRestrict R (fun x => LinearMap.mem_range_self _ x) with hp₀
  have hfix : ∀ y ∈ R, P z₀ y = y := by
    rintro y ⟨x, rfl⟩
    exact DFunLike.congr_fun (hP z₀) x
  have h0 : IsFibreFrame (P z₀) e₀ p₀ := by
    refine ⟨?_, ?_⟩
    · ext1 x
      have h1 : (P z₀).codRestrict R (fun x => LinearMap.mem_range_self _ x) (b x : Fin a → ℝ) =
          b x := Subtype.ext (hfix _ (b x).2)
      change b.symm ((P z₀).codRestrict R _ (b x : Fin a → ℝ)) = x
      rw [h1, b.symm_apply_apply]
    · ext1 x
      change (b (b.symm ((P z₀).codRestrict R _ x)) : Fin a → ℝ) = P z₀ x
      rw [b.apply_symm_apply]
      rfl
  obtain ⟨e, p, hf, -, -⟩ := exists_fibreFrame_extension (P.comp K) (fun w => hP (K w))
    (ContinuousMap.const Z e₀) (ContinuousMap.const Z p₀) fun z => by
      change IsFibreFrame (P (K (0, z))) e₀ p₀
      rw [K0]
      exact h0
  refine ⟨e.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩,
    p.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩, fun z => ?_⟩
  have h1 := hf (1, z)
  change IsFibreFrame (P (K (1, z))) (e (1, z)) (p (1, z)) at h1
  rwa [K1] at h1

end Trivialization

end Novikov.WallSurgery.Normal
