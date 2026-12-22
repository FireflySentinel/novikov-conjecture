module

public import Novikov.WallSurgery.Tori.Tools
public import Novikov.WallSurgery.Odd.NormalData
public import Novikov.WallSurgery.Normal.Complete

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff InnerProductSpace

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold HandleSphere)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab
  exists_partialDiffeomorph bijective_mfderiv_val dtau dtau_bijective)

theorem exists_unit_intertwine {R : Type*} [NormedRing R] [CompleteSpace R] (p : C(unitInterval, R))
    (hp : ∀ t, p t * p t = p t) : ∃ u : Rˣ, (u : R) * p 0 = p 1 * u ∧
      ∀ (S : Type _) [Ring S] (φ : R →+* S), (∀ t, φ (p t) = φ (p 0)) → φ u = 1 := by
  obtain ⟨C, hC⟩ := (isCompact_range p.continuous).isBounded.exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (mem_range_self 0))
  set ε := 1 / (2 * C + 1) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous p.continuous) ε hε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ0
  set t : ℕ → unitInterval := fun i => projIcc 0 1 zero_le_one ((i : ℝ) / (m + 1)) with ht
  have hstep : ∀ i, dist (p (t (i + 1))) (p (t i)) < ε := by
    refine fun i => hδ (lt_of_le_of_lt ?_ hm)
    refine ((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Nat.cast_succ, ← sub_div, add_sub_cancel_left,
      abs_of_nonneg (by positivity)]
  have key : ∀ i, ∃ u : Rˣ, (u : R) * p (t 0) = p (t i) * u ∧
      ∀ (S : Type _) [Ring S] (φ : R →+* S), (∀ t, φ (p t) = φ (p 0)) → φ u = 1 := by
    intro i
    induction i with
    | zero => exact ⟨1, by simp, fun S _ φ _ => by rw [Units.val_one, map_one]⟩
    | succ i ih =>
      obtain ⟨u, hu, hφ⟩ := ih
      set q₀ := p (t i) with hq₀
      set q₁ := p (t (i + 1)) with hq₁
      have h₀ : q₀ * q₀ = q₀ := hp _
      have h₁ : q₁ * q₁ = q₁ := hp _
      set U := q₁ * q₀ + (1 - q₁) * (1 - q₀) with hU
      have hsub : 1 - U = -(q₁ * (q₀ - q₁) + (q₁ - q₀) * q₀) := by
        have e : q₁ * (q₀ - q₁) + (q₁ - q₀) * q₀ = q₁ * q₀ + q₁ * q₀ - q₁ - q₀ := by
          rw [mul_sub, sub_mul, h₀, h₁]
          abel
        rw [e, hU]
        noncomm_ring
      have hlt : ‖1 - U‖ < 1 := by
        have hd : ‖q₁ - q₀‖ < ε := by
          rw [← dist_eq_norm]
          exact hstep i
        have hd' : ‖q₀ - q₁‖ < ε := by rwa [norm_sub_rev]
        have hb₀ : ‖q₀‖ ≤ C := hC _ (mem_range_self _)
        have hb₁ : ‖q₁‖ ≤ C := hC _ (mem_range_self _)
        rw [hsub, norm_neg]
        refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul hb₁ hd'.le (norm_nonneg _) hC0))
          ((norm_mul_le _ _).trans (mul_le_mul hd.le hb₀ (norm_nonneg _) hε0.le)))) ?_
        rw [show C * ε + ε * C = (2 * C) / (2 * C + 1) by rw [hε]; ring,
          div_lt_one (by positivity)]
        linarith
      set V := Units.oneSub (1 - U) hlt with hV
      have hVU : (V : R) = U := by
        rw [hV, Units.val_oneSub, sub_sub_cancel]
      have hint : U * q₀ = q₁ * U := by
        have e₀ : (1 - q₀) * q₀ = 0 := by rw [sub_mul, one_mul, h₀, sub_self]
        have e₁ : q₁ * (1 - q₁) = 0 := by rw [mul_sub, mul_one, h₁, sub_self]
        rw [hU, add_mul, mul_add, mul_assoc q₁ q₀, h₀, mul_assoc (1 - q₁), e₀, mul_zero,
          ← mul_assoc q₁ q₁, h₁, ← mul_assoc q₁ (1 - q₁), e₁, zero_mul]
      refine ⟨V * u, ?_, fun S _ φ hc => ?_⟩
      · rw [Units.val_mul, mul_assoc, hu, ← mul_assoc, ← mul_assoc, hVU, hint]
      · have e₀ : φ q₀ = φ (p 0) := hc _
        have e₁ : φ q₁ = φ (p 0) := hc _
        have hi : φ (p 0) * φ (p 0) = φ (p 0) := by rw [← map_mul, hp]
        rw [Units.val_mul, map_mul, hφ S φ hc, mul_one, hVU, hU, map_add, map_mul, map_mul,
          map_sub, map_sub, map_one, e₀, e₁, hi, sub_mul, one_mul, mul_sub, mul_one, hi,
          sub_self, sub_zero, add_sub_cancel]
  obtain ⟨u, hu, hφ⟩ := key (m + 1)
  have e₀ : t 0 = 0 := by
    rw [ht]
    simp only [Nat.cast_zero, zero_div]
    exact projIcc_left zero_le_one
  have e₁ : t (m + 1) = 1 := by
    rw [ht]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [div_self (by positivity)]
    exact projIcc_right zero_le_one
  rw [e₀, e₁] at hu
  exact ⟨u, hu, hφ⟩

theorem exists_transport {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (P : C(unitInterval × X, V →L[ℝ] V))
    (hP : ∀ q v, P q (P q v) = P q v) :
    ∃ T : C(X, V →L[ℝ] V), (∀ x, BijOn (T x) {v | P (0, x) v = v} {v | P (1, x) v = v}) ∧
      ∀ x, (∀ t, P (t, x) = P (0, x)) → T x = 1 := by
  obtain ⟨u, hu, hφ⟩ := exists_unit_intertwine (R := C(X, V →L[ℝ] V)) P.curry fun t =>
    ContinuousMap.ext fun x => ContinuousLinearMap.ext fun v => hP (t, x) v
  refine ⟨u.val, fun x => ?_, fun x hx =>
    hφ _ ((Pi.evalRingHom (fun _ : X => V →L[ℝ] V) x).comp ContinuousMap.coeFnRingHom)
      fun t => hx t⟩
  have h₁ : ∀ v, u.inv x (u.val x v) = v := fun v =>
    DFunLike.congr_fun (DFunLike.congr_fun u.inv_val x) v
  have h₂ : ∀ v, u.val x (u.inv x v) = v := fun v =>
    DFunLike.congr_fun (DFunLike.congr_fun u.val_inv x) v
  have h₃ : ∀ v, u.val x (P (0, x) v) = P (1, x) (u.val x v) := fun v =>
    DFunLike.congr_fun (DFunLike.congr_fun hu x) v
  have inj : Injective (u.val x) := LeftInverse.injective h₁
  refine ⟨fun v hv => ?_, inj.injOn, fun w hw => ⟨u.inv x w, inj ?_, h₂ w⟩⟩
  · change P (1, x) (u.val x v) = u.val x v
    rw [← h₃, show P (0, x) v = v from hv]
  · rw [h₃, h₂]
    exact hw

section Inverse

variable {k n : ℕ}

theorem exists_collarPoint_eq {z : Target k n}
    (hz : 1 / 2 < ‖(z.1 : EuclideanSpace ℝ (Fin k))‖) :
    ∃ a : collarDomain k n ⊤, collarPoint a.1 = z := by
  have h0 : (z.1 : EuclideanSpace ℝ (Fin k)) ≠ 0 := by
    rw [← norm_pos_iff]
    linarith
  have h1 := norm_coe_disc_le z.1
  have ht : ∀ i, ∃ t : ℝ, (t : AddCircle (1 : ℝ)) = z.2 i := fun i =>
    QuotientAddGroup.mk_surjective (z.2 i)
  choose t ht using ht
  refine ⟨⟨(⟨‖(z.1 : EuclideanSpace ℝ (Fin k))‖⁻¹ • (z.1 : EuclideanSpace ℝ (Fin k)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]⟩, t,
    ⟨2 * (1 - ‖(z.1 : EuclideanSpace ℝ (Fin k))‖), by linarith, by linarith⟩),
    trivial, show 2 * (1 - ‖(z.1 : EuclideanSpace ℝ (Fin k))‖) < 1 by linarith⟩, ?_⟩
  refine Prod.ext (Subtype.ext ?_) (funext ht)
  change (1 - 2 * (1 - ‖(z.1 : EuclideanSpace ℝ (Fin k))‖) / 2) •
    (‖(z.1 : EuclideanSpace ℝ (Fin k))‖⁻¹ • (z.1 : EuclideanSpace ℝ (Fin k))) = z.1
  rw [show 1 - 2 * (1 - ‖(z.1 : EuclideanSpace ℝ (Fin k))‖) / 2 =
    ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ by ring, smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]

theorem exists_collar_homotopyInverse (y : StructureRep k n) :
    ∃ g : C(Target k n, y.manifold),
      (∀ z : Target k n, 3 / 4 ≤ ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ → y.map (g z) = z) ∧
      (∀ x, 3 / 4 ≤ ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ → g (y.map x) = x) ∧
      (g.comp y.map).Homotopic (ContinuousMap.id _) := by
  obtain ⟨h, hh⟩ := y.isHomotopyEquiv
  set g₀ : C(Target k n, y.manifold) := h.invFun with hg₀
  have hK : (g₀.comp y.map).Homotopic (ContinuousMap.id _) := hh ▸ h.left_inv
  obtain ⟨K⟩ := hK
  set O : Set (Target k n) := {z | 1 / 2 < ‖(z.1 : EuclideanSpace ℝ (Fin k))‖} with hO
  have hOo : IsOpen O := isOpen_lt continuous_const
    (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
  have hinj : Injective (O.restrictPreimage y.map) := by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ e
    have e' : y.map x = y.map x' := congrArg Subtype.val e
    obtain ⟨a, ha⟩ := exists_collar_eq y hx
    obtain ⟨b, hb⟩ := exists_collar_eq y hx'
    refine Subtype.ext ?_
    change x = x'
    rw [← ha, ← hb]
    refine collar_eq_of_collarPoint_eq y ?_
    rw [← y.collar.map_toFun, ← y.collar.map_toFun, ha, hb, e']
  have hsurj : Surjective (O.restrictPreimage y.map) := by
    rintro ⟨z, hz⟩
    obtain ⟨a, ha⟩ := exists_collarPoint_eq hz
    have e : y.map (y.collar.toFun a) = z := (y.collar.map_toFun a).trans ha
    exact ⟨⟨y.collar.toFun a, show y.map (y.collar.toFun a) ∈ O from e.symm ▸ hz⟩, Subtype.ext e⟩
  set φ := (Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed
    y.map.continuous.restrictPreimage (y.map.continuous.isClosedMap.restrictPreimage O) with hφ
  classical
  set e : Target k n → y.manifold := fun z => if hz : z ∈ O then (φ.symm ⟨z, hz⟩).1 else g₀ z
    with he
  have hec : ContinuousOn e O := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp φ.symm.continuous).congr fun z => ?_
    simp [he, z.2]
  have hfe : ∀ z ∈ O, y.map (e z) = z := fun z hz => by
    have h₁ := congrArg Subtype.val (φ.apply_symm_apply ⟨z, hz⟩)
    simp only [he, dite_eq_left hz]
    exact h₁
  have hef : ∀ x, y.map x ∈ O → e (y.map x) = x := fun x hx => by
    have h₁ : φ.symm ⟨y.map x, hx⟩ = ⟨x, hx⟩ := φ.symm_apply_eq.2 rfl
    simp only [he, dite_eq_left hx, h₁]
  set w : Target k n → EuclideanSpace ℝ (Fin k) := fun z =>
    ‖(z.1 : EuclideanSpace ℝ (Fin k))‖⁻¹ • (z.1 : EuclideanSpace ℝ (Fin k)) with hw
  set pt : ℝ → Target k n → Target k n := fun r z => (discPoint (r • w z), z.2) with hpt
  set ρ : ℝ → ℝ := fun p => max (min 1 (5 / 4 - p)) ((p + 1) / 2) with hρ
  have hnorm : ∀ (z : Target k n) (r : ℝ), 1 / 2 ≤ ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ → 0 ≤ r →
      r ≤ 1 → ‖((pt r z).1 : EuclideanSpace ℝ (Fin k))‖ = r := by
    intro z r hz h0 h1
    have hz0 : ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ ≠ 0 := by
      intro h
      linarith
    have hwn : ‖w z‖ = 1 := by
      rw [hw]
      simp only [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0]
    have hrw : ‖r • w z‖ = r := by rw [norm_smul, hwn, mul_one, Real.norm_of_nonneg h0]
    change ‖(discPoint (r • w z) : EuclideanSpace ℝ (Fin k))‖ = r
    rw [discPoint_of_le (hrw.trans_le h1), hrw]
  have hρ1 : ∀ p, 0 ≤ p → p ≤ 1 → 3 / 4 ≤ ρ p ∧ ρ p ≤ 1 := by
    intro p h0 h1
    refine ⟨?_, max_le (min_le_left _ _) (by linarith)⟩
    rcases le_total p (1 / 2) with h | h
    · exact le_max_of_le_left (le_min (by norm_num) (by linarith))
    · exact le_max_of_le_right (by linarith)
  have hρq : ρ (1 / 4) = 1 := by
    rw [hρ]
    norm_num
  set Γ : ℝ → Target k n → y.manifold := fun p z =>
    if p ≤ 1 / 4 then K (projIcc 0 1 zero_le_one (4 * p), e (pt 1 z)) else e (pt (ρ p) z) with hΓ
  set G : unitInterval × Target k n → y.manifold := fun q =>
    if ‖(q.2.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 - (q.1 : ℝ) / 2 then
      g₀ (discPoint ((1 - (q.1 : ℝ) / 2)⁻¹ • (q.2.1 : EuclideanSpace ℝ (Fin k))), q.2.2)
    else Γ (2 * (‖(q.2.1 : EuclideanSpace ℝ (Fin k))‖ - 1 + (q.1 : ℝ) / 2)) q.2 with hG
  have hτ : ∀ τ : unitInterval, 0 < 1 - (τ : ℝ) / 2 := fun τ => by
    have := τ.2.2
    linarith
  have hr : Continuous fun q : unitInterval × Target k n =>
      ‖(q.2.1 : EuclideanSpace ℝ (Fin k))‖ :=
    continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have hsc : Continuous fun q : unitInterval × Target k n => 1 - (q.1 : ℝ) / 2 :=
    continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)
  have hGc : Continuous G := by
    refine continuous_if_le hr hsc ?_ ?_ ?_
    · refine (g₀.continuous.comp ((continuous_discPoint.comp ((hsc.inv₀ fun q => (hτ q.1).ne').smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).prodMk
          (continuous_snd.comp continuous_snd))).continuousOn
    · rw [continuousOn_iff_continuous_domRestrict]
      set S := {q : unitInterval × Target k n |
        1 - (q.1 : ℝ) / 2 ≤ ‖(q.2.1 : EuclideanSpace ℝ (Fin k))‖} with hS
      have hhalf : ∀ q : S, 1 / 2 ≤ ‖(q.1.2.1 : EuclideanSpace ℝ (Fin k))‖ := fun q => by
        have h₁ := q.1.1.2.2
        have h₂ : 1 - (q.1.1 : ℝ) / 2 ≤ ‖(q.1.2.1 : EuclideanSpace ℝ (Fin k))‖ := q.2
        linarith
      have hwc : Continuous fun q : S => w q.1.2 := by
        have h₁ : Continuous fun q : S => (q.1.2.1 : EuclideanSpace ℝ (Fin k)) :=
          continuous_subtype_val.comp (continuous_fst.comp
            (continuous_snd.comp continuous_subtype_val))
        refine (h₁.norm.inv₀ fun q => ?_).smul h₁
        have := hhalf q
        intro h
        linarith
      have hec' : ∀ r : S → ℝ, Continuous r → (∀ q, 3 / 4 ≤ r q ∧ r q ≤ 1) →
          Continuous fun q : S => e (pt (r q) q.1.2) := by
        intro r hrc hr1
        refine hec.comp_continuous ?_ fun q => ?_
        · exact (continuous_discPoint.comp (hrc.smul hwc)).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
        · change 1 / 2 < ‖((pt (r q) q.1.2).1 : EuclideanSpace ℝ (Fin k))‖
          rw [hnorm _ _ (hhalf q) (by linarith [(hr1 q).1]) (hr1 q).2]
          linarith [(hr1 q).1]
      set p : S → ℝ := fun q =>
        2 * (‖(q.1.2.1 : EuclideanSpace ℝ (Fin k))‖ - 1 + (q.1.1 : ℝ) / 2) with hp
      have hpc : Continuous p := continuous_const.mul
        (((hr.comp continuous_subtype_val).sub continuous_const).add
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).div_const 2))
      have hp0 : ∀ q, 0 ≤ p q ∧ p q ≤ 1 := fun q => by
        have h₁ : 1 - (q.1.1 : ℝ) / 2 ≤ ‖(q.1.2.1 : EuclideanSpace ℝ (Fin k))‖ := q.2
        have h₂ := norm_coe_disc_le q.1.2.1
        have h₃ := q.1.1.2.2
        rw [hp]
        constructor <;> dsimp only <;> linarith
      set p' : S → ℝ := fun q => max (p q) (1 / 4) with hp'
      have h₂ : Continuous fun q : S => e (pt (ρ (p' q)) q.1.2) := by
        refine hec' _ ?_ fun q => hρ1 _ (le_max_of_le_right (by norm_num))
          (max_le (hp0 q).2 (by norm_num))
        have hp'c : Continuous p' := hpc.max continuous_const
        exact (continuous_const.min (continuous_const.sub hp'c)).max
          ((hp'c.add continuous_const).div_const 2)
      refine (continuous_if_le (f := p) (g := fun _ => (1 / 4 : ℝ))
        (f' := fun q => K (projIcc 0 1 zero_le_one (4 * p q), e (pt 1 q.1.2)))
        (g' := fun q => e (pt (ρ (p' q)) q.1.2)) hpc continuous_const ?_ h₂.continuousOn
        ?_).congr fun q => ?_
      · exact (K.continuous.comp ((continuous_projIcc.comp (continuous_const.mul hpc)).prodMk
          (hec' (fun _ => 1) continuous_const fun _ => ⟨by norm_num, le_rfl⟩))).continuousOn
      · intro q hq
        have e₁ : p' q = 1 / 4 := by rw [hp']; dsimp only; rw [hq, max_self]
        rw [hq, e₁, hρq, show (4 : ℝ) * (1 / 4) = 1 by norm_num, projIcc_right]
        exact K.apply_one _
      · change _ = Γ (p q) q.1.2
        rw [hΓ]
        dsimp only
        split_ifs with hc
        · rfl
        · rw [hp']
          dsimp only
          rw [max_eq_left (not_le.1 hc).le]
    · intro q hq
      have h₁ : 2 * (‖(q.2.1 : EuclideanSpace ℝ (Fin k))‖ - 1 + (q.1 : ℝ) / 2) = 0 := by
        rw [hq]
        ring
      have h₂ : discPoint ((1 - (q.1 : ℝ) / 2)⁻¹ • (q.2.1 : EuclideanSpace ℝ (Fin k))) =
          discPoint ((1 : ℝ) • w q.2) := by
        rw [one_smul, hw]
        dsimp only
        rw [hq]
      have h₃ : 1 / 2 ≤ ‖(q.2.1 : EuclideanSpace ℝ (Fin k))‖ := by
        have := q.1.2.2
        linarith
      have h₄ : pt 1 q.2 ∈ O := by
        change 1 / 2 < ‖((pt 1 q.2).1 : EuclideanSpace ℝ (Fin k))‖
        rw [hnorm _ _ h₃ zero_le_one le_rfl]
        norm_num
      rw [h₁, h₂]
      change g₀ (pt 1 q.2) = Γ 0 q.2
      rw [hΓ]
      dsimp only
      rw [ite_eq_left (show (0 : ℝ) ≤ 1 / 4 by norm_num), mul_zero,
        show projIcc (0 : ℝ) 1 zero_le_one 0 = 0 from projIcc_left zero_le_one, K.apply_zero]
      change _ = g₀ (y.map (e (pt 1 q.2)))
      rw [hfe _ h₄]
  set g : C(Target k n, y.manifold) := ⟨fun z => G (1, z), hGc.comp (continuous_const.prodMk
    continuous_id)⟩ with hg
  have hg0 : ∀ z, G (0, z) = g₀ z := fun z => by
    have h₁ : ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 - ((0 : unitInterval) : ℝ) / 2 := by
      simpa using norm_coe_disc_le z.1
    rw [hG]
    dsimp only
    rw [ite_eq_left h₁]
    refine congrArg g₀ (Prod.ext (Subtype.ext ?_) rfl)
    have h₂ : (1 - ((0 : unitInterval) : ℝ) / 2)⁻¹ • (z.1 : EuclideanSpace ℝ (Fin k)) = z.1 := by
      simp
    change ((discPoint _ : Disc k) : EuclideanSpace ℝ (Fin k)) = z.1
    rw [h₂, discPoint_of_le (norm_coe_disc_le z.1)]
  have hgf : ∀ x, 3 / 4 ≤ ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ → g (y.map x) = x := by
    intro x hx
    set z := y.map x with hz
    have h1 := norm_coe_disc_le z.1
    have h₁ : ¬‖(z.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 - ((1 : unitInterval) : ℝ) / 2 := by
      rw [Icc.coe_one]
      intro h
      linarith
    have h₂ : 2 * (‖(z.1 : EuclideanSpace ℝ (Fin k))‖ - 1 + ((1 : unitInterval) : ℝ) / 2) =
        2 * ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ - 1 := by
      rw [Icc.coe_one]
      ring
    have h₃ : ¬2 * ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ - 1 ≤ 1 / 4 := by
      intro h
      linarith
    have h₄ : ρ (2 * ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ - 1) =
        ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ := by
      rw [hρ]
      dsimp only
      rw [show (2 * ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ - 1 + 1) / 2 =
        ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ by ring]
      exact max_eq_right ((min_le_right _ _).trans (by linarith))
    have h₅ : pt ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ z = z := by
      refine Prod.ext (Subtype.ext ?_) rfl
      have h₆ : ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ • w z = z.1 := by
        rw [hw]
        exact smul_inv_smul₀ (by intro h; linarith) _
      change ((discPoint _ : Disc k) : EuclideanSpace ℝ (Fin k)) = z.1
      rw [h₆, discPoint_of_le h1]
    change G (1, z) = x
    rw [hG]
    dsimp only
    rw [ite_eq_right h₁, h₂, hΓ]
    dsimp only
    rw [ite_eq_right h₃, h₄, h₅]
    exact hef x (show y.map x ∈ O from lt_of_lt_of_le (by norm_num) (hz ▸ hx))
  refine ⟨g, fun z hz => ?_, hgf, ?_⟩
  · have hzO : z ∈ O := lt_of_lt_of_le (by norm_num) hz
    have h₁ : y.map (e z) = z := hfe z hzO
    have h₂ := hgf (e z) (h₁.symm ▸ hz)
    rw [h₁] at h₂
    rw [h₂, h₁]
  · have h₁ : g₀.Homotopic g :=
      ⟨{ toContinuousMap := ⟨G, hGc⟩, map_zero_left := hg0, map_one_left := fun _ => rfl }⟩
    exact (ContinuousMap.Homotopic.comp h₁.symm (ContinuousMap.Homotopic.refl y.map)).trans ⟨K⟩

end Inverse

section CollarDerivative

variable {k n : ℕ}

theorem injective_mfderiv_collarCoord {O : Opens (HandleSphere k)} (a : collarDomain k n O) :
    Injective (mfderiv (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
      (collarCoord (j := k) (n := n) (O := O)) a) := by
  cases k with
  | zero => exact isEmptyElim a.1.1
  | succ m =>
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let L : (Fin (m + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (m + 1) => ℝ).symm.toContinuousLinearMap
    let Pm : (Fin (m + 1) → ℝ) × (Fin n → ℝ) →
        EuclideanSpace ℝ (Fin (m + 1)) × (Fin n → ℝ) × ℝ :=
      fun q => (‖L q.1‖⁻¹ • L q.1, q.2, 2 * (1 - ‖L q.1‖))
    let c₁ : HandleSphere (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := Subtype.val
    let c₂ : (Fin n → ℝ) → (Fin n → ℝ) := id
    let c₃ : unitInterval → ℝ := Subtype.val
    let Jm := Prod.map c₁ (Prod.map c₂ c₃)
    have hn : ∀ b : collarDomain (m + 1) n O,
        L (collarCoord b).1 = (1 - (b.1.2.2 : ℝ) / 2) • (b.1.1 : EuclideanSpace ℝ (Fin (m + 1))) ∧
          ‖L (collarCoord b).1‖ = 1 - (b.1.2.2 : ℝ) / 2 := by
      intro b
      have h₁ : L (collarCoord b).1 =
          (1 - (b.1.2.2 : ℝ) / 2) • (b.1.1 : EuclideanSpace ℝ (Fin (m + 1))) := rfl
      have h₂ : (b.1.2.2 : ℝ) < 1 := b.2.2
      refine ⟨h₁, ?_⟩
      rw [h₁, norm_smul, norm_coe_sphere, mul_one, Real.norm_of_nonneg (by linarith)]
    have hpos : ∀ b : collarDomain (m + 1) n O, 0 < 1 - (b.1.2.2 : ℝ) / 2 := fun b => by
      have h₂ : (b.1.2.2 : ℝ) < 1 := b.2.2
      linarith
    have hcomp : (fun b => Pm (collarCoord b)) =
        fun b : collarDomain (m + 1) n O => Jm b.1 := by
      funext b
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · change ‖L (collarCoord b).1‖⁻¹ • L (collarCoord b).1 = (b.1.1 : EuclideanSpace ℝ _)
        rw [(hn b).2, (hn b).1, inv_smul_smul₀ (hpos b).ne']
      · change 2 * (1 - ‖L (collarCoord b).1‖) = (b.1.2.2 : ℝ)
        rw [(hn b).2]
        ring
    have hPm : DifferentiableAt ℝ Pm (collarCoord a) := by
      have hne : L (collarCoord a).1 ≠ 0 := by
        rw [← norm_pos_iff, (hn a).2]
        exact hpos a
      have h₁ : DifferentiableAt ℝ (fun q : (Fin (m + 1) → ℝ) × (Fin n → ℝ) => L q.1)
          (collarCoord a) := L.differentiableAt.comp _ differentiableAt_fst
      have h₂ := h₁.norm ℝ hne
      exact ((h₂.inv (norm_ne_zero_iff.2 hne)).smul h₁).prodMk
        (differentiableAt_snd.prodMk (((differentiableAt_const _).sub h₂).const_mul _))
    have hcc : MDifferentiableAt (collarModel (m + 1) n) 𝓘(ℝ, (Fin (m + 1) → ℝ) × (Fin n → ℝ))
        (collarCoord (j := m + 1) (n := n) (O := O)) a := by
      have key : ContMDiff (collarModel (m + 1) n)
          𝓘(ℝ, (Fin (m + 1) → ℝ) × (Fin n → ℝ)) ∞
          (fun y : HandleSphere (m + 1) × (Fin n → ℝ) × unitInterval =>
            (WithLp.ofLp ((1 - (y.2.2 : ℝ) / 2) • (y.1 : EuclideanSpace ℝ (Fin (m + 1)))),
              y.2.1)) := by
        have h₁ : ContMDiff (collarModel (m + 1) n) 𝓘(ℝ, ℝ) ∞
            (fun y : HandleSphere (m + 1) × (Fin n → ℝ) × unitInterval =>
              1 - (y.2.2 : ℝ) / 2) := by
          have h : ContDiff ℝ ∞ (fun s : ℝ => 1 - s / 2) :=
            contDiff_const.sub (contDiff_id.div_const 2)
          exact h.contMDiff.comp (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd))
        have h₂ : ContMDiff (collarModel (m + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
            (fun y : HandleSphere (m + 1) × (Fin n → ℝ) × unitInterval =>
              (y.1 : EuclideanSpace ℝ (Fin (m + 1)))) :=
          (contMDiff_coe_handleSphere (m + 1)).comp contMDiff_fst
        have h₃ : ContMDiff (collarModel (m + 1) n) 𝓘(ℝ, Fin n → ℝ) ∞
            (fun y : HandleSphere (m + 1) × (Fin n → ℝ) × unitInterval => y.2.1) :=
          contMDiff_fst.comp contMDiff_snd
        exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (m + 1) => ℝ).contDiff.contMDiff.comp
          (h₁.smul h₂)).prodMk_space h₃
      exact ((key.comp contMDiff_subtype_val) a).mdifferentiableAt (by simp)
    have hc₁ : MDifferentiableAt (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) c₁ a.1.1 :=
      (contMDiff_coe_sphere (n := m) (m := ∞) a.1.1).mdifferentiableAt (by simp)
    have hc₂ : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) c₂ a.1.2.1 :=
      mdifferentiableAt_id
    have hc₃ : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) c₃ a.1.2.2 :=
      (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞) a.1.2.2).mdifferentiableAt
        (by simp)
    have hJm := hc₁.hasMFDerivAt.prodMap (hc₂.hasMFDerivAt.prodMap hc₃.hasMFDerivAt)
    have hval : MDifferentiableAt (collarModel (m + 1) n) (collarModel (m + 1) n)
        (Subtype.val : collarDomain (m + 1) n O → _) a :=
      (contMDiff_subtype_val (n := ∞) a).mdifferentiableAt (by simp)
    have d₁ := hPm.hasFDerivAt.hasMFDerivAt.comp a hcc.hasMFDerivAt
    have d₂ := hJm.comp a hval.hasMFDerivAt
    have key := hasMFDerivAt_unique (d₁.congr_of_eventuallyEq
      (Eventually.of_forall fun b => (congrFun hcomp b).symm)) d₂
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h₁ := DFunLike.congr_fun key v
    set u := mfderiv (collarModel (m + 1) n) (collarModel (m + 1) n)
      (Subtype.val : collarDomain (m + 1) n O → _) a v with hu
    have h₂ : (mfderiv (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) c₁ a.1.1 u.1,
        mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) c₂ a.1.2.1 u.2.1,
        mfderiv (𝓡∂ 1) 𝓘(ℝ) c₃ a.1.2.2 u.2.2) = 0 := by
      have h₆ : mfderiv (𝓘(ℝ, Fin n → ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ))
          (Prod.map c₂ c₃) a.1.2 = (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) c₂ a.1.2.1).prodMap
            (mfderiv (𝓡∂ 1) 𝓘(ℝ) c₃ a.1.2.2) := mfderiv_prodMap hc₂ hc₃
      change (mfderiv (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) c₁ a.1.1 u.1,
        ((mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) c₂ a.1.2.1).prodMap
          (mfderiv (𝓡∂ 1) 𝓘(ℝ) c₃ a.1.2.2)) u.2) = 0
      rw [← h₆]
      refine h₁.symm.trans ?_
      change fderiv ℝ Pm (collarCoord a) (mfderiv (collarModel (m + 1) n)
        𝓘(ℝ, (Fin (m + 1) → ℝ) × (Fin n → ℝ)) collarCoord a v) = 0
      rw [hv]
      exact map_zero _
    obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 h₂
    obtain ⟨h₄, h₅⟩ := Prod.ext_iff.1 h₄
    have e₁ : u.1 = 0 := injective_mvfderiv_subtypeVal_sphere (n := m) a.1.1
      (h₃.trans (map_zero (mfderiv (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) c₁ a.1.1)).symm)
    have e₂ : u.2.1 = 0 := by
      have h₆ : mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) c₂ a.1.2.1 =
          ContinuousLinearMap.id ℝ (Fin n → ℝ) := mfderiv_id
      rw [h₆] at h₄
      exact h₄
    have e₃ : u.2.2 = 0 := (dtau_bijective a.1.2.2).1 (h₅.trans (map_zero (dtau a.1.2.2)).symm)
    have e₄ : u = 0 := Prod.ext e₁ (Prod.ext e₂ e₃)
    exact (bijective_mfderiv_val (I := collarModel (m + 1) n) (collarDomain (m + 1) n O) a).1
      (e₄.trans (map_zero (mfderiv (collarModel (m + 1) n) (collarModel (m + 1) n)
        (Subtype.val : collarDomain (m + 1) n O → _) a)).symm)

theorem exists_collarDerivative {M : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (k + n)) M] [IsManifold (manifoldModel (k + n)) ∞ M]
    {f : C(M, Target k n)} (c : Collar f ⊤) :
    ∃ L : M → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ),
      (∀ x ∈ range c.toFun, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ ContinuousOn
        (fun p : TangentBundle (manifoldModel (k + n)) M =>
          L p.proj (show Fin (k + n) → ℝ from p.2)) (Bundle.TotalSpace.proj ⁻¹' W)) ∧
      (∀ x ∈ range c.toFun, Injective (L x)) ∧
      ∀ a (v : TangentSpace (collarModel k n) a),
        L (c.toFun a) (mfderiv (collarModel k n) (manifoldModel (k + n)) c.toFun a v) =
          appendStab k n (mfderiv (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
            collarCoord a v) := by
  set J := manifoldModel (k + n) with hJ
  set cc : collarDomain k n ⊤ → (Fin (k + n) → ℝ) := fun a => appendStab k n (collarCoord a)
    with hcc
  have hccm : ContMDiff (collarModel k n) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ cc := by
    have key : ContMDiff (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) ∞
        (fun y : HandleSphere k × (Fin n → ℝ) × unitInterval =>
          (WithLp.ofLp ((1 - (y.2.2 : ℝ) / 2) • (y.1 : EuclideanSpace ℝ (Fin k))), y.2.1)) := by
      have h₁ : ContMDiff (collarModel k n) 𝓘(ℝ, ℝ) ∞
          (fun y : HandleSphere k × (Fin n → ℝ) × unitInterval => 1 - (y.2.2 : ℝ) / 2) := by
        have h : ContDiff ℝ ∞ (fun s : ℝ => 1 - s / 2) :=
          contDiff_const.sub (contDiff_id.div_const 2)
        exact h.contMDiff.comp (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd))
      have h₂ : ContMDiff (collarModel k n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
          (fun y : HandleSphere k × (Fin n → ℝ) × unitInterval =>
            (y.1 : EuclideanSpace ℝ (Fin k))) :=
        (contMDiff_coe_handleSphere k).comp contMDiff_fst
      have h₃ : ContMDiff (collarModel k n) 𝓘(ℝ, Fin n → ℝ) ∞
          (fun y : HandleSphere k × (Fin n → ℝ) × unitInterval => y.2.1) :=
        contMDiff_fst.comp contMDiff_snd
      exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).contDiff.contMDiff.comp
        (h₁.smul h₂)).prodMk_space h₃
    exact (appendStab k n).contDiff.contMDiff.comp (key.comp contMDiff_subtype_val)
  have hsec : ∀ a, ∃ (W : Set M) (s : M → collarDomain k n ⊤), IsOpen W ∧ c.toFun a ∈ W ∧
      s (c.toFun a) = a ∧ (∀ z ∈ W, c.toFun (s z) = z) ∧
      ContMDiffOn J (collarModel k n) ∞ s W ∧ ∀ᶠ b in 𝓝 a, s (c.toFun b) = b := by
    intro a
    obtain ⟨Φ, ha, he⟩ := exists_partialDiffeomorph (c.isLocalDiffeomorph a)
    have h₁ : c.toFun a = Φ.toFun a := he ha
    refine ⟨Φ.target, Φ.invFun, Φ.open_target, h₁ ▸ Φ.map_source' ha, h₁ ▸ Φ.left_inv' ha,
      fun z hz => ?_, Φ.contMDiffOn_invFun, ?_⟩
    · exact (he (Φ.map_target' hz)).trans (Φ.right_inv' hz)
    · filter_upwards [Φ.open_source.mem_nhds ha] with b hb
      rw [he hb]
      exact Φ.left_inv' hb
  choose W s hWo haW hsa hcs hsm hsc using hsec
  have huniq : ∀ (x : M) (s₁ s₂ : M → collarDomain k n ⊤), MDifferentiableAt J (collarModel k n) s₁ x →
      MDifferentiableAt J (collarModel k n) s₂ x → (∀ᶠ z in 𝓝 x, c.toFun (s₁ z) = z) →
      (∀ᶠ z in 𝓝 x, c.toFun (s₂ z) = z) →
      mfderiv J 𝓘(ℝ, Fin (k + n) → ℝ) (cc ∘ s₁) x =
        mfderiv J 𝓘(ℝ, Fin (k + n) → ℝ) (cc ∘ s₂) x := by
    intro x s₁ s₂ h₁ h₂ e₁ e₂
    have heq : ∀ᶠ z in 𝓝 x, (s₁ z).1.1 = (s₂ z).1.1 ∧
        torusMk (s₁ z).1.2.1 = torusMk (s₂ z).1.2.1 ∧ (s₁ z).1.2.2 = (s₂ z).1.2.2 := by
      filter_upwards [e₁, e₂] with z hz₁ hz₂
      exact (c.eq_iff _ _).1 (hz₁.trans hz₂.symm)
    have hcont : ∀ s' : M → collarDomain k n ⊤, MDifferentiableAt J (collarModel k n) s' x →
        ContinuousAt (fun z => (s' z).1.2.1) x := fun s' h =>
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).continuousAt.comp
        h.continuousAt
    obtain ⟨m, hm⟩ := exists_eventually_eq_add_intCast (hcont s₁ h₁) (hcont s₂ h₂)
      (heq.mono fun z hz => hz.2.1)
    have hev : cc ∘ s₁ =ᶠ[𝓝 x]
        (cc ∘ s₂) + fun _ => appendStab k n (0, fun i => (m i : ℝ)) := by
      filter_upwards [heq, hm] with z hz hz'
      have h₃ : collarCoord (s₁ z) = collarCoord (s₂ z) + (0, fun i => (m i : ℝ)) := by
        refine Prod.ext ?_ hz'
        change _ = _ + 0
        rw [add_zero]
        change WithLp.ofLp ((1 - ((s₁ z).1.2.2 : ℝ) / 2) •
            ((s₁ z).1.1 : EuclideanSpace ℝ (Fin k))) =
          WithLp.ofLp ((1 - ((s₂ z).1.2.2 : ℝ) / 2) • ((s₂ z).1.1 : EuclideanSpace ℝ (Fin k)))
        rw [hz.1, hz.2.2]
      change appendStab k n (collarCoord (s₁ z)) =
        appendStab k n (collarCoord (s₂ z)) + appendStab k n (0, fun i => (m i : ℝ))
      rw [h₃, map_add]
    have h₄ : MDifferentiableAt J 𝓘(ℝ, Fin (k + n) → ℝ) (cc ∘ s₂) x :=
      ((hccm _).mdifferentiableAt (by simp)).comp x h₂
    have h₅ := h₄.hasMFDerivAt.add (hasMFDerivAt_const (I := J)
      (I' := 𝓘(ℝ, Fin (k + n) → ℝ)) (appendStab k n (0, fun i => (m i : ℝ))) x)
    exact (h₅.congr_of_eventuallyEq hev).mfderiv.trans (add_zero (M := (Fin (k + n) → ℝ) →L[ℝ]
      (Fin (k + n) → ℝ)) _)
  have hsd : ∀ a, ∀ x ∈ W a, MDifferentiableAt J (collarModel k n) (s a) x ∧
      ∀ᶠ z in 𝓝 x, c.toFun (s a z) = z := by
    intro a x hx
    refine ⟨((hsm a).contMDiffAt ((hWo a).mem_nhds hx)).mdifferentiableAt (by simp), ?_⟩
    filter_upwards [(hWo a).mem_nhds hx] with z hz
    exact hcs a z hz
  classical
  set L : M → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) := fun x =>
    if h : ∃ a, c.toFun a = x then mfderiv J 𝓘(ℝ, Fin (k + n) → ℝ) (cc ∘ s h.choose) x else 0
    with hL
  have hLeq : ∀ a, ∀ x ∈ W a,
      L x = mfderiv J 𝓘(ℝ, Fin (k + n) → ℝ) (cc ∘ s a) x := by
    intro a x hx
    have h : ∃ b, c.toFun b = x := ⟨s a x, hcs a x hx⟩
    have hx' : x ∈ W h.choose := by
      have := haW h.choose
      rwa [h.choose_spec] at this
    exact (dite_eq_left h).trans
      (huniq x _ _ (hsd _ x hx').1 (hsd _ x hx).1 (hsd _ x hx').2 (hsd _ x hx).2)
  have hkey : ∀ a (v : TangentSpace (collarModel k n) a),
      L (c.toFun a) (mfderiv (collarModel k n) J c.toFun a v) =
        appendStab k n (mfderiv (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
          collarCoord a v) := by
    intro a v
    have hcd : MDifferentiableAt (collarModel k n) J c.toFun a :=
      (c.isLocalDiffeomorph a).mdifferentiableAt (by simp)
    have h₁ : MDifferentiableAt J 𝓘(ℝ, Fin (k + n) → ℝ) (cc ∘ s a) (c.toFun a) :=
      ((hccm _).mdifferentiableAt (by simp)).comp _ (hsd a _ (haW a)).1
    have h₂ := mfderiv_comp_apply a h₁ hcd v
    have h₃ : (cc ∘ s a) ∘ c.toFun =ᶠ[𝓝 a] cc := by
      filter_upwards [hsc a] with b hb
      exact congrArg cc hb
    have h₄ : MDifferentiableAt (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
        (collarCoord (j := k) (n := n) (O := ⊤)) a := by
      have h₅ := (appendStab k n).symm.differentiableAt.mdifferentiableAt.comp a
        ((hccm a).mdifferentiableAt (by simp))
      refine h₅.congr_of_eventuallyEq (Eventually.of_forall fun b => ?_)
      exact ((appendStab k n).symm_apply_apply _).symm
    have h₆ := mfderiv_comp_apply a
      ((appendStab k n).differentiableAt (x := collarCoord a)).mdifferentiableAt h₄ v
    refine (DFunLike.congr_fun (hLeq a _ (haW a)) _).trans (h₂.symm.trans
      ((DFunLike.congr_fun h₃.mfderiv_eq v).trans (h₆.trans ?_)))
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  refine ⟨L, ?_, ?_, hkey⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨W a, hWo a, haW a, ?_⟩
    have hm : ContMDiffOn J 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (cc ∘ s a) (W a) :=
      hccm.comp_contMDiffOn (hsm a)
    have h₁ := hm.continuousOn_tangentMapWithin (by simp) (hWo a).uniqueMDiffOn
    have h₂ := continuous_snd.comp_continuousOn ((tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, Fin (k + n) → ℝ)).continuous.comp_continuousOn h₁)
    refine h₂.congr fun p hp => ?_
    rw [hLeq a p.proj hp]
    change _ = mfderivWithin J 𝓘(ℝ, Fin (k + n) → ℝ) (cc ∘ s a) (W a) p.proj p.2
    rw [mfderivWithin_of_isOpen (hWo a) hp]
    rfl
  · rintro _ ⟨a, rfl⟩
    have hb := (c.isLocalDiffeomorph a)
    have hbij : Bijective (mfderiv (collarModel k n) J c.toFun a) := by
      have h := (hb.mfderivToContinuousLinearEquiv (by simp)).bijective
      rw [← hb.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact h
    intro u v huv
    obtain ⟨u', hu'⟩ := hbij.2 u
    obtain ⟨v', hv'⟩ := hbij.2 v
    rw [← hu', ← hv']
    refine congrArg _ (injective_mfderiv_collarCoord a ((appendStab k n).injective ?_))
    refine (hkey a u').symm.trans (Eq.trans ?_ (hkey a v'))
    rw [hu', hv']
    exact huv

end CollarDerivative

section Normal

theorem inner_appendStab_zero (p q : ℕ) (x : Fin p → ℝ) (z : Fin q → ℝ) :
    ⟪WithLp.toLp 2 (appendStab p q (x, 0)), WithLp.toLp 2 (appendStab p q (0, z))⟫_ℝ = 0 := by
  have h₁ : ∀ (a : Fin p → ℝ) (b : Fin q → ℝ) i, appendStab p q (a, b) (Fin.castAdd q i) = a i := by
    intro a b i
    change Sum.elim a b (finSumFinEquiv.symm (Fin.castAdd q i)) = a i
    rw [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
  have h₂ : ∀ (a : Fin p → ℝ) (b : Fin q → ℝ) i, appendStab p q (a, b) (Fin.natAdd p i) = b i := by
    intro a b i
    change Sum.elim a b (finSumFinEquiv.symm (Fin.natAdd p i)) = b i
    rw [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
  rw [PiLp.inner_apply, Fin.sum_univ_add]
  simp [h₁, h₂]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

theorem continuous_starProjection_tangent {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {B : (x : M) → TangentSpace I x →L[ℝ] W}
    (hB : Continuous fun p : TangentBundle I M => B p.proj p.2) (hi : ∀ x, Injective (B x)) :
    Continuous fun x => (LinearMap.range (B x).toLinearMap).starProjection := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  set τ := trivializationAt E (TangentSpace I) x₀ with hτ
  let C : M → E →L[ℝ] W := fun y => (B y).comp (τ.symmL ℝ y)
  have hC : ContinuousOn C τ.baseSet := by
    refine continuousOn_clm_apply.2 fun v => ?_
    have h₁ : ContinuousOn (fun y => (⟨y, τ.symm y v⟩ : TangentBundle I M)) τ.baseSet :=
      τ.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
        fun y hy => ⟨hy, mem_univ _⟩
    exact (hB.comp_continuousOn h₁).congr fun y hy => congrArg (B y) (τ.symmL_apply hy v)
  have hsurj : ∀ y ∈ τ.baseSet, LinearMap.range (C y).toLinearMap =
      LinearMap.range (B y).toLinearMap := by
    intro y hy
    refine LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun v => ?_)
    exact ⟨τ.continuousLinearMapAt ℝ y v, τ.symmL_continuousLinearMapAt hy v⟩
  have hinj : ∀ y ∈ τ.baseSet, Injective (C y) := by
    intro y hy
    refine (hi y).comp fun u v huv => ?_
    have h := congrArg (τ.continuousLinearMapAt ℝ y) huv
    exact (τ.continuousLinearMapAt_symmL hy u).symm.trans
      (h.trans (τ.continuousLinearMapAt_symmL hy v))
  let ε : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq
    finrank_euclideanSpace_fin
  have h := Odd.continuousOn_starProjection_range
    (A := fun y => (C y).comp ε.toContinuousLinearMap) (s := τ.baseSet)
    (hC.clm_comp continuousOn_const) (fun y hy => (hinj y hy).comp ε.injective)
  have hmem : τ.baseSet ∈ 𝓝 x₀ :=
    τ.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
  refine (h.continuousAt hmem).congr ?_
  filter_upwards [hmem] with y hy
  have e : LinearMap.range ((C y).comp ε.toContinuousLinearMap).toLinearMap =
      LinearMap.range (B y).toLinearMap :=
    (LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range ε.toLinearEquiv)).trans
      (hsurj y hy)
  simp only [e]

end Normal

theorem exists_stableFraming_of_structure {k n : ℕ} (y : StructureRep k n) :
    ∃ (ξ : Coefficient k n ⊤)
      (F : StableFraming (manifoldModel (k + n)) (ξ.bundle.pullback y.map) 0),
      ∀ b : collarDomain k n ⊤, (b.1.2.2 : ℝ) ≤ 1 / 2 → ∀ v w u,
        F.toFun (y.collar.toFun b)
            (mfderiv (collarModel k n) (manifoldModel (k + n)) y.collar.toFun b v, w, u) =
          (appendStab k n (mfderiv (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
            collarCoord b v), ξ.triv (y.map (y.collar.toFun b)) w, u) := by
  set J := manifoldModel (k + n) with hJ
  obtain ⟨g, hfg, hgf, ⟨K⟩⟩ := exists_collar_homotopyInverse y
  obtain ⟨L, hLc, hLi, hLkey⟩ := exists_collarDerivative y.collar
  obtain ⟨N, F, hF, -, hFi⟩ := exists_embedding_euclidean_of_compact (I := J) (M := y.manifold)
  let eN : EuclideanSpace ℝ (Fin N) ≃L[ℝ] (Fin N → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  set D : y.manifold → (Fin (k + n) → ℝ) →L[ℝ] (Fin N → ℝ) := fun x =>
    eN.toContinuousLinearMap.comp (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) F x) with hD
  set ρ : y.manifold → ℝ := fun x =>
    max 0 (min 1 (8 * ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ - 5)) with hρ
  have hρc : Continuous ρ := continuous_const.max (continuous_const.min
    ((continuous_const.mul (continuous_norm.comp (continuous_subtype_val.comp
      (continuous_fst.comp y.map.continuous)))).sub continuous_const))
  have hρ1 : ∀ x, 3 / 4 ≤ ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ → ρ x = 1 := by
    intro x hx
    rw [hρ]
    dsimp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hmem : ∀ x, 1 / 2 < ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ →
      x ∈ range y.collar.toFun := fun x hx => exists_collar_eq y hx
  have hρ0 : ∀ x, ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ < 5 / 8 → ρ x = 0 := by
    intro x hx
    rw [hρ]
    dsimp only
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hρU : ∀ x, ρ x = 1 → x ∈ range y.collar.toFun := by
    intro x hx
    refine hmem x (lt_of_not_ge fun h => ?_)
    rw [hρ0 x (lt_of_le_of_lt h (by norm_num))] at hx
    exact zero_ne_one hx
  set a := k + n + N with ha
  set ap := appendStab (k + n) N with hap
  set A : y.manifold → (Fin (k + n) → ℝ) →L[ℝ] (Fin a → ℝ) := fun x =>
    ap.toContinuousLinearMap.comp ((ρ x • L x).prod ((1 - ρ x) • D x)) with hA
  have hAapply : ∀ x v, A x v = ap (ρ x • L x v, (1 - ρ x) • D x v) := fun _ _ => rfl
  have hAi : ∀ x, Injective (A x) := by
    intro x
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hAapply, ← map_zero ap] at hv
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (ap.injective hv)
    by_cases h : ρ x = 1
    · change ρ x • L x v = 0 at h₁
      rw [h, one_smul] at h₁
      exact hLi x (hρU x h) (h₁.trans (map_zero (L x)).symm)
    · change (1 - ρ x) • D x v = 0 at h₂
      have h₃ : D x v = 0 := (smul_eq_zero.1 h₂).resolve_left (sub_ne_zero.2 (Ne.symm h))
      have h₄ : mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) F x v = 0 :=
        eN.injective (h₃.trans (map_zero eN).symm)
      exact hFi x (h₄.trans (map_zero (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) F x)).symm)
  have hAc : Continuous fun p : TangentBundle J y.manifold =>
      A p.proj (show Fin (k + n) → ℝ from p.2) := by
    have hproj : Continuous fun p : TangentBundle J y.manifold => p.proj :=
      FiberBundle.continuous_proj _ _
    have h₁ : Continuous fun p : TangentBundle J y.manifold =>
        D p.proj (show Fin (k + n) → ℝ from p.2) := by
      have h := ContMDiff.continuous_tangentMap (n := ∞) hF (by simp)
      exact eN.continuous.comp (continuous_snd.comp ((tangentBundleModelSpaceHomeomorph
        𝓘(ℝ, EuclideanSpace ℝ (Fin N))).continuous.comp h))
    have h₂ : Continuous fun p : TangentBundle J y.manifold =>
        ρ p.proj • L p.proj (show Fin (k + n) → ℝ from p.2) := by
      refine continuous_iff_continuousAt.2 fun p => ?_
      by_cases h : 1 / 2 < ‖((y.map p.proj).1 : EuclideanSpace ℝ (Fin k))‖
      · obtain ⟨W, hW, hp, hc⟩ := hLc p.proj (hmem _ h)
        exact (hρc.comp hproj).continuousAt.smul
          (hc.continuousAt ((hW.preimage hproj).mem_nhds hp))
      · have hev : ∀ᶠ q : TangentBundle J y.manifold in 𝓝 p,
            ‖((y.map q.proj).1 : EuclideanSpace ℝ (Fin k))‖ < 5 / 8 :=
          (continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp
            (y.map.continuous.comp hproj)))).continuousAt.eventually_lt_const
              (lt_of_le_of_lt (not_lt.1 h) (by norm_num))
        refine (continuousAt_const (y := (0 : Fin (k + n) → ℝ))).congr ?_
        filter_upwards [hev] with q hq
        rw [hρ0 _ hq, zero_smul]
    exact ap.continuous.comp (h₂.prodMk ((continuous_const.sub (hρc.comp hproj)).smul h₁))
  let e : EuclideanSpace ℝ (Fin a) ≃L[ℝ] (Fin a → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  set B : (x : y.manifold) → TangentSpace J x →L[ℝ] EuclideanSpace ℝ (Fin a) := fun x =>
    e.symm.toContinuousLinearMap.comp (A x) with hB
  set R : y.manifold → Submodule ℝ (EuclideanSpace ℝ (Fin a)) := fun x =>
    LinearMap.range (B x).toLinearMap with hR'
  have hBi : ∀ x, Injective (B x) := fun x => e.symm.injective.comp (hAi x)
  have hR : ∀ x, finrank ℝ (R x) = k + n := fun x =>
    (LinearMap.finrank_range_of_inj (f := (B x).toLinearMap) (hBi x)).trans (finrank_fin_fun ℝ)
  have hPc : Continuous fun x => (R x).starProjection :=
    continuous_starProjection_tangent (B := B) (e.symm.continuous.comp hAc) hBi
  set Q : y.manifold → (Fin a → ℝ) →L[ℝ] (Fin a → ℝ) := fun x =>
    e.toContinuousLinearMap.comp
      (((R x)ᗮ.starProjection).comp e.symm.toContinuousLinearMap) with hQdef
  have hQc : Continuous Q := by
    have h : Continuous fun x => (R x)ᗮ.starProjection := by
      have e' : (fun x => (R x)ᗮ.starProjection) =
          fun x => ContinuousLinearMap.id ℝ _ - (R x).starProjection :=
        funext fun x => Submodule.starProjection_orthogonal (R x)
      rw [e']
      exact continuous_const.sub hPc
    exact continuous_const.clm_comp (h.clm_comp continuous_const)
  have hQ : ∀ x (w : Fin a → ℝ), Q x w = w ↔ e.symm w ∈ (R x)ᗮ := by
    intro x w
    change e ((R x)ᗮ.starProjection (e.symm w)) = w ↔ _
    rw [← Submodule.starProjection_eq_self_iff]
    exact ⟨fun h => e.injective (h.trans (e.apply_symm_apply w).symm),
      fun h => by rw [h, e.apply_symm_apply]⟩
  have hQQ : ∀ x w, Q x (Q x w) = Q x w := by
    intro x w
    rw [hQ]
    change e.symm (e _) ∈ _
    rw [e.symm_apply_apply]
    exact Submodule.starProjection_apply_mem _ _
  have hQr : ∀ x, finrank ℝ (LinearMap.range (Q x).toLinearMap) = N := by
    intro x
    have h₁ : LinearMap.range (Q x).toLinearMap = (R x)ᗮ.map e.toLinearEquiv.toLinearMap := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨w, rfl⟩
        exact ⟨_, Submodule.starProjection_apply_mem _ _, rfl⟩
      · rintro _ ⟨u, hu, rfl⟩
        refine ⟨e u, ?_⟩
        refine (hQ x (e u)).2 ?_
        rw [e.symm_apply_apply]
        exact hu
    rw [h₁, LinearEquiv.finrank_map_eq]
    have h₂ := Submodule.finrank_add_finrank_orthogonal (R x)
    rw [hR, finrank_euclideanSpace_fin] at h₂
    omega
  have hQ1 : ∀ x, ρ x = 1 → ∀ w, Q x w = ap (0, (ap.symm w).2) := by
    intro x hx w
    have hLs : Surjective (L x) :=
      (LinearMap.injective_iff_surjective (f := (L x).toLinearMap)).1 (hLi x (hρU x hx))
    have hAx : ∀ v, A x v = ap (L x v, 0) := fun v => by
      rw [hAapply, hx, one_smul, sub_self, zero_smul]
    have h₁ : e.symm (ap ((ap.symm w).1, 0)) ∈ R x := by
      obtain ⟨v, hv⟩ := hLs (ap.symm w).1
      refine ⟨v, ?_⟩
      change e.symm (A x v) = _
      rw [hAx, hv]
    have h₂ : e.symm (ap (0, (ap.symm w).2)) ∈ (R x)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨(v : Fin (k + n) → ℝ), rfl⟩
      change ⟪e.symm (A x v), e.symm (ap (0, (ap.symm w).2))⟫_ℝ = 0
      rw [hAx]
      exact inner_appendStab_zero _ _ _ _
    have h₃ : (R x)ᗮ.starProjection (e.symm w) = e.symm (ap (0, (ap.symm w).2)) := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero h₂ fun u hu => ?_
      have h₄ : e.symm w - e.symm (ap (0, (ap.symm w).2)) = e.symm (ap ((ap.symm w).1, 0)) := by
        rw [sub_eq_iff_eq_add, ← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add,
          Prod.mk.eta, ap.apply_symm_apply]
      rw [h₄]
      exact Submodule.inner_right_of_mem_orthogonal h₁ hu
    change e ((R x)ᗮ.starProjection (e.symm w)) = _
    rw [h₃, e.apply_symm_apply]
  obtain ⟨T, hT, -⟩ := exists_transport (X := y.manifold) (V := Fin a → ℝ)
    ⟨fun q => Q (K q), hQc.comp K.continuous⟩ (fun q v => hQQ (K q) v)
  have hTb : ∀ x, BijOn (T x) {w | Q (g (y.map x)) w = w} {w | Q x w = w} := by
    intro x
    have h := hT x
    change BijOn (T x) {w | Q (K (0, x)) w = w} {w | Q (K (1, x)) w = w} at h
    rwa [K.apply_zero, K.apply_one] at h
  set S := (appendStab (k + n) N).symm with hS
  set trivF : y.manifold → (Fin a → ℝ) →L[ℝ] (Fin N → ℝ) := fun x =>
    (ContinuousLinearMap.snd ℝ (Fin (k + n) → ℝ) (Fin N → ℝ)).comp
      (S.toContinuousLinearMap.comp ((T x).comp ((Q (g (y.map x))).comp (Q x)))) with htrivF
  have htrivc : Continuous trivF := continuous_const.clm_comp (continuous_const.clm_comp
    (T.continuous.clm_comp ((hQc.comp (g.continuous.comp y.map.continuous)).clm_comp hQc)))
  have hcore : ∀ z ∈ coreImage k n ⊤,
      3 / 4 ≤ ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ := by
    rintro z ⟨u, -, r, hr, hz⟩
    rw [hz, norm_smul, norm_coe_sphere, mul_one, Real.norm_of_nonneg (le_trans (by norm_num) hr.1)]
    exact hr.1
  let bundle : ProjectionBundle (Target k n) :=
    { amb := a
      rank := N
      proj := ⟨fun z => Q (g z), hQc.comp g.continuous⟩
      idem := fun z => ContinuousLinearMap.ext fun w => hQQ (g z) w
      finrank_range := fun z => hQr (g z) }
  let ξ : Coefficient k n ⊤ :=
    { bundle := bundle
      triv := ⟨fun z => trivF (g z), htrivc.comp g.continuous⟩
      triv_proj := fun z w => by
        change trivF (g z) (Q (g z) w) = trivF (g z) w
        change (S (T (g z) (Q (g (y.map (g z))) (Q (g z) (Q (g z) w))))).2 =
          (S (T (g z) (Q (g (y.map (g z))) (Q (g z) w)))).2
        rw [hQQ]
      bijOn_triv := fun z hz => by
        have h34 := hcore z hz
        set x := g z with hx
        have hfx : y.map x = z := hfg z h34
        have h34' : 3 / 4 ≤ ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ := hfx.symm ▸ h34
        have hgx : g (y.map x) = x := hgf x h34'
        have hρx := hρ1 x h34'
        have hTx := hTb x
        rw [hgx] at hTx
        have htv : ∀ w, Q x w = w → trivF x w = (S (T x w)).2 := by
          intro w hw
          change (S (T x (Q (g (y.map x)) (Q x w)))).2 = _
          rw [hgx, hw, hw]
        have hsnd : BijOn (fun w => (S w).2) {w | Q x w = w} univ := by
          refine ⟨fun _ _ => mem_univ _, fun u hu v hv huv => ?_, fun v _ => ?_⟩
          · change (S u).2 = (S v).2 at huv
            rw [← show Q x u = u from hu, ← show Q x v = v from hv, hQ1 x hρx, hQ1 x hρx]
            exact congrArg (fun t => ap (0, t)) huv
          · have h₁ : (S (ap (0, v))).2 = v := by rw [hS, ← hap, ap.symm_apply_apply]
            refine ⟨ap (0, v), ?_, h₁⟩
            change Q x (ap (0, v)) = ap (0, v)
            rw [hQ1 x hρx]
            exact congrArg (fun t => ap (0, t)) h₁
        refine (hsnd.comp hTx).congr fun w hw => ?_
        exact (htv w hw).symm }
  set Φ : (x : y.manifold) → (TangentSpace J x × (Fin a → ℝ) × (Fin 0 → ℝ)) →L[ℝ]
      (Fin (k + n) → ℝ) × (Fin N → ℝ) × (Fin 0 → ℝ) := fun x =>
    let V : (TangentSpace J x × (Fin a → ℝ) × (Fin 0 → ℝ)) →L[ℝ] (Fin a → ℝ) :=
      (show TangentSpace J x →L[ℝ] (Fin a → ℝ) from A x).comp (ContinuousLinearMap.fst ℝ _ _) +
        ((Q x).comp ((T x).comp (Q (g (y.map x))))).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    (ContinuousLinearEquiv.prodAssoc ℝ (Fin (k + n) → ℝ) (Fin N → ℝ)
        (Fin 0 → ℝ)).toContinuousLinearMap.comp
      ((S.toContinuousLinearMap.comp V).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) with hΦ
  have hΦa : ∀ x (v : TangentSpace J x) w u, Φ x (v, w, u) =
      ((S (A x v + Q x (T x (Q (g (y.map x)) w)))).1,
        (S (A x v + Q x (T x (Q (g (y.map x)) w)))).2, u) := fun _ _ _ _ => rfl
  let framing : StableFraming J (ξ.bundle.pullback y.map) 0 :=
    { toFun := Φ
      continuous := by
        have hproj : Continuous fun p : TangentBundle J y.manifold ×
            (Fin a → ℝ) × (Fin 0 → ℝ) => p.1.proj :=
          (FiberBundle.continuous_proj _ _).comp continuous_fst
        have h₁ : Continuous fun p : TangentBundle J y.manifold × (Fin a → ℝ) × (Fin 0 → ℝ) =>
            A p.1.proj (show Fin (k + n) → ℝ from p.1.2) +
              Q p.1.proj (T p.1.proj (Q (g (y.map p.1.proj)) p.2.1)) :=
          (hAc.comp continuous_fst).add ((hQc.comp hproj).clm_apply ((T.continuous.comp
            hproj).clm_apply ((hQc.comp (g.continuous.comp (y.map.continuous.comp
              hproj))).clm_apply (continuous_fst.comp continuous_snd))))
        have h₂ := S.continuous.comp h₁
        have h₃ : Continuous fun p : TangentBundle J y.manifold × (Fin a → ℝ) × (Fin 0 → ℝ) =>
            p.2.2 := continuous_snd.comp continuous_snd
        exact (continuous_fst.comp h₂).prodMk ((continuous_snd.comp h₂).prodMk h₃)
      apply_proj := fun x (v : Fin (k + n) → ℝ) (w : Fin a → ℝ) u =>
        (hΦa x v _ u).trans (Eq.trans (congrArg (fun z : Fin a → ℝ =>
          ((S (A x v + Q x (T x z))).1, (S (A x v + Q x (T x z))).2, u))
            (hQQ (g (y.map x)) w)) (hΦa x v w u).symm)
      bijOn := fun x => by
        refine ⟨fun _ _ => mem_univ _, ?_, ?_⟩
        · rintro ⟨v, w, c⟩ hw ⟨v', w', c'⟩ hw' h
          change Q (g (y.map x)) w = w at hw
          change Q (g (y.map x)) w' = w' at hw'
          replace h := (hΦa x v w c).symm.trans (h.trans (hΦa x v' w' c'))
          obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
          obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
          have h₄ := S.injective (Prod.ext h₁ h₂)
          have hq : Q x (T x w) = T x w := (hTb x).mapsTo hw
          have hq' : Q x (T x w') = T x w' := (hTb x).mapsTo hw'
          rw [hw, hw', hq, hq'] at h₄
          have h₅ : B x v + e.symm (T x w) = B x v' + e.symm (T x w') := by
            change e.symm (A x v) + e.symm (T x w) = e.symm (A x v') + e.symm (T x w')
            rw [← map_add, ← map_add, h₄]
          have hk : B x v - B x v' = e.symm (T x w') - e.symm (T x w) := by
            rw [sub_eq_sub_iff_add_eq_add, h₅, add_comm]
          have hR₁ : B x v - B x v' ∈ R x := sub_mem ⟨v, rfl⟩ ⟨v', rfl⟩
          have hR₂ : B x v - B x v' ∈ (R x)ᗮ :=
            hk ▸ sub_mem ((hQ _ _).1 hq') ((hQ _ _).1 hq)
          have h0 : B x v - B x v' = 0 :=
            inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hR₂ _ hR₁)
          have hvv : v = v' := hBi x (sub_eq_zero.1 h0)
          have hww : w = w' := by
            rw [h0, eq_comm, sub_eq_zero] at hk
            exact (hTb x).injOn hw hw' (e.symm.injective hk).symm
          exact Prod.ext hvv (Prod.ext hww h₃)
        · rintro ⟨y₁, y₂, c⟩ _
          set z := e.symm (S.symm (y₁, y₂)) with hz
          obtain ⟨v, hv⟩ := (R x).starProjection_apply_mem z
          have hm : z - (R x).starProjection z ∈ (R x)ᗮ :=
            Submodule.sub_starProjection_mem_orthogonal z
          have hq : Q x (e (z - (R x).starProjection z)) = e (z - (R x).starProjection z) :=
            (hQ _ _).2 (by rw [e.symm_apply_apply]; exact hm)
          obtain ⟨w, hw, hwT⟩ := (hTb x).surjOn hq
          refine ⟨(v, w, c), hw, ?_⟩
          have hsum : A x v + Q x (T x (Q (g (y.map x)) w)) = S.symm (y₁, y₂) := by
            have h₁ : A x v = e ((R x).starProjection z) := by
              rw [← hv]
              exact (e.apply_symm_apply _).symm
            rw [show Q (g (y.map x)) w = w from hw, hwT, hq, h₁, ← map_add, add_sub_cancel, hz,
              e.apply_symm_apply]
          refine (hΦa x v w c).trans ?_
          rw [hsum, S.apply_symm_apply]
          rfl }
  have framing_collar : ∀ b : collarDomain k n ⊤, (b.1.2.2 : ℝ) ≤ 1 / 2 → ∀ v w u,
      framing.toFun (y.collar.toFun b)
        (mfderiv (collarModel k n) J y.collar.toFun b v, w, u) =
      (appendStab k n (mfderiv (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) collarCoord b v),
        ξ.triv (y.map (y.collar.toFun b)) w, u) := by
    intro b hb v (w : Fin a → ℝ) u
    set x := y.collar.toFun b with hx
    have h34 : 3 / 4 ≤ ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ := by
      rw [hx, y.collar.map_toFun, norm_collarPoint]
      linarith
    have hρx := hρ1 x h34
    have hgx : g (y.map x) = x := hgf x h34
    set dv : Fin (k + n) → ℝ := mfderiv (collarModel k n) J y.collar.toFun b v with hdv
    have h₁ : A x dv = ap (L x dv, 0) := by
      rw [hAapply, hρx, one_smul, sub_self, zero_smul]
    have h₂ : S (A x dv + Q x (T x (Q (g (y.map x)) w))) =
        (L x dv, (S (T x (Q (g (y.map x)) w))).2) := by
      rw [h₁, hQ1 x hρx, ← map_add, Prod.mk_add_mk, add_zero, zero_add, hS, ← hap,
        ap.symm_apply_apply]
    have h₃ : L x dv = appendStab k n (mfderiv (collarModel k n)
        𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) collarCoord b v) := hLkey b v
    have h₄ : ξ.triv (y.map x) w = (S (T x (Q (g (y.map x)) w))).2 := by
      change trivF (g (y.map x)) w = _
      rw [hgx]
      change (S (T x (Q (g (y.map x)) (Q x w)))).2 = _
      rw [hgx, hQQ]
    change Φ x (dv, w, u) = _
    rw [hΦa, h₂, h₄, h₃]
  exact ⟨ξ, framing, framing_collar⟩

end Novikov.WallSurgery.Tori
