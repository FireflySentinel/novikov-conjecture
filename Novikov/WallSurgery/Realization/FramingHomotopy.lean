module

public import Novikov.WallSurgery.Normal.Frame

@[expose] public section

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal.StableFraming

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {η : ProjectionBundle M} {s t u N : ℕ}

theorem ext_toFun {F G : StableFraming I η s} (h : ∀ x p, F.toFun x p = G.toFun x p) : F = G := by
  have e : F.toFun = G.toFun := funext fun x => ContinuousLinearMap.ext (h x)
  cases F
  cases G
  subst e
  rfl

theorem homotopic_self (F : StableFraming I η s) : F.Homotopic F :=
  ⟨fun _ => F, rfl, rfl, F.continuous.comp continuous_snd⟩

theorem Homotopic.symm {F G : StableFraming I η s} (h : F.Homotopic G) : G.Homotopic F := by
  obtain ⟨Φ, h0, h1, hc⟩ := h
  refine ⟨fun t => Φ (unitInterval.symm t), ?_, ?_, ?_⟩
  · simpa only [unitInterval.symm_zero] using h1
  · simpa only [unitInterval.symm_one] using h0
  · exact hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)

theorem Homotopic.trans {F G K : StableFraming I η s} (h : F.Homotopic G) (h' : G.Homotopic K) :
    F.Homotopic K := by
  obtain ⟨Φ, h0, h1, hc⟩ := h
  obtain ⟨Ψ, k0, k1, kc⟩ := h'
  let a : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let b : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have ha : Continuous a :=
    continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have hb : Continuous b :=
    continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  have ha1 : ∀ t : unitInterval, (t : ℝ) = 1 / 2 → a t = 1 := fun t ht => by
    change projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)) = 1
    rw [ht, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
    rfl
  have hb0 : ∀ t : unitInterval, (t : ℝ) = 1 / 2 → b t = 0 := fun t ht => by
    change projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) = 0
    rw [ht, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left]
    rfl
  refine ⟨fun t => if (t : ℝ) ≤ 1 / 2 then Φ (a t) else Ψ (b t), ?_, ?_, ?_⟩
  · have e : a 0 = 0 := by
      change projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0
      rw [Set.Icc.coe_zero, mul_zero, projIcc_left]
      rfl
    dsimp only
    rw [ite_eq_left (by norm_num : ((0 : unitInterval) : ℝ) ≤ 1 / 2), e, h0]
  · have e : b 1 = 1 := by
      change projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1
      rw [Set.Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
      rfl
    dsimp only
    rw [ite_eq_right (by norm_num : ¬((1 : unitInterval) : ℝ) ≤ 1 / 2), e, k1]
  · have e : (fun p : unitInterval × TangentBundle I M × (Fin η.amb → ℝ) × (Fin s → ℝ) =>
        (if (p.1 : ℝ) ≤ 1 / 2 then Φ (a p.1) else Ψ (b p.1)).toFun p.2.1.proj (p.2.1.2, p.2.2)) =
        fun p => if (p.1 : ℝ) ≤ 1 / 2 then (Φ (a p.1)).toFun p.2.1.proj (p.2.1.2, p.2.2)
          else (Ψ (b p.1)).toFun p.2.1.proj (p.2.1.2, p.2.2) :=
      funext fun p => by split_ifs <;> rfl
    rw [e]
    refine Continuous.if_le (hc.comp ((ha.comp continuous_fst).prodMk continuous_snd))
      (kc.comp ((hb.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => ?_
    rw [ha1 p.1 hp, hb0 p.1 hp, h1, k0]

def extendTo (F : StableFraming I η s) (N : ℕ) (h : s ≤ N) : StableFraming I η N :=
  (Nat.add_sub_cancel' h) ▸ F.stabilize (N - s)

theorem cast_stabilize_apply (F : StableFraming I η s) (j N : ℕ) (e : s + j = N) (h : s ≤ N)
    (x : M) (v : TangentSpace I x) (w : Fin η.amb → ℝ) (c : Fin N → ℝ) :
    (e ▸ F.stabilize j).toFun x (v, w, c) =
      ((F.toFun x (v, w, c ∘ Fin.castLE h)).1, (F.toFun x (v, w, c ∘ Fin.castLE h)).2.1,
        fun i : Fin N => if hi : (i : ℕ) < s then (F.toFun x (v, w, c ∘ Fin.castLE h)).2.2 ⟨i, hi⟩
          else c i) := by
  subst e
  change (F.stabilize j).toFun x (v, w, c) = _
  rw [stabilize_apply]
  have ec : c ∘ Fin.castLE h = c ∘ Fin.castAdd j := rfl
  rw [ec]
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  refine Fin.addCases (fun l => ?_) (fun r => ?_) i
  · change Fin.append _ _ (Fin.castAdd j l) = if hi : (l : ℕ) < s then _ else _
    rw [Fin.append_left, dite_eq_left l.2]
    rfl
  · change Fin.append _ _ (Fin.natAdd s r) = if hi : s + (r : ℕ) < s then _ else _
    rw [Fin.append_right, dite_eq_right (by omega)]
    rfl

theorem extendTo_apply (F : StableFraming I η s) (h : s ≤ N) (x : M) (v : TangentSpace I x)
    (w : Fin η.amb → ℝ) (c : Fin N → ℝ) :
    (F.extendTo N h).toFun x (v, w, c) =
      ((F.toFun x (v, w, c ∘ Fin.castLE h)).1, (F.toFun x (v, w, c ∘ Fin.castLE h)).2.1,
        fun i : Fin N => if hi : (i : ℕ) < s then (F.toFun x (v, w, c ∘ Fin.castLE h)).2.2 ⟨i, hi⟩
          else c i) :=
  cast_stabilize_apply F (N - s) N (Nat.add_sub_cancel' h) h x v w c

theorem cast_stabilize (F : StableFraming I η s) (j N : ℕ) (e : s + j = N) (h : s ≤ N) :
    e ▸ F.stabilize j = F.extendTo N h :=
  ext_toFun fun x p => by
    obtain ⟨v, w, c⟩ := p
    rw [cast_stabilize_apply F j N e h, extendTo_apply]

theorem stabilize_eq_extendTo (F : StableFraming I η s) (j : ℕ) :
    F.stabilize j = F.extendTo (s + j) (Nat.le_add_right s j) :=
  cast_stabilize F j (s + j) rfl (Nat.le_add_right s j)

theorem extendTo_extendTo (F : StableFraming I η s) {K : ℕ} (h : s ≤ N) (h' : N ≤ K) :
    (F.extendTo N h).extendTo K h' = F.extendTo K (h.trans h') :=
  ext_toFun fun x p => by
    obtain ⟨v, w, c⟩ := p
    rw [extendTo_apply, extendTo_apply, extendTo_apply]
    have e : (c ∘ Fin.castLE h') ∘ Fin.castLE h = c ∘ Fin.castLE (h.trans h') := rfl
    rw [e]
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    dsimp only
    by_cases hN : (i : ℕ) < N
    · rw [dite_eq_left hN]
      rfl
    · rw [dite_eq_right hN, dite_eq_right fun hs => hN (hs.trans_le h)]

theorem Homotopic.extendTo {F G : StableFraming I η s} (hFG : F.Homotopic G) (h : s ≤ N) :
    (F.extendTo N h).Homotopic (G.extendTo N h) := by
  obtain ⟨Φ, h0, h1, hc⟩ := hFG
  refine ⟨fun t => (Φ t).extendTo N h, ?_, ?_, ?_⟩
  · dsimp only
    rw [h0]
  · dsimp only
    rw [h1]
  · have hy : Continuous fun p : unitInterval × TangentBundle I M × (Fin η.amb → ℝ) × (Fin N → ℝ) =>
        (Φ p.1).toFun p.2.1.proj (p.2.1.2, p.2.2.1, p.2.2.2 ∘ Fin.castLE h) :=
      hc.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
          (continuous_pi fun i => (continuous_apply _).comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
    have e : (fun p : unitInterval × TangentBundle I M × (Fin η.amb → ℝ) × (Fin N → ℝ) =>
        ((Φ p.1).extendTo N h).toFun p.2.1.proj (p.2.1.2, p.2.2)) = fun p =>
        (((Φ p.1).toFun p.2.1.proj (p.2.1.2, p.2.2.1, p.2.2.2 ∘ Fin.castLE h)).1,
          ((Φ p.1).toFun p.2.1.proj (p.2.1.2, p.2.2.1, p.2.2.2 ∘ Fin.castLE h)).2.1,
          fun i : Fin N => if hi : (i : ℕ) < s then
            ((Φ p.1).toFun p.2.1.proj (p.2.1.2, p.2.2.1, p.2.2.2 ∘ Fin.castLE h)).2.2 ⟨i, hi⟩
          else p.2.2.2 i) := funext fun p => extendTo_apply _ _ _ _ _ _
    rw [e]
    refine (continuous_fst.comp hy).prodMk ((continuous_fst.comp (continuous_snd.comp hy)).prodMk
      (continuous_pi fun i => ?_))
    by_cases hi : (i : ℕ) < s
    · simp only [dite_eq_left hi]
      exact (continuous_apply _).comp (continuous_snd.comp (continuous_snd.comp hy))
    · simp only [dite_eq_right hi]
      exact (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

theorem stablyHomotopic_iff (F : StableFraming I η s) (G : StableFraming I η t) :
    F.StablyHomotopic G ↔ ∃ (N : ℕ) (hF : s ≤ N) (hG : t ≤ N),
      (F.extendTo N hF).Homotopic (G.extendTo N hG) := by
  constructor
  · rintro ⟨j, k, h, hh⟩
    refine ⟨t + k, h ▸ Nat.le_add_right s j, Nat.le_add_right t k, ?_⟩
    rwa [cast_stabilize F j (t + k) h (h ▸ Nat.le_add_right s j), stabilize_eq_extendTo G] at hh
  · rintro ⟨N, hF, hG, hh⟩
    have h : s + (N - s) = t + (N - t) := by omega
    refine ⟨N - s, N - t, h, ?_⟩
    have hN : N ≤ t + (N - t) := by omega
    have := hh.extendTo hN
    rw [extendTo_extendTo, extendTo_extendTo] at this
    rwa [cast_stabilize F _ _ h (hF.trans hN), stabilize_eq_extendTo G]

theorem StablyHomotopic.symm {F : StableFraming I η s} {G : StableFraming I η t}
    (h : F.StablyHomotopic G) : G.StablyHomotopic F := by
  obtain ⟨N, hF, hG, hh⟩ := (stablyHomotopic_iff F G).1 h
  exact (stablyHomotopic_iff G F).2 ⟨N, hG, hF, hh.symm⟩

theorem StablyHomotopic.trans {F : StableFraming I η s} {G : StableFraming I η t}
    {K : StableFraming I η u} (h : F.StablyHomotopic G) (h' : G.StablyHomotopic K) :
    F.StablyHomotopic K := by
  obtain ⟨N, hF, hG, hh⟩ := (stablyHomotopic_iff F G).1 h
  obtain ⟨N', hG', hK, hh'⟩ := (stablyHomotopic_iff G K).1 h'
  have a := hh.extendTo (le_max_left N N')
  have b := hh'.extendTo (le_max_right N N')
  rw [extendTo_extendTo, extendTo_extendTo] at a b
  exact (stablyHomotopic_iff F K).2
    ⟨max N N', hF.trans (le_max_left _ _), hK.trans (le_max_right _ _), a.trans b⟩

def conj (F : StableFraming I η s) (A : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ)) : StableFraming I η s where
  toFun x :=
    (((ContinuousLinearEquiv.refl ℝ E).prodCongr
        ((ContinuousLinearEquiv.refl ℝ (Fin η.rank → ℝ)).prodCongr A)).toContinuousLinearMap.comp
      (F.toFun x)).comp
    ((ContinuousLinearEquiv.refl ℝ (TangentSpace I x)).prodCongr
      ((ContinuousLinearEquiv.refl ℝ (Fin η.amb → ℝ)).prodCongr A.symm)).toContinuousLinearMap
  continuous := by
    have h : Continuous fun p : TangentBundle I M × (Fin η.amb → ℝ) × (Fin s → ℝ) =>
        F.toFun p.1.proj (p.1.2, p.2.1, A.symm p.2.2) :=
      F.continuous.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (A.symm.continuous.comp (continuous_snd.comp continuous_snd))))
    exact (continuous_fst.comp h).prodMk ((continuous_fst.comp (continuous_snd.comp h)).prodMk
      (A.continuous.comp (continuous_snd.comp (continuous_snd.comp h))))
  apply_proj x v w c := by
    change ((F.toFun x (v, η.proj x w, A.symm c)).1, (F.toFun x (v, η.proj x w, A.symm c)).2.1,
        A (F.toFun x (v, η.proj x w, A.symm c)).2.2) =
      ((F.toFun x (v, w, A.symm c)).1, (F.toFun x (v, w, A.symm c)).2.1,
        A (F.toFun x (v, w, A.symm c)).2.2)
    rw [F.apply_proj]
  bijOn x := by
    let a := (LinearEquiv.refl ℝ (TangentSpace I x)).prodCongr
      ((LinearEquiv.refl ℝ (Fin η.amb → ℝ)).prodCongr A.symm.toLinearEquiv)
    let b := (LinearEquiv.refl ℝ E).prodCongr
      ((LinearEquiv.refl ℝ (Fin η.rank → ℝ)).prodCongr A.toLinearEquiv)
    have ha : BijOn a {p | η.proj x p.2.1 = p.2.1} {p | η.proj x p.2.1 = p.2.1} := by
      refine ⟨fun p hp => hp, a.injective.injOn, fun p hp => ⟨a.symm p, hp, a.apply_symm_apply p⟩⟩
    exact b.bijective.bijOn_univ.comp ((F.bijOn x).comp ha)

theorem conj_apply (F : StableFraming I η s) (A : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ)) (x : M)
    (v : TangentSpace I x) (w : Fin η.amb → ℝ) (c : Fin s → ℝ) :
    (F.conj A).toFun x (v, w, c) =
      ((F.toFun x (v, w, A.symm c)).1, (F.toFun x (v, w, A.symm c)).2.1,
        A (F.toFun x (v, w, A.symm c)).2.2) :=
  rfl

def rotate {n : ℕ} (i j : Fin n) (hij : i ≠ j) (θ : ℝ) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun c l => if l = i then Real.cos θ * c i - Real.sin θ * c j
        else if l = j then Real.sin θ * c i + Real.cos θ * c j else c l
      map_add' := fun a b => funext fun l => by
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun r a => funext fun l => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring
      invFun := fun c l => if l = i then Real.cos θ * c i + Real.sin θ * c j
        else if l = j then -Real.sin θ * c i + Real.cos θ * c j else c l
      left_inv := fun c => funext fun l => by
        simp only [ite_eq_left, ite_eq_right hij.symm]
        split_ifs with h₁ h₂
        · rw [h₁]
          linear_combination c i * Real.cos_sq_add_sin_sq θ
        · rw [h₂]
          linear_combination c j * Real.cos_sq_add_sin_sq θ
        · rfl
      right_inv := fun c => funext fun l => by
        simp only [ite_eq_left, ite_eq_right hij.symm]
        split_ifs with h₁ h₂
        · rw [h₁]
          linear_combination c i * Real.cos_sq_add_sin_sq θ
        · rw [h₂]
          linear_combination c j * Real.cos_sq_add_sin_sq θ
        · rfl }

def negate {n : ℕ} (i : Fin n) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofInvolutive
      { toFun := fun c l => if l = i then -c l else c l
        map_add' := fun a b => funext fun l => by
          simp only [Pi.add_apply]
          split_ifs <;> ring
        map_smul' := fun r a => funext fun l => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring }
      fun c => funext fun l => by
        change (if l = i then -(if l = i then -c l else c l) else if l = i then -c l else c l) = c l
        split_ifs
        · exact neg_neg _
        · rfl)

theorem negate_apply {n : ℕ} (i : Fin n) (c : Fin n → ℝ) (l : Fin n) :
    negate i c l = if l = i then -c l else c l :=
  rfl

theorem negate_symm_apply {n : ℕ} (i : Fin n) (c : Fin n → ℝ) : (negate i).symm c = negate i c :=
  rfl

theorem stablyHomotopic_conj_negate (F : StableFraming I η s) (i : Fin s) :
    F.StablyHomotopic (F.conj (negate i)) := by
  have hij : (i.castSucc : Fin (s + 1)) ≠ Fin.last s := (Fin.castSucc_lt_last i).ne
  let G := F.extendTo (s + 1) (Nat.le_succ s)
  let A : unitInterval → (Fin (s + 1) → ℝ) ≃L[ℝ] (Fin (s + 1) → ℝ) := fun t =>
    rotate i.castSucc (Fin.last s) hij (Real.pi * t)
  refine (stablyHomotopic_iff _ _).2 ⟨s + 1, Nat.le_succ s, Nat.le_succ s,
    fun t => G.conj (A t), ?_, ?_, ?_⟩
  · refine ext_toFun fun x p => ?_
    obtain ⟨v, w, c⟩ := p
    have e : ∀ d : Fin (s + 1) → ℝ, A 0 d = d ∧ (A 0).symm d = d := fun d => by
      constructor
      · funext l
        change (if l = i.castSucc then Real.cos (Real.pi * ((0 : unitInterval) : ℝ)) * d i.castSucc -
          Real.sin (Real.pi * ((0 : unitInterval) : ℝ)) * d (Fin.last s) else if l = Fin.last s then
          Real.sin (Real.pi * ((0 : unitInterval) : ℝ)) * d i.castSucc +
          Real.cos (Real.pi * ((0 : unitInterval) : ℝ)) * d (Fin.last s) else d l) = d l
        rw [Set.Icc.coe_zero, mul_zero, Real.cos_zero, Real.sin_zero]
        split_ifs with h₁ h₂
        · rw [h₁]
          ring
        · rw [h₂]
          ring
        · rfl
      · funext l
        change (if l = i.castSucc then Real.cos (Real.pi * ((0 : unitInterval) : ℝ)) * d i.castSucc +
          Real.sin (Real.pi * ((0 : unitInterval) : ℝ)) * d (Fin.last s) else if l = Fin.last s then
          -Real.sin (Real.pi * ((0 : unitInterval) : ℝ)) * d i.castSucc +
          Real.cos (Real.pi * ((0 : unitInterval) : ℝ)) * d (Fin.last s) else d l) = d l
        rw [Set.Icc.coe_zero, mul_zero, Real.cos_zero, Real.sin_zero]
        split_ifs with h₁ h₂
        · rw [h₁]
          ring
        · rw [h₂]
          ring
        · rfl
    rw [conj_apply, (e c).2, (e _).1]
  · refine ext_toFun fun x p => ?_
    obtain ⟨v, w, c⟩ := p
    have e : ∀ d : Fin (s + 1) → ℝ,
        A 1 d = negate i.castSucc (negate (Fin.last s) d) ∧
          (A 1).symm d = negate i.castSucc (negate (Fin.last s) d) := fun d => by
      constructor
      · funext l
        change (if l = i.castSucc then Real.cos (Real.pi * ((1 : unitInterval) : ℝ)) * d i.castSucc -
          Real.sin (Real.pi * ((1 : unitInterval) : ℝ)) * d (Fin.last s) else if l = Fin.last s then
          Real.sin (Real.pi * ((1 : unitInterval) : ℝ)) * d i.castSucc +
          Real.cos (Real.pi * ((1 : unitInterval) : ℝ)) * d (Fin.last s) else d l) = _
        rw [Set.Icc.coe_one, mul_one, Real.cos_pi, Real.sin_pi, negate_apply, negate_apply]
        by_cases h₁ : l = i.castSucc
        · rw [ite_eq_left h₁, ite_eq_left h₁, ite_eq_right (h₁ ▸ hij), h₁]
          ring
        · by_cases h₂ : l = Fin.last s
          · rw [ite_eq_right h₁, ite_eq_left h₂, ite_eq_right h₁, ite_eq_left h₂, h₂]
            ring
          · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₁, ite_eq_right h₂]
      · funext l
        change (if l = i.castSucc then Real.cos (Real.pi * ((1 : unitInterval) : ℝ)) * d i.castSucc +
          Real.sin (Real.pi * ((1 : unitInterval) : ℝ)) * d (Fin.last s) else if l = Fin.last s then
          -Real.sin (Real.pi * ((1 : unitInterval) : ℝ)) * d i.castSucc +
          Real.cos (Real.pi * ((1 : unitInterval) : ℝ)) * d (Fin.last s) else d l) = _
        rw [Set.Icc.coe_one, mul_one, Real.cos_pi, Real.sin_pi, negate_apply, negate_apply]
        by_cases h₁ : l = i.castSucc
        · rw [ite_eq_left h₁, ite_eq_left h₁, ite_eq_right (h₁ ▸ hij), h₁]
          ring
        · by_cases h₂ : l = Fin.last s
          · rw [ite_eq_right h₁, ite_eq_left h₂, ite_eq_right h₁, ite_eq_left h₂, h₂]
            ring
          · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₁, ite_eq_right h₂]
    have hlast : ∀ d : Fin (s + 1) → ℝ,
        negate i.castSucc (negate (Fin.last s) d) ∘ Fin.castLE (Nat.le_succ s) =
          negate i (d ∘ Fin.castLE (Nat.le_succ s)) := fun d => funext fun l => by
      have h₁ : (Fin.castLE (Nat.le_succ s) l = i.castSucc) ↔ l = i := Fin.castSucc_inj
      have h₂ : Fin.castLE (Nat.le_succ s) l ≠ Fin.last s := (Fin.castSucc_lt_last l).ne
      simp only [comp_apply, negate_apply, h₁, ite_eq_right h₂]
    rw [conj_apply, (e c).2, (e _).1]
    change _ = ((F.conj (negate i)).extendTo (s + 1) (Nat.le_succ s)).toFun x (v, w, c)
    simp only [G, extendTo_apply, conj_apply, negate_symm_apply, hlast]
    refine Prod.ext rfl (Prod.ext rfl (funext fun l => ?_))
    refine Fin.lastCases ?_ (fun m => ?_) l
    · have h : ¬((Fin.last s : Fin (s + 1)) : ℕ) < s := by simp
      simp only [negate_apply, ite_eq_right hij.symm, dite_eq_right h, ite_true, neg_neg]
    · have h : ((m.castSucc : Fin (s + 1)) : ℕ) < s := m.2
      have h₂ : (m.castSucc : Fin (s + 1)) ≠ Fin.last s := (Fin.castSucc_lt_last m).ne
      have h₃ : (m.castSucc : Fin (s + 1)) = i.castSucc ↔ m = i := Fin.castSucc_inj
      simp only [negate_apply, ite_eq_right h₂, dite_eq_left h, h₃]
      rfl
  · have hA : Continuous fun p : unitInterval × (Fin (s + 1) → ℝ) => A p.1 p.2 := by
      have hθ : Continuous fun p : unitInterval × (Fin (s + 1) → ℝ) => Real.pi * (p.1 : ℝ) :=
        continuous_const.mul (continuous_subtype_val.comp continuous_fst)
      have hd : ∀ l : Fin (s + 1),
          Continuous fun p : unitInterval × (Fin (s + 1) → ℝ) => p.2 l :=
        fun l => (continuous_apply l).comp continuous_snd
      refine continuous_pi fun l => ?_
      change Continuous fun p : unitInterval × (Fin (s + 1) → ℝ) =>
        if l = i.castSucc then Real.cos (Real.pi * (p.1 : ℝ)) * p.2 i.castSucc -
          Real.sin (Real.pi * (p.1 : ℝ)) * p.2 (Fin.last s) else if l = Fin.last s then
          Real.sin (Real.pi * (p.1 : ℝ)) * p.2 i.castSucc +
          Real.cos (Real.pi * (p.1 : ℝ)) * p.2 (Fin.last s) else p.2 l
      split_ifs
      · exact ((Real.continuous_cos.comp hθ).mul (hd _)).sub
          ((Real.continuous_sin.comp hθ).mul (hd _))
      · exact ((Real.continuous_sin.comp hθ).mul (hd _)).add
          ((Real.continuous_cos.comp hθ).mul (hd _))
      · exact hd _
    have hA' : Continuous fun p : unitInterval × (Fin (s + 1) → ℝ) => (A p.1).symm p.2 := by
      have hθ : Continuous fun p : unitInterval × (Fin (s + 1) → ℝ) => Real.pi * (p.1 : ℝ) :=
        continuous_const.mul (continuous_subtype_val.comp continuous_fst)
      have hd : ∀ l : Fin (s + 1),
          Continuous fun p : unitInterval × (Fin (s + 1) → ℝ) => p.2 l :=
        fun l => (continuous_apply l).comp continuous_snd
      refine continuous_pi fun l => ?_
      change Continuous fun p : unitInterval × (Fin (s + 1) → ℝ) =>
        if l = i.castSucc then Real.cos (Real.pi * (p.1 : ℝ)) * p.2 i.castSucc +
          Real.sin (Real.pi * (p.1 : ℝ)) * p.2 (Fin.last s) else if l = Fin.last s then
          -Real.sin (Real.pi * (p.1 : ℝ)) * p.2 i.castSucc +
          Real.cos (Real.pi * (p.1 : ℝ)) * p.2 (Fin.last s) else p.2 l
      split_ifs
      · exact ((Real.continuous_cos.comp hθ).mul (hd _)).add
          ((Real.continuous_sin.comp hθ).mul (hd _))
      · exact ((Real.continuous_sin.comp hθ).neg.mul (hd _)).add
          ((Real.continuous_cos.comp hθ).mul (hd _))
      · exact hd _
    have h : Continuous fun p : unitInterval × TangentBundle I M × (Fin η.amb → ℝ) ×
        (Fin (s + 1) → ℝ) => G.toFun p.2.1.proj (p.2.1.2, p.2.2.1, (A p.1).symm p.2.2.2) :=
      G.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
          (hA'.comp (continuous_fst.prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
    exact (continuous_fst.comp h).prodMk ((continuous_fst.comp (continuous_snd.comp h)).prodMk
      (hA.comp (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp h)))))

end Novikov.WallSurgery.Normal.StableFraming
