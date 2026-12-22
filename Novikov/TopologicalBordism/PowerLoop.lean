module

public import Novikov.TopologicalBordism.Copies
public import Mathlib.Topology.Homotopy.HomotopyGroup

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval Topology.Homotopy

namespace Novikov

def boxPoint (n : ℕ) (R s : ℝ) (t : Fin n → I) : Fin n → ℝ :=
  fun i => if i.val = 0 then R * (2 * s - 1) else R * (2 * (t i : ℝ) - 1)

def cubePoint (n : ℕ) (R : ℝ) (t : Fin n → I) : Fin n → ℝ := fun i => R * (2 * (t i : ℝ) - 1)

theorem continuous_cubePoint (n : ℕ) (R : ℝ) : Continuous (cubePoint n R) :=
  continuous_pi fun i => continuous_const.mul
    ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
      continuous_const)

theorem continuous_boxPoint (n : ℕ) (R : ℝ) {Z : Type} [TopologicalSpace Z] {s : Z → ℝ}
    {t : Z → Fin n → I} (hs : Continuous s) (ht : Continuous t) :
    Continuous fun z => boxPoint n R (s z) (t z) := by
  refine continuous_pi fun i => ?_
  by_cases h : i.val = 0
  · simp only [boxPoint, ite_eq_left h]
    exact continuous_const.mul ((continuous_const.mul hs).sub continuous_const)
  · simp only [boxPoint, ite_eq_right h]
    exact continuous_const.mul ((continuous_const.mul
      (continuous_subtype_val.comp ((continuous_apply i).comp ht))).sub continuous_const)

theorem le_norm_of_le_abs {n : ℕ} {R : ℝ} (y : Fin n → ℝ) (i : Fin n) (h : R ≤ |y i|) :
    R ≤ ‖y‖ :=
  h.trans ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm y i))

theorem le_abs_side {R : ℝ} (hR : 0 < R) {u : I} (hu : u = 0 ∨ u = 1) :
    R ≤ |R * (2 * (u : ℝ) - 1)| := by
  rcases hu with rfl | rfl <;> norm_num [abs_of_pos hR]

theorem le_norm_cubePoint {n : ℕ} {R : ℝ} (hR : 0 < R) {t : Fin n → I}
    (ht : t ∈ Cube.boundary (Fin n)) : R ≤ ‖cubePoint n R t‖ := by
  obtain ⟨i, hi⟩ := ht
  exact le_norm_of_le_abs _ i (le_abs_side hR hi)

def cubeLoop {n : ℕ} {Y : Type} [TopologicalSpace Y] {y₀ : Y} (g : C(Fin n → ℝ, Y)) {R : ℝ}
    (hR : 0 < R) (hg : ∀ y, R ≤ ‖y‖ → g y = y₀) : Ω^ (Fin n) Y y₀ :=
  ⟨⟨fun t => g (cubePoint n R t), g.continuous.comp (continuous_cubePoint n R)⟩,
    fun _ ht => hg _ (le_norm_cubePoint hR ht)⟩

def loopClass {n : ℕ} {Y : Type} [TopologicalSpace Y] {y₀ : Y} (c : Ω^ (Fin n) Y y₀) :
    HomotopyGroup (Fin n) Y y₀ :=
  ⟦c⟧

theorem exists_copies_loop {n N : ℕ} (hn : 0 < n) (hN : 0 < N) {Y : Type} [TopologicalSpace Y]
    {y₀ : Y} (g g' : C(Fin n → ℝ, Y)) {R : ℝ} (hR : 0 < R)
    (hg : ∀ y, R ≤ ‖y‖ → g y = y₀)
    (hfar : ∀ y, (∀ j : Fin N, R ≤ ‖y - copyShift n R j‖) → g' y = y₀)
    (hnear : ∀ (j : Fin N) y, ‖y - copyShift n R j‖ ≤ R → g' y = g (y - copyShift n R j)) :
    ∃ c : Ω^ (Fin n) Y y₀,
      (∀ t, c t = g' (boxPoint n R (N * (t ⟨0, hn⟩ : ℝ)) t)) ∧
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      loopClass c = loopClass (cubeLoop g hR hg) ^ N := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let z : Fin n := ⟨0, hn⟩
  have hshift0 (j : ℕ) (y : Fin n → ℝ) : (y - copyShift n R j) z = y z - 2 * R * j :=
    congrArg (y z - ·) (ite_eq_left rfl)
  have hshift (j : ℕ) (y : Fin n → ℝ) (i : Fin n) (hi : i.val ≠ 0) :
      (y - copyShift n R j) i = y i := by
    change y i - (if i.val = 0 then 2 * R * j else 0) = y i
    rw [ite_eq_right hi, sub_zero]
  have hbox0 (s : ℝ) (t : Fin n → I) : boxPoint n R s t z = R * (2 * s - 1) := ite_eq_left rfl
  have hside (s : ℝ) (t : Fin n → I) (i : Fin n) (hi : i.val ≠ 0) (ht : t i = 0 ∨ t i = 1) :
      g' (boxPoint n R s t) = y₀ := by
    refine hfar _ fun j => le_norm_of_le_abs _ i ?_
    rw [hshift j _ i hi, show boxPoint n R s t i = R * (2 * (t i : ℝ) - 1) from ite_eq_right hi]
    exact le_abs_side hR ht
  have hend (M : ℕ) (t : Fin n → I) : g' (boxPoint n R M t) = y₀ := by
    refine hfar _ fun j => le_norm_of_le_abs _ z ?_
    rw [hshift0, hbox0]
    have e : R * (2 * (M : ℝ) - 1) - 2 * R * (j.val : ℝ) =
        R * (2 * ((M : ℝ) - j.val) - 1) := by ring
    rw [e, abs_mul, abs_of_pos hR]
    refine le_mul_of_one_le_right hR.le (le_abs.mpr ?_)
    rcases lt_or_ge j.val M with h | h
    · have h' : (j.val : ℝ) + 1 ≤ M := by exact_mod_cast h
      exact Or.inl (by linarith)
    · have h' : (M : ℝ) ≤ j.val := by exact_mod_cast h
      exact Or.inr (by linarith)
  have hbd (M : ℕ) (s : ℝ) (t : Fin n → I) (ht : t ∈ Cube.boundary (Fin n))
      (h0 : t z = 0 → s = 0) (h1 : t z = 1 → s = M) : g' (boxPoint n R s t) = y₀ := by
    obtain ⟨i, hi⟩ := ht
    by_cases h : i.val = 0
    · have e : i = z := Fin.ext h
      rw [e] at hi
      rcases hi with hi | hi
      · rw [h0 hi]
        exact_mod_cast hend 0 t
      · rw [h1 hi]
        exact hend M t
    · exact hside s t i h hi
  have htz : Continuous fun t : Fin n → I => (t z : ℝ) :=
    continuous_subtype_val.comp (continuous_apply z)
  let c (M : ℕ) : Ω^ (Fin n) Y y₀ :=
    ⟨⟨fun t => g' (boxPoint n R (M * (t z : ℝ)) t), g'.continuous.comp
        (continuous_boxPoint n R (continuous_const.mul htz) continuous_id)⟩,
      fun t ht => hbd M _ t ht (fun h => by rw [h]; simp) fun h => by rw [h]; simp⟩
  have hcopy (j : Fin N) (t : Fin n → I) :
      g' (boxPoint n R (j.val + (t z : ℝ)) t) = g (cubePoint n R t) := by
    have e : boxPoint n R (j.val + (t z : ℝ)) t - copyShift n R j = cubePoint n R t := by
      funext i
      by_cases h : i.val = 0
      · have e : i = z := Fin.ext h
        rw [e, hshift0, hbox0]
        change _ = R * (2 * (t z : ℝ) - 1)
        ring
      · rw [hshift _ _ i h]
        exact ite_eq_right h
    have hle : ‖cubePoint n R t‖ ≤ R := by
      refine (pi_norm_le_iff_of_nonneg hR.le).mpr fun i => ?_
      change ‖R * (2 * (t i : ℝ) - 1)‖ ≤ R
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hR]
      exact mul_le_of_le_one_right hR.le
        (abs_le.mpr ⟨by linarith [(t i).2.1], by linarith [(t i).2.2]⟩)
    rw [hnear j _ (e ▸ hle), e]
  have hone : c 1 = cubeLoop g hR hg := by
    refine GenLoop.ext _ _ fun t => ?_
    have h := hcopy ⟨0, hN⟩ t
    change g' (boxPoint n R ((1 : ℕ) * (t z : ℝ)) t) = g (cubePoint n R t)
    simpa using h
  have hstep (M : ℕ) (hM : 0 < M) (hMN : M < N) :
      loopClass (c (M + 1)) = loopClass (c 1) * loopClass (c M) := by
    refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := z)).symm
    refine Quotient.sound (GenLoop.Homotopic.symm ?_)
    let φ : C(Fin n → I, ℝ) :=
      ⟨fun t => min (2 * M * (t z : ℝ)) (M + 2 * (t z : ℝ) - 1),
        (continuous_const.mul htz).min
          ((continuous_const.add (continuous_const.mul htz)).sub continuous_const)⟩
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hlow (t : Fin n → I) (h : (t z : ℝ) ≤ 1 / 2) : φ t = 2 * M * (t z : ℝ) :=
      min_eq_left (by nlinarith)
    have hhigh (t : Fin n → I) (h : ¬(t z : ℝ) ≤ 1 / 2) : φ t = M + 2 * (t z : ℝ) - 1 :=
      min_eq_right (by nlinarith)
    have htrans (t : Fin n → I) :
        GenLoop.transAt z (c M) (c 1) t = g' (boxPoint n R (φ t) t) := by
      change (if (t z : ℝ) ≤ 1 / 2
        then c M (Function.update t z (Set.projIcc 0 1 zero_le_one (2 * (t z : ℝ))))
        else c 1 (Function.update t z (Set.projIcc 0 1 zero_le_one (2 * (t z : ℝ) - 1)))) = _
      have hupd (u : I) (s : ℝ) :
          boxPoint n R s (Function.update t z u) = boxPoint n R s t := by
        funext i
        by_cases h : i.val = 0
        · simp only [boxPoint, ite_eq_left h]
        · have e : i ≠ z := fun e => h (congrArg Fin.val e)
          simp only [boxPoint, ite_eq_right h, Function.update_of_ne e]
      split
      · rename_i h
        have hu : (2 * (t z : ℝ)) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [(t z).2.1], by linarith⟩
        change g' (boxPoint n R (M * (Function.update t z _ z : ℝ)) (Function.update t z _)) = _
        rw [hupd, Function.update_self, projIcc_of_mem zero_le_one hu, hlow t h]
        congr 2
        ring
      · rename_i h
        have hu : (2 * (t z : ℝ) - 1) ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [not_le.mp h], by linarith [(t z).2.2]⟩
        let t' := Function.update t z (Set.projIcc 0 1 zero_le_one (2 * (t z : ℝ) - 1))
        have ht' : (t' z : ℝ) = 2 * (t z : ℝ) - 1 := by
          change ((Function.update t z _ z : I) : ℝ) = _
          rw [Function.update_self, projIcc_of_mem zero_le_one hu]
        have h1 := hcopy ⟨M, hMN⟩ t'
        have h2 := hcopy ⟨0, hN⟩ t'
        have e : φ t = M + (t' z : ℝ) := by
          rw [hhigh t h, ht']
          ring
        change g' (boxPoint n R ((1 : ℕ) * (t' z : ℝ)) t') = _
        rw [e, show boxPoint n R (M + (t' z : ℝ)) t = boxPoint n R (M + (t' z : ℝ)) t' from
          (hupd _ _).symm, h1, ← h2]
        simp
    let s : C(I × (Fin n → I), ℝ) :=
      ⟨fun a => (1 - (a.1 : ℝ)) * φ a.2 + (a.1 : ℝ) * ((M + 1 : ℕ) * (a.2 z : ℝ)), by
        have h1 : Continuous fun a : I × (Fin n → I) => (a.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        exact ((continuous_const.sub h1).mul (φ.continuous.comp continuous_snd)).add
          (h1.mul (continuous_const.mul (htz.comp continuous_snd)))⟩
    refine ⟨{
      toFun := fun a => g' (boxPoint n R (s a) a.2)
      continuous_toFun := g'.continuous.comp (continuous_boxPoint n R s.continuous continuous_snd)
      map_zero_left := fun t => ?_
      map_one_left := fun t => ?_
      prop' := fun τ t ht => ?_ }⟩
    · change g' (boxPoint n R ((1 - 0) * φ t + 0 * ((M + 1 : ℕ) * (t z : ℝ))) t) =
        GenLoop.transAt z (c M) (c 1) t
      rw [htrans, sub_zero, one_mul, zero_mul, add_zero]
    · change g' (boxPoint n R ((1 - 1) * φ t + 1 * ((M + 1 : ℕ) * (t z : ℝ))) t) =
        g' (boxPoint n R ((M + 1 : ℕ) * (t z : ℝ)) t)
      rw [sub_self, zero_mul, one_mul, zero_add]
    · change g' (boxPoint n R (s (τ, t)) t) = GenLoop.transAt z (c M) (c 1) t
      refine Eq.trans ?_ ((GenLoop.transAt z (c M) (c 1)).2 t ht).symm
      refine hbd (M + 1) _ t ht (fun h => ?_) fun h => ?_
      · have h0 : (t z : ℝ) = 0 := by rw [h]; rfl
        change (1 - (τ : ℝ)) * φ t + (τ : ℝ) * ((M + 1 : ℕ) * (t z : ℝ)) = 0
        rw [hlow t (by rw [h0]; norm_num), h0]
        ring
      · have h0 : (t z : ℝ) = 1 := by rw [h]; rfl
        change (1 - (τ : ℝ)) * φ t + (τ : ℝ) * ((M + 1 : ℕ) * (t z : ℝ)) = ((M + 1 : ℕ) : ℝ)
        rw [hhigh t (by rw [h0]; norm_num), h0]
        push_cast
        ring
  have hpow (M : ℕ) (hM : 0 < M) (hMN : M ≤ N) :
      loopClass (c M) = loopClass (c 1) ^ M := by
    induction M, hM using Nat.le_induction with
    | base => rw [pow_one]
    | succ M hM ih => rw [hstep M hM hMN, ih (Nat.le_of_succ_le hMN), pow_succ']
  exact ⟨c N, fun _ => rfl, hone ▸ hpow N hN le_rfl⟩

end Novikov
