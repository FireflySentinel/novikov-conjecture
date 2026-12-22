module

public import Novikov.WallSurgery.Tori.Normal.SphereTorsionFree
public import Novikov.WallSurgery.Tori.Normal.Grass

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval Matrix Novikov.PontryaginDef Novikov.HomotopySphere
open scoped Topology Topology.Homotopy

namespace Novikov.WallSurgery.Tori

variable {m K : ℕ}

def torusJoin {a b N : ℕ} (h : a + b = N) : Torus a × Torus b ≃ₜ Torus N where
  toFun p i := Fin.append p.1 p.2 (Fin.cast h.symm i)
  invFun z := (fun i => z (Fin.cast h (Fin.castAdd b i)), fun i => z (Fin.cast h (Fin.natAdd a i)))
  left_inv p := Prod.ext (funext fun i => by simp) (funext fun i => by simp)
  right_inv z := funext fun i => by
    obtain ⟨j, rfl⟩ : ∃ j, i = Fin.cast h j := ⟨Fin.cast h.symm i, by simp⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
  continuous_toFun := continuous_pi fun i => by
    obtain ⟨j, rfl⟩ : ∃ j, i = Fin.cast h j := ⟨Fin.cast h.symm i, by simp⟩
    simp only [Fin.cast_cast, Fin.cast_eq_self]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact (continuous_apply j).comp continuous_fst
    · simp only [Fin.append_right]
      exact (continuous_apply j).comp continuous_snd
  continuous_invFun := (continuous_pi fun _ => continuous_apply _).prodMk
    (continuous_pi fun _ => continuous_apply _)

theorem exists_planeForget_lift_double_prod (hK : 0 < K) {a b : ℕ}
    (X : C(Torus a × Torus b, NormalGrass m K)) :
    ∃ L : C(Torus a × Torus b, OrientedPlane m K),
      ∀ p, planeForget m K (L p) = X (2 • p.1, 2 • p.2) := by
  let J := torusJoin (a := a) (b := b) rfl
  obtain ⟨L, hL⟩ := exists_planeForget_lift_double hK
    (X.comp (J.symm : C(Torus (a + b), Torus a × Torus b)))
  refine ⟨L.comp (J : C(Torus a × Torus b, Torus (a + b))), fun p => ?_⟩
  change planeForget m K (L (J p)) = X (2 • p.1, 2 • p.2)
  rw [hL]
  change X (J.symm (2 • J p)) = X (2 • p.1, 2 • p.2)
  have e : (2 • p.1, 2 • p.2) = 2 • J.symm (J p) := by
    rw [J.symm_apply_apply]
    rfl
  exact congrArg X (e.trans rfl).symm

theorem continuous_genLoop_eval {k : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    {x : X} {g : Y → Ω^ (Fin k) X x} (hg : Continuous g) {u : Y → (Fin k → I)}
    (hu : Continuous u) : Continuous fun y => g y (u y) :=
  (continuous_eval.comp ((continuous_subtype_val.comp hg).prodMk hu))

def genLoopFamily {k : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] {x : X}
    (F : C(Y × (Fin k → I), X)) (hF : ∀ y, ∀ u ∈ Cube.boundary (Fin k), F (y, u) = x) :
    C(Y, Ω^ (Fin k) X x) :=
  ⟨fun y => ⟨F.curry y, hF y⟩, F.curry.continuous.subtype_mk _⟩

def concatLoop {k : ℕ} [NeZero k] {X : Type} [TopologicalSpace X] {x : X}
    (c : Ω^ (Fin k) X x) : C(Ω^ (Fin k) X x, Ω^ (Fin k) X x) := by
  refine ⟨fun ω => GenLoop.transAt 0 ω c, ?_⟩
  refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  change Continuous fun w : Ω^ (Fin k) X x × (Fin k → I) =>
    if (w.2 0 : ℝ) ≤ 1 / 2 then w.1 (update w.2 0 (projIcc 0 1 zero_le_one (2 * w.2 0)))
    else c (update w.2 0 (projIcc 0 1 zero_le_one (2 * w.2 0 - 1)))
  have u0 : Continuous fun w : Ω^ (Fin k) X x × (Fin k → I) => (w.2 0 : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)
  refine continuous_if_le u0 continuous_const ?_ ?_ fun w e => ?_
  · exact (continuous_genLoop_eval continuous_fst (continuous_snd.update 0
      (continuous_projIcc.comp (continuous_const.mul u0)))).continuousOn
  · exact (c.1.continuous.comp (continuous_snd.update 0
      (continuous_projIcc.comp ((continuous_const.mul u0).sub continuous_const)))).continuousOn
  · have a : 2 * (w.2 0 : ℝ) = 1 := by rw [e]; norm_num
    rw [a, sub_self, projIcc_right, projIcc_left]
    exact (w.1.2 _ ⟨0, Or.inr (update_self _ _ _)⟩).trans (c.2 _ ⟨0, Or.inl (update_self _ _ _)⟩).symm

theorem genLoop_boundary_update {k : ℕ} [NeZero k] {u : Fin k → I} (hu : u ∈ Cube.boundary (Fin k))
    {v : I} (hv : u 0 = 0 ∨ u 0 = 1 → v = 0 ∨ v = 1) : update u 0 v ∈ Cube.boundary (Fin k) := by
  obtain ⟨i, hi⟩ := hu
  by_cases h : i = 0
  · subst h
    exact ⟨0, by rw [update_self]; exact hv hi⟩
  · exact ⟨i, by rw [update_of_ne h]; exact hi⟩

theorem exists_concat_cancel {k : ℕ} [NeZero k] {X : Type} [TopologicalSpace X] {x : X}
    (c : Ω^ (Fin k) X x) :
    ∃ N : C(I × Ω^ (Fin k) X x, Ω^ (Fin k) X x), (∀ ω, N (0, ω) = ω) ∧
      ∀ ω, N (1, ω) = concatLoop c (concatLoop (GenLoop.symmAt 0 c) ω) := by
  let lam : ℝ → ℝ := fun a => min (4 * a) (2 * a + 1)
  let F : (I × Ω^ (Fin k) X x) × (Fin k → I) → X := fun w =>
    if (w.1.1 : ℝ) ≤ 1 / 2 then
      w.1.2 (update w.2 0 (projIcc 0 1 zero_le_one
        ((2 - 2 * (1 - (w.1.1 : ℝ))) * min (4 * (w.2 0 : ℝ)) 1 +
          (2 * (1 - (w.1.1 : ℝ)) - 1) * w.2 0)))
    else if lam (w.2 0) ≤ 1 then w.1.2 (update w.2 0 (projIcc 0 1 zero_le_one (lam (w.2 0))))
    else c (update w.2 0 (projIcc 0 1 zero_le_one
      (1 - (1 - 2 * (1 - (w.1.1 : ℝ))) * (1 - |lam (w.2 0) - 2|))))
  have u0 : Continuous fun w : (I × Ω^ (Fin k) X x) × (Fin k → I) => (w.2 0 : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)
  have s0 : Continuous fun w : (I × Ω^ (Fin k) X x) × (Fin k → I) => (w.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have lamc : Continuous fun w : (I × Ω^ (Fin k) X x) × (Fin k → I) => lam (w.2 0) :=
    (continuous_const.mul u0).min ((continuous_const.mul u0).add continuous_const)
  have ev : ∀ {v : (I × Ω^ (Fin k) X x) × (Fin k → I) → ℝ}, Continuous v →
      Continuous fun w : (I × Ω^ (Fin k) X x) × (Fin k → I) =>
        w.1.2 (update w.2 0 (projIcc 0 1 zero_le_one (v w))) := fun hv =>
    continuous_genLoop_eval (continuous_snd.comp continuous_fst)
      (continuous_snd.update 0 (continuous_projIcc.comp hv))
  have evc : ∀ {v : (I × Ω^ (Fin k) X x) × (Fin k → I) → ℝ}, Continuous v →
      Continuous fun w : (I × Ω^ (Fin k) X x) × (Fin k → I) =>
        c (update w.2 0 (projIcc 0 1 zero_le_one (v w))) := fun hv =>
    c.1.continuous.comp (continuous_snd.update 0 (continuous_projIcc.comp hv))
  have lam0 : lam 0 = 0 := by norm_num [lam]
  have lam1 : lam 1 = 3 := by norm_num [lam]
  have inner : Continuous fun w : (I × Ω^ (Fin k) X x) × (Fin k → I) =>
      if lam (w.2 0) ≤ 1 then w.1.2 (update w.2 0 (projIcc 0 1 zero_le_one (lam (w.2 0))))
      else c (update w.2 0 (projIcc 0 1 zero_le_one
        (1 - (1 - 2 * (1 - (w.1.1 : ℝ))) * (1 - |lam (w.2 0) - 2|)))) := by
    refine continuous_if_le lamc continuous_const (ev lamc).continuousOn
      (evc (continuous_const.sub ((continuous_const.sub (continuous_const.mul
        (continuous_const.sub s0))).mul (continuous_const.sub
          (lamc.sub continuous_const).abs)))).continuousOn fun w e => ?_
    have a : (1 - (1 - 2 * (1 - (w.1.1 : ℝ))) * (1 - |(1 : ℝ) - 2|)) = 1 := by norm_num
    rw [e, a]
    exact (w.1.2.2 _ ⟨0, Or.inr ((update_self _ _ _).trans (projIcc_right _))⟩).trans
      (c.2 _ ⟨0, Or.inr ((update_self _ _ _).trans (projIcc_right _))⟩).symm
  have Fc : Continuous F := by
    refine continuous_if_le s0 continuous_const (ev ?_).continuousOn inner.continuousOn
      fun w e => ?_
    · exact ((continuous_const.sub (continuous_const.mul (continuous_const.sub s0))).mul
        ((continuous_const.mul u0).min continuous_const)).add
        (((continuous_const.mul (continuous_const.sub s0)).sub continuous_const).mul u0)
    · have a : (2 - 2 * (1 - (w.1.1 : ℝ))) * min (4 * (w.2 0 : ℝ)) 1 +
          (2 * (1 - (w.1.1 : ℝ)) - 1) * w.2 0 = min (4 * (w.2 0 : ℝ)) 1 := by
        rw [e]
        ring
      have b : (1 - 2 * (1 - (w.1.1 : ℝ))) = 0 := by
        rw [e]
        norm_num
      have h0 := (w.2 0).2.1
      rw [a, b]
      split_ifs with h
      · have q : lam (w.2 0) = min (4 * (w.2 0 : ℝ)) 1 := by
          change min (4 * (w.2 0 : ℝ)) (2 * (w.2 0 : ℝ) + 1) = _
          have l : min (4 * (w.2 0 : ℝ)) (2 * (w.2 0 : ℝ) + 1) ≤ 1 := h
          rcases le_total (4 * (w.2 0 : ℝ)) (2 * (w.2 0 : ℝ) + 1) with t | t
          · rw [min_eq_left t] at l ⊢
            rw [min_eq_left l]
          · rw [min_eq_right t] at l ⊢
            have z : (w.2 0 : ℝ) = 0 := by linarith
            rw [z] at t
            norm_num at t
        rw [q]
      · have q : min (4 * (w.2 0 : ℝ)) 1 = 1 := by
          refine min_eq_right (not_lt.1 fun t => h ?_)
          exact (min_le_left _ _).trans t.le
        rw [q, zero_mul, sub_zero]
        exact (w.1.2.2 _ ⟨0, Or.inr ((update_self _ _ _).trans (projIcc_right _))⟩).trans
          (c.2 _ ⟨0, Or.inr ((update_self _ _ _).trans (projIcc_right _))⟩).symm
  have bd : ∀ (z : I × Ω^ (Fin k) X x), ∀ u ∈ Cube.boundary (Fin k), F (z, u) = x := by
    intro z u hu
    have key : ∀ (f : Ω^ (Fin k) X x) (v : I), (u 0 = 0 ∨ u 0 = 1 → v = 0 ∨ v = 1) →
        f (update u 0 v) = x := fun f v hv => f.2 _ (genLoop_boundary_update hu hv)
    change (if (z.1 : ℝ) ≤ 1 / 2 then
      z.2 (update u 0 (projIcc 0 1 zero_le_one
        ((2 - 2 * (1 - (z.1 : ℝ))) * min (4 * (u 0 : ℝ)) 1 +
          (2 * (1 - (z.1 : ℝ)) - 1) * u 0)))
      else if lam (u 0) ≤ 1 then z.2 (update u 0 (projIcc 0 1 zero_le_one (lam (u 0))))
      else c (update u 0 (projIcc 0 1 zero_le_one
        (1 - (1 - 2 * (1 - (z.1 : ℝ))) * (1 - |lam (u 0) - 2|))))) = x
    split_ifs with h h'
    · refine key _ _ fun e => ?_
      rcases e with e | e
      · refine Or.inl ?_
        have a : ((2 - 2 * (1 - (z.1 : ℝ))) * min (4 * (u 0 : ℝ)) 1 +
            (2 * (1 - (z.1 : ℝ)) - 1) * u 0) = 0 := by
          rw [e, Icc.coe_zero, mul_zero, min_eq_left zero_le_one, mul_zero, mul_zero, add_zero]
        rw [a]
        exact projIcc_left _
      · refine Or.inr ?_
        have a : ((2 - 2 * (1 - (z.1 : ℝ))) * min (4 * (u 0 : ℝ)) 1 +
            (2 * (1 - (z.1 : ℝ)) - 1) * u 0) = 1 := by
          rw [e, Icc.coe_one, mul_one, min_eq_right (by norm_num : (1 : ℝ) ≤ 4)]
          ring
        rw [a]
        exact projIcc_right _
    · refine key _ _ fun e => ?_
      rcases e with e | e
      · rw [e, Icc.coe_zero, lam0]
        exact Or.inl (projIcc_left _)
      · rw [e, Icc.coe_one, lam1] at h'
        norm_num at h'
    · refine key _ _ fun e => ?_
      rcases e with e | e
      · rw [e, Icc.coe_zero, lam0] at h'
        exact (h' zero_le_one).elim
      · refine Or.inr ?_
        have a : (1 - (1 - 2 * (1 - (z.1 : ℝ))) * (1 - |lam (u 0) - 2|)) = 1 := by
          rw [e, Icc.coe_one, lam1]
          norm_num
        rw [a]
        exact projIcc_right _
  refine ⟨genLoopFamily ⟨F, Fc⟩ bd, fun ω => GenLoop.ext _ _ fun u => ?_,
    fun ω => GenLoop.ext _ _ fun u => ?_⟩
  · change F ((0, ω), u) = ω u
    have a : ((2 - 2 * (1 - ((0 : I) : ℝ))) * min (4 * (u 0 : ℝ)) 1 +
        (2 * (1 - ((0 : I) : ℝ)) - 1) * u 0) = u 0 := by
      rw [Icc.coe_zero]
      ring
    refine (ite_eq_left (show (((0 : I) : ℝ)) ≤ 1 / 2 by norm_num)).trans ?_
    change ω (update u 0 (projIcc 0 1 zero_le_one _)) = ω u
    rw [a, projIcc_val, update_eq_self]
  · change F ((1, ω), u) = concatLoop c (concatLoop (GenLoop.symmAt 0 c) ω) u
    refine (ite_eq_right (show ¬(((1 : I) : ℝ)) ≤ 1 / 2 by norm_num)).trans ?_
    change (if lam (u 0) ≤ 1 then ω (update u 0 (projIcc 0 1 zero_le_one (lam (u 0))))
      else c (update u 0 (projIcc 0 1 zero_le_one
        (1 - (1 - 2 * (1 - ((1 : I) : ℝ))) * (1 - |lam (u 0) - 2|))))) =
      GenLoop.transAt 0 (GenLoop.transAt 0 ω (GenLoop.symmAt 0 c)) c u
    have h0 := (u 0).2.1
    have h1 := (u 0).2.2
    have a : (1 - (1 - 2 * (1 - ((1 : I) : ℝ))) * (1 - |lam (u 0) - 2|)) = |lam (u 0) - 2| := by
      rw [Icc.coe_one]
      ring
    rw [a]
    change _ = if (u 0 : ℝ) ≤ 1 / 2 then
      GenLoop.transAt 0 ω (GenLoop.symmAt 0 c) (update u 0 (projIcc 0 1 zero_le_one (2 * u 0)))
      else c (update u 0 (projIcc 0 1 zero_le_one (2 * u 0 - 1)))
    by_cases half : (u 0 : ℝ) ≤ 1 / 2
    · rw [ite_eq_left half]
      have m2 : 2 * (u 0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have l : lam (u 0) = 4 * u 0 := min_eq_left (by linarith)
      change _ = if ((update u 0 (projIcc 0 1 zero_le_one (2 * (u 0 : ℝ)))) 0 : ℝ) ≤ 1 / 2 then
        ω (update (update u 0 (projIcc 0 1 zero_le_one (2 * (u 0 : ℝ)))) 0
          (projIcc 0 1 zero_le_one
            (2 * ((update u 0 (projIcc 0 1 zero_le_one (2 * (u 0 : ℝ)))) 0 : ℝ))))
        else GenLoop.symmAt 0 c (update (update u 0 (projIcc 0 1 zero_le_one (2 * (u 0 : ℝ)))) 0
          (projIcc 0 1 zero_le_one
            (2 * ((update u 0 (projIcc 0 1 zero_le_one (2 * (u 0 : ℝ)))) 0 : ℝ) - 1)))
      simp only [update_self, update_idem]
      rw [projIcc_of_mem _ m2]
      simp only [l]
      have e1 : (4 * (u 0 : ℝ) ≤ 1) ↔ (2 * (u 0 : ℝ) ≤ 1 / 2) := by
        constructor <;> intro h <;> linarith
      by_cases quarter : 4 * (u 0 : ℝ) ≤ 1
      · rw [ite_eq_left quarter, ite_eq_left (e1.1 quarter),
          show 2 * (2 * (u 0 : ℝ)) = 4 * u 0 by ring]
      · rw [ite_eq_right quarter, ite_eq_right (mt e1.2 quarter)]
        have m4 : 4 * (u 0 : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rw [show 2 * (2 * (u 0 : ℝ)) - 1 = 4 * u 0 - 1 by ring, projIcc_of_mem _ m4]
        change c _ = c (fun j => if j = 0 then σ (update u 0 ⟨4 * (u 0 : ℝ) - 1, m4⟩ 0)
          else update u 0 ⟨4 * (u 0 : ℝ) - 1, m4⟩ j)
        refine congrArg c (funext fun j => ?_)
        have v : |4 * (u 0 : ℝ) - 2| = 1 - (4 * u 0 - 1) := by
          rw [abs_of_nonpos (by linarith)]
          ring
        by_cases hj : j = 0
        · subst hj
          rw [ite_eq_left rfl, update_self, update_self, v,
            projIcc_of_mem _ (show 1 - (4 * (u 0 : ℝ) - 1) ∈ Icc (0 : ℝ) 1 from
              ⟨by linarith, by linarith⟩)]
          rfl
        · rw [ite_eq_right hj, update_of_ne hj, update_of_ne hj]
    · rw [ite_eq_right half]
      have l : lam (u 0) = 2 * u 0 + 1 := min_eq_right (by linarith)
      have big : ¬lam (u 0) ≤ 1 := by rw [l]; linarith
      rw [ite_eq_right big, l, show 2 * (u 0 : ℝ) + 1 - 2 = 2 * u 0 - 1 by ring,
        abs_of_nonneg (by linarith)]

end Novikov.WallSurgery.Tori
