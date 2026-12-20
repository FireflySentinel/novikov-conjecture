module

public import NovikovDefinitions.PathOperators

public import NovikovDefinitions.Curvature

public import NovikovDefinitions.GrCalculus

public import Novikov.PathCalculus

@[expose] public section

noncomputable section

open scoped NNReal ContDiff

namespace Novikov.PathCalculus

open Gr Function

theorem evalAtTime_smooth {f : LocalForm} (hf : Gr.GCD ∞ f) (j : ℤ) (u : ℝ) :
    Gr.GCD ∞ (evalAtTime j u f) := by
  intro I S v
  refine (hf I).contDiff_comp (γ := fun w : S → ℝ => update (Function.updateFinset v S w) j u) (insert j S) v ?_ ?_
  · intro w k hk
    have h : k ≠ j ∧ k ∉ S := by simpa using hk
    simp [Function.updateFinset, h.1,h.2]
  · intro k _
    by_cases h : k=j
    · subst k; simp only [Function.update_self]; exact contDiff_const
    · simp only [Function.update_of_ne h]; exact Gr.contDiff_updateFinset_apply _ _ _

private theorem evalAtTime_pd_other {f : (ℤ → ℝ) → ℝ} (v : ℤ → ℝ) {i j : ℤ} (h : i ≠ j) (u : ℝ) :
    Gr.pd i (fun w => f (update w j u)) v = Gr.pd i f (update v j u) := by
  unfold Gr.pd
  simp [Function.update_comm h, Function.update_of_ne h]

private theorem evalAtTime_pd_same (f : (ℤ → ℝ) → ℝ) (v : ℤ → ℝ) (j : ℤ) (u : ℝ) :
    Gr.pd j (fun w => f (update w j u)) v = 0 := by
  simp [Gr.pd, Function.update_idem]

private theorem evalAtTime_d (j : ℤ) (u : ℝ) (f : LocalForm) (h : horizontal j f = f) (v : ℤ → ℝ) :
    Gr.d (evalAtTime j u f) v = evalAtTime j u (horizontalD j f) v := by
  ext I
  have hz (w : ℤ → ℝ) (J : Finset ℤ) (hj : j ∈ J) : f w J = 0 := by
    rw [← h]; simp [horizontal, Gr.omitAxis_apply, hj]
  unfold evalAtTime horizontalD horizontal
  simp only [Gr.omitAxis_apply, Gr.d_apply]
  by_cases hI : j ∈ I
  · rw [ite_eq_left hI]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hij : i=j
    · subst i
      rw [evalAtTime_pd_same (fun w => f w (I.erase j)), smul_zero]
    · have hj : j ∈ I.erase i := Finset.mem_erase.mpr ⟨(fun h => hij h.symm),hI⟩
      simp [hz _ _ hj,Gr.pd_const]
  · rw [ite_eq_right hI]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i≠j := by rintro rfl; exact hI hi
    congr 1
    unfold Gr.pd
    simp [Function.update_comm hij, Function.update_of_ne hij]

variable {G : Type*} [Group G]

namespace ChartConnection

variable (C : ChartConnection G)













def timeDerivativeK (u : ℝ≥0) (f : ChartFamily G) : ChartFamily G := fun n labels =>
  evalAtTime (n : ℤ) u (Gr.gpd (n : ℤ) (weightedK (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) (f (n+1) (Fin.snoc labels 1))))

def timeDerivativeL (u : ℝ≥0) (f : ChartFamily G) : ChartFamily G := fun n labels =>
  evalAtTime (n : ℤ) u (Gr.gpd (n : ℤ) (weightedL (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) (f (n+1) (Fin.snoc labels 1))))

private theorem initial_eq (n : ℕ) (labels : Fin (n+1) → G) (u : ℝ) :
    evalAtTime (n : ℤ) u (initialConnection (n : ℤ) (pulledConnectionCoeff (chartAxes n) (n : ℤ)
      (C.coeff (n+1) (Fin.snoc labels 1)))) = C.form n labels := by
  change _ = fun w => Gr.oneForm (C.coeff n labels w)
  rw [← C.zeroFace n labels]
  funext v
  unfold evalAtTime initialConnection horizontal pulledConnectionCoeff
  rw [omitAxis_oneForm]
  congr 1
  funext i
  split_ifs with h
  · rfl
  · congr 1
    funext k
    by_cases hk : k = (n : ℤ)
    · subst k; simp [moveCuts]
    · simp [moveCuts, hk]

theorem covariant_evalAtTime (n : ℕ) (labels : Fin (n+1) → G) (u : ℝ)
    (f : LocalForm) (hf : horizontal (n : ℤ) f = f) (v : ℤ → ℝ) :
    covariant (C.form n labels) (evalAtTime (n : ℤ) u f) v =
      evalAtTime (n : ℤ) u (horizontalCovariant (n : ℤ) (initialConnection (n : ℤ)
        (pulledConnectionCoeff (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1)))) f) v := by
  unfold covariant
  rw [evalAtTime_d _ _ _ hf]
  rw [← C.initial_eq n labels u]
  rfl

theorem D_square (f : ChartFamily G) (hf : chartSmooth f) : C.D (C.D f) = C.O f := by
  funext n labels v
  exact covariant_square _ _ ((Gr.GCD.oneForm (C.smooth n labels)).of_le (by simp)) (fun _ => Gr.bar_oneForm _) ((hf n labels).of_le (by simp)) _

theorem DK_commutator (u : ℝ≥0) (f : ChartFamily G) (hf : chartSmooth f) :
    C.D (C.K u f) - C.K u (C.D f) = -C.L u f := by
  funext n labels v
  change covariant (C.form n labels) (C.K u f n labels) v - C.K u (C.D f) n labels v = -C.L u f n labels v
  unfold K L D
  rw [C.covariant_evalAtTime n labels u (weightedK (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) (f (n+1) (Fin.snoc labels 1))) (funext fun w => horizontal_horizontal _ _ w) v]
  exact weighted_K_commutator _ _ _ (C.smooth (n+1) _) _ (hf (n+1) _) _

theorem DH_commutator (u : ℝ≥0) (f : ChartFamily G) (hf : chartSmooth f) :
    C.D (C.H u f) + C.H u (C.D f) = C.timeDerivativeK u f + C.Y u f := by
  funext n labels v
  change covariant (C.form n labels) (C.H u f n labels) v + C.H u (C.D f) n labels v = C.timeDerivativeK u f n labels v + C.Y u f n labels v
  unfold H D timeDerivativeK Y
  rw [C.covariant_evalAtTime n labels u (weightedH (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) (f (n+1) (Fin.snoc labels 1))) (funext fun w => horizontal_vertical _ _ w) v]
  exact weighted_H_commutator _ _ _ (C.smooth (n+1) _) _ (hf (n+1) _) _

def ZeroFaceCompatible (f : ChartFamily G) : Prop :=
  ∀ (n : ℕ) (labels : Fin (n+1) → G), evalAtTime (n : ℤ) 0 (horizontal (n : ℤ) (f (n+1) (Fin.snoc labels 1))) = f n labels

theorem K_zero (f : ChartFamily G) (h : ZeroFaceCompatible f) : C.K 0 f = f := by
  funext n labels v
  unfold K evalAtTime weightedK weightedPullback horizontal transportWeight logarithmicTransport timeIntegral
  simp only [NNReal.coe_zero, Function.update_self, intervalIntegral.integral_same, Real.exp_zero, one_smul]
  change horizontal (n : ℤ) (motionPullback (chartAxes n) (n : ℤ) (f (n+1) (Fin.snoc labels 1))) (update v (n : ℤ) 0) = _
  rw [horizontal_motionPullback]
  unfold motionHorizontal horizontal
  have hh : moveCuts (chartAxes n) (n : ℤ) (update v (n : ℤ) 0) = update v (n : ℤ) 0 := by
    funext i
    by_cases hi : i = (n : ℤ)
    · subst i; simp [moveCuts]
    · simp [moveCuts,hi]
  simp only [Function.comp_apply]
  rw [hh]
  exact congrFun (h n labels) v

theorem L_zero (f : ChartFamily G) : C.L 0 f = 0 := by
  funext n labels v
  unfold L evalAtTime weightedL curvatureIntegral timeIntegral
  simp only [NNReal.coe_zero, Function.update_self, intervalIntegral.integral_same, ite_self, Gr.oneForm_zero, zero_mul]
  rfl

private theorem y_horizontal (n : ℕ) (labels : Fin (n+1) → G) (v : ℤ → ℝ) :
    Gr.omitAxis (n : ℤ) (curvatureIntegral (n : ℤ) (pulledConnectionCoeff (chartAxes n) (n : ℤ)
      (C.coeff (n+1) (Fin.snoc labels 1))) v) = curvatureIntegral (n : ℤ) (pulledConnectionCoeff (chartAxes n) (n : ℤ)
      (C.coeff (n+1) (Fin.snoc labels 1))) v := by
  simp [curvatureIntegral, omitAxis_oneForm]
  congr 1; funext i; split_ifs <;> rfl

theorem L_horizontal (n : ℕ) (labels : Fin (n+1) → G) (f : LocalForm) :
    horizontal (n : ℤ) (weightedL (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) f) =
      weightedL (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) f := by
  funext v
  simp only [horizontal, weightedL, Gr.omitAxis_mul, C.y_horizontal]
  rw [show Gr.omitAxis (n : ℤ) (weightedK (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) f v) = _ from
    horizontal_horizontal _ _ _]
  rfl

theorem Y_horizontal (n : ℕ) (labels : Fin (n+1) → G) (f : LocalForm) :
    horizontal (n : ℤ) (weightedY (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) f) =
      weightedY (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) f := by
  funext v
  unfold horizontal weightedY
  have hn (g : Gr ℝ) : Gr.omitAxis (n : ℤ) (-g) = -Gr.omitAxis (n : ℤ) g := by
    ext I; simp [Gr.omitAxis_apply]; split_ifs <;> simp
  rw [hn, Gr.omitAxis_mul, C.y_horizontal]
  rw [show Gr.omitAxis (n : ℤ) (weightedH (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) f v) = _ from
    horizontal_vertical _ _ _]
  rfl

theorem curvature_evalAtTime (n : ℕ) (labels : Fin (n+1) → G) (u : ℝ) (v : ℤ → ℝ) :
    evalAtTime (n : ℤ) u (horizontalD (n : ℤ) (initialConnection (n : ℤ)
        (pulledConnectionCoeff (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1))))) v = Gr.d (C.form n labels) v := by
  rw [← C.initial_eq n labels u, evalAtTime_d]
  funext w
  simp [horizontal, initialConnection, omitAxis_oneForm]
  congr 1; funext i; split_ifs <;> rfl

theorem DL_commutator (u : ℝ≥0) (f : ChartFamily G) (hf : chartSmooth f) :
    C.D (C.L u f) + C.L u (C.D f) = -(C.O (C.K u f) - C.K u (C.O f)) := by
  funext n labels v
  change covariant (C.form n labels) (C.L u f n labels) v + C.L u (C.D f) n labels v =
    -(C.O (C.K u f) n labels v - C.K u (C.O f) n labels v)
  unfold L D O K
  rw [C.covariant_evalAtTime n labels u _ (C.L_horizontal n labels _), ← C.curvature_evalAtTime n labels u v]
  exact weighted_L_commutator _ _ _ (C.smooth (n+1) _) _ (hf (n+1) _) _

theorem DY_commutator (u : ℝ≥0) (f : ChartFamily G) (hf : chartSmooth f) :
    C.D (C.Y u f) - C.Y u (C.D f) = C.O (C.H u f) - C.H u (C.O f) + C.timeDerivativeL u f := by
  funext n labels v
  change covariant (C.form n labels) (C.Y u f n labels) v - C.Y u (C.D f) n labels v =
    C.O (C.H u f) n labels v - C.H u (C.O f) n labels v + C.timeDerivativeL u f n labels v
  unfold Y D O H timeDerivativeL
  rw [C.covariant_evalAtTime n labels u _ (C.Y_horizontal n labels _), ← C.curvature_evalAtTime n labels u v]
  exact weighted_Y_commutator _ _ _ (C.smooth (n+1) _) _ (hf (n+1) _) _

end ChartConnection
end Novikov.PathCalculus
