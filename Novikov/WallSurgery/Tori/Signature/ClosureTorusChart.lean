module

public import Novikov.WallSurgery.Tori.CornerIntroduction

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n q : ℕ}

theorem exists_seamCharts {k n j : ℕ} (hj : k + n = j + 1) :
    ∃ ψ : HandleSphere k × (Fin n → ℝ) → (Fin j → ℝ) → HandleSphere k × (Fin n → ℝ),
      (∀ a w, IsLocalDiffeomorphAt 𝓘(ℝ, Fin j → ℝ) ((𝓡 (k - 1)).prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (ψ a) w) ∧ (∀ a, ψ a 0 = a) ∧
      ∀ a w w', (ψ a w).1 = (ψ a w').1 → torusMk (ψ a w).2 = torusMk (ψ a w').2 → w = w' := by
  cases k with
  | zero =>
    exact ⟨fun a _ => a, fun a => isEmptyElim a.1, fun a => isEmptyElim a.1,
      fun a => isEmptyElim a.1⟩
  | succ q =>
    obtain rfl : j = q + n := by omega
    have L : (Fin (q + n) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearEquiv.ofFinrankEq (by
        rw [finrank_fin_fun, finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin])
    have key : ∀ a : HandleSphere (q + 1) × (Fin n → ℝ),
        ∃ ψ : (Fin (q + n) → ℝ) → HandleSphere (q + 1) × (Fin n → ℝ),
          (∀ w, IsLocalDiffeomorphAt 𝓘(ℝ, Fin (q + n) → ℝ) ((𝓡 q).prod 𝓘(ℝ, Fin n → ℝ)) ∞ ψ w) ∧
          ψ 0 = a ∧ ∀ w w', (ψ w).1 = (ψ w').1 → torusMk (ψ w).2 = torusMk (ψ w').2 → w = w' := by
      rintro ⟨σ, t⟩
      set e := chartAt (EuclideanSpace ℝ (Fin q)) σ with he
      have σe : σ ∈ e.source := mem_chart_source _ σ
      obtain ⟨ρ, ρpos, hρ⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source σe)
      set B1 := OpenPartialHomeomorph.univBall (e σ) ρ with hB1
      set t' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 t with ht'
      set B2 := OpenPartialHomeomorph.univBall t' (1 / 4) with hB2
      have q4 : (0 : ℝ) < 1 / 4 := by norm_num
      have s1 : ∀ x, x ∈ B1.source := fun x => by
        rw [hB1, OpenPartialHomeomorph.univBall_source]; trivial
      have s2 : ∀ x, x ∈ B2.source := fun x => by
        rw [hB2, OpenPartialHomeomorph.univBall_source]; trivial
      have t1 : B1.target = ball (e σ) ρ := by
        rw [hB1, OpenPartialHomeomorph.univBall_target _ ρpos]
      have t2 : B2.target = ball t' (1 / 4) := by
        rw [hB2, OpenPartialHomeomorph.univBall_target _ q4]
      have m1 : ∀ x, B1 x ∈ e.target := fun x => hρ (t1 ▸ B1.map_source (s1 x))
      have m2 : ∀ x, B2 x ∈ ball t' (1 / 4) := fun x => t2 ▸ B2.map_source (s2 x)
      set ψ : (Fin (q + n) → ℝ) → HandleSphere (q + 1) × (Fin n → ℝ) := fun w =>
        (e.symm (B1 (L w).1), WithLp.ofLp (B2 (L w).2)) with hψ
      refine ⟨ψ, fun w => ?_, ?_, ?_⟩
      · set g : HandleSphere (q + 1) × (Fin n → ℝ) → (Fin (q + n) → ℝ) := fun y =>
          L.symm (B1.symm (e y.1), B2.symm (WithLp.toLp 2 y.2)) with hg
        set V : Set (HandleSphere (q + 1) × (Fin n → ℝ)) :=
          {y | (y.1 ∈ e.source ∧ e y.1 ∈ B1.target) ∧ WithLp.toLp 2 y.2 ∈ B2.target} with hV
        have Vo : IsOpen V :=
          (e.continuousOn.isOpen_inter_preimage e.open_source B1.open_target |>.preimage
            continuous_fst).inter
            (B2.open_target.preimage ((PiLp.continuous_toLp 2 _).comp continuous_snd))
        have fV : ψ w ∈ V := by
          have h : e (e.symm (B1 (L w).1)) = B1 (L w).1 := e.right_inv (m1 _)
          refine ⟨⟨e.map_target (m1 _), ?_⟩, ?_⟩
          · change e (e.symm (B1 (L w).1)) ∈ B1.target
            rw [h]
            exact B1.map_source (s1 _)
          · exact B2.map_source (s2 _)
        have fs : ∀ x, ContMDiffAt 𝓘(ℝ, Fin (q + n) → ℝ) ((𝓡 q).prod 𝓘(ℝ, Fin n → ℝ)) ∞ ψ x := by
          intro x
          refine ContMDiffAt.prodMk ?_ ?_
          · have c1 : ContMDiffAt (𝓡 q) (𝓡 q) ∞ e.symm (B1 (L x).1) :=
              (contMDiffOn_chart_symm (I := 𝓡 q) (n := ∞) (x := σ)).contMDiffAt
                (e.open_target.mem_nhds (m1 _))
            have c2 : ContDiff ℝ ∞ fun x => B1 (L x).1 :=
              (OpenPartialHomeomorph.contDiff_univBall (c := e σ) (r := ρ)).comp
                (contDiff_fst.comp L.contDiff)
            exact c1.comp x (f := fun x => B1 (L x).1) c2.contMDiff.contMDiffAt
          · have c2 : ContDiff ℝ ∞ fun x => WithLp.ofLp (B2 (L x).2) :=
              (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).contDiff.comp
                ((OpenPartialHomeomorph.contDiff_univBall (c := t') (r := 1 / 4)).comp
                  (contDiff_snd.comp L.contDiff))
            exact c2.contMDiff.contMDiffAt
        have gs : ∀ y ∈ V, ContMDiffAt ((𝓡 q).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin (q + n) → ℝ) ∞ g y := by
          intro y hy
          have c1 : ContMDiffAt (𝓡 q) (𝓡 q) ∞ e y.1 :=
            (contMDiffOn_chart (I := 𝓡 q) (n := ∞) (x := σ)).contMDiffAt
              (e.open_source.mem_nhds hy.1.1)
          have d1 : ContDiffAt ℝ ∞ B1.symm (e y.1) := by
            have h : ContDiffOn ℝ ∞ B1.symm (ball (e σ) ρ) :=
              OpenPartialHomeomorph.contDiffOn_univBall_symm
            exact h.contDiffAt (isOpen_ball.mem_nhds (t1 ▸ hy.1.2))
          have a1 : ContMDiffAt ((𝓡 q).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞
              (fun y => B1.symm (e y.1)) y :=
            d1.contMDiffAt.comp y (c1.comp y contMDiffAt_fst)
          have d2 : ContDiffAt ℝ ∞ B2.symm (WithLp.toLp 2 y.2) := by
            have h : ContDiffOn ℝ ∞ B2.symm (ball t' (1 / 4)) :=
              OpenPartialHomeomorph.contDiffOn_univBall_symm
            exact h.contDiffAt (isOpen_ball.mem_nhds (t2 ▸ hy.2))
          have c3 : ContDiff ℝ ∞ fun v : Fin n → ℝ => WithLp.toLp 2 v :=
            (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).symm.contDiff
          have a2 : ContMDiffAt ((𝓡 q).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
              (fun y => B2.symm (WithLp.toLp 2 y.2)) y :=
            d2.contMDiffAt.comp y (c3.contMDiff.contMDiffAt.comp y contMDiffAt_snd)
          exact L.symm.contDiff.contMDiff.contMDiffAt.comp y (a1.prodMk_space a2)
        have gf : ∀ x, g (ψ x) = x := by
          intro x
          have h : e (e.symm (B1 (L x).1)) = B1 (L x).1 := e.right_inv (m1 _)
          change L.symm (B1.symm (e (e.symm (B1 (L x).1))), B2.symm (B2 (L x).2)) = x
          rw [h, B1.left_inv (s1 _), B2.left_inv (s2 _)]
          exact L.symm_apply_apply x
        have fg : ∀ y ∈ V, ψ (g y) = y := by
          intro y hy
          have h : L (g y) = (B1.symm (e y.1), B2.symm (WithLp.toLp 2 y.2)) :=
            L.apply_symm_apply _
          change (e.symm (B1 (L (g y)).1), WithLp.ofLp (B2 (L (g y)).2)) = y
          rw [h]
          change (e.symm (B1 (B1.symm (e y.1))),
            WithLp.ofLp (B2 (B2.symm (WithLp.toLp 2 y.2)))) = y
          rw [B1.right_inv hy.1.2, B2.right_inv hy.2, e.left_inv hy.1.1]
        exact isLocalDiffeomorphAt_of_germ (g := g) (Eventually.of_forall fs)
          (eventually_of_mem (Vo.mem_nhds fV) gs) (Eventually.of_forall gf)
          (eventually_of_mem (Vo.mem_nhds fV) fg)
      · have z : L 0 = 0 := map_zero L
        change (e.symm (B1 (L 0).1), WithLp.ofLp (B2 (L 0).2)) = (σ, t)
        rw [z]
        change (e.symm (B1 0), WithLp.ofLp (B2 0)) = (σ, t)
        rw [hB1, hB2, OpenPartialHomeomorph.univBall_apply_zero,
          OpenPartialHomeomorph.univBall_apply_zero, e.left_inv σe]
      · intro w w' h1 h2
        refine L.injective (Prod.ext ?_ ?_)
        · have h : B1 (L w).1 = B1 (L w').1 := e.symm.injOn (m1 _) (m1 _) h1
          exact B1.injOn (s1 _) (s1 _) h
        · refine B2.injOn (s2 _) (s2 _) (PiLp.ext fun i => ?_)
          have c : ∀ x, |B2 x i - t i| < 1 / 4 := by
            intro x
            have h := mem_ball_iff_norm.1 (m2 x)
            exact (PiLp.norm_apply_le (B2 x - t') i).trans_lt h
          have h : ((B2 (L w).2 i : ℝ) : AddCircle (1 : ℝ)) =
              ((B2 (L w').2 i : ℝ) : AddCircle (1 : ℝ)) := congrFun h2 i
          have z : ((B2 (L w).2 i - B2 (L w').2 i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
            rw [AddCircle.coe_sub, h, sub_self]
          obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 z
          rw [zsmul_eq_mul, mul_one] at hm
          have b : |(m : ℝ)| < 1 := by
            rw [hm]
            obtain ⟨a1, a2⟩ := abs_lt.1 (c (L w).2)
            obtain ⟨b1, b2⟩ := abs_lt.1 (c (L w').2)
            exact abs_lt.2 ⟨by linarith, by linarith⟩
          have m0 : m = 0 := by
            have h' : |m| < 1 := by exact_mod_cast b
            exact Int.abs_lt_one_iff.1 h'
          rw [m0, Int.cast_zero] at hm
          linarith
    choose ψ h1 h2 h3 using key
    exact ⟨ψ, h1, h2, h3⟩

end Novikov.WallSurgery.Tori
