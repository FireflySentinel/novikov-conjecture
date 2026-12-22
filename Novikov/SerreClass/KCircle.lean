module

public import Novikov.SerreClass.KBase

@[expose] public section

noncomputable section

open Matrix Set Function Topology Novikov.Cut Novikov.HomotopySphere
open scoped ComplexOrder TensorProduct Matrix.Norms.L2Operator MatrixOrder unitInterval

namespace Novikov.Serre.VectorK

theorem isUnit_transfer {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q * Q = Q) (hQh : Qᴴ = Q)
    (h : ‖P - Q‖ < 1) : IsUnit (1 + (P - Q) * (2 • Q - 1)) := by
  have square : (2 • Q - 1) * (2 • Q - 1) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [two_smul]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,hQ,Matrix.mul_one,
      Matrix.one_mul]
    abel
  have self : (2 • Q - 1)ᴴ = 2 • Q - 1 := by
    rw [conjTranspose_sub,conjTranspose_one,two_smul,conjTranspose_add,hQh]
  have small : ‖(P - Q) * (2 • Q - 1)‖ < 1 := by
    have e : ‖(P - Q) * (2 • Q - 1)‖ = ‖P - Q‖ := by
      refine CStarRing.norm_mul_mem_unitary _ ?_
      rw [Unitary.mem_iff,star_eq_conjTranspose,self]
      exact ⟨square,square⟩
    rw [e]
    exact h
  have := isUnit_one_sub_of_norm_lt_one (x := -((P - Q) * (2 • Q - 1))) (by rwa [norm_neg])
  rwa [sub_neg_eq_add] at this

theorem transfer_intertwines {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ} (hP : P * P = P)
    (hQ : Q * Q = Q) :
    (1 + (P - Q) * (2 • Q - 1)) * Q = P * (1 + (P - Q) * (2 • Q - 1)) := by
  rw [two_smul]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.one_mul,Matrix.mul_assoc,hQ]
  simp only [← Matrix.mul_assoc,hP]
  abel

theorem exists_similarity {n : ℕ} (P : ℝ → Matrix (Fin n) (Fin n) ℂ) (hc : Continuous P)
    (hi : ∀ t, P t * P t = P t) (hh : ∀ t, (P t)ᴴ = P t) :
    ∃ G : ℝ → Matrix (Fin n) (Fin n) ℂ, Continuous G ∧ (∀ t, IsUnit (G t)) ∧ G 0 = 1 ∧
      ∀ t ∈ Icc (0:ℝ) 1, G t * P 0 = P t * G t := by
  have uc : UniformContinuousOn P (Icc (0:ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ,δpos,hδ⟩ := Metric.uniformContinuousOn_iff.mp uc 1 one_pos
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt δpos
  set h : ℝ := 1/(N+1) with hh'
  have hpos : 0 < h := by positivity
  set s : ℕ → ℝ := fun k => min (k * h) 1 with hs
  have s_mem : ∀ k, s k ∈ Icc (0:ℝ) 1 := fun k =>
    ⟨le_min (by positivity) zero_le_one,min_le_right _ _⟩
  have s_mono : ∀ k, s k ≤ s (k+1) := fun k => by
    refine min_le_min_right _ (mul_le_mul_of_nonneg_right ?_ hpos.le)
    exact_mod_cast Nat.le_succ k
  have s_step : ∀ k, s (k+1) - s k ≤ h := by
    intro k
    have e : ((k+1 : ℕ) : ℝ) * h = k * h + h := by push_cast; ring
    simp only [hs,e]
    rcases le_total (k*h) 1 with c | c
    · rw [min_eq_left c]
      linarith [min_le_left (k*h + h) 1]
    · rw [min_eq_right c,min_eq_right (by linarith)]
      linarith
  have step : ∀ k, ∃ G : ℝ → Matrix (Fin n) (Fin n) ℂ, Continuous G ∧ (∀ t, IsUnit (G t)) ∧
      G 0 = 1 ∧ ∀ t ∈ Icc (0:ℝ) 1, G t * P 0 = P (min t (s k)) * G t := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => 1,continuous_const,fun _ => isUnit_one,rfl,fun t ht => ?_⟩
      have : min t (s 0) = 0 := by
        have : s 0 = 0 := by simp [hs]
        rw [this,min_eq_right ht.1]
      rw [this,Matrix.one_mul,Matrix.mul_one]
    | succ k ih =>
      obtain ⟨G,Gc,Gu,G0,Ge⟩ := ih
      set c : ℝ → ℝ := fun t => min (max t (s k)) (s (k+1)) with hcdef
      have cc : Continuous c := (continuous_id.max continuous_const).min continuous_const
      have c_mem : ∀ t, c t ∈ Icc (0:ℝ) 1 := fun t =>
        ⟨le_min ((s_mem k).1.trans (le_max_right _ _)) (s_mem (k+1)).1,
          (min_le_right _ _).trans (s_mem (k+1)).2⟩
      have c_low : ∀ t, s k ≤ c t := fun t => le_min (le_max_right _ _) (s_mono k)
      have c_high : ∀ t, c t ≤ s (k+1) := fun t => min_le_right _ _
      have close : ∀ t, ‖P (c t) - P (s k)‖ < 1 := by
        intro t
        rw [← dist_eq_norm]
        refine hδ _ (c_mem t) _ (s_mem k) ?_
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (c_low t))]
        have := s_step k
        have := c_high t
        linarith
      set z : ℝ → Matrix (Fin n) (Fin n) ℂ :=
        fun t => 1 + (P (c t) - P (s k)) * (2 • P (s k) - 1) with hz
      have zc : Continuous z :=
        continuous_const.add (((hc.comp cc).sub continuous_const).matrix_mul continuous_const)
      have zu : ∀ t, IsUnit (z t) := fun t => isUnit_transfer (hi _) (hh _) (close t)
      refine ⟨fun t => z t * G (min t (s k)),
        zc.matrix_mul (Gc.comp (continuous_id.min continuous_const)),
        fun t => (zu t).mul (Gu _),?_,fun t ht => ?_⟩
      · have c0 : c 0 = s k := by
          simp only [hcdef]
          rw [max_eq_right (s_mem k).1,min_eq_left (s_mono k)]
        have z0 : z 0 = 1 := by
          simp only [hz,c0,sub_self,Matrix.zero_mul,add_zero]
        change z 0 * G (min 0 (s k)) = 1
        rw [z0,min_eq_left (s_mem k).1,G0,Matrix.one_mul]
      · have m : min t (s k) ∈ Icc (0:ℝ) 1 :=
          ⟨le_min ht.1 (s_mem k).1,(min_le_left _ _).trans ht.2⟩
        have g := Ge _ m
        rw [min_assoc,min_self] at g
        change z t * G (min t (s k)) * P 0 = P (min t (s (k+1))) * (z t * G (min t (s k)))
        rw [Matrix.mul_assoc,g,← Matrix.mul_assoc,← Matrix.mul_assoc]
        refine congrArg (· * G (min t (s k))) ?_
        rcases le_total t (s k) with a | a
        · have ct : c t = s k := by
            simp only [hcdef]
            rw [max_eq_right a,min_eq_left (s_mono k)]
          have z1 : z t = 1 := by
            simp only [hz,ct,sub_self,Matrix.zero_mul,add_zero]
          rw [z1,Matrix.one_mul,Matrix.mul_one,min_eq_left a,
            min_eq_left (a.trans (s_mono k))]
        · have ct : c t = min t (s (k+1)) := by
            simp only [hcdef]
            rw [max_eq_left a]
          rw [min_eq_right a,← ct]
          exact transfer_intertwines (hi _) (hi _)
  obtain ⟨G,Gc,Gu,G0,Ge⟩ := step (N+1)
  have last : s (N+1) = 1 := by
    have : ((N+1 : ℕ) : ℝ) * h = 1 := by
      rw [hh']
      push_cast
      field_simp
    simp only [hs,this,min_self]
  refine ⟨G,Gc,Gu,G0,fun t ht => ?_⟩
  have := Ge t ht
  rwa [last,min_eq_left ht.2] at this

theorem exists_periodic_similarity {n : ℕ} (P : ℝ → Matrix (Fin n) (Fin n) ℂ) (hc : Continuous P)
    (hi : ∀ t, P t * P t = P t) (hh : ∀ t, (P t)ᴴ = P t) (h01 : P 1 = P 0) :
    ∃ W : ℝ → Matrix (Fin n) (Fin n) ℂ, Continuous W ∧ (∀ t, IsUnit (W t)) ∧ W 0 = 1 ∧
      W 1 = 1 ∧ ∀ t ∈ Icc (0:ℝ) 1, W t * P 0 = P t * W t := by
  obtain ⟨G,Gc,Gu,G0,Ge⟩ := exists_similarity P hc hi hh
  set M := G 1 with hM
  have comm : M * P 0 = P 0 * M := by
    have := Ge 1 ⟨zero_le_one,le_rfl⟩
    rwa [h01] at this
  set f : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => (1 - z) • 1 + z • M with hf
  set p : Polynomial ℂ := det (of fun i j => Polynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) i j) *
    (1 - Polynomial.X) + Polynomial.X * Polynomial.C (M i j)) with hp
  have eval : ∀ z, p.eval z = (f z).det := by
    intro z
    rw [hp,← Polynomial.coe_evalRingHom,RingHom.map_det]
    refine congrArg det ?_
    ext i j
    change Polynomial.eval z (Polynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) i j) *
      (1 - Polynomial.X) + Polynomial.X * Polynomial.C (M i j)) = f z i j
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_one,
      Polynomial.eval_X,Polynomial.eval_C,hf,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have f0 : f 0 = 1 := by simp [hf]
  have f1 : f 1 = M := by simp [hf]
  have p0 : p ≠ 0 := by
    intro c
    have := eval 0
    rw [c,Polynomial.eval_zero,f0,det_one] at this
    exact zero_ne_one this
  have bad : {z : ℂ | p.IsRoot z}.Countable := (Polynomial.finite_setOfPred_isRoot p0).countable
  have conn := bad.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
  have m0 : (0:ℂ) ∈ {z : ℂ | p.IsRoot z}ᶜ := by
    change ¬p.eval 0 = 0
    rw [eval,f0,det_one]
    exact one_ne_zero
  have m1 : (1:ℂ) ∈ {z : ℂ | p.IsRoot z}ᶜ := by
    change ¬p.eval 1 = 0
    rw [eval,f1]
    exact ((isUnit_iff_isUnit_det _).mp (Gu 1)).ne_zero
  obtain ⟨γ,hγ⟩ := conn.joinedIn 0 m0 1 m1
  set H : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => f (γ.extend t) with hH
  have Hc : Continuous H := by
    have fc : Continuous f :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact fc.comp γ.continuous_extend
  have Hu : ∀ t, IsUnit (H t) := by
    intro t
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,hH]
    have := hγ (projIcc (0:ℝ) 1 zero_le_one t)
    change ¬p.eval (γ.extend t) = 0 at this
    rwa [eval] at this
  have H0 : H 0 = 1 := by rw [hH]; change f (γ.extend 0) = 1; rw [γ.extend_zero,f0]
  have H1 : H 1 = M := by rw [hH]; change f (γ.extend 1) = M; rw [γ.extend_one,f1]
  have Hcomm : ∀ t, H t * P 0 = P 0 * H t := by
    intro t
    change ((1 - γ.extend t) • 1 + γ.extend t • M) * P 0 =
      P 0 * ((1 - γ.extend t) • 1 + γ.extend t • M)
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,comm]
  have Hd : ∀ t, IsUnit (H t).det := fun t => (isUnit_iff_isUnit_det _).mp (Hu t)
  have Hi : Continuous fun t => (H t)⁻¹ := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h1 := NormedRing.inverse_continuousAt (Hu t).unit
    rw [(Hu t).unit_spec] at h1
    have e : (fun t => (H t)⁻¹) = fun t => Ring.inverse (H t) :=
      funext fun t => nonsing_inv_eq_ringInverse (H t)
    rw [e]
    exact ContinuousAt.comp (g := Ring.inverse) (f := H) h1 Hc.continuousAt
  refine ⟨fun t => G t * (H t)⁻¹,Gc.matrix_mul Hi,fun t => (Gu t).mul
    ((isUnit_nonsing_inv_iff).mpr (Hu t)),?_,?_,fun t ht => ?_⟩
  · change G 0 * (H 0)⁻¹ = 1
    rw [G0,H0,inv_one,Matrix.mul_one]
  · change G 1 * (H 1)⁻¹ = 1
    rw [H1,← hM]
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (Gu 1))
  · change G t * (H t)⁻¹ * P 0 = P t * (G t * (H t)⁻¹)
    have key : (H t)⁻¹ * P 0 = P 0 * (H t)⁻¹ := by
      have e := congrArg (fun A => (H t)⁻¹ * A * (H t)⁻¹) (Hcomm t)
      simp only [← Matrix.mul_assoc] at e
      rw [nonsing_inv_mul _ (Hd t),Matrix.one_mul,Matrix.mul_assoc (_ * P 0),
        mul_nonsing_inv _ (Hd t),Matrix.mul_one] at e
      exact e.symm
    rw [Matrix.mul_assoc,key,← Matrix.mul_assoc,Ge t ht,Matrix.mul_assoc]

theorem circle_bundle_trivial (p : Bundle (S 1)) :
    ∃ r : ℕ, Equivalent p (constantBundle (S 1) r) := by
  set P0 := p.proj OnePoint.infty with hP0
  let path : ℝ → (Fin 1 → I) := fun t _ => projIcc (0:ℝ) 1 zero_le_one t
  have path_cont : Continuous path := continuous_pi fun _ => continuous_projIcc
  set P : ℝ → Matrix (Fin p.n) (Fin p.n) ℂ := fun t => p.proj (cubeCollapse 1 (path t)) with hP
  have ends : ∀ y : Fin 1 → I, y 0 = 0 ∨ y 0 = 1 → cubeCollapse 1 y = OnePoint.infty :=
    fun y hy => cubeCollapse_boundary ⟨0,hy⟩
  have P_0 : P 0 = P0 := congrArg p.proj (ends _ (Or.inl (projIcc_left zero_le_one)))
  have P_1 : P 1 = P 0 := by
    rw [P_0]
    exact congrArg p.proj (ends _ (Or.inr (projIcc_right zero_le_one)))
  obtain ⟨W,Wc,Wu,W0,W1,We⟩ := exists_periodic_similarity P
    (p.proj.continuous.comp ((cubeCollapse 1).continuous.comp path_cont))
    (fun t => p.idem _) (fun t => p.herm _) P_1
  have surj : Surjective (cubeCollapse 1) := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact ⟨fun _ => 0,ends _ (Or.inl rfl)⟩
    | coe a =>
      refine ⟨cubeEmbedding 1 a,?_⟩
      simp only [cubeCollapse,ContinuousMap.coe_mk]
      exact (isOpenEmbedding_cubeEmbedding 1).injective.extend_apply _ _ a
  have quot : IsQuotientMap (cubeCollapse 1) :=
    (cubeCollapse 1).continuous.isClosedMap.isQuotientMap (cubeCollapse 1).continuous surj
  let Wy : C(Fin 1 → I, Matrix (Fin p.n) (Fin p.n) ℂ) :=
    ⟨fun y => W (y 0),Wc.comp (continuous_subtype_val.comp (continuous_apply 0))⟩
  have boundary_value : ∀ y : Fin 1 → I, y 0 = 0 ∨ y 0 = 1 → Wy y = 1 := by
    rintro y (h | h)
    · change W (y 0) = 1
      rw [h]
      exact W0
    · change W (y 0) = 1
      rw [h]
      exact W1
  have compat : ∀ y y' : Fin 1 → I, cubeCollapse 1 y = cubeCollapse 1 y' → Wy y = Wy y' := by
    have split : ∀ y : Fin 1 → I, (y 0 = 0 ∨ y 0 = 1) ∨
        ∃ a, y = cubeEmbedding 1 a := by
      intro y
      by_cases h : y 0 = 0 ∨ y 0 = 1
      · exact Or.inl h
      push Not at h
      have h0 : (0:I) < y 0 := lt_of_le_of_ne (y 0).2.1 (Ne.symm h.1)
      have h1 : y 0 < 1 := lt_of_le_of_ne (y 0).2.2 h.2
      have : y 0 ∈ Set.range unitInterval.sigmoid := by
        rw [unitInterval.range_sigmoid]
        exact ⟨h0,h1⟩
      obtain ⟨a,ha⟩ := this
      refine Or.inr ⟨fun _ => a,funext fun i => ?_⟩
      rw [Subsingleton.elim i 0]
      exact ha.symm
    have inside : ∀ a, cubeCollapse 1 (cubeEmbedding 1 a) = (a : S 1) := fun a => by
      simp only [cubeCollapse,ContinuousMap.coe_mk]
      exact (isOpenEmbedding_cubeEmbedding 1).injective.extend_apply _ _ a
    intro y y' h
    rcases split y with hy | ⟨a,rfl⟩ <;> rcases split y' with hy' | ⟨a',rfl⟩
    · rw [boundary_value y hy,boundary_value y' hy']
    · rw [ends y hy,inside] at h
      exact absurd h.symm (OnePoint.coe_ne_infty _)
    · rw [ends y' hy',inside] at h
      exact absurd h (OnePoint.coe_ne_infty _)
    · rw [inside,inside] at h
      rw [OnePoint.coe_injective h]
  set Wt := quot.lift Wy (fun a b h => compat a b h) with hWt
  have Wt_apply : ∀ y, Wt (cubeCollapse 1 y) = Wy y := fun y =>
    DFunLike.congr_fun (quot.lift_comp Wy (fun a b h => compat a b h)) y
  have reach : ∀ x : S 1, ∃ t ∈ Icc (0:ℝ) 1, cubeCollapse 1 (path t) = x := by
    intro x
    obtain ⟨y,rfl⟩ := surj x
    refine ⟨y 0,(y 0).2,congrArg _ (funext fun i => ?_)⟩
    rw [Subsingleton.elim i 0]
    exact projIcc_val zero_le_one (y 0)
  have value : ∀ t ∈ Icc (0:ℝ) 1, Wt (cubeCollapse 1 (path t)) = W t := by
    intro t ht
    rw [Wt_apply]
    change W (path t 0) = W t
    exact congrArg W (congrArg Subtype.val (projIcc_of_mem zero_le_one ht))
  have Wtu : ∀ x, IsUnit (Wt x) := by
    intro x
    obtain ⟨t,ht,rfl⟩ := reach x
    rw [value t ht]
    exact Wu t
  have Wte : ∀ x, Wt x * P0 = p.proj x * Wt x := by
    intro x
    obtain ⟨t,ht,rfl⟩ := reach x
    rw [value t ht,← P_0]
    exact We t ht
  have Wtd : ∀ x, IsUnit (Wt x).det := fun x => (isUnit_iff_isUnit_det _).mp (Wtu x)
  have Wti : Continuous fun x => (Wt x)⁻¹ := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h1 := NormedRing.inverse_continuousAt (Wtu x).unit
    rw [(Wtu x).unit_spec] at h1
    have e : (fun x => (Wt x)⁻¹) = fun x => Ring.inverse (Wt x) :=
      funext fun x => nonsing_inv_eq_ringInverse (Wt x)
    rw [e]
    exact ContinuousAt.comp (g := Ring.inverse) (f := fun x => Wt x) h1 Wt.continuous.continuousAt
  have P0i : P0 * P0 = P0 := p.idem _
  have P0h : P0ᴴ = P0 := p.herm _
  let F : C(S 1, Matrix (Fin p.n) (Fin p.n) ℂ) :=
    ⟨fun x => Wt x * P0,Wt.continuous.matrix_mul continuous_const⟩
  let F' : C(S 1, Matrix (Fin p.n) (Fin p.n) ℂ) :=
    ⟨fun x => P0 * (Wt x)⁻¹,continuous_const.matrix_mul Wti⟩
  let Ga : C(S 1, Matrix (Fin p.n) (Fin p.n) ℂ) :=
    ⟨fun x => (F x)ᴴ * F x,F.continuous.matrix_conjTranspose.matrix_mul F.continuous⟩
  let Ha : C(S 1, Matrix (Fin p.n) (Fin p.n) ℂ) :=
    ⟨fun x => F' x * (F' x)ᴴ,F'.continuous.matrix_mul F'.continuous.matrix_conjTranspose⟩
  have PF : ∀ x, p.proj x * F x = F x := fun x => by
    change p.proj x * (Wt x * P0) = Wt x * P0
    rw [← Matrix.mul_assoc,← Wte,Matrix.mul_assoc,P0i]
  have FF' : ∀ x, F x * F' x = p.proj x := fun x => by
    change Wt x * P0 * (P0 * (Wt x)⁻¹) = p.proj x
    rw [Matrix.mul_assoc,← Matrix.mul_assoc P0,P0i,← Matrix.mul_assoc,Wte,Matrix.mul_assoc,
      mul_nonsing_inv _ (Wtd x),Matrix.mul_one]
  have GP : ∀ x, P0 * Ga x = Ga x := fun x => by
    have e : P0 * (F x)ᴴ = (F x)ᴴ := by
      change P0 * (Wt x * P0)ᴴ = (Wt x * P0)ᴴ
      rw [conjTranspose_mul,P0h,← Matrix.mul_assoc,P0i]
    change P0 * ((F x)ᴴ * F x) = (F x)ᴴ * F x
    rw [← Matrix.mul_assoc,e]
  have GH : ∀ x, Ga x * Ha x = P0 := fun x => by
    have back : (Wt x)⁻¹ * p.proj x * Wt x = P0 := by
      rw [Matrix.mul_assoc,← Wte,← Matrix.mul_assoc,nonsing_inv_mul _ (Wtd x),Matrix.one_mul]
    have swap : (Wt x)ᴴ * p.proj x * ((Wt x)⁻¹)ᴴ = P0 := by
      have := congrArg conjTranspose back
      rw [conjTranspose_mul,conjTranspose_mul,p.herm,P0h,← Matrix.mul_assoc] at this
      exact this
    have mid : Wt x * P0 * (P0 * (Wt x)⁻¹) = p.proj x := FF' x
    change (Wt x * P0)ᴴ * (Wt x * P0) * (P0 * (Wt x)⁻¹ * (P0 * (Wt x)⁻¹)ᴴ) = P0
    have e : (Wt x * P0)ᴴ * (Wt x * P0) * (P0 * (Wt x)⁻¹ * (P0 * (Wt x)⁻¹)ᴴ) =
        P0 * ((Wt x)ᴴ * (Wt x * P0 * (P0 * (Wt x)⁻¹)) * ((Wt x)⁻¹)ᴴ) * P0 := by
      simp only [conjTranspose_mul,P0h,Matrix.mul_assoc]
    rw [e,mid,swap,P0i,P0i]
  have ra : Regular Ga Ha := by
    refine ⟨fun x => ?_,fun x => by rw [GH,GP]⟩
    change (Ga x)ᴴ = Ga x
    change ((F x)ᴴ * F x)ᴴ = (F x)ᴴ * F x
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
  have rb : Regular p.proj p.proj :=
    ⟨fun x => p.herm x,fun x => by rw [p.idem,p.idem]⟩
  have e := equivalent_of_isometric ra rb F F' (fun x => by
      change (F x)ᴴ * p.proj x * F x = (F x)ᴴ * F x
      rw [Matrix.mul_assoc,PF]) (fun x => by
      change (F' x)ᴴ * ((F x)ᴴ * F x) * F' x = p.proj x
      rw [show (F' x)ᴴ * ((F x)ᴴ * F x) * F' x = (F x * F' x)ᴴ * (F x * F' x) from by
        simp only [conjTranspose_mul,Matrix.mul_assoc],FF',p.herm,p.idem])
  have pos_b : ∀ x, posProj p.proj p.proj rb.self x = p.proj x := by
    intro x
    change cfc (ramp (gap p.proj)) (p.proj x) = p.proj x
    have self : IsSelfAdjoint (p.proj x) := p.herm x
    have idem : IsIdempotentElem (p.proj x) := p.idem x
    conv_rhs => rw [← cfc_id' ℝ (p.proj x) self]
    refine cfc_congr fun t ht => ?_
    rcases idem.spectrum_subset ℝ ht with h | h
    · rw [h,ramp_of_nonpos (gap_pos _) le_rfl]
    · rw [Set.mem_singleton_iff] at h
      rw [h,ramp_of_ge (gap_pos _)]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (norm_nonneg _))
  have pos_a : ∀ x, posProj Ga Ha ra.self x = P0 := by
    intro x
    set Q := posProj Ga Ha ra.self x with hQ
    have Qi : Q * Q = Q := posProj_idem ra x
    have Qh : Qᴴ = Q := posProj_self Ga Ha ra.self x
    have GQ : Ga x * Q = Q * Ga x := by
      change (Ga x) * cfc (ramp (gap Ha)) (Ga x) = cfc (ramp (gap Ha)) (Ga x) * (Ga x)
      exact ((Commute.refl (Ga x)).cfc_real (ramp (gap Ha))).eq.symm
    have part := positive_part ra x
    rw [← hQ] at part
    have psd : (Ga x).PosSemidef := posSemidef_conjTranspose_mul_self _
    have zero1 : Ga x - Ga x * Q = 0 := by
      have nonneg : 0 ≤ Ga x - Ga x * Q := by
        rw [Matrix.nonneg_iff_posSemidef]
        have e : (1 - Q)ᴴ * Ga x * (1 - Q) = Ga x - Ga x * Q := by
          rw [conjTranspose_sub,conjTranspose_one,Qh,Matrix.sub_mul,Matrix.one_mul,← GQ,
            Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_one,
            Matrix.mul_assoc (Ga x) Q Q,Qi]
          abel
        rw [← e]
        exact psd.conjTranspose_mul_mul_same _
      exact le_antisymm part.2 nonneg
    have Hh : (Ha x)ᴴ = Ha x := by
      change (F' x * (F' x)ᴴ)ᴴ = F' x * (F' x)ᴴ
      rw [conjTranspose_mul,conjTranspose_conjTranspose]
    have Gh : (Ga x)ᴴ = Ga x := ra.self x
    have HG : Ha x * Ga x = P0 := by
      have := congrArg conjTranspose (GH x)
      rwa [conjTranspose_mul,Hh,Gh,P0h] at this
    have PQ : P0 * Q = P0 := by
      have : Ha x * (Ga x - Ga x * Q) = 0 := by rw [zero1,Matrix.mul_zero]
      rw [Matrix.mul_sub,← Matrix.mul_assoc,HG,sub_eq_zero] at this
      exact this.symm
    have QP : Q * P0 = Q := by
      have G0' : Ga x * (1 - P0) = 0 := by
        have : Ga x * P0 = Ga x := by
          have := congrArg conjTranspose (GP x)
          rwa [conjTranspose_mul,Gh,P0h] at this
        rw [Matrix.mul_sub,Matrix.mul_one,this,sub_self]
      have R : (1 - P0)ᴴ = 1 - P0 := by rw [conjTranspose_sub,conjTranspose_one,P0h]
      have le : (1 - P0)ᴴ * (gap Ha • Q) * (1 - P0) ≤ (1 - P0)ᴴ * (Ga x * Q) * (1 - P0) := by
        have distribute : ∀ C A B : Matrix (Fin p.n) (Fin p.n) ℂ,
            Cᴴ * (A - B) * C = Cᴴ * A * C - Cᴴ * B * C := fun C A B => by
          rw [Matrix.mul_sub,Matrix.sub_mul]
        rw [Matrix.le_iff] at part ⊢
        have := part.1.conjTranspose_mul_mul_same (1 - P0)
        rwa [distribute] at this
      have right : (1 - P0)ᴴ * (Ga x * Q) * (1 - P0) = 0 := by
        have z : (1 - P0)ᴴ * Ga x = 0 := by
          have := congrArg conjTranspose G0'
          rwa [conjTranspose_mul,Gh,conjTranspose_zero] at this
        rw [← Matrix.mul_assoc (1 - P0)ᴴ,z,Matrix.zero_mul,Matrix.zero_mul]
      have left : (Q * (1 - P0))ᴴ * (Q * (1 - P0)) = 0 := by
        have e : (Q * (1 - P0))ᴴ * (Q * (1 - P0)) = (1 - P0)ᴴ * Q * (1 - P0) := by
          rw [conjTranspose_mul,Qh,Matrix.mul_assoc,← Matrix.mul_assoc Q,Qi,← Matrix.mul_assoc]
        have nonneg : 0 ≤ (1 - P0)ᴴ * Q * (1 - P0) := by
          rw [← e,Matrix.nonneg_iff_posSemidef]
          exact posSemidef_conjTranspose_mul_self _
        have up : gap Ha • ((1 - P0)ᴴ * Q * (1 - P0)) ≤ 0 := by
          rw [right,Matrix.mul_smul,Matrix.smul_mul] at le
          exact le
        have zero : (1 - P0)ᴴ * Q * (1 - P0) = 0 := by
          refine le_antisymm ?_ nonneg
          have := smul_le_smul_of_nonneg_left up (inv_nonneg.mpr (gap_pos Ha).le)
          rwa [smul_smul,inv_mul_cancel₀ (gap_pos Ha).ne',one_smul,smul_zero] at this
        rw [e,zero]
      have := conjTranspose_mul_self_eq_zero.mp left
      rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at this
      exact this.symm
    have flip := congrArg conjTranspose QP
    rw [conjTranspose_mul,P0h,Qh,PQ] at flip
    exact flip.symm
  set r := Module.finrank ℂ (LinearMap.range (toLin' P0)) with hr
  have one_rank : Module.finrank ℂ (LinearMap.range (toLin' P0)) =
      Module.finrank ℂ (LinearMap.range (toLin' (1 : Matrix (Fin r) (Fin r) ℂ))) := by
    rw [toLin'_one,LinearMap.range_id,finrank_top,Module.finrank_fin_fun]
  obtain ⟨v,v1,v2⟩ := exists_partialIsometry P0 (1 : Matrix (Fin r) (Fin r) ℂ) P0i P0h
    (Matrix.one_mul 1) conjTranspose_one one_rank
  have const : Equivalent (posBundle ra) (constantBundle (S 1) r) := by
    have first : Equivalent (posBundle ra)
        (ofIndex (ContinuousMap.const (S 1) P0) (fun _ => P0i) (fun _ => P0h)) :=
      ofIndex_equivalent (ContinuousMap.const (S 1) P0) fun x => by
        change (P0)ᴴ * P0 = posProj Ga Ha ra.self x ∧ P0 * (P0)ᴴ = P0
        rw [pos_a,P0h,P0i]
        exact ⟨rfl,rfl⟩
    refine first.trans ?_
    refine ⟨⟨fun _ => reindex (Equiv.refl (Fin r)) (Fintype.equivFin (Fin p.n)) v,
      continuous_const⟩,fun x => ?_⟩
    change (reindex (Equiv.refl (Fin r)) (Fintype.equivFin (Fin p.n)) v)ᴴ *
        reindex (Equiv.refl (Fin r)) (Fintype.equivFin (Fin p.n)) v =
          reindex (Fintype.equivFin (Fin p.n)) (Fintype.equivFin (Fin p.n)) P0 ∧
      reindex (Equiv.refl (Fin r)) (Fintype.equivFin (Fin p.n)) v *
        (reindex (Equiv.refl (Fin r)) (Fintype.equivFin (Fin p.n)) v)ᴴ =
          (1 : Matrix (Fin r) (Fin r) ℂ)
    rw [conjTranspose_reindex]
    constructor
    · simp only [reindex_apply,submatrix_mul_equiv,v1]
    · simp only [reindex_apply,submatrix_mul_equiv,v2,Equiv.refl_symm,Equiv.coe_refl,
        submatrix_id_id]
  have back : Equivalent (posBundle rb) p := by
    have first : Equivalent (posBundle rb) (ofIndex p.proj p.idem p.herm) :=
      ofIndex_equivalent p.proj fun x => by
        rw [pos_b,p.herm,p.idem]
        exact ⟨rfl,rfl⟩
    refine first.trans (equivalent_of_reindex (Fintype.equivFin (Fin p.n)).symm fun x => ?_)
    change p.proj x = reindex (Fintype.equivFin (Fin p.n)).symm (Fintype.equivFin (Fin p.n)).symm
      (reindex (Fintype.equivFin (Fin p.n)) (Fintype.equivFin (Fin p.n)) (p.proj x))
    ext i j
    simp
  exact ⟨r,back.symm.trans (e.symm.trans const)⟩

theorem trivial_one : Trivial 1 := by
  intro z hz
  obtain ⟨N,N0,x,e⟩ := exists_rat z
  obtain ⟨p,r,hx⟩ := exists_bundle_sub x
  obtain ⟨m,hm⟩ := circle_bundle_trivial p
  have cm : cls p = cls (constantBundle (S 1) m) := by
    unfold cls
    exact congrArg _ (Quotient.sound (s := bundleSetoid (S 1)) hm)
  have fixed : pull (base 1) x = x := by
    rw [hx,cm,map_sub,pull_cls,pull_cls]
    rfl
  have h : rat (S 1) x = 0 := by
    rw [← fixed,← vmap_rat,← e,map_zsmul,hz,smul_zero]
  rw [h] at e
  have : (N : ℚ) • z = 0 := by rwa [Int.cast_smul_eq_zsmul]
  exact (smul_eq_zero.mp this).resolve_left (Int.cast_ne_zero.mpr N0)

theorem trivial_odd (m : ℕ) : Trivial (2*m+1) := by
  induction m with
  | zero => exact trivial_one
  | succ m ih => exact trivial_step _ ih

end Novikov.Serre.VectorK
