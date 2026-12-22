module

public import Novikov.WallSurgery.Tori.Normal.SphereTorsionLoops

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval Matrix Novikov.PontryaginDef Novikov.HomotopySphere
open scoped Topology Topology.Homotopy

namespace Novikov.WallSurgery.Tori

variable {k n K m r : ℕ} (hr : 2 ≤ r) (hm : m = n + k + r + K) (hK : n + k + 2 ≤ K)
  (P₀ : NormalGrass m K) (f : C(Torus n, Ω^ (Fin k) (NormalGrass m K) P₀))
  (Φ : C(Torus n × Torus k, NormalGrass m K)) (hΦ : ∀ t u, Φ (t, cubeTorus k u) = f t u)
  (hvan : ∀ (j : ℕ) (c : LinearStableCochain (4*(j+1))), IsLinearStableCocycle c →
    LinearNormalizedPontryagin j c →
      ∀ a, IsFrameClass (d := n + k + r) (fun w => 1 - (Φ w).1) c a → a = 0)

include hr hm hK hΦ hvan

theorem isOfFinOrder_cell_of_vanishing :
    ∀ (s : ℕ) (e : Fin (s + 1) ↪ Fin n) (l : ℕ), l ≠ 0 →
      ∀ g : C(Torus n, Ω^ (Fin k) (NormalGrass m K) P₀),
      g.Homotopic (f.comp (torusNsmul n l)) → (∀ z ∈ torusSkeleton n s, g z = f 0) →
      ∀ a : Ω^ (Fin (s + 1)) (Ω^ (Fin k) (NormalGrass m K) P₀) (f 0),
        (∀ t, a t = g (torusExtend e (cubeTorus (s + 1) t))) → IsOfFinOrder (loopClass a) := by
  intro s e l _ g hgf hg a ha
  have sn : s + 1 ≤ n := by
    have := Fintype.card_le_of_embedding e
    rwa [Fintype.card_fin, Fintype.card_fin] at this
  have hd : m = K + (n + k + r) := by omega
  have V : FrameVanishing (n + k + r) Φ := hvan
  set Ψ : C(Torus (s + 1), Ω^ (Fin k) (NormalGrass m K) P₀) := g.comp (torusExtend e) with hΨ
  have wedge : ∀ w : Torus (s + 1), (∃ j, w j = 0) → Ψ w = f 0 := fun w hw =>
    hg _ (torusExtend_mem_torusSkeleton e hw)
  have ea : loopClass a = loopClass (torusLoop Ψ wedge) :=
    congrArg loopClass (GenLoop.ext _ _ ha)
  rw [ea]
  obtain ⟨E⟩ := hgf
  set h : C(Torus (s + 1), Torus n) := (torusNsmul n l).comp (torusExtend e) with hh
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · set Q : C(Torus (s + 1), NormalGrass m K) :=
      ⟨fun z => Ψ z default, continuous_genLoop_eval Ψ.continuous continuous_const⟩ with hQdef
    have hQ : ∀ w : Torus (s + 1), (∃ j, w j = 0) → Q w = f 0 default := fun w hw =>
      congrArg (fun ω : Ω^ (Fin 0) (NormalGrass m K) P₀ => ω default) (wedge w hw)
    have vQ : FrameVanishing (n + 0 + r) Q := by
      let R : C(Torus (s + 1), NormalGrass m K) :=
        Φ.comp (h.prodMk (ContinuousMap.const _ (cubeTorus 0 default)))
      have vR : FrameVanishing (n + 0 + r) R := V.comp hd _
      refine vR.homotopic (ContinuousMap.Homotopic.symm ?_) hd
      refine ⟨{
        toFun := fun w => E (w.1, torusExtend e w.2) default
        continuous_toFun := continuous_genLoop_eval (E.continuous.comp
          (continuous_fst.prodMk ((torusExtend e).continuous.comp continuous_snd)))
          continuous_const
        map_zero_left := fun z => by
          change E (0, torusExtend e z) default = Ψ z default
          rw [E.apply_zero]
          rfl
        map_one_left := fun z => by
          change E (1, torusExtend e z) default = Φ (h z, cubeTorus 0 default)
          rw [E.apply_one, hΦ]
          rfl }⟩
    have finQ := isOfFinOrder_torusLoop_of_frameVanishing hd (by omega) (by omega) Q hQ vQ
    let inv : C(NormalGrass m K, Ω^ (Fin 0) (NormalGrass m K) P₀) :=
      genLoopFamily ⟨fun p => p.1, continuous_fst⟩ fun _ u hu => by
        obtain ⟨i, -⟩ := hu
        exact i.elim0
    have back : ∀ ω : Ω^ (Fin 0) (NormalGrass m K) P₀, inv (ω default) = ω := fun ω =>
      GenLoop.ext _ _ fun u => by
        change ω default = ω u
        rw [Subsingleton.elim u default]
    have base : inv (f 0 default) = f 0 := back _
    have key : ∀ (y : Ω^ (Fin 0) (NormalGrass m K) P₀) (_ : inv (f 0 default) = y)
        (wy : ∀ w : Torus (s + 1), (∃ j, w j = 0) → Ψ w = y),
        IsOfFinOrder (loopClass (torusLoop Ψ wy)) := by
      intro y e wy
      subst e
      have image : Novikov.Serre.homotopyGroupMap inv (f 0 default) s
          (loopClass (torusLoop Q hQ)) = loopClass (torusLoop Ψ wy) :=
        congrArg loopClass (GenLoop.ext _ _ fun t => back _)
      rw [← image]
      exact MonoidHom.isOfFinOrder _ finQ
    exact key _ base wedge
  have : NeZero k := ⟨by omega⟩
  set f₀ := f 0 with hf₀
  set finv := GenLoop.symmAt 0 f₀ with hfinv
  set Tr := concatLoop finv with hTr
  set Rr := concatLoop f₀ with hRr
  have cancel : GenLoop.Homotopic (GenLoop.transAt 0 f₀ finv) GenLoop.const := by
    refine Quotient.exact (s := GenLoop.Homotopic.setoid _ _) ?_
    change (loopClass (GenLoop.transAt 0 f₀ finv) : HomotopyGroup (Fin k) (NormalGrass m K) P₀) =
      loopClass GenLoop.const
    have m₁ : (loopClass finv : HomotopyGroup (Fin k) (NormalGrass m K) P₀) * loopClass f₀ =
        loopClass (GenLoop.transAt 0 f₀ finv) := HomotopyGroup.mul_spec
    have i₁ : (loopClass f₀ : HomotopyGroup (Fin k) (NormalGrass m K) P₀)⁻¹ = loopClass finv :=
      HomotopyGroup.inv_spec
    rw [← m₁, ← i₁, inv_mul_cancel]
    exact HomotopyGroup.one_def
  obtain ⟨H₀⟩ := cancel
  let γ : C(I, Ω^ (Fin k) (NormalGrass m K) P₀) :=
    genLoopFamily H₀.toContinuousMap fun τ u hu =>
      (H₀.eq_fst τ hu).trans ((GenLoop.transAt 0 f₀ finv).2 u hu)
  have γ0 : γ 0 = Tr f₀ := GenLoop.ext _ _ fun u => H₀.apply_zero u
  have γ1 : γ 1 = GenLoop.const := GenLoop.ext _ _ fun u => H₀.apply_one u
  have skel : ∀ w : Torus (s + 1), w ∈ torusSkeleton (s + 1) s ↔ ∃ j, w j = 0 := by
    intro w
    constructor
    · rintro ⟨S, hS, hw⟩
      obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
        by_contra c
        have all : S = Finset.univ := Finset.eq_univ_of_forall fun j =>
          not_not.1 fun hj => c ⟨j, hj⟩
        rw [all, Finset.card_univ, Fintype.card_fin] at hS
        omega
      exact ⟨j, hw j hj⟩
    · rintro ⟨j, hj⟩
      refine ⟨Finset.univ.erase j, by simp, fun i hi => ?_⟩
      have e : i = j := by
        by_contra c
        exact hi (Finset.mem_erase.2 ⟨c, Finset.mem_univ i⟩)
      rw [e, hj]
  obtain ⟨G, G0, G1⟩ := exists_homotopy_extension_torusSkeleton (n := s + 1) (r := s)
    (Tr.comp Ψ) (fun p => γ p.1) (γ.continuous.comp continuous_fst).continuousOn fun z hz => by
      change γ 0 = Tr (Ψ z)
      rw [γ0, wedge z ((skel z).1 hz)]
  set B : C(Torus (s + 1), Ω^ (Fin k) (NormalGrass m K) P₀) :=
    G.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)) with hB
  have wB : ∀ w : Torus (s + 1), (∃ j, w j = 0) → B w = GenLoop.const := fun w hw =>
    (G1 1 w ((skel w).2 hw)).trans γ1
  obtain ⟨D, hD, hD0⟩ := exists_torus_descent (Y := Torus (s + 1)) (x := P₀)
    ⟨fun p => B p.1 p.2, continuous_genLoop_eval (B.continuous.comp continuous_fst)
      continuous_snd⟩ fun w u hu => (B w).2 u hu
  have join : s + 1 + k = s + k + 1 := by omega
  set J := torusJoin join with hJ
  set Q : C(Torus (s + k + 1), NormalGrass m K) :=
    D.comp (J.symm : C(Torus (s + k + 1), Torus (s + 1) × Torus k)) with hQdef
  have hQ : ∀ z : Torus (s + k + 1), (∃ j, z j = 0) → Q z = P₀ := by
    rintro z ⟨j, hj⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = Fin.cast join i := ⟨Fin.cast join.symm j, by simp⟩
    revert hj
    refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) i
    · have w0 : ∃ a, (J.symm z).1 a = 0 := ⟨i, hi⟩
      obtain ⟨u, hu⟩ := cubeTorus_surjective k (J.symm z).2
      change D ((J.symm z).1, (J.symm z).2) = P₀
      rw [← hu, hD]
      change B (J.symm z).1 u = P₀
      rw [wB _ w0]
      rfl
    · exact hD0 _ _ ⟨i, hi⟩
  have finQ : IsOfFinOrder (loopClass (torusLoop Q hQ)) := by
    set A : C(Torus (s + 1), Ω^ (Fin k) (NormalGrass m K) P₀) := Tr.comp Ψ with hA
    obtain ⟨DA, hDA, -⟩ := exists_torus_descent (Y := Torus (s + 1)) (x := P₀)
      ⟨fun p => A p.1 p.2, continuous_genLoop_eval (A.continuous.comp continuous_fst)
        continuous_snd⟩ fun w u hu => (A w).2 u hu
    obtain ⟨Gm, hGm, -⟩ := exists_torus_descent (Y := Torus (s + 1)) (x := P₀)
      ⟨fun p => Ψ p.1 p.2, continuous_genLoop_eval (Ψ.continuous.comp continuous_fst)
        continuous_snd⟩ fun w u hu => (Ψ w).2 u hu
    let neg : C(Torus k, Torus k) :=
      ⟨fun v => update v 0 (-(v 0)), continuous_id.update 0 (continuous_apply 0).neg⟩
    let Fm : C(Torus (s + 1) × Torus k, NormalGrass m K) :=
      Φ.comp ((ContinuousMap.const _ 0).prodMk (neg.comp ContinuousMap.snd))
    have flip : ∀ u : Fin k → I, neg (cubeTorus k u) = cubeTorus k (update u 0 (σ (u 0))) := by
      intro u
      funext i
      rcases eq_or_ne i 0 with rfl | hi
      · change update (cubeTorus k u) 0 (-(cubeTorus k u 0)) 0 =
          ((update u 0 (σ (u 0)) 0 : ℝ) : AddCircle (1 : ℝ))
        rw [update_self, update_self]
        change -((u 0 : ℝ) : AddCircle (1 : ℝ)) = ((1 - (u 0 : ℝ) : ℝ) : AddCircle (1 : ℝ))
        rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub]
      · change update (cubeTorus k u) 0 (-(cubeTorus k u 0)) i =
          ((update u 0 (σ (u 0)) i : ℝ) : AddCircle (1 : ℝ))
        rw [update_of_ne hi, update_of_ne hi]
        rfl
    have finv_apply : ∀ u : Fin k → I, finv u = f₀ (update u 0 (σ (u 0))) := by
      intro u
      change f₀ (fun j => if j = 0 then σ (u 0) else u j) = f₀ (update u 0 (σ (u 0)))
      refine congrArg f₀ (funext fun j => ?_)
      rw [update_apply]
    have Fm_apply : ∀ (w : Torus (s + 1)) (u : Fin k → I), Fm (w, cubeTorus k u) = finv u := by
      intro w u
      change Φ (0, neg (cubeTorus k u)) = finv u
      rw [flip, hΦ, finv_apply]
    have vGm : FrameVanishing (n + k + r) Gm := by
      let R : C(Torus (s + 1) × Torus k, NormalGrass m K) := Φ.comp (h.prodMap (ContinuousMap.id _))
      have vR : FrameVanishing (n + k + r) R := V.comp hd _
      obtain ⟨W, hW, -⟩ := exists_torus_descent (Y := I × Torus (s + 1)) (x := P₀)
        ⟨fun p => E (p.1.1, torusExtend e p.1.2) p.2, continuous_genLoop_eval (E.continuous.comp
          ((continuous_fst.comp continuous_fst).prodMk ((torusExtend e).continuous.comp
            (continuous_snd.comp continuous_fst)))) continuous_snd⟩
        fun p u hu => (E (p.1, torusExtend e p.2)).2 u hu
      refine vR.homotopic (ContinuousMap.Homotopic.symm ?_) hd
      refine ⟨{
        toFun := fun p => W ((p.1, p.2.1), p.2.2)
        continuous_toFun := W.continuous.comp ((continuous_fst.prodMk
          (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
        map_zero_left := fun p => by
          obtain ⟨w, v⟩ := p
          obtain ⟨u, rfl⟩ := cubeTorus_surjective k v
          change W ((0, w), cubeTorus k u) = Gm (w, cubeTorus k u)
          rw [hW, hGm]
          change E (0, torusExtend e w) u = Ψ w u
          rw [E.apply_zero]
          rfl
        map_one_left := fun p => by
          obtain ⟨w, v⟩ := p
          obtain ⟨u, rfl⟩ := cubeTorus_surjective k v
          change W ((1, w), cubeTorus k u) = Φ (h w, cubeTorus k u)
          rw [hW, hΦ]
          change E (1, torusExtend e w) u = f (h w) u
          rw [E.apply_one]
          rfl }⟩
    have vFm : FrameVanishing (n + k + r) Fm := V.comp hd _
    let dbl : C(Torus (s + 1) × Torus k, Torus (s + 1) × Torus k) :=
      (torusNsmul (s + 1) 2).prodMap (torusNsmul k 2)
    have K0 : 0 < K := by omega
    obtain ⟨vG, hvG⟩ := exists_planeForget_lift_double_prod K0 Gm
    obtain ⟨vF, hvF⟩ := exists_planeForget_lift_double_prod K0 Fm
    obtain ⟨vA, hvA⟩ := exists_planeForget_lift_double_prod K0 DA
    have eG : (planeForget m K).comp vG = Gm.comp dbl := ContinuousMap.ext hvG
    have eF : (planeForget m K).comp vF = Fm.comp dbl := ContinuousMap.ext hvF
    have eA : (planeForget m K).comp vA = DA.comp dbl := ContinuousMap.ext hvA
    have total := FrameVanishing.sum hd vG vF (eG ▸ vGm.comp hd dbl) (eF ▸ vFm.comp hd dbl)
    rw [eG, eF] at total
    obtain ⟨V₀, hV₀⟩ := planeForget_surjective P₀
    set P := grassSum m K (P₀, P₀) with hP
    let α : (Fin k → I) → (Fin k → I) := fun u => update u 0 (projIcc 0 1 zero_le_one (2 * u 0))
    let β : (Fin k → I) → (Fin k → I) := fun u =>
      update u 0 (projIcc 0 1 zero_le_one (2 * u 0 - 1))
    have u0 : Continuous fun u : Fin k → I => (u 0 : ℝ) :=
      continuous_subtype_val.comp (continuous_apply 0)
    have αc : Continuous α := continuous_id.update 0
      (continuous_projIcc.comp (continuous_const.mul u0))
    have βc : Continuous β := continuous_id.update 0
      (continuous_projIcc.comp ((continuous_const.mul u0).sub continuous_const))
    have αbd : ∀ u : Fin k → I, (u 0 : ℝ) = 1 / 2 → α u ∈ Cube.boundary (Fin k) := by
      intro u e
      refine ⟨0, Or.inr ?_⟩
      change update u 0 (projIcc 0 1 zero_le_one (2 * (u 0 : ℝ))) 0 = 1
      rw [update_self, e, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
      rfl
    have βbd : ∀ u : Fin k → I, (u 0 : ℝ) ≤ 1 / 2 → β u ∈ Cube.boundary (Fin k) := by
      intro u e
      refine ⟨0, Or.inl ?_⟩
      change update u 0 (projIcc 0 1 zero_le_one (2 * (u 0 : ℝ) - 1)) 0 = 0
      rw [update_self, projIcc_of_le_left _ (by linarith)]
      rfl
    have αbd' : ∀ u : Fin k → I, 1 / 2 ≤ (u 0 : ℝ) → α u ∈ Cube.boundary (Fin k) := by
      intro u e
      refine ⟨0, Or.inr ?_⟩
      change update u 0 (projIcc 0 1 zero_le_one (2 * (u 0 : ℝ))) 0 = 1
      rw [update_self, projIcc_of_right_le _ (by linarith)]
      rfl
    have keep : ∀ u ∈ Cube.boundary (Fin k), ∀ v : I, (u 0 = 0 → v = 0) → (u 0 = 1 → v = 1) →
        update u 0 v ∈ Cube.boundary (Fin k) := by
      intro u hu v h0 h1
      refine genLoop_boundary_update hu fun e => ?_
      rcases e with e | e
      · exact Or.inl (h0 e)
      · exact Or.inr (h1 e)
    have αkeep : ∀ u ∈ Cube.boundary (Fin k), α u ∈ Cube.boundary (Fin k) := by
      intro u hu
      refine keep u hu _ (fun e => ?_) fun e => ?_
      · rw [e, Icc.coe_zero, mul_zero, projIcc_left]
        rfl
      · rw [e, Icc.coe_one, mul_one, projIcc_of_right_le _ one_le_two]
        rfl
    have βkeep : ∀ u ∈ Cube.boundary (Fin k), β u ∈ Cube.boundary (Fin k) := by
      intro u hu
      refine keep u hu _ (fun e => ?_) fun e => ?_
      · rw [e, Icc.coe_zero, mul_zero, zero_sub,
          projIcc_of_le_left _ (by norm_num : (-1 : ℝ) ≤ 0)]
        rfl
      · rw [e, Icc.coe_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, projIcc_right]
        rfl
    have zΨ : ∀ (w : Torus (s + 1)), ∀ u ∈ Cube.boundary (Fin k), Ψ w u = P₀ :=
      fun w u hu => (Ψ w).2 u hu
    have zf : ∀ u ∈ Cube.boundary (Fin k), finv u = P₀ := fun u hu => finv.2 u hu
    let one : C((I × Torus (s + 1)) × (Fin k → I), NormalGrass (m + m) (K + K)) :=
      ⟨fun p => if (p.2 0 : ℝ) ≤ 1 / 2 then grassSum m K (Ψ p.1.2 (α p.2), P₀)
        else grassRotate m K (Real.pi / 2 * p.1.1, grassSum m K (finv (β p.2), P₀)), by
        refine continuous_if_le (u0.comp continuous_snd) continuous_const
          ((grassSum m K).continuous.comp ((continuous_genLoop_eval
            (Ψ.continuous.comp (continuous_snd.comp continuous_fst))
            (αc.comp continuous_snd)).prodMk continuous_const)).continuousOn
          ((grassRotate m K).continuous.comp ((continuous_const.mul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
            ((grassSum m K).continuous.comp ((finv.1.continuous.comp
              (βc.comp continuous_snd)).prodMk continuous_const)))).continuousOn fun p e => ?_
        rw [zΨ _ _ (αbd _ e), zf _ (βbd _ e.le), grassRotate_same]⟩
    have oneb : ∀ y : I × Torus (s + 1), ∀ u ∈ Cube.boundary (Fin k), one (y, u) = P := by
      intro y u hu
      change (if (u 0 : ℝ) ≤ 1 / 2 then grassSum m K (Ψ y.2 (α u), P₀)
        else grassRotate m K (Real.pi / 2 * y.1, grassSum m K (finv (β u), P₀))) = P
      split_ifs
      · rw [zΨ _ _ (αkeep u hu)]
      · rw [zf _ (βkeep u hu), grassRotate_same]
    let α' : I × (Fin k → I) → (Fin k → I) := fun p => update p.2 0
      (projIcc 0 1 zero_le_one ((1 - (p.1 : ℝ)) * min (2 * (p.2 0 : ℝ)) 1 + p.1 * p.2 0))
    let β' : I × (Fin k → I) → (Fin k → I) := fun p => update p.2 0
      (projIcc 0 1 zero_le_one ((1 - (p.1 : ℝ)) * max (2 * (p.2 0 : ℝ) - 1) 0 + p.1 * p.2 0))
    have s1 : Continuous fun p : I × (Fin k → I) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have α'c : Continuous α' := continuous_snd.update 0 (continuous_projIcc.comp
      (((continuous_const.sub s1).mul ((continuous_const.mul (u0.comp continuous_snd)).min
        continuous_const)).add (s1.mul (u0.comp continuous_snd))))
    have β'c : Continuous β' := continuous_snd.update 0 (continuous_projIcc.comp
      (((continuous_const.sub s1).mul (((continuous_const.mul (u0.comp continuous_snd)).sub
        continuous_const).max continuous_const)).add (s1.mul (u0.comp continuous_snd))))
    have α'b : ∀ (τ : I), ∀ u ∈ Cube.boundary (Fin k), α' (τ, u) ∈ Cube.boundary (Fin k) := by
      intro τ u hu
      refine keep u hu _ (fun e => ?_) fun e => ?_
      · change projIcc 0 1 zero_le_one
          ((1 - (τ : ℝ)) * min (2 * (u 0 : ℝ)) 1 + τ * u 0) = 0
        rw [e, Icc.coe_zero, mul_zero, min_eq_left zero_le_one, mul_zero, mul_zero, add_zero,
          projIcc_left]
        rfl
      · change projIcc 0 1 zero_le_one
          ((1 - (τ : ℝ)) * min (2 * (u 0 : ℝ)) 1 + τ * u 0) = 1
        rw [e, Icc.coe_one, mul_one, min_eq_right one_le_two, mul_one, mul_one, sub_add_cancel,
          projIcc_right]
        rfl
    have β'b : ∀ (τ : I), ∀ u ∈ Cube.boundary (Fin k), β' (τ, u) ∈ Cube.boundary (Fin k) := by
      intro τ u hu
      refine keep u hu _ (fun e => ?_) fun e => ?_
      · change projIcc 0 1 zero_le_one
          ((1 - (τ : ℝ)) * max (2 * (u 0 : ℝ) - 1) 0 + τ * u 0) = 0
        rw [e, Icc.coe_zero, mul_zero, zero_sub, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
          mul_zero, mul_zero, add_zero, projIcc_left]
        rfl
      · change projIcc 0 1 zero_le_one
          ((1 - (τ : ℝ)) * max (2 * (u 0 : ℝ) - 1) 0 + τ * u 0) = 1
        rw [e, Icc.coe_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, max_eq_left zero_le_one,
          mul_one, mul_one, sub_add_cancel, projIcc_right]
        rfl
    let two : C((I × Torus (s + 1)) × (Fin k → I), NormalGrass (m + m) (K + K)) :=
      ⟨fun p => grassSum m K (Ψ p.1.2 (α' (p.1.1, p.2)), finv (β' (p.1.1, p.2))),
        (grassSum m K).continuous.comp ((continuous_genLoop_eval
          (Ψ.continuous.comp (continuous_snd.comp continuous_fst))
          (α'c.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).prodMk
          (finv.1.continuous.comp (β'c.comp ((continuous_fst.comp continuous_fst).prodMk
            continuous_snd))))⟩
    have twob : ∀ y : I × Torus (s + 1), ∀ u ∈ Cube.boundary (Fin k), two (y, u) = P := by
      intro y u hu
      change grassSum m K (Ψ y.2 (α' (y.1, u)), finv (β' (y.1, u))) = P
      rw [zΨ _ _ (α'b _ u hu), zf _ (β'b _ u hu)]
    obtain ⟨W₁, hW₁, -⟩ := exists_torus_descent one oneb
    obtain ⟨W₂, hW₂, -⟩ := exists_torus_descent two twob
    let S₀ : C(Torus (s + 1) × Torus k, NormalGrass (m + m) (K + K)) :=
      (grassSum m K).comp (DA.prodMk (ContinuousMap.const _ P₀))
    let S₁ : C(Torus (s + 1) × Torus k, NormalGrass (m + m) (K + K)) :=
      (grassSum m K).comp (Gm.prodMk Fm)
    let M : C(Torus (s + 1) × Torus k, NormalGrass (m + m) (K + K)) :=
      W₁.comp (((ContinuousMap.const _ 1).prodMk ContinuousMap.fst).prodMk ContinuousMap.snd)
    have homotopy : ∀ (W : C((I × Torus (s + 1)) × Torus k, NormalGrass (m + m) (K + K)))
        (X Y : C(Torus (s + 1) × Torus k, NormalGrass (m + m) (K + K))),
        (∀ w u, W ((0, w), cubeTorus k u) = X (w, cubeTorus k u)) →
        (∀ w u, W ((1, w), cubeTorus k u) = Y (w, cubeTorus k u)) → X.Homotopic Y := by
      intro W X Y h0 h1
      refine ⟨{
        toFun := fun p => W ((p.1, p.2.1), p.2.2)
        continuous_toFun := W.continuous.comp ((continuous_fst.prodMk
          (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
        map_zero_left := fun p => by
          obtain ⟨w, v⟩ := p
          obtain ⟨u, rfl⟩ := cubeTorus_surjective k v
          exact h0 w u
        map_one_left := fun p => by
          obtain ⟨w, v⟩ := p
          obtain ⟨u, rfl⟩ := cubeTorus_surjective k v
          exact h1 w u }⟩
    have first : S₀.Homotopic M := by
      refine homotopy W₁ S₀ M (fun w u => ?_) fun w u => ?_
      · rw [hW₁]
        change (if (u 0 : ℝ) ≤ 1 / 2 then grassSum m K (Ψ w (α u), P₀)
          else grassRotate m K (Real.pi / 2 * ((0 : I) : ℝ), grassSum m K (finv (β u), P₀))) =
            grassSum m K (DA (w, cubeTorus k u), P₀)
        rw [Icc.coe_zero, mul_zero, grassRotate_zero, hDA]
        change _ = grassSum m K (GenLoop.transAt 0 (Ψ w) finv u, P₀)
        change _ = grassSum m K (if (u 0 : ℝ) ≤ 1 / 2 then Ψ w (α u) else finv (β u), P₀)
        split_ifs <;> rfl
      · rfl
    have second : M.Homotopic S₁ := by
      refine homotopy W₂ M S₁ (fun w u => ?_) fun w u => ?_
      · change W₂ ((0, w), cubeTorus k u) = W₁ ((1, w), cubeTorus k u)
        rw [hW₂, hW₁]
        change grassSum m K (Ψ w (α' (0, u)), finv (β' (0, u))) =
          if (u 0 : ℝ) ≤ 1 / 2 then grassSum m K (Ψ w (α u), P₀)
          else grassRotate m K (Real.pi / 2 * ((1 : I) : ℝ), grassSum m K (finv (β u), P₀))
        have h0 := (u 0).2.1
        have h1 := (u 0).2.2
        have eα : α' (0, u) = update u 0 (projIcc 0 1 zero_le_one (min (2 * (u 0 : ℝ)) 1)) := by
          change update u 0 (projIcc 0 1 zero_le_one
            ((1 - ((0 : I) : ℝ)) * min (2 * (u 0 : ℝ)) 1 + ((0 : I) : ℝ) * u 0)) = _
          rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
        have eβ : β' (0, u) = update u 0 (projIcc 0 1 zero_le_one (max (2 * (u 0 : ℝ) - 1) 0)) := by
          change update u 0 (projIcc 0 1 zero_le_one
            ((1 - ((0 : I) : ℝ)) * max (2 * (u 0 : ℝ) - 1) 0 + ((0 : I) : ℝ) * u 0)) = _
          rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
        rw [eα, eβ, Icc.coe_one, mul_one]
        split_ifs with half
        · have a : update u 0 (projIcc 0 1 zero_le_one (min (2 * (u 0 : ℝ)) 1)) = α u := by
            rw [min_eq_left (by linarith)]
          have b : update u 0 (projIcc 0 1 zero_le_one (max (2 * (u 0 : ℝ) - 1) 0)) = β u := by
            change _ = update u 0 (projIcc 0 1 zero_le_one (2 * (u 0 : ℝ) - 1))
            rw [max_eq_right (by linarith), projIcc_left,
              projIcc_of_le_left _ (by linarith : 2 * (u 0 : ℝ) - 1 ≤ 0)]
          rw [a, b, zf _ (βbd u half)]
        · have big : 1 / 2 ≤ (u 0 : ℝ) := (not_le.1 half).le
          have a : update u 0 (projIcc 0 1 zero_le_one (min (2 * (u 0 : ℝ)) 1)) = α u := by
            change _ = update u 0 (projIcc 0 1 zero_le_one (2 * (u 0 : ℝ)))
            rw [min_eq_right (by linarith), projIcc_right,
              projIcc_of_right_le _ (by linarith : (1 : ℝ) ≤ 2 * (u 0 : ℝ))]
          have b : update u 0 (projIcc 0 1 zero_le_one (max (2 * (u 0 : ℝ) - 1) 0)) = β u := by
            rw [max_eq_left (by linarith)]
          rw [a, b, zΨ _ _ (αbd' u big), grassRotate_quarter]
      · rw [hW₂]
        change grassSum m K (Ψ w (α' (1, u)), finv (β' (1, u))) =
          grassSum m K (Gm (w, cubeTorus k u), Fm (w, cubeTorus k u))
        have eα : α' (1, u) = u := by
          change update u 0 (projIcc 0 1 zero_le_one
            ((1 - ((1 : I) : ℝ)) * min (2 * (u 0 : ℝ)) 1 + ((1 : I) : ℝ) * u 0)) = u
          rw [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, projIcc_val, update_eq_self]
        have eβ : β' (1, u) = u := by
          change update u 0 (projIcc 0 1 zero_le_one
            ((1 - ((1 : I) : ℝ)) * max (2 * (u 0 : ℝ) - 1) 0 + ((1 : I) : ℝ) * u 0)) = u
          rw [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, projIcc_val, update_eq_self]
        rw [eα, eβ, hGm, Fm_apply]
        rfl
    have chain : (S₁.comp dbl).Homotopic (S₀.comp dbl) :=
      (first.trans second).symm.comp (ContinuousMap.Homotopic.refl dbl)
    have hdd : m + m = (K + K) + ((n + k + r) + (n + k + r)) := by omega
    have esum : (grassSum m K).comp ((Gm.comp dbl).prodMk (Fm.comp dbl)) = S₁.comp dbl := rfl
    rw [esum] at total
    have shifted := total.homotopic chain hdd
    have efirst : S₀.comp dbl = (grassSum m K).comp (((planeForget m K).comp vA).prodMk
        (ContinuousMap.const _ (planeForget m K V₀))) := by
      rw [eA, hV₀]
      rfl
    rw [efirst] at shifted
    have vDA : FrameVanishing (n + k + r) (DA.comp dbl) :=
      eA ▸ FrameVanishing.of_sum_const hd vA V₀ shifted
    have DD : (DA.comp dbl).Homotopic (D.comp dbl) := by
      obtain ⟨W, hW, -⟩ := exists_torus_descent (Y := I × Torus (s + 1)) (x := P₀)
        ⟨fun p => G (p.1.1, p.1.2) p.2, continuous_genLoop_eval (G.continuous.comp
          continuous_fst) continuous_snd⟩ fun p u hu => (G (p.1, p.2)).2 u hu
      have base : DA.Homotopic D := by
        refine ⟨{
          toFun := fun p => W ((p.1, p.2.1), p.2.2)
          continuous_toFun := W.continuous.comp ((continuous_fst.prodMk
            (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
          map_zero_left := fun p => by
            obtain ⟨w, v⟩ := p
            obtain ⟨u, rfl⟩ := cubeTorus_surjective k v
            change W ((0, w), cubeTorus k u) = DA (w, cubeTorus k u)
            rw [hW, hDA]
            change G (0, w) u = A w u
            rw [G0]
          map_one_left := fun p => by
            obtain ⟨w, v⟩ := p
            obtain ⟨u, rfl⟩ := cubeTorus_surjective k v
            change W ((1, w), cubeTorus k u) = D (w, cubeTorus k u)
            rw [hW, hD]
            rfl }⟩
      exact base.comp (ContinuousMap.Homotopic.refl dbl)
    have vD : FrameVanishing (n + k + r) (D.comp dbl) := vDA.homotopic DD hd
    have vQ₂ : FrameVanishing (n + k + r) (Q.comp (torusScale Finset.univ 2)) := by
      have e2 : Q.comp (torusScale Finset.univ 2) =
          (D.comp dbl).comp (J.symm : C(Torus (s + k + 1), Torus (s + 1) × Torus k)) := by
        ext1 z
        change D (J.symm (torusScale Finset.univ 2 z)) = D (dbl (J.symm z))
        refine congrArg D (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
          exact ite_eq_left (Finset.mem_univ _)
      rw [e2]
      exact vD.comp hd _
    have fin₂ := isOfFinOrder_torusLoop_of_frameVanishing hd (by omega) (by omega)
      (Q.comp (torusScale Finset.univ 2)) (torusScale_vanishes hQ Finset.univ 2) vQ₂
    rw [class_torusLoop_scale Q hQ Finset.univ 2] at fin₂
    obtain ⟨p, p0, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 fin₂
    rw [← pow_mul] at hp
    exact isOfFinOrder_iff_pow_eq_one.2
      ⟨_, Nat.mul_pos (pow_pos two_pos _) p0, hp⟩
  set M := orderOf (loopClass (torusLoop Q hQ)) with hM
  have Mpos : 0 < M := finQ.orderOf_pos
  set T : Finset (Fin (s + k + 1)) :=
    Finset.univ.map ((Fin.castAddEmb k).trans (finCongr join).toEmbedding) with hT
  have card : T.card = s + 1 := by
    rw [hT, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have scaled := class_torusLoop_scale Q hQ T M
  rw [card, hM, orderOf_dvd_iff_pow_eq_one.1 (dvd_pow_self _ (Nat.succ_ne_zero s)),
    HomotopyGroup.one_def, ← hM] at scaled
  obtain ⟨Hh⟩ := Quotient.exact (s := GenLoop.Homotopic.setoid _ _) scaled
  have app : ∀ (w : Fin (s + 1) → I) (u : Fin k → I),
      J.symm (torusScale T M (cubeTorus (s + k + 1)
        (fun i => Fin.append w u (Fin.cast join.symm i)))) =
        (torusScale Finset.univ M (cubeTorus (s + 1) w), cubeTorus k u) := by
    intro w u
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change (if Fin.cast join (Fin.castAdd k i) ∈ T then
          M • (((Fin.append w u (Fin.cast join.symm (Fin.cast join (Fin.castAdd k i))) : I) : ℝ) :
            AddCircle (1 : ℝ))
          else (((Fin.append w u (Fin.cast join.symm (Fin.cast join (Fin.castAdd k i))) : I) : ℝ) :
            AddCircle (1 : ℝ))) =
        if i ∈ Finset.univ then M • cubeTorus (s + 1) w i else cubeTorus (s + 1) w i
      have mem : Fin.cast join (Fin.castAdd k i) ∈ T :=
        Finset.mem_map_of_mem _ (Finset.mem_univ i)
      rw [ite_eq_left mem, ite_eq_left (Finset.mem_univ i), Fin.cast_cast, Fin.cast_eq_self,
        Fin.append_left]
      rfl
    · change (if Fin.cast join (Fin.natAdd (s + 1) i) ∈ T then
          M • (((Fin.append w u (Fin.cast join.symm (Fin.cast join (Fin.natAdd (s + 1) i))) : I) : ℝ) :
            AddCircle (1 : ℝ))
          else (((Fin.append w u (Fin.cast join.symm (Fin.cast join (Fin.natAdd (s + 1) i))) : I) : ℝ) :
            AddCircle (1 : ℝ))) = cubeTorus k u i
      have out : Fin.cast join (Fin.natAdd (s + 1) i) ∉ T := by
        intro c
        obtain ⟨a, -, ha⟩ := Finset.mem_map.1 c
        have v := congrArg Fin.val ha
        change a.val = s + 1 + i.val at v
        have := a.isLt
        omega
      rw [ite_eq_right out, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]
      rfl
  have value : ∀ (w : Fin (s + 1) → I) (u : Fin k → I),
      Q (torusScale T M (cubeTorus (s + k + 1)
        (fun i => Fin.append w u (Fin.cast join.symm i)))) =
        B (torusScale Finset.univ M (cubeTorus (s + 1) w)) u := by
    intro w u
    change D (J.symm _) = _
    rw [app, hD]
    rfl
  have bd : ∀ (w : Fin (s + 1) → I) (u : Fin k → I),
      w ∈ Cube.boundary (Fin (s + 1)) ∨ u ∈ Cube.boundary (Fin k) →
      (fun i => Fin.append w u (Fin.cast join.symm i)) ∈ Cube.boundary (Fin (s + k + 1)) := by
    rintro w u (⟨i, hi⟩ | ⟨i, hi⟩)
    · refine ⟨Fin.cast join (Fin.castAdd k i), ?_⟩
      simpa only [Fin.cast_cast, Fin.cast_eq_self, Fin.append_left] using hi
    · refine ⟨Fin.cast join (Fin.natAdd (s + 1) i), ?_⟩
      simpa only [Fin.cast_cast, Fin.cast_eq_self, Fin.append_right] using hi
  have finB : IsOfFinOrder (loopClass (torusLoop B wB)) := by
    have cube : Continuous fun p : I × ((Fin (s + 1) → I) × (Fin k → I)) =>
        (p.1, fun i => Fin.append p.2.1 p.2.2 (Fin.cast join.symm i)) := by
      refine continuous_fst.prodMk (continuous_pi fun i => ?_)
      refine Fin.addCases (motive := fun j => Continuous fun p :
        I × ((Fin (s + 1) → I) × (Fin k → I)) => Fin.append p.2.1 p.2.2 j)
        (fun j => ?_) (fun j => ?_) (Fin.cast join.symm i)
      · simp only [Fin.append_left]
        exact (continuous_apply j).comp (continuous_fst.comp continuous_snd)
      · simp only [Fin.append_right]
        exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)
    have zero : loopClass (torusLoop (B.comp (torusScale Finset.univ M))
        (torusScale_vanishes wB Finset.univ M)) = 1 := by
      let curried : C((I × (Fin (s + 1) → I)) × (Fin k → I), NormalGrass m K) :=
        ⟨fun p => Hh (p.1.1, fun i => Fin.append p.1.2 p.2 (Fin.cast join.symm i)),
          Hh.continuous.comp (cube.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩
      have rel : ∀ (τ : I) (w : Fin (s + 1) → I) (u : Fin k → I),
          w ∈ Cube.boundary (Fin (s + 1)) ∨ u ∈ Cube.boundary (Fin k) →
            curried ((τ, w), u) = P₀ := by
        intro τ w u h
        change Hh (τ, _) = P₀
        rw [Hh.eq_fst τ (bd w u h)]
        exact (torusLoop _ (torusScale_vanishes hQ T M)).2 _ (bd w u h)
      let Hc : C(I × (Fin (s + 1) → I), Ω^ (Fin k) (NormalGrass m K) P₀) :=
        genLoopFamily curried fun p u hu => rel p.1 p.2 u (Or.inr hu)
      refine loopClass_eq_one_of_free_null _ Hc (ContinuousMap.const _ GenLoop.const)
        (z := GenLoop.const) (fun w => GenLoop.ext _ _ fun u => ?_)
        (fun w => GenLoop.ext _ _ fun u => ?_) fun τ w hw => GenLoop.ext _ _ fun u => ?_
      · change Hh (0, _) = B (torusScale Finset.univ M (cubeTorus (s + 1) w)) u
        rw [Hh.apply_zero]
        exact value w u
      · change Hh (1, _) = P₀
        rw [Hh.apply_one]
        rfl
      · exact rel τ w u (Or.inl hw)
    have scaledB := class_torusLoop_scale B wB Finset.univ M
    rw [Finset.card_univ, Fintype.card_fin] at scaledB
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨M ^ (s + 1), pow_pos Mpos _, scaledB.symm.trans zero⟩
  have finR : IsOfFinOrder (loopClass (torusLoop (Rr.comp B)
      (fun w hw => congrArg Rr (wB w hw)))) := by
    have image : Novikov.Serre.homotopyGroupMap Rr GenLoop.const s (loopClass (torusLoop B wB)) =
        loopClass (torusLoop (Rr.comp B) (fun w hw => congrArg Rr (wB w hw))) :=
      congrArg loopClass (GenLoop.ext _ _ fun _ => rfl)
    rw [← image]
    exact MonoidHom.isOfFinOrder _ finB
  obtain ⟨N, N0, N1⟩ := exists_concat_cancel f₀
  have at_half : ∀ w : Torus (s + 1), N (1, Ψ w) = Rr (G (0, w)) := by
    intro w
    rw [N1, G0]
    rfl
  let P : C(I × Torus (s + 1), Ω^ (Fin k) (NormalGrass m K) P₀) :=
    ⟨fun p => if (p.1 : ℝ) ≤ 1 / 2 then N (projIcc 0 1 zero_le_one (2 * p.1), Ψ p.2)
      else Rr (G (projIcc 0 1 zero_le_one (2 * p.1 - 1), p.2)), by
      have τc : Continuous fun p : I × Torus (s + 1) => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      refine continuous_if_le τc continuous_const
        (N.continuous.comp ((continuous_projIcc.comp (continuous_const.mul τc)).prodMk
          (Ψ.continuous.comp continuous_snd))).continuousOn
        (Rr.continuous.comp (G.continuous.comp ((continuous_projIcc.comp
          ((continuous_const.mul τc).sub continuous_const)).prodMk continuous_snd))).continuousOn
        fun p e => ?_
      have a : 2 * (p.1 : ℝ) = 1 := by rw [e]; norm_num
      rw [a, sub_self, projIcc_right, projIcc_left]
      exact at_half p.2⟩
  let δ : C(I, Ω^ (Fin k) (NormalGrass m K) P₀) :=
    ⟨fun τ => if (τ : ℝ) ≤ 1 / 2 then N (projIcc 0 1 zero_le_one (2 * τ), f₀)
      else Rr (γ (projIcc 0 1 zero_le_one (2 * τ - 1))), by
      refine continuous_if_le continuous_subtype_val continuous_const
        (N.continuous.comp ((continuous_projIcc.comp
          (continuous_const.mul continuous_subtype_val)).prodMk continuous_const)).continuousOn
        (Rr.continuous.comp (γ.continuous.comp (continuous_projIcc.comp
          ((continuous_const.mul continuous_subtype_val).sub continuous_const)))).continuousOn
        fun τ e => ?_
      have a : 2 * (τ : ℝ) = 1 := by rw [e]; norm_num
      rw [a, sub_self, projIcc_right, projIcc_left]
      exact (N1 f₀).trans (congrArg Rr γ0.symm)⟩
  refine isOfFinOrder_of_free_homotopy P δ (fun τ w hw => ?_) Ψ (Rr.comp B) wedge
    (fun w hw => congrArg Rr (wB w hw)) (fun w => ?_) (fun w => ?_) finR
  · change (if (τ : ℝ) ≤ 1 / 2 then N (projIcc 0 1 zero_le_one (2 * τ), Ψ w)
      else Rr (G (projIcc 0 1 zero_le_one (2 * τ - 1), w))) =
      if (τ : ℝ) ≤ 1 / 2 then N (projIcc 0 1 zero_le_one (2 * τ), f₀)
      else Rr (γ (projIcc 0 1 zero_le_one (2 * τ - 1)))
    rw [wedge w hw, G1 _ w ((skel w).2 hw)]
  · change (if ((0 : I) : ℝ) ≤ 1 / 2 then N (projIcc 0 1 zero_le_one (2 * ((0 : I) : ℝ)), Ψ w)
      else Rr (G (projIcc 0 1 zero_le_one (2 * ((0 : I) : ℝ) - 1), w))) = Ψ w
    rw [ite_eq_left (by norm_num), Icc.coe_zero, mul_zero, projIcc_left]
    exact N0 _
  · change (if ((1 : I) : ℝ) ≤ 1 / 2 then N (projIcc 0 1 zero_le_one (2 * ((1 : I) : ℝ)), Ψ w)
      else Rr (G (projIcc 0 1 zero_le_one (2 * ((1 : I) : ℝ) - 1), w))) = Rr (B w)
    rw [ite_eq_right (by norm_num), Icc.coe_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
      projIcc_right]
    rfl

theorem isOfFinOrder_base_of_vanishing [NeZero k] : IsOfFinOrder (loopClass (f 0)) := by
  have hd : m = K + (n + k + r) := by omega
  have V : FrameVanishing (n + k + r) Φ := hvan
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by have := NeZero.ne k; omega⟩
  set D : C(Torus (s + 1), NormalGrass m K) :=
    Φ.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _)) with hD
  have wedge : ∀ w : Torus (s + 1), (∃ j, w j = 0) → D w = P₀ := by
    rintro w ⟨j, hj⟩
    obtain ⟨u, rfl⟩ := cubeTorus_surjective (s + 1) w
    have e : cubeTorus (s + 1) (update u j 0) = cubeTorus (s + 1) u := by
      funext i
      rcases eq_or_ne i j with rfl | h
      · rw [hj]
        change (((update u i 0 i : I) : ℝ) : AddCircle (1 : ℝ)) = 0
        rw [update_self]
        rfl
      · change (((update u j 0 i : I) : ℝ) : AddCircle (1 : ℝ)) = ((u i : ℝ) : AddCircle (1 : ℝ))
        rw [update_of_ne h]
    change Φ (0, cubeTorus (s + 1) u) = P₀
    rw [← e, hΦ]
    exact (f 0).2 _ ⟨j, Or.inl (update_self _ _ _)⟩
  have finD := isOfFinOrder_torusLoop_of_frameVanishing hd (by omega) (by omega) D wedge
    (V.comp hd _)
  have e : loopClass (torusLoop D wedge) = loopClass (f 0) :=
    congrArg loopClass (GenLoop.ext _ _ fun u => hΦ 0 u)
  rwa [e] at finD

end Novikov.WallSurgery.Tori
