module

public import Novikov.WallSurgery.Tori.AlignInverse
public import Novikov.WallSurgery.Tori.Normal.Hemisphere
public import Novikov.WallSurgery.Tori.Tools
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (appendStab liftTo eventually_liftTo contMDiffAt_liftTo)

variable {k n : ℕ}

theorem NormalRep.bijOn_triv_of_closure {j : ℕ} {O : Opens (HandleSphere j)}
    {ξ : Coefficient j n O} (x : NormalRep ξ) {z : Target j n}
    (hz : z ∈ closure (coreImage j n O)) :
    BijOn (ξ.triv z) {w | ξ.bundle.proj z w = w} univ := by
  set S : Set x.manifold := {p | ∀ w : Fin ξ.bundle.amb → ℝ,
    x.framing.toFun p (0, ξ.bundle.proj (x.map p) w, 0) =
      (0, ξ.triv (x.map p) (ξ.bundle.proj (x.map p) w), 0)} with hS
  have hSc : IsClosed S := by
    have e : S = ⋂ w : Fin ξ.bundle.amb → ℝ, {p | x.framing.toFun p
        (0, ξ.bundle.proj (x.map p) w, 0) =
          (0, ξ.triv (x.map p) (ξ.bundle.proj (x.map p) w), 0)} := by
      ext p
      simp only [hS, mem_ofPred_eq, mem_iInter]
    rw [e]
    refine isClosed_iInter fun w => isClosed_eq ?_ ?_
    · have h₀ : Continuous fun p : x.manifold =>
          (⟨p, 0⟩ : TangentBundle (manifoldModel (j + n)) x.manifold) :=
        (Bundle.contMDiff_zeroSection (IB := manifoldModel (j + n)) (n := 0) ℝ
          (TangentSpace (manifoldModel (j + n)) : x.manifold → Type _)).continuous
      have h₁ : Continuous fun p : x.manifold =>
          ((⟨p, 0⟩ : TangentBundle (manifoldModel (j + n)) x.manifold),
            ξ.bundle.proj (x.map p) w, (0 : Fin x.stab → ℝ)) :=
        h₀.prodMk (((ξ.bundle.proj.continuous.comp x.map.continuous).clm_apply
          continuous_const).prodMk continuous_const)
      exact x.framing.continuous.comp h₁
    · exact continuous_const.prodMk (((ξ.triv.continuous.comp x.map.continuous).clm_apply
        ((ξ.bundle.proj.continuous.comp x.map.continuous).clm_apply continuous_const)).prodMk
          continuous_const)
  have hsub : coreImage j n O ⊆ x.map '' S := by
    rintro z' ⟨u, hu, r, hr, hz'⟩
    have ht : ∀ i, ∃ t : ℝ, (t : AddCircle (1 : ℝ)) = z'.2 i := fun i =>
      QuotientAddGroup.mk_surjective (z'.2 i)
    choose t ht using ht
    have hr1 : r ≤ 1 := hr.2
    have hr2 : 3 / 4 ≤ r := hr.1
    let a : collarDomain j n O := ⟨(u, t, ⟨2 * (1 - r), by linarith, by linarith⟩), hu,
      show 2 * (1 - r) < 1 by linarith⟩
    have ha : (a.1.2.2 : ℝ) ≤ 1 / 2 := show 2 * (1 - r) ≤ 1 / 2 by linarith
    have hm : x.map (x.collar.toFun a) = z' := by
      rw [x.collar.map_toFun]
      refine Prod.ext (Subtype.ext ?_) (funext ht)
      rw [hz']
      change (1 - 2 * (1 - r) / 2) • (u : EuclideanSpace ℝ (Fin j)) = r • _
      rw [show 1 - 2 * (1 - r) / 2 = r by ring]
    refine ⟨x.collar.toFun a, fun w => ?_, hm⟩
    have h := x.framing_collar a ha 0
      (show Fin ξ.bundle.amb → ℝ from ξ.bundle.proj (x.map (x.collar.toFun a)) w) 0
    refine (congrArg (fun v => x.framing.toFun (x.collar.toFun a) (v, _, 0)) (map_zero _).symm).trans
      (h.trans (Prod.ext ?_ rfl))
    change appendStab j n (mfderiv (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) collarCoord a 0) = 0
    rw [map_zero]
    exact map_zero _
  have himg : IsClosed (x.map '' S) := (hSc.isCompact.image x.map.continuous).isClosed
  obtain ⟨p, hp, hpz⟩ := closure_minimal hsub himg hz
  have hinj : InjOn (ξ.triv z) {w | ξ.bundle.proj z w = w} := by
    intro w₁ hw₁ w₂ hw₂ h
    have h₁ := hp w₁
    have h₂ := hp w₂
    rw [hpz, hw₁] at h₁
    rw [hpz, hw₂] at h₂
    have e : x.framing.toFun p (0, w₁, 0) = x.framing.toFun p (0, w₂, 0) := by
      rw [h₁, h₂, h]
    have hfib : ∀ w, ξ.bundle.proj z w = w →
        (0, w, 0) ∈ {q : TangentSpace (manifoldModel (j + n)) p × (Fin ξ.bundle.amb → ℝ) ×
          (Fin x.stab → ℝ) | (ξ.bundle.pullback x.map).proj p q.2.1 = q.2.1} := by
      intro w hw
      change ξ.bundle.proj (x.map p) w = w
      rw [hpz, hw]
    have h₃ := (x.framing.bijOn p).injOn (hfib _ hw₁) (hfib _ hw₂) e
    exact congrArg (fun q => q.2.1) h₃
  refine ⟨fun _ _ => mem_univ _, hinj, fun v _ => ?_⟩
  set F : Submodule ℝ (Fin ξ.bundle.amb → ℝ) :=
    LinearMap.range (ξ.bundle.proj z).toLinearMap with hF
  have hmem : ∀ w, w ∈ F → ξ.bundle.proj z w = w := by
    rintro _ ⟨u, rfl⟩
    exact DFunLike.congr_fun (ξ.bundle.idem z) u
  set T : F →ₗ[ℝ] (Fin ξ.bundle.rank → ℝ) := (ξ.triv z).toLinearMap.domRestrict F with hT
  have hTi : Injective T := fun a b hab =>
    Subtype.ext (hinj (hmem _ a.2) (hmem _ b.2) hab)
  have hTs : Surjective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [hF, ξ.bundle.finrank_range, Module.finrank_fin_fun])).1 hTi
  obtain ⟨a, ha⟩ := hTs v
  exact ⟨a, hmem _ a.2, ha⟩

theorem mem_closure_coreImage_equator {z : Target (k + 1) n}
    (h₁ : 3 / 4 ≤ ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖)
    (h₂ : |(z.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| ≤
      Real.sin (Real.pi / 8) * ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖) :
    z ∈ closure (coreImage (k + 1) n (equatorBand k)) := by
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin (k + 1)), v = z.1 := ⟨_, rfl⟩
  rw [← hv] at h₁ h₂
  set R := ‖v‖ with hR
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) h₁
  have hR1 : R ≤ 1 := by
    rw [hR, hv]
    exact norm_coe_disc_le z.1
  set w : ℝ → EuclideanSpace ℝ (Fin (k + 1)) := fun ε =>
    WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => v i.castSucc) ((1 - ε) * v (Fin.last k)))
    with hw
  have hwc : Continuous w := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact (continuous_const.sub continuous_id).mul continuous_const
    · simp only [Fin.snoc_castSucc]
      exact continuous_const
  have hw0 : w 0 = v := by
    refine eq_of_initCoords_eq (PiLp.ext fun i => ?_) ?_
    · rw [initCoords_apply, initCoords_apply]
      change Fin.snoc (α := fun _ => ℝ) (fun i => v i.castSucc) _ i.castSucc = _
      rw [Fin.snoc_castSucc]
    · change Fin.snoc (α := fun _ => ℝ) (fun i => v i.castSucc) ((1 - 0) * v (Fin.last k))
        (Fin.last k) = _
      rw [Fin.snoc_last, sub_zero, one_mul]
  have hlast : ∀ ε, w ε (Fin.last k) = (1 - ε) * v (Fin.last k) := fun ε => by
    change Fin.snoc (α := fun _ => ℝ) (fun i => v i.castSucc) _ (Fin.last k) = _
    rw [Fin.snoc_last]
  have hinit : ∀ ε, initCoords (w ε) = initCoords v := fun ε => PiLp.ext fun i => by
    rw [initCoords_apply, initCoords_apply]
    change Fin.snoc (α := fun _ => ℝ) (fun i => v i.castSucc) _ i.castSucc = _
    rw [Fin.snoc_castSucc]
  have hs0 : 0 < Real.sin (Real.pi / 8) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])
  have hs1 : Real.sin (Real.pi / 8) ≤ 1 / 2 := by
    refine (Real.sin_le (by positivity)).trans ?_
    linarith [Real.pi_lt_four]
  have hsq := norm_sq_eq_init_add_last v
  rw [← hR] at hsq
  have hlv : v (Fin.last k) ^ 2 ≤ R ^ 2 / 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs, mul_pow] at h
    have h' := pow_le_pow_left₀ hs0.le hs1 2
    nlinarith [sq_nonneg R]
  have hi : 0 < ‖initCoords v‖ ^ 2 := by nlinarith
  have hwn : ∀ ε, w ε ≠ 0 := fun ε h => by
    have h' := hinit ε
    rw [h, map_zero] at h'
    rw [← h', norm_zero] at hi
    norm_num at hi
  set p : ℝ → Target (k + 1) n := fun ε => (discPoint ((R * ‖w ε‖⁻¹) • w ε), z.2) with hp
  have hpc : Continuous p :=
    (continuous_discPoint.comp ((continuous_const.mul (hwc.norm.inv₀ fun ε =>
      norm_ne_zero_iff.2 (hwn ε))).smul hwc)).prodMk continuous_const
  have hnorm : ∀ ε, ‖(R * ‖w ε‖⁻¹) • w ε‖ = R := fun ε => by
    rw [norm_smul, norm_mul, norm_inv, Real.norm_of_nonneg hR0.le, norm_norm, mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hwn ε)), mul_one]
  have hp0 : p 0 = z := by
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [← hv]
    change ((discPoint ((R * ‖w 0‖⁻¹) • w 0) : Disc (k + 1)) : EuclideanSpace ℝ (Fin (k + 1))) = v
    rw [discPoint_of_le ((hnorm 0).trans_le hR1), hw0, ← hR, mul_inv_cancel₀ hR0.ne', one_smul]
  have ht : Tendsto p (𝓝[>] 0) (𝓝 z) :=
    hp0 ▸ hpc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have hwpos : 0 < ‖w ε‖ := norm_pos_iff.2 (hwn ε)
  set u : EuclideanSpace ℝ (Fin (k + 1)) := ‖w ε‖⁻¹ • w ε with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne']
  have hband : |u (Fin.last k)| < Real.sin (Real.pi / 8) := by
    have hwsq := norm_sq_eq_init_add_last (w ε)
    rw [hinit, hlast] at hwsq
    have e : u (Fin.last k) = ‖w ε‖⁻¹ * ((1 - ε) * v (Fin.last k)) := by
      rw [hu, PiLp.smul_apply, hlast, smul_eq_mul]
    rw [e, abs_mul, abs_inv, abs_norm, inv_mul_lt_iff₀ hwpos]
    have hb : |(1 - ε) * v (Fin.last k)| = (1 - ε) * |v (Fin.last k)| := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
    have hsin2 : Real.sin (Real.pi / 8) ^ 2 < 1 := by nlinarith
    have key : ((1 - ε) * |v (Fin.last k)|) ^ 2 < (‖w ε‖ * Real.sin (Real.pi / 8)) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
      rw [sq_abs, mul_pow] at h
      have he : (1 - ε) ^ 2 < 1 := by nlinarith
      have hmain : (1 - ε) ^ 2 * v (Fin.last k) ^ 2 * (1 - Real.sin (Real.pi / 8) ^ 2) <
          Real.sin (Real.pi / 8) ^ 2 * ‖initCoords v‖ ^ 2 := by
        have h₃ : v (Fin.last k) ^ 2 * (1 - Real.sin (Real.pi / 8) ^ 2) ≤
            Real.sin (Real.pi / 8) ^ 2 * ‖initCoords v‖ ^ 2 := by nlinarith
        have h₄ : (1 - ε) ^ 2 * (Real.sin (Real.pi / 8) ^ 2 * ‖initCoords v‖ ^ 2) <
            Real.sin (Real.pi / 8) ^ 2 * ‖initCoords v‖ ^ 2 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos hs0 2) hi) he
        calc (1 - ε) ^ 2 * v (Fin.last k) ^ 2 * (1 - Real.sin (Real.pi / 8) ^ 2)
            = (1 - ε) ^ 2 * (v (Fin.last k) ^ 2 * (1 - Real.sin (Real.pi / 8) ^ 2)) := by ring
          _ ≤ (1 - ε) ^ 2 * (Real.sin (Real.pi / 8) ^ 2 * ‖initCoords v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)
          _ < _ := h₄
      rw [mul_pow, sq_abs, mul_pow, hwsq]
      nlinarith
    rw [hb]
    have h₅ := (abs_lt_of_sq_lt_sq' key (mul_nonneg hwpos.le hs0.le)).2
    exact h₅
  refine ⟨⟨u, mem_sphere_zero_iff_norm.2 hun⟩, hband, R, ⟨h₁, hR1⟩, ?_⟩
  change ((discPoint _ : Disc (k + 1)) : EuclideanSpace ℝ (Fin (k + 1))) = R • u
  rw [discPoint_of_le ((hnorm ε).trans_le hR1), hu, smul_smul]

end Novikov.WallSurgery.Tori
