module

public import Novikov.WallSurgery.Tori.CobordismGlueAtlas

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold)
open _root_.Novikov.WallSurgery.Normal (liftTo eventually_liftTo contMDiffAt_liftTo
  contMDiffAt_interval)

variable {k n : ℕ}

theorem exists_smoothInverse {E H E' H' M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} {x : M} {z : N} (h : IsLocalDiffeomorphAt I J ∞ f x) (e : f x = z) :
    ∃ Ψ : N → M, ContMDiffAt J I ∞ Ψ z ∧ Ψ z = x ∧ Tendsto Ψ (𝓝 z) (𝓝 x) ∧
      ∀ᶠ w in 𝓝 z, f (Ψ w) = w := by
  subst e
  have h1 := h.localInverse_isLocalDiffeomorphAt.contMDiffAt
  have h2 : h.localInverse (f x) = x := h.localInverse_left_inv h.localInverse_mem_target
  have h3 : Tendsto h.localInverse (𝓝 (f x)) (𝓝 x) := by
    have h4 := h1.continuousAt
    unfold ContinuousAt at h4
    rwa [h2] at h4
  exact ⟨h.localInverse, h1, h2, h3, h.localInverse_eventuallyEq_right⟩

namespace GlueData

variable {y y' y'' : StructureRep k n} {c : Cobordism y y'} {c' : Cobordism y' y''}
  (D : GlueData c c')

theorem sig_neg_of_C_phi {a : BandDomain k n} {w : c.data.2.manifold} (hw : w ∈ D.U0)
    (h : D.γ a = D.inl w) : sig a < 0 ∧ w = D.C (phiBand a) := by
  obtain ⟨hs, e⟩ := D.γ_eq_inl.1 h
  refine ⟨hs.lt_of_ne fun h0 => hw ?_, e⟩
  rw [e, D.C_phiBand_of_sig_eq_zero h0]
  exact mem_range_self _

theorem sig_pos_of_C_phi {a : BandDomain k n} {w : c'.data.2.manifold} (hw : w ∈ D.U1)
    (h : D.γ a = D.inr w) : 0 < sig a ∧ w = D.C' (phiBand a) := by
  obtain ⟨hs, e⟩ := D.γ_eq_inr.1 h
  refine ⟨hs.lt_of_ne fun h0 => hw ?_, e⟩
  rw [e, D.C'_phiBand_of_sig_eq_zero h0.symm]
  exact mem_range_self _

theorem trans_02 {w : c.data.2.manifold} {a : BandDomain k n} (hw : w ∈ D.U0)
    (h : D.inl w = D.γ a) :
    Trans (manifoldModel (k + 1 + n)) D.inl D.e2 w (D.C a) := by
  obtain ⟨hs, rfl⟩ := D.sig_neg_of_C_phi hw h.symm
  obtain ⟨Ψ, hΨ, hΨb, hΨt, hΨr⟩ := exists_smoothInverse
    (D.isLocalDiffeomorph_C (phiBand a)) rfl
  have hnear := nearRoot_phiBand a
  have hu : unphiT (-1) (by norm_num) (phiBand a) = a := by
    rw [unphiT_of_near _ _ hnear, unphiBand_phiBand _ _ a (by rw [abs_of_neg hs]; ring)]
  have hdep : 0 < dep (phiBand a) ∨ sig (phiBand a) ≠ 0 := by
    rcases (dep_nonneg (phiBand a)).lt_or_eq with h | h
    · exact Or.inl h
    refine Or.inr fun h0 => ?_
    have h1 := (rootPt_phiBand a).2
    rw [rootPt, h0, ← h] at h1
    have e : halfRoot 0 0 = 0 := by simp [halfRoot]
    rw [e, Complex.zero_im, eq_comm, abs_eq_zero] at h1
    exact hs.ne h1
  have hun := contMDiffAt_unphiT (-1) (by norm_num) hnear hdep
  refine ⟨D.C ∘ unphiT (-1) (by norm_num) ∘ Ψ, ?_, ?_, ?_⟩
  · refine (D.isLocalDiffeomorph_C _).contMDiffAt.comp _ ?_
    exact (hΨb.symm ▸ hun :).comp _ hΨ
  · change D.C (unphiT _ _ (Ψ (D.C (phiBand a)))) = D.C a
    rw [hΨb, hu]
  · filter_upwards [hΨr, hΨt.eventually (isOpen_nearRoot.mem_nhds hnear)] with x hx hb
    change D.e2 (D.C (unphiT _ _ (Ψ x))) = D.inl x
    have hb' : NearRoot (Ψ x) := hb
    rw [D.e2_C, unphiT_of_near _ _ hb']
    have hsig : sig (unphiBand (-1) (by norm_num) (Ψ x) hb') ≤ 0 := by
      rw [show sig (unphiBand (-1) (by norm_num) (Ψ x) hb') = -1 * (rootPt (Ψ x)).im from
        sig_bandPoint ..]
      linarith [(rootPt_nonneg (Ψ x)).2]
    rw [D.γ_of_nonpos hsig, phiBand_unphiBand, hx]

theorem trans_20 {w : c.data.2.manifold} {a : BandDomain k n} (hw : w ∈ D.U0)
    (h : D.inl w = D.γ a) :
    Trans (manifoldModel (k + 1 + n)) D.e2 D.inl (D.C a) w := by
  obtain ⟨hs, rfl⟩ := D.sig_neg_of_C_phi hw h.symm
  obtain ⟨Ψ, hΨ, hΨa, hΨt, hΨr⟩ := exists_smoothInverse (D.isLocalDiffeomorph_C a) rfl
  refine ⟨D.C ∘ phiBand ∘ Ψ, ?_, ?_, ?_⟩
  · refine (D.isLocalDiffeomorph_C _).contMDiffAt.comp _ ?_
    exact (hΨa.symm ▸ contMDiffAt_phiBand hs.ne :).comp _ hΨ
  · change D.C (phiBand (Ψ (D.C a))) = _
    rw [hΨa]
  · have hn : ∀ᶠ b in 𝓝 a, sig b < 0 :=
      continuous_sig.continuousAt.eventually_lt_const hs
    filter_upwards [hΨr, hΨt.eventually hn] with x hx hb
    change D.inl (D.C (phiBand (Ψ x))) = D.e2 x
    rw [← D.γ_of_nonpos hb.le, ← D.e2_C, hx]

theorem trans_12 {w : c'.data.2.manifold} {a : BandDomain k n} (hw : w ∈ D.U1)
    (h : D.inr w = D.γ a) :
    Trans (manifoldModel (k + 1 + n)) D.inr D.e2 w (D.C a) := by
  obtain ⟨hs, rfl⟩ := D.sig_pos_of_C_phi hw h.symm
  obtain ⟨Ψ, hΨ, hΨb, hΨt, hΨr⟩ := exists_smoothInverse
    (D.isLocalDiffeomorph_C' (phiBand a)) rfl
  have hnear := nearRoot_phiBand a
  have hu : unphiT 1 (by norm_num) (phiBand a) = a := by
    rw [unphiT_of_near _ _ hnear, unphiBand_phiBand _ _ a (by rw [abs_of_pos hs]; ring)]
  have hdep : 0 < dep (phiBand a) ∨ sig (phiBand a) ≠ 0 := by
    rcases (dep_nonneg (phiBand a)).lt_or_eq with h | h
    · exact Or.inl h
    refine Or.inr fun h0 => ?_
    have h1 := (rootPt_phiBand a).2
    rw [rootPt, h0, ← h] at h1
    have e : halfRoot 0 0 = 0 := by simp [halfRoot]
    rw [e, Complex.zero_im, eq_comm, abs_eq_zero] at h1
    exact hs.ne' h1
  have hun := contMDiffAt_unphiT 1 (by norm_num) hnear hdep
  refine ⟨D.C ∘ unphiT 1 (by norm_num) ∘ Ψ, ?_, ?_, ?_⟩
  · refine (D.isLocalDiffeomorph_C _).contMDiffAt.comp _ ?_
    exact (hΨb.symm ▸ hun :).comp _ hΨ
  · change D.C (unphiT _ _ (Ψ (D.C' (phiBand a)))) = D.C a
    rw [hΨb, hu]
  · filter_upwards [hΨr, hΨt.eventually (isOpen_nearRoot.mem_nhds hnear)] with x hx hb
    change D.e2 (D.C (unphiT _ _ (Ψ x))) = D.inr x
    have hb' : NearRoot (Ψ x) := hb
    rw [D.e2_C, unphiT_of_near _ _ hb']
    have hsig : 0 ≤ sig (unphiBand 1 (by norm_num) (Ψ x) hb') := by
      rw [show sig (unphiBand 1 (by norm_num) (Ψ x) hb') = 1 * (rootPt (Ψ x)).im from
        sig_bandPoint ..]
      linarith [(rootPt_nonneg (Ψ x)).2]
    rw [D.γ_of_nonneg hsig, phiBand_unphiBand, hx]

theorem trans_21 {w : c'.data.2.manifold} {a : BandDomain k n} (hw : w ∈ D.U1)
    (h : D.inr w = D.γ a) :
    Trans (manifoldModel (k + 1 + n)) D.e2 D.inr (D.C a) w := by
  obtain ⟨hs, rfl⟩ := D.sig_pos_of_C_phi hw h.symm
  obtain ⟨Ψ, hΨ, hΨa, hΨt, hΨr⟩ := exists_smoothInverse (D.isLocalDiffeomorph_C a) rfl
  refine ⟨D.C' ∘ phiBand ∘ Ψ, ?_, ?_, ?_⟩
  · refine (D.isLocalDiffeomorph_C' _).contMDiffAt.comp _ ?_
    exact (hΨa.symm ▸ contMDiffAt_phiBand hs.ne' :).comp _ hΨ
  · change D.C' (phiBand (Ψ (D.C a))) = _
    rw [hΨa]
  · have hn : ∀ᶠ b in 𝓝 a, 0 < sig b :=
      continuous_sig.continuousAt.eventually_const_lt hs
    filter_upwards [hΨr, hΨt.eventually hn] with x hx hb
    change D.inr (D.C' (phiBand (Ψ x))) = D.e2 x
    rw [← D.γ_of_nonneg hb.le, ← D.e2_C, hx]

def kmap (α : y'.manifold × unitInterval → ℝ) (p : y'.manifold × unitInterval) :
    y'.manifold × unitInterval :=
  (p.1, projIcc 0 1 zero_le_one (α p))

theorem contMDiffAt_kmap {a b : ℝ} {p : y'.manifold × unitInterval}
    (h0 : 0 < a + b * (p.2 : ℝ)) (h1 : a + b * (p.2 : ℝ) < 1) :
    ContMDiffAt ((manifoldModel (k + n)).prod (𝓡∂ 1)) ((manifoldModel (k + n)).prod (𝓡∂ 1)) ∞
      (kmap (k := k) (n := n) (y' := y') fun p => a + b * (p.2 : ℝ)) p := by
  have h : ContMDiffAt ((manifoldModel (k + n)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun p : y'.manifold × unitInterval => a + b * (p.2 : ℝ)) p :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.contMDiffAt.comp p
      (contMDiff_subtypeVal_Icc.contMDiffAt.comp p contMDiffAt_snd)
  exact contMDiffAt_fst.prodMk (contMDiffAt_projAffine h h0 h1)

theorem coe_kmap {α : y'.manifold × unitInterval → ℝ} {p : y'.manifold × unitInterval}
    (h0 : 0 ≤ α p) (h1 : α p ≤ 1) : ((kmap α p).2 : ℝ) = α p := by
  change ((projIcc (0 : ℝ) 1 zero_le_one (α p) : unitInterval) : ℝ) = α p
  rw [projIcc_of_mem _ ⟨h0, h1⟩]

theorem trans_kk {W W' : Type} [TopologicalSpace W] [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) W]
    [TopologicalSpace W'] [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) W']
    {κ : y'.manifold × unitInterval → W} {κ₂ : y'.manifold × unitInterval → W'}
    (hκ : ∀ q ∉ (manifoldModel (k + n)).boundary y'.manifold, ∀ τ : unitInterval,
      (τ : ℝ) < 1 → IsLocalDiffeomorphAt ((manifoldModel (k + n)).prod (𝓡∂ 1))
        (manifoldModel (k + 1 + n)) ∞ κ (q, τ))
    (hκ₂ : ∀ q ∉ (manifoldModel (k + n)).boundary y'.manifold, ∀ τ : unitInterval,
      (τ : ℝ) < 1 → IsLocalDiffeomorphAt ((manifoldModel (k + n)).prod (𝓡∂ 1))
        (manifoldModel (k + 1 + n)) ∞ κ₂ (q, τ))
    {V : Type*} {e : W → V} {e' : W' → V} {p p₂ : y'.manifold × unitInterval} {a b : ℝ}
    (hq : p.1 ∈ D.inner) (hp : (p.2 : ℝ) < 1) (hp₂ : p₂.1 = p.1) (hv : (p₂.2 : ℝ) = a + b * p.2)
    (h0 : 0 < a + b * (p.2 : ℝ)) (h1 : a + b * (p.2 : ℝ) < 1)
    (heq : ∀ᶠ r in 𝓝 p, e' (κ₂ (kmap (fun p => a + b * (p.2 : ℝ)) r)) = e (κ r)) :
    Trans (manifoldModel (k + 1 + n)) e e' (κ p) (κ₂ p₂) := by
  have hb := D.notMem_boundary_of_inner hq
  obtain ⟨Ψ, hΨ, hΨp, hΨt, hΨr⟩ := exists_smoothInverse (hκ p.1 hb p.2 hp) rfl
  have hk : kmap (fun p => a + b * (p.2 : ℝ)) p = p₂ :=
    Prod.ext hp₂.symm (Subtype.ext ((coe_kmap h0.le h1.le).trans hv.symm))
  have hκ₂' : ContMDiffAt ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) ∞
      κ₂ (kmap (fun p => a + b * (p.2 : ℝ)) p) := by
    refine (hκ₂ p.1 hb _ ?_).contMDiffAt
    change ((kmap (fun p => a + b * (p.2 : ℝ)) p).2 : ℝ) < 1
    rw [coe_kmap h0.le h1.le]
    exact h1
  refine ⟨κ₂ ∘ kmap (fun p => a + b * (p.2 : ℝ)) ∘ Ψ, ?_, ?_, ?_⟩
  · refine ContMDiffAt.comp_of_eq hκ₂' (ContMDiffAt.comp_of_eq (contMDiffAt_kmap h0 h1) hΨ hΨp) ?_
    change kmap _ (Ψ (κ p)) = kmap _ p
    rw [hΨp]
  · change κ₂ (kmap _ (Ψ (κ p))) = _
    rw [hΨp, hk]
  · filter_upwards [hΨr, hΨt.eventually heq] with x hx he
    change e' (κ₂ (kmap _ (Ψ x))) = e x
    rw [he, hx]

theorem tau_of_inl {p : y'.manifold × unitInterval} (hp : p ∈ D.P4) {w : c.data.2.manifold}
    (hw : w ∈ D.U0) (h : D.inl w = D.seam p.1 (2 * (p.2 : ℝ) - 1 / 2)) :
    2 * (p.2 : ℝ) - 1 / 2 < 0 ∧
      w = D.κ (p.1, projIcc 0 1 zero_le_one (-(2 * (p.2 : ℝ) - 1 / 2))) := by
  obtain ⟨hs, e⟩ := (D.seam_eq_inl (abs_lt_of_mem_half (D.half_mem hp))).1 h.symm
  refine ⟨hs.lt_of_ne fun h0 => hw ?_, e⟩
  rw [e, h0, neg_zero, projIcc_left]
  exact (D.hκ.zero p.1).symm ▸ mem_range_self _

theorem tau_of_inr {p : y'.manifold × unitInterval} (hp : p ∈ D.P4) {w : c'.data.2.manifold}
    (hw : w ∈ D.U1) (h : D.inr w = D.seam p.1 (2 * (p.2 : ℝ) - 1 / 2)) :
    0 < 2 * (p.2 : ℝ) - 1 / 2 ∧
      w = D.κ' (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1 / 2)) := by
  obtain ⟨hs, e⟩ := (D.seam_eq_inr (abs_lt_of_mem_half (D.half_mem hp))).1 h.symm
  refine ⟨hs.lt_of_ne fun h0 => hw ?_, e⟩
  rw [e, ← h0, projIcc_left]
  exact (D.hκ'.zero p.1).symm ▸ mem_range_self _

theorem trans_03 {w : c.data.2.manifold} {p : y'.manifold × unitInterval} (hw : w ∈ D.U0)
    (hp : p ∈ D.P4) (h : D.inl w = D.e3 (D.κ p)) :
    Trans (manifoldModel (k + 1 + n)) D.inl D.e3 w (D.κ p) := by
  rw [D.e3_κ hp] at h
  obtain ⟨hs, rfl⟩ := D.tau_of_inl hp hw h
  have h1 := hp.2.1
  have m : -(2 * (p.2 : ℝ) - 1 / 2) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set r : y'.manifold × unitInterval :=
    (p.1, projIcc 0 1 zero_le_one (-(2 * (p.2 : ℝ) - 1 / 2))) with hr
  have hr2 : (r.2 : ℝ) = 1 / 2 - 2 * (p.2 : ℝ) := by
    change ((projIcc (0 : ℝ) 1 zero_le_one (-(2 * (p.2 : ℝ) - 1 / 2)) : unitInterval) : ℝ) = _
    rw [projIcc_of_mem _ m]
    change -(2 * (p.2 : ℝ) - 1 / 2) = _
    ring
  have hr12 : (r.2 : ℝ) < 1 / 2 := by rw [hr2]; linarith
  have hr0 : 0 < (r.2 : ℝ) := by rw [hr2]; linarith
  refine D.trans_kk D.hκ.isLocalDiffeomorphAt D.hκ.isLocalDiffeomorphAt (a := 1 / 4)
    (b := -(1 / 2)) hp.1 (lt_trans hr12 (by norm_num)) rfl (by rw [hr2]; ring)
    (by linarith) (by linarith) ?_
  have hn : ∀ᶠ s in 𝓝 r, s.1 ∈ D.inner ∧ 0 < (s.2 : ℝ) ∧ (s.2 : ℝ) < 1 / 2 :=
    (D.isOpen_P4).mem_nhds ⟨hp.1, hr0, hr12⟩
  filter_upwards [hn] with s hs'
  have v : ((kmap (k := k) (n := n) (y' := y') (fun p => 1 / 4 + -(1 / 2) * (p.2 : ℝ)) s).2 : ℝ) =
      1 / 4 + -(1 / 2) * (s.2 : ℝ) :=
    coe_kmap (by linarith [hs'.2.2]) (by linarith [hs'.2.1])
  have hm : kmap (fun p => 1 / 4 + -(1 / 2) * (p.2 : ℝ)) s ∈ D.P4 :=
    ⟨hs'.1, by rw [v]; linarith [hs'.2.2], by rw [v]; linarith [hs'.2.1]⟩
  rw [D.e3_κ hm, v]
  have e : 2 * (1 / 4 + -(1 / 2) * (s.2 : ℝ)) - 1 / 2 = -(s.2 : ℝ) := by ring
  rw [e, show (kmap (fun p => 1 / 4 + -(1 / 2) * (p.2 : ℝ)) s).1 = s.1 from rfl,
    D.seam_of_nonpos _ (neg_nonpos.2 hs'.2.1.le), neg_neg, projIcc_val]

theorem trans_30 {w : c.data.2.manifold} {p : y'.manifold × unitInterval} (hw : w ∈ D.U0)
    (hp : p ∈ D.P4) (h : D.inl w = D.e3 (D.κ p)) :
    Trans (manifoldModel (k + 1 + n)) D.e3 D.inl (D.κ p) w := by
  rw [D.e3_κ hp] at h
  obtain ⟨hs, rfl⟩ := D.tau_of_inl hp hw h
  have h1 := hp.2.1
  have m : -(2 * (p.2 : ℝ) - 1 / 2) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine D.trans_kk D.hκ.isLocalDiffeomorphAt D.hκ.isLocalDiffeomorphAt (a := 1 / 2) (b := -2)
    hp.1 (lt_trans hp.2.2 (by norm_num)) rfl ?_ (by linarith) (by linarith) ?_
  · change ((projIcc (0 : ℝ) 1 zero_le_one (-(2 * (p.2 : ℝ) - 1 / 2)) : unitInterval) : ℝ) = _
    rw [projIcc_of_mem _ m]
    change -(2 * (p.2 : ℝ) - 1 / 2) = _
    ring
  have hn : ∀ᶠ s in 𝓝 p, s.1 ∈ D.inner ∧ 0 < (s.2 : ℝ) ∧ (s.2 : ℝ) < 1 / 4 :=
    ((D.isOpen_inner.preimage continuous_fst).inter
      ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))).mem_nhds
      ⟨hp.1, h1, show (p.2 : ℝ) < 1 / 4 by linarith⟩
  filter_upwards [hn] with s hs'
  have v : ((kmap (k := k) (n := n) (y' := y') (fun p => 1 / 2 + -2 * (p.2 : ℝ)) s).2 : ℝ) =
      1 / 2 + -2 * (s.2 : ℝ) :=
    coe_kmap (by linarith [hs'.2.2]) (by linarith [hs'.2.1])
  have hm : s ∈ D.P4 := ⟨hs'.1, hs'.2.1, lt_trans hs'.2.2 (by norm_num)⟩
  rw [D.e3_κ hm, D.seam_of_nonpos _ (by linarith [hs'.2.2])]
  congr 2
  refine Prod.ext rfl (Subtype.ext ?_)
  change ((kmap (fun p => 1 / 2 + -2 * (p.2 : ℝ)) s).2 : ℝ) =
    ((projIcc (0 : ℝ) 1 zero_le_one (-(2 * (s.2 : ℝ) - 1 / 2)) : unitInterval) : ℝ)
  rw [v, projIcc_of_mem _ ⟨by linarith [hs'.2.2], by linarith [hs'.2.1]⟩]
  change _ = -(2 * (s.2 : ℝ) - 1 / 2)
  ring

theorem trans_13 {w : c'.data.2.manifold} {p : y'.manifold × unitInterval} (hw : w ∈ D.U1)
    (hp : p ∈ D.P4) (h : D.inr w = D.e3 (D.κ p)) :
    Trans (manifoldModel (k + 1 + n)) D.inr D.e3 w (D.κ p) := by
  rw [D.e3_κ hp] at h
  obtain ⟨hs, rfl⟩ := D.tau_of_inr hp hw h
  have h2 := hp.2.2
  have m : 2 * (p.2 : ℝ) - 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set r : y'.manifold × unitInterval :=
    (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1 / 2)) with hr
  have hr2 : (r.2 : ℝ) = 2 * (p.2 : ℝ) - 1 / 2 := by
    change ((projIcc (0 : ℝ) 1 zero_le_one (2 * (p.2 : ℝ) - 1 / 2) : unitInterval) : ℝ) = _
    rw [projIcc_of_mem _ m]
  have hr12 : (r.2 : ℝ) < 1 / 2 := by rw [hr2]; linarith
  have hr0 : 0 < (r.2 : ℝ) := by rw [hr2]; linarith
  refine D.trans_kk D.hκ'.isLocalDiffeomorphAt D.hκ.isLocalDiffeomorphAt (a := 1 / 4)
    (b := 1 / 2) hp.1 (lt_trans hr12 (by norm_num)) rfl (by rw [hr2]; ring)
    (by linarith) (by linarith) ?_
  have hn : ∀ᶠ s in 𝓝 r, s.1 ∈ D.inner ∧ 0 < (s.2 : ℝ) ∧ (s.2 : ℝ) < 1 / 2 :=
    (D.isOpen_P4).mem_nhds ⟨hp.1, hr0, hr12⟩
  filter_upwards [hn] with s hs'
  have v : ((kmap (k := k) (n := n) (y' := y') (fun p => 1 / 4 + 1 / 2 * (p.2 : ℝ)) s).2 : ℝ) =
      1 / 4 + 1 / 2 * (s.2 : ℝ) :=
    coe_kmap (by linarith [hs'.2.1]) (by linarith [hs'.2.2])
  have hm : kmap (fun p => 1 / 4 + 1 / 2 * (p.2 : ℝ)) s ∈ D.P4 :=
    ⟨hs'.1, by rw [v]; linarith [hs'.2.1], by rw [v]; linarith [hs'.2.2]⟩
  rw [D.e3_κ hm, v]
  have e : 2 * (1 / 4 + 1 / 2 * (s.2 : ℝ)) - 1 / 2 = (s.2 : ℝ) := by ring
  rw [e, show (kmap (fun p => 1 / 4 + 1 / 2 * (p.2 : ℝ)) s).1 = s.1 from rfl,
    D.seam_of_nonneg _ hs'.2.1.le, projIcc_val]

theorem trans_31 {w : c'.data.2.manifold} {p : y'.manifold × unitInterval} (hw : w ∈ D.U1)
    (hp : p ∈ D.P4) (h : D.inr w = D.e3 (D.κ p)) :
    Trans (manifoldModel (k + 1 + n)) D.e3 D.inr (D.κ p) w := by
  rw [D.e3_κ hp] at h
  obtain ⟨hs, rfl⟩ := D.tau_of_inr hp hw h
  have h2 := hp.2.2
  have m : 2 * (p.2 : ℝ) - 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine D.trans_kk D.hκ.isLocalDiffeomorphAt D.hκ'.isLocalDiffeomorphAt (a := -(1 / 2)) (b := 2)
    hp.1 (lt_trans hp.2.2 (by norm_num)) rfl ?_ (by linarith) (by linarith) ?_
  · change ((projIcc (0 : ℝ) 1 zero_le_one (2 * (p.2 : ℝ) - 1 / 2) : unitInterval) : ℝ) = _
    rw [projIcc_of_mem _ m]
    change 2 * (p.2 : ℝ) - 1 / 2 = _
    ring
  have hn : ∀ᶠ s in 𝓝 p, s.1 ∈ D.inner ∧ 1 / 4 < (s.2 : ℝ) ∧ (s.2 : ℝ) < 1 / 2 :=
    ((D.isOpen_inner.preimage continuous_fst).inter
      ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))).mem_nhds
      ⟨hp.1, show 1 / 4 < (p.2 : ℝ) by linarith, h2⟩
  filter_upwards [hn] with s hs'
  have v : ((kmap (k := k) (n := n) (y' := y') (fun p => -(1 / 2) + 2 * (p.2 : ℝ)) s).2 : ℝ) =
      -(1 / 2) + 2 * (s.2 : ℝ) :=
    coe_kmap (by linarith [hs'.2.1]) (by linarith [hs'.2.2])
  have hm : s ∈ D.P4 := ⟨hs'.1, lt_trans (by norm_num) hs'.2.1, hs'.2.2⟩
  rw [D.e3_κ hm, D.seam_of_nonneg _ (by linarith [hs'.2.1])]
  congr 2
  refine Prod.ext rfl (Subtype.ext ?_)
  change ((kmap (fun p => -(1 / 2) + 2 * (p.2 : ℝ)) s).2 : ℝ) =
    ((projIcc (0 : ℝ) 1 zero_le_one (2 * (s.2 : ℝ) - 1 / 2) : unitInterval) : ℝ)
  rw [v, projIcc_of_mem _ ⟨by linarith [hs'.2.1], by linarith [hs'.2.2]⟩]
  change _ = 2 * (s.2 : ℝ) - 1 / 2
  ring

end GlueData

end Novikov.WallSurgery.Tori
