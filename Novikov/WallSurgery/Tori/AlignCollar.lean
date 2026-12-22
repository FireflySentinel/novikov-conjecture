module

public import Novikov.WallSurgery.Tori.AlignFace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (liftTo eventually_liftTo contMDiffAt_liftTo)

variable {k n : ℕ} {y y' : StructureRep k n}

def faceAmbient (p : EuclideanSpace ℝ (Fin k) × ℝ) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => Real.cos (Real.pi * p.2 / 4) * p.1 i)
    (Real.sin (Real.pi * p.2 / 4)))

def faceAmbientInv (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) × ℝ :=
  ((Real.sqrt (1 - w (Fin.last k) ^ 2))⁻¹ • initCoords w, 4 / Real.pi * Real.arcsin (w (Fin.last k)))

theorem faceAmbient_last (p : EuclideanSpace ℝ (Fin k) × ℝ) :
    faceAmbient p (Fin.last k) = Real.sin (Real.pi * p.2 / 4) := by
  change Fin.snoc (α := fun _ => ℝ) (fun i => Real.cos (Real.pi * p.2 / 4) * p.1 i) _
    (Fin.last k) = _
  rw [Fin.snoc_last]

theorem initCoords_faceAmbient (p : EuclideanSpace ℝ (Fin k) × ℝ) :
    initCoords (faceAmbient p) = Real.cos (Real.pi * p.2 / 4) • p.1 :=
  PiLp.ext fun i => by
    rw [initCoords_apply]
    change Fin.snoc (α := fun _ => ℝ) (fun i => Real.cos (Real.pi * p.2 / 4) * p.1 i) _
      i.castSucc = _
    rw [Fin.snoc_castSucc]
    rfl

theorem contDiff_faceAmbient : ContDiff ℝ ∞ (faceAmbient (k := k)) := by
  have h : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin k) × ℝ => Real.pi * p.2 / 4 :=
    (contDiff_const.mul contDiff_snd).div_const 4
  refine (contDiff_piLp 2).2 fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [faceAmbient, Fin.snoc_last]
    exact h.sin
  · simp only [faceAmbient, Fin.snoc_castSucc]
    exact h.cos.mul ((contDiff_piLp_apply 2).comp contDiff_fst)

theorem faceAmbientInv_faceAmbient (v : EuclideanSpace ℝ (Fin k)) {σ : ℝ} (hσ : |σ| < 2) :
    faceAmbientInv (faceAmbient (v, σ)) = (v, σ) := by
  have h₁ := (abs_lt.1 hσ).1
  have h₂ := (abs_lt.1 hσ).2
  have hπ := Real.pi_pos
  have hc : 0 < Real.cos (Real.pi * σ / 4) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith, by nlinarith⟩
  have hsq : Real.sqrt (1 - Real.sin (Real.pi * σ / 4) ^ 2) = Real.cos (Real.pi * σ / 4) := by
    rw [← Real.cos_sq', Real.sqrt_sq hc.le]
  rw [faceAmbientInv, faceAmbient_last, initCoords_faceAmbient, hsq,
    Real.arcsin_sin (by nlinarith) (by nlinarith), inv_smul_smul₀ hc.ne']
  refine Prod.ext rfl ?_
  change 4 / Real.pi * (Real.pi * σ / 4) = σ
  field_simp

theorem contDiffAt_faceAmbientInv {w : EuclideanSpace ℝ (Fin (k + 1))}
    (h : |w (Fin.last k)| < 1) : ContDiffAt ℝ ∞ (faceAmbientInv (k := k)) w := by
  have h₁ := (abs_lt.1 h).1
  have h₂ := (abs_lt.1 h).2
  have hp : 0 < 1 - w (Fin.last k) ^ 2 := by nlinarith
  have hl : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (k + 1)) => w (Fin.last k)) w :=
    (contDiff_piLp_apply 2).contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (k + 1)) =>
      Real.sqrt (1 - w (Fin.last k) ^ 2)) w := (contDiffAt_const.sub (hl.pow 2)).sqrt hp.ne'
  refine ((hs.inv (Real.sqrt_pos.2 hp).ne').smul initCoords.contDiff.contDiffAt).prodMk
    (contDiffAt_const.mul ?_)
  exact (Real.contDiffAt_arcsin (by linarith) (by linarith)).comp w hl

theorem injective_mfderiv_subtypeVal_unitInterval (z : unitInterval) :
    Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) z) := by
  have h := mfderiv_subtypeVal_Icc_one (x := (0 : ℝ)) (y := 1) z
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ,
      ∀ v, L v = mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) z v :=
    ⟨(mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) z).toLinearMap, fun _ => rfl⟩
  have hne : L ≠ 0 := by
    intro h0
    have h1 : L (show EuclideanSpace ℝ (Fin 1) from (1 : TangentSpace (𝓡∂ 1) z)) = (1 : ℝ) :=
      (hL _).trans h
    rw [h0] at h1
    exact zero_ne_one h1
  have hi : Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2
    (LinearMap.surjective_of_ne_zero hne)
  exact fun a b hab => hi ((hL a).trans (hab.trans (hL b).symm))

theorem faceAnglePoint_mem (p : collarDomain k n ⊤ × unitInterval) (h₁ : (p.1.1.2.2 : ℝ) < 1 / 2)
    (h₂ : (p.2 : ℝ) < 1) : faceAnglePoint p.1 p.2 ∈ collarDomain (k + 1) n (equatorBand k) := by
  refine ⟨?_, h₂⟩
  change |faceAmbient ((p.1.1.1 : EuclideanSpace ℝ (Fin k)), (p.1.1.2.2 : ℝ)) (Fin.last k)| <
    Real.sin (Real.pi / 8)
  have h0 : (0 : ℝ) ≤ p.1.1.2.2 := p.1.1.2.2.2.1
  have hπ := Real.pi_pos
  rw [faceAmbient_last, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by nlinarith))]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith) (by linarith) (by nlinarith)

theorem contMDiff_faceAnglePoint :
    ContMDiff ((collarModel k n).prod (𝓡∂ 1)) (collarModel (k + 1) n) ∞
      (fun p : collarDomain k n ⊤ × unitInterval => faceAnglePoint p.1 p.2) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hval : ContMDiff ((collarModel k n).prod (𝓡∂ 1)) (collarModel k n) ∞
      (fun p : collarDomain k n ⊤ × unitInterval => p.1.1) :=
    contMDiff_subtype_val.comp contMDiff_fst
  have hu : ContMDiff ((collarModel k n).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      (fun p : collarDomain k n ⊤ × unitInterval =>
        (p.1.1.1 : EuclideanSpace ℝ (Fin k))) :=
    (contMDiff_coe_handleSphere k).comp (contMDiff_fst.comp hval)
  have hσ : ContMDiff ((collarModel k n).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun p : collarDomain k n ⊤ × unitInterval => (p.1.1.2.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp (contMDiff_snd.comp hval))
  have hamb : ContMDiff ((collarModel k n).prod (𝓡∂ 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
      (fun p : collarDomain k n ⊤ × unitInterval =>
        faceAmbient ((p.1.1.1 : EuclideanSpace ℝ (Fin k)), (p.1.1.2.2 : ℝ))) :=
    contDiff_faceAmbient.contMDiff.comp (hu.prodMk_space hσ)
  have hsph : ContMDiff ((collarModel k n).prod (𝓡∂ 1)) (𝓡 k) ∞
      (fun p : collarDomain k n ⊤ × unitInterval => faceSphere p.1.1.1 p.1.1.2.2) :=
    hamb.codRestrict_sphere (n := k) fun p => (faceSphere p.1.1.1 (p.1.1.2.2 : ℝ)).2
  exact hsph.prodMk ((contMDiff_fst.comp (contMDiff_snd.comp hval)).prodMk contMDiff_snd)

theorem exists_faceLift (a : collarDomain k n ⊤) (ha : (a.1.2.2 : ℝ) < 1 / 4) :
    ∃ B : collarDomain k n ⊤ × unitInterval → collarDomain (k + 1) n (equatorBand k),
      ∀ p : collarDomain k n ⊤ × unitInterval, (p.1.1.2.2 : ℝ) < 1 / 4 → (p.2 : ℝ) < 1 / 2 →
        (B p).1 = faceAnglePoint p.1 p.2 ∧
          ContMDiffAt ((collarModel k n).prod (𝓡∂ 1)) (collarModel (k + 1) n) ∞ B p := by
  classical
  have hmem : ∀ p : collarDomain k n ⊤ × unitInterval, (p.1.1.2.2 : ℝ) < 1 / 4 →
      (p.2 : ℝ) < 1 / 2 → faceAnglePoint p.1 p.2 ∈ collarDomain (k + 1) n (equatorBand k) :=
    fun p h₁ h₂ => faceAnglePoint_mem p (by linarith) (by linarith)
  refine ⟨liftTo (collarDomain (k + 1) n (equatorBand k))
    ⟨faceAnglePoint a 0, hmem (a, 0) ha (by simp)⟩ (fun p => faceAnglePoint p.1 p.2),
    fun p h₁ h₂ => ⟨?_, contMDiffAt_liftTo _ _ contMDiff_faceAnglePoint.contMDiffAt
      (hmem p h₁ h₂)⟩⟩
  rw [liftTo, dite_eq_left (hmem p h₁ h₂)]

theorem Cobordism.Marking.IsFaceCollar.exists_smooth {c : Cobordism y y'} {m : c.Marking}
    {κ : y'.manifold × unitInterval → c.data.2.manifold} (hκ : m.IsFaceCollar κ)
    (q : y'.manifold) :
    (∃ U : Set (y'.manifold × unitInterval), IsOpen U ∧ (q, 0) ∈ U ∧
      ContMDiffOn ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) ∞ κ U) ∧
    Injective (mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) κ
      (q, 0)) := by
  by_cases hq : q ∈ (manifoldModel (k + n)).boundary y'.manifold
  swap
  · have h := hκ.isLocalDiffeomorphAt q hq 0 (by simp)
    refine ⟨?_, (h.mfderivToContinuousLinearEquiv (by simp)).injective⟩
    have hcl : IsClosed ((manifoldModel (k + n)).boundary y'.manifold) :=
      ModelWithCorners.isClosed_boundary (I := manifoldModel (k + n)) (M := y'.manifold)
        (n := ∞) (by simp)
    refine ⟨{p | p.1 ∉ (manifoldModel (k + n)).boundary y'.manifold ∧ (p.2 : ℝ) < 1},
      (hcl.isOpen_compl.preimage continuous_fst).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const),
      ⟨hq, by simp⟩, fun p hp => ?_⟩
    exact (hκ.isLocalDiffeomorphAt p.1 hp.1 p.2 hp.2).contMDiffAt.contMDiffWithinAt
  have hq1 : ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ = 1 := y'.norm_map q hq
  obtain ⟨a, ha⟩ := exists_collar_eq y' (q := q) (by rw [hq1]; norm_num)
  have haσ : (a.1.2.2 : ℝ) = 0 := by
    have h := norm_collarPoint (k := k) (n := n) a.1
    rw [← y'.collar.map_toFun, ha, hq1] at h
    linarith
  have hk : 0 < k := pos_of_handleSphere a.1.1
  subst ha
  have hL := y'.collar.isLocalDiffeomorph a
  set L := hL.localInverse with hLdef
  have hLq : L (y'.collar.toFun a) = a := hL.localInverse_left_inv hL.localInverse_mem_target
  have hLs : y'.collar.toFun a ∈ L.source := hL.localInverse_mem_source
  have ha14 : (a.1.2.2 : ℝ) < 1 / 4 := by rw [haσ]; norm_num
  have h012 : ((0 : unitInterval) : ℝ) < 1 / 2 := by simp
  obtain ⟨B, hBB⟩ := exists_faceLift (k := k) a ha14
  have hB : ∀ p : collarDomain k n ⊤ × unitInterval, (p.1.1.2.2 : ℝ) < 1 / 4 →
      (p.2 : ℝ) < 1 / 2 → (B p).1 = faceAnglePoint p.1 p.2 := fun p h₁ h₂ => (hBB p h₁ h₂).1
  have hBs : ∀ p : collarDomain k n ⊤ × unitInterval, (p.1.1.2.2 : ℝ) < 1 / 4 →
      (p.2 : ℝ) < 1 / 2 → ContMDiffAt ((collarModel k n).prod (𝓡∂ 1)) (collarModel (k + 1) n) ∞
        B p := fun p h₁ h₂ => (hBB p h₁ h₂).2
  set U : Set (y'.manifold × unitInterval) :=
    {p | p.1 ∈ L.source ∧ ((L p.1).1.2.2 : ℝ) < 1 / 4 ∧ (p.2 : ℝ) < 1 / 2} with hU
  have hσc : ContinuousOn (fun x => ((L x).1.2.2 : ℝ)) L.source :=
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
      continuous_subtype_val))).comp_continuousOn L.contMDiffOn_toFun.continuousOn
  have hUo : IsOpen U := by
    have h₁ : IsOpen (L.source ∩ (fun x => ((L x).1.2.2 : ℝ)) ⁻¹' Iio (1 / 4)) :=
      hσc.isOpen_inter_preimage L.open_source isOpen_Iio
    have e : U = (Prod.fst ⁻¹' (L.source ∩ (fun x => ((L x).1.2.2 : ℝ)) ⁻¹' Iio (1 / 4))) ∩
        {p : y'.manifold × unitInterval | (p.2 : ℝ) < 1 / 2} := by
      ext p
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [e]
    exact (h₁.preimage continuous_fst).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hqU : (y'.collar.toFun a, (0 : unitInterval)) ∈ U := by
    refine ⟨hLs, ?_, h012⟩
    change ((L (y'.collar.toFun a)).1.2.2 : ℝ) < 1 / 4
    rw [hLq]
    exact ha14
  set G : y'.manifold × unitInterval → c.data.2.manifold := fun p =>
    c.data.2.collar.toFun (B (L p.1, p.2)) with hG
  have hκG : EqOn κ G U := by
    rintro ⟨x, τ⟩ ⟨h₁, h₂, h₃⟩
    have hx : y'.collar.toFun (L x) = x := hL.localInverse_right_inv h₁
    have h := hκ.collar (L x) τ (B (L x, τ)) h₂.le h₃.le (hB (L x, τ) h₂ h₃)
    rw [hx] at h
    exact h
  have hLm : ∀ p ∈ U, ContMDiffAt ((manifoldModel (k + n)).prod (𝓡∂ 1))
      ((collarModel k n).prod (𝓡∂ 1)) ∞ (Prod.map L id) p := fun p hp =>
    (L.contMDiffOn_toFun.contMDiffAt (L.open_source.mem_nhds hp.1)).prodMap contMDiffAt_id
  have hGs : ∀ p ∈ U, ContMDiffAt ((manifoldModel (k + n)).prod (𝓡∂ 1))
      (manifoldModel (k + 1 + n)) ∞ G p := by
    intro p hp
    exact (c.data.2.collar.isLocalDiffeomorph _).contMDiffAt.comp p
      ((hBs (L p.1, p.2) hp.2.1 hp.2.2).comp p (hLm p hp))
  refine ⟨⟨U, hUo, hqU, fun p hp =>
    ((hGs p hp).contMDiffWithinAt).congr hκG (hκG hp)⟩, ?_⟩
  have hev : κ =ᶠ[𝓝 (y'.collar.toFun a, (0 : unitInterval))] G :=
    hκG.eventuallyEq_of_mem (hUo.mem_nhds hqU)
  rw [hev.mfderiv_eq]
  set p₀ : y'.manifold × unitInterval := (y'.collar.toFun a, 0) with hp₀
  have hLp : Prod.map L id p₀ = (a, (0 : unitInterval)) := Prod.ext hLq rfl
  have hC : MDifferentiableAt (collarModel (k + 1) n) (manifoldModel (k + 1 + n))
      c.data.2.collar.toFun (B (a, 0)) :=
    (c.data.2.collar.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt (by simp)
  have hBd : MDifferentiableAt ((collarModel k n).prod (𝓡∂ 1)) (collarModel (k + 1) n) B (a, 0) :=
    (hBs (a, 0) ha14 h012).mdifferentiableAt (by simp)
  have hLd : MDifferentiableAt ((manifoldModel (k + n)).prod (𝓡∂ 1))
      ((collarModel k n).prod (𝓡∂ 1)) (Prod.map L id) p₀ :=
    (hLm p₀ hqU).mdifferentiableAt (by simp)
  have hLi : Injective (mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1))
      ((collarModel k n).prod (𝓡∂ 1)) (Prod.map L id) p₀) := by
    have h₁ : MDifferentiableAt (manifoldModel (k + n)) (collarModel k n) L p₀.1 :=
      (L.contMDiffOn_toFun.contMDiffAt (L.open_source.mem_nhds hLs)).mdifferentiableAt (by simp)
    have h₂ : Injective (mfderiv (manifoldModel (k + n)) (collarModel k n) L p₀.1) :=
      (hL.localInverse_isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (by simp)).injective
    rw [mfderiv_prodMap h₁ mdifferentiableAt_id, mfderiv_id]
    exact Injective.prodMap h₂ injective_id
  have hBi : Injective (mfderiv ((collarModel k n).prod (𝓡∂ 1)) (collarModel (k + 1) n) B
      (a, 0)) := by
    have hev : ∀ᶠ p in 𝓝 ((a, 0) : collarDomain k n ⊤ × unitInterval),
        (p.1.1.2.2 : ℝ) < 1 / 4 ∧ (p.2 : ℝ) < 1 / 2 := by
      refine (IsOpen.and (isOpen_lt ?_ continuous_const) (isOpen_lt ?_ continuous_const)).mem_nhds
        ⟨ha14, h012⟩
      · exact continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_fst)))
      · exact continuous_subtype_val.comp continuous_snd
    have hinv : ∀ p : collarDomain k n ⊤ × unitInterval, (p.1.1.2.2 : ℝ) < 1 / 4 ∧
        (p.2 : ℝ) < 1 / 2 → faceAmbientInv ((B p).1.1 : EuclideanSpace ℝ (Fin (k + 1))) =
          ((p.1.1.1 : EuclideanSpace ℝ (Fin k)), (p.1.1.2.2 : ℝ)) := by
      intro p hp
      rw [hB p hp.1 hp.2]
      change faceAmbientInv (faceAmbient ((p.1.1.1 : EuclideanSpace ℝ (Fin k)),
        (p.1.1.2.2 : ℝ))) = _
      refine faceAmbientInv_faceAmbient _ ?_
      rw [abs_lt]
      exact ⟨by linarith [p.1.1.2.2.2.1, hp.1], by linarith [hp.1]⟩
    have hgd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (G : EuclideanSpace ℝ (Fin k) × ℝ →L[ℝ] F),
        MDifferentiableAt (collarModel (k + 1) n) 𝓘(ℝ, F)
          (fun b : collarDomain (k + 1) n (equatorBand k) =>
            G (faceAmbientInv (b.1.1 : EuclideanSpace ℝ (Fin (k + 1))))) (B (a, 0)) := by
      intro F _ _ G
      have h' := (faceAnglePoint_mem (a, (0 : unitInterval)) (by linarith) (by norm_num)).1
      have hlt : |((B (a, 0)).1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < 1 := by
        rw [hB (a, 0) ha14 h012]
        exact lt_of_lt_of_le h' (Real.sin_le_one _)
      have h₁ : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
          (fun b : collarDomain (k + 1) n (equatorBand k) =>
            (b.1.1 : EuclideanSpace ℝ (Fin (k + 1)))) (B (a, 0)) :=
        ((contMDiff_coe_handleSphere (k + 1)).comp (contMDiff_fst.comp
          contMDiff_subtype_val)).contMDiffAt
      have h₃ : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (k + 1)) => G (faceAmbientInv w))
          ((B (a, 0)).1.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
        G.contDiff.contDiffAt.comp _ (contDiffAt_faceAmbientInv hlt)
      exact (ContMDiffAt.comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))) (B (a, 0))
        h₃.contMDiffAt h₁).mdifferentiableAt (by simp)
    rw [injective_iff_map_eq_zero]
    intro v hv
    have key : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (g : collarDomain (k + 1) n (equatorBand k) → F)
        (h : collarDomain k n ⊤ × unitInterval → F),
        MDifferentiableAt (collarModel (k + 1) n) 𝓘(ℝ, F) g (B (a, 0)) →
        g ∘ B =ᶠ[𝓝 (a, 0)] h →
        mfderiv ((collarModel k n).prod (𝓡∂ 1)) 𝓘(ℝ, F) h (a, 0) v = 0 := by
      intro F _ _ g h hg he
      have e := mfderiv_comp (I' := collarModel (k + 1) n) (a, (0 : unitInterval)) hg hBd
      rw [he.mfderiv_eq] at e
      refine (DFunLike.congr_fun e v).trans ?_
      change mfderiv (collarModel (k + 1) n) 𝓘(ℝ, F) g (B (a, 0))
        (mfderiv ((collarModel k n).prod (𝓡∂ 1)) (collarModel (k + 1) n) B (a, 0) v) = 0
      rw [hv, map_zero]
    have k₁ := key _ (fun p => (p.1.1.1 : EuclideanSpace ℝ (Fin k)))
      (hgd (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) ℝ))
      (by
        filter_upwards [hev] with p hp
        exact congrArg Prod.fst (hinv p hp))
    have k₄ := key _ (fun p => (p.1.1.2.2 : ℝ))
      (hgd (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) ℝ))
      (by
        filter_upwards [hev] with p hp
        exact congrArg Prod.snd (hinv p hp))
    have k₂ := key (fun b : collarDomain (k + 1) n (equatorBand k) => b.1.2.1)
      (fun p => p.1.1.2.1)
      (((contMDiff_fst.comp (contMDiff_snd.comp contMDiff_subtype_val)).contMDiffAt
        (n := ∞)).mdifferentiableAt (by simp))
      (by
        filter_upwards [hev] with p hp
        change (B p).1.2.1 = _
        rw [hB p hp.1 hp.2]
        rfl)
    have k₃ := key (fun b : collarDomain (k + 1) n (equatorBand k) => (b.1.2.2 : ℝ))
      (fun p => (p.2 : ℝ))
      (((contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp (contMDiff_snd.comp
        contMDiff_subtype_val))).contMDiffAt (n := ∞)).mdifferentiableAt (by simp))
      (by
        filter_upwards [hev] with p hp
        change ((B p).1.2.2 : ℝ) = _
        rw [hB p hp.1 hp.2]
        rfl)
    set f : collarDomain k n ⊤ × unitInterval →
        HandleSphere k × (Fin n → ℝ) × unitInterval := fun p => p.1.1 with hf
    have hfd : MDifferentiableAt ((collarModel k n).prod (𝓡∂ 1)) (collarModel k n) f (a, 0) :=
      ((contMDiff_subtype_val.comp contMDiff_fst).contMDiffAt (n := ∞)).mdifferentiableAt
        (by simp)
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin (k - 1)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1),
        w = mfderiv ((collarModel k n).prod (𝓡∂ 1)) (collarModel k n) f (a, 0) v := ⟨_, rfl⟩
    have hcomp : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (g : HandleSphere k × (Fin n → ℝ) × unitInterval → F),
        MDifferentiableAt (collarModel k n) 𝓘(ℝ, F) g (f (a, 0)) →
        mfderiv ((collarModel k n).prod (𝓡∂ 1)) 𝓘(ℝ, F) (g ∘ f) (a, 0) v =
          mfderiv (collarModel k n) 𝓘(ℝ, F) g (f (a, 0)) w := by
      intro F _ _ g hg
      rw [hw]
      exact mfderiv_comp_apply (a, (0 : unitInterval)) hg hfd v
    have w₁ : w.1 = 0 := by
      have hs : MDifferentiableAt (𝓡 (k - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
          (fun u : HandleSphere k => (u : EuclideanSpace ℝ (Fin k))) (f (a, 0)).1 :=
        (contMDiff_coe_handleSphere k).contMDiffAt.mdifferentiableAt (by simp)
      have hcu : MDifferentiableAt (collarModel k n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
          (fun p : HandleSphere k × (Fin n → ℝ) × unitInterval =>
            (p.1 : EuclideanSpace ℝ (Fin k))) (f (a, 0)) :=
        hs.comp _ mdifferentiableAt_fst
      have h := (hcomp _ hcu).symm.trans k₁
      have h₂ := mfderiv_comp_apply (I := collarModel k n) (I' := 𝓡 (k - 1)) (f (a, 0)) hs
        mdifferentiableAt_fst w
      rw [mfderiv_fst] at h₂
      have h₃ := h₂.symm.trans h
      have aux : ∀ (j : ℕ) (u : HandleSphere j), 0 < j →
          Injective (mfderiv (𝓡 (j - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin j))
            (fun u : HandleSphere j => (u : EuclideanSpace ℝ (Fin j))) u) := by
        intro j u hj
        cases j with
        | zero => omega
        | succ p =>
          have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1) :=
            ⟨finrank_euclideanSpace_fin⟩
          exact injective_mvfderiv_subtypeVal_sphere (n := p) u
      exact (injective_iff_map_eq_zero _).1 (aux k _ hk) _ h₃
    have w₂ : w.2.1 = 0 := by
      have h₁ : MDifferentiableAt (collarModel k n) 𝓘(ℝ, Fin n → ℝ)
          (fun p : HandleSphere k × (Fin n → ℝ) × unitInterval => p.2.1) (f (a, 0)) :=
        ((contMDiff_fst.comp contMDiff_snd).contMDiffAt (n := ∞)).mdifferentiableAt (by simp)
      have h := (hcomp _ h₁).symm.trans k₂
      have h₂ := mfderiv_comp_apply (I := collarModel k n)
        (I' := (𝓘(ℝ, Fin n → ℝ)).prod (𝓡∂ 1)) (f (a, 0)) mdifferentiableAt_fst
        mdifferentiableAt_snd w
      rw [mfderiv_fst, mfderiv_snd] at h₂
      exact h₂.symm.trans h
    have w₃ : w.2.2 = 0 := by
      have hs : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (f (a, 0)).2.2 :=
        (contMDiff_subtypeVal_Icc.contMDiffAt (n := ∞)).mdifferentiableAt (by simp)
      have h₂ : MDifferentiableAt (collarModel k n) (𝓡∂ 1)
          (fun p : HandleSphere k × (Fin n → ℝ) × unitInterval => p.2.2) (f (a, 0)) :=
        ((contMDiff_snd.comp contMDiff_snd).contMDiffAt (n := ∞)).mdifferentiableAt (by simp)
      have hcσ : MDifferentiableAt (collarModel k n) 𝓘(ℝ)
          (fun p : HandleSphere k × (Fin n → ℝ) × unitInterval => (p.2.2 : ℝ)) (f (a, 0)) :=
        MDifferentiableAt.comp (I' := 𝓡∂ 1) (f (a, 0)) hs h₂
      have h₁ := (hcomp _ hcσ).symm.trans k₄
      have h₃ := mfderiv_comp_apply (I' := 𝓡∂ 1) (f (a, 0)) hs h₂ w
      have h₄ : mfderiv (collarModel k n) (𝓡∂ 1)
          (fun p : HandleSphere k × (Fin n → ℝ) × unitInterval => p.2.2) (f (a, 0)) w = w.2.2 := by
        have h₅ := mfderiv_comp_apply (I := collarModel k n)
          (I' := (𝓘(ℝ, Fin n → ℝ)).prod (𝓡∂ 1)) (f (a, 0)) mdifferentiableAt_snd
          mdifferentiableAt_snd w
        rw [mfderiv_snd, mfderiv_snd] at h₅
        exact h₅
      have h₆ := h₃.symm.trans h₁
      rw [h₄] at h₆
      exact injective_mfderiv_subtypeVal_unitInterval _ (h₆.trans (map_zero _).symm)
    have hw0 : w = 0 := Prod.ext w₁ (Prod.ext w₂ w₃)
    have v₁ : v.1 = 0 := by
      have h₁ : MDifferentiableAt (collarModel k n) (collarModel k n)
          (Subtype.val : collarDomain k n ⊤ → _) a :=
        (contMDiff_subtype_val.contMDiffAt (n := ∞)).mdifferentiableAt (by simp)
      have h := mfderiv_comp_apply (I := (collarModel k n).prod (𝓡∂ 1)) (I' := collarModel k n)
        ((a, 0) : collarDomain k n ⊤ × unitInterval) h₁ mdifferentiableAt_fst v
      rw [mfderiv_fst] at h
      have hinj := ((isLocalDiffeomorphAt_opensVal (I := collarModel k n)
        (collarDomain k n ⊤) a).mfderivToContinuousLinearEquiv (by simp)).injective
      refine hinj (Eq.trans ?_ (map_zero _).symm)
      exact (h.symm.trans hw.symm).trans hw0
    have v₂ : v.2 = 0 := by
      have h₁ : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) 0 :=
        (contMDiff_subtypeVal_Icc.contMDiffAt (n := ∞)).mdifferentiableAt (by simp)
      have h := mfderiv_comp_apply (I := (collarModel k n).prod (𝓡∂ 1)) (I' := 𝓡∂ 1)
        ((a, 0) : collarDomain k n ⊤ × unitInterval) h₁ mdifferentiableAt_snd v
      rw [mfderiv_snd] at h
      exact injective_mfderiv_subtypeVal_unitInterval _ ((h.symm.trans k₃).trans (map_zero _).symm)
    exact Prod.ext v₁ v₂
  have h₁ := mfderiv_comp (I' := (collarModel k n).prod (𝓡∂ 1)) p₀ (hLp ▸ hBd) hLd
  have h₂ : MDifferentiableAt ((manifoldModel (k + n)).prod (𝓡∂ 1)) (collarModel (k + 1) n)
      (B ∘ Prod.map L id) p₀ := (hLp ▸ hBd : _).comp p₀ hLd
  have hBL : (B ∘ Prod.map L id) p₀ = B (a, 0) := congrArg B hLp
  have h₃ := mfderiv_comp (I' := collarModel (k + 1) n) p₀ (hBL ▸ hC) h₂
  have e : G = c.data.2.collar.toFun ∘ (B ∘ Prod.map L id) := rfl
  rw [e, h₃, h₁]
  have hCi : Injective (mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n))
      c.data.2.collar.toFun ((B ∘ Prod.map L id) p₀)) :=
    ((c.data.2.collar.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective
  have hBi' : Injective (mfderiv ((collarModel k n).prod (𝓡∂ 1)) (collarModel (k + 1) n) B
      (Prod.map L id p₀)) := by
    rw [hLp]
    exact hBi
  exact hCi.comp (hBi'.comp hLi)

end Novikov.WallSurgery.Tori
