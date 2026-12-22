module

public import Novikov.WallSurgery.Tori.Normal.CollarZone

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ}

theorem homotopicRel_collarZone {X : Type*} [TopologicalSpace X] (y : StructureRep k n)
    (G₀ G₁ : C(y.manifold, X)) (c : X) (h₀ : ∀ x, 5 / 8 ≤ radialNorm y x → G₀ x = c)
    (h₁ : ∀ x, 5 / 8 ≤ radialNorm y x → G₁ x = c)
    (h : G₀.HomotopicRel G₁ {x | radialNorm y x = 1}) :
    G₀.HomotopicRel G₁ {x | 5 / 8 ≤ radialNorm y x} := by
  set g : ℝ → ℝ := fun t => max t (min 1 (7 * t - 27 / 8)) with hg
  set f : unitInterval → ℝ → ℝ := fun s t => (1 - (s : ℝ)) * t + s * g t with hf
  have hgt : ∀ t, t ≤ g t := fun t => le_max_left _ _
  have hg1 : ∀ t ≤ 1, g t ≤ 1 := fun t ht => max_le ht (min_le_left _ _)
  have hft : ∀ s t, t ≤ f s t := fun s t => by
    have h₂ := mul_le_mul_of_nonneg_left (hgt t) s.2.1
    have h₃ : (1 - (s : ℝ)) * t + s * t = t := by ring
    rw [hf]
    dsimp only
    linarith
  have hf1 : ∀ s, ∀ t ≤ 1, f s t ≤ 1 := fun s t ht => by
    have h₂ := mul_le_mul_of_nonneg_left (hg1 t ht) s.2.1
    have h₃ := mul_le_mul_of_nonneg_left ht (sub_nonneg.2 s.2.2)
    rw [hf]
    dsimp only
    linarith
  have hfs : ∀ s, ∀ t ≤ 9 / 16, f s t = t := fun s t ht => by
    have h₂ : g t = t := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [hf]
    dsimp only
    rw [h₂]
    ring
  set O := outerTarget k n (1 / 2) with hO
  obtain ⟨e, he⟩ : ∃ e : (y.map ⁻¹' O) ≃ₜ O, ∀ x, (e x).1 = y.map x.1 := exists_outerHomeomorph y
  set ρ : unitInterval → Target k n → Target k n := fun s z =>
    (discPoint ((f s ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ / ‖(z.1 : EuclideanSpace ℝ (Fin k))‖) •
      (z.1 : EuclideanSpace ℝ (Fin k))), z.2) with hρ
  have hρn : ∀ s, ∀ z ∈ O, ‖((ρ s z).1 : EuclideanSpace ℝ (Fin k))‖ =
      f s ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ := by
    intro s z hz
    have hz' : 1 / 2 < ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ := hz
    have h1 := norm_coe_disc_le z.1
    have h2 := hft s ‖(z.1 : EuclideanSpace ℝ (Fin k))‖
    have h3 := hf1 s _ h1
    have hn : ‖(f s ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ / ‖(z.1 : EuclideanSpace ℝ (Fin k))‖) •
        (z.1 : EuclideanSpace ℝ (Fin k))‖ = f s ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ := by
      rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (by linarith),
        div_mul_cancel₀ _ (by intro h; linarith)]
    change ‖((discPoint _ : Disc k) : EuclideanSpace ℝ (Fin k))‖ = _
    rw [discPoint_of_le (hn.trans_le h3), hn]
  have hρO : ∀ s, ∀ z ∈ O, ρ s z ∈ O := fun s z hz => by
    change 1 / 2 < ‖((ρ s z).1 : EuclideanSpace ℝ (Fin k))‖
    rw [hρn s z hz]
    exact lt_of_lt_of_le hz (hft _ _)
  have hρid : ∀ s, ∀ z ∈ O, ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 9 / 16 → ρ s z = z := by
    intro s z hz h9
    have hz' : 1 / 2 < ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ := hz
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((discPoint _ : Disc k) : EuclideanSpace ℝ (Fin k)) = z.1
    rw [hfs s _ h9, div_self (by intro h; linarith), one_smul,
      discPoint_of_le (norm_coe_disc_le _)]
  classical
  set ψ : unitInterval × y.manifold → y.manifold := fun w =>
    if h : y.map w.2 ∈ O then (e.symm ⟨ρ w.1 (y.map w.2), hρO _ _ h⟩).1 else w.2 with hψ
  have hes : ∀ z : O, y.map (e.symm z).1 = z.1 := fun z => by
    rw [← he, e.apply_symm_apply]
  have hes' : ∀ x (hx : y.map x ∈ O), (e.symm ⟨y.map x, hx⟩).1 = x := fun x hx => by
    have h₂ : e ⟨x, hx⟩ = ⟨y.map x, hx⟩ := Subtype.ext (he _)
    rw [← h₂, e.symm_apply_apply]
  have hψid : ∀ s x, radialNorm y x ≤ 9 / 16 → ψ (s, x) = x := by
    intro s x hx
    rw [hψ]
    dsimp only
    split_ifs with h
    · have h₂ : (⟨ρ s (y.map x), hρO _ _ h⟩ : O) = ⟨y.map x, h⟩ :=
        Subtype.ext (hρid s _ h hx)
      rw [h₂, hes']
    · rfl
  have hψn : ∀ s x, radialNorm y (ψ (s, x)) =
      if y.map x ∈ O then f s (radialNorm y x) else radialNorm y x := by
    intro s x
    rw [hψ]
    dsimp only
    split_ifs with h
    · change ‖((y.map _).1 : EuclideanSpace ℝ (Fin k))‖ = _
      rw [hes]
      exact hρn s _ h
    · rfl
  have hψc : Continuous ψ := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : radialNorm y w.2 < 9 / 16
    · have hev : ∀ᶠ w' : unitInterval × y.manifold in 𝓝 w, ψ w' = w'.2 := by
        have h₂ : ∀ᶠ w' : unitInterval × y.manifold in 𝓝 w, radialNorm y w'.2 < 9 / 16 :=
          ((continuous_radialNorm y).comp continuous_snd).continuousAt.eventually_lt_const hw
        filter_upwards [h₂] with w' hw'
        exact hψid _ _ hw'.le
      exact continuous_snd.continuousAt.congr (hev.mono fun _ h => h.symm)
    · have hwO : y.map w.2 ∈ O := by
        change 1 / 2 < radialNorm y w.2
        linarith
      set S := {w : unitInterval × y.manifold | y.map w.2 ∈ O} with hS
      have hSo : IsOpen S := (isOpen_outerTarget k n _).preimage
        (y.map.continuous.comp continuous_snd)
      refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hSo.mem_nhds hwO)
      have hz : Continuous fun w : S => y.map w.1.2 :=
        y.map.continuous.comp (continuous_snd.comp continuous_subtype_val)
      have hr : Continuous fun w : S => ‖((y.map w.1.2).1 : EuclideanSpace ℝ (Fin k))‖ :=
        continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp hz))
      have hfc : Continuous fun w : S =>
          f w.1.1 ‖((y.map w.1.2).1 : EuclideanSpace ℝ (Fin k))‖ := by
        have hs : Continuous fun w : S => (w.1.1 : ℝ) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
        exact ((continuous_const.sub hs).mul hr).add (hs.mul (hr.max (continuous_const.min
          ((continuous_const.mul hr).sub continuous_const))))
      have hρc : Continuous fun w : S => ρ w.1.1 (y.map w.1.2) := by
        refine (continuous_discPoint.comp ((hfc.div hr fun w h => ?_).smul
          (continuous_subtype_val.comp (continuous_fst.comp hz)))).prodMk (continuous_snd.comp hz)
        have h₂ : 1 / 2 < ‖((y.map w.1.2).1 : EuclideanSpace ℝ (Fin k))‖ := w.2
        linarith
      refine (continuous_subtype_val.comp (e.symm.continuous.comp
        (hρc.subtype_mk fun w => hρO _ _ w.2))).congr fun w => ?_
      have hw' : y.map w.1.2 ∈ O := w.2
      simp [ψ, hw']
  have hψ0 : ∀ x, ψ (0, x) = x := by
    intro x
    rw [hψ]
    dsimp only
    split_ifs with h
    · have h₂ : (⟨ρ 0 (y.map x), hρO _ _ h⟩ : O) = ⟨y.map x, h⟩ := by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
        change ((discPoint _ : Disc k) : EuclideanSpace ℝ (Fin k)) = (y.map x).1
        have h₃ : f 0 ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ =
            ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ := by
          rw [hf]
          simp
        have h₄ : 1 / 2 < ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ := h
        rw [h₃, div_self (by intro h'; linarith), one_smul,
          discPoint_of_le (norm_coe_disc_le _)]
      rw [h₂, hes']
    · rfl
  have hup : ∀ s x, 5 / 8 ≤ radialNorm y x → 5 / 8 ≤ radialNorm y (ψ (s, x)) := by
    intro s x hx
    rw [hψn]
    split_ifs
    · exact hx.trans (hft _ _)
    · exact hx
  have h1 : ∀ x, 5 / 8 ≤ radialNorm y x → radialNorm y (ψ (1, x)) = 1 := by
    intro x hx
    have hxO : y.map x ∈ O := by
      change 1 / 2 < radialNorm y x
      linarith
    rw [hψn, ite_eq_left hxO]
    have h₂ : f 1 (radialNorm y x) = g (radialNorm y x) := by
      rw [hf]
      simp
    rw [h₂]
    refine le_antisymm (hg1 _ (norm_coe_disc_le _)) ?_
    refine le_trans (le_min le_rfl (by linarith)) (le_max_right _ _)
  set ψ₁ : C(y.manifold, y.manifold) := ⟨fun x => ψ (1, x),
    hψc.comp (continuous_const.prodMk continuous_id)⟩ with hψ₁
  have squeeze : ∀ G : C(y.manifold, X), (∀ x, 5 / 8 ≤ radialNorm y x → G x = c) →
      G.HomotopicRel (G.comp ψ₁) {x | 5 / 8 ≤ radialNorm y x} := by
    intro G hG
    refine ⟨{ toFun := fun w => G (ψ w), continuous_toFun := G.continuous.comp hψc
              map_zero_left := fun x => congrArg G (hψ0 x), map_one_left := fun _ => rfl
              prop' := fun s x hx => ?_ }⟩
    exact (hG _ (hup s x hx)).trans (hG x hx).symm
  have mid : (G₀.comp ψ₁).HomotopicRel (G₁.comp ψ₁) {x | 5 / 8 ≤ radialNorm y x} := by
    obtain ⟨H⟩ := h
    refine ⟨{ toFun := fun w => H (w.1, ψ₁ w.2)
              continuous_toFun := H.continuous.comp
                (continuous_fst.prodMk (ψ₁.continuous.comp continuous_snd))
              map_zero_left := fun x => H.apply_zero _, map_one_left := fun x => H.apply_one _
              prop' := fun s x hx => H.eq_fst s (h1 x hx) }⟩
  exact ((squeeze G₀ h₀).trans mid).trans (squeeze G₁ h₁).symm

end Novikov.WallSurgery.Tori
