module

public import Novikov.WallSurgery.Immersion.Smale.Spaces

@[expose] public section

noncomputable section

open Set Function Metric Topology ContinuousMap
open scoped unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Smale

variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] {m : ℕ}

def Compresses (f : C(X, Y)) : Prop :=
  ∀ (m : ℕ) (u : C(Cube.boundary (Fin m), X)) (v : C(Fin m → I, Y)),
    (∀ z : Cube.boundary (Fin m), v z = f (u z)) →
      ∃ w : C(Fin m → I, X), (∀ z : Cube.boundary (Fin m), w z = u z) ∧
        HomotopicRel (f.comp w) v (Cube.boundary (Fin m))

def centered (z : Fin m → I) : Fin m → ℝ := fun i => 2 * (z i : ℝ) - 1

theorem continuous_centered : Continuous (centered : (Fin m → I) → Fin m → ℝ) :=
  continuous_pi fun i => (continuous_const.mul
    (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const

theorem norm_centered_le (z : Fin m → I) : ‖centered z‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> simp only [centered] <;> linarith [(z i).2.1, (z i).2.2]

theorem norm_centered_of_mem {z : Fin m → I} (hz : z ∈ Cube.boundary (Fin m)) :
    ‖centered z‖ = 1 := by
  obtain ⟨i, hi⟩ := hz
  refine le_antisymm (norm_centered_le z) (le_trans ?_ (norm_le_pi_norm (centered z) i))
  rcases hi with h | h <;> simp only [centered, h] <;> norm_num

theorem mem_boundary_of_norm {z : Fin m → I} (hz : 1 ≤ ‖centered z‖) :
    z ∈ Cube.boundary (Fin m) := by
  by_contra h
  refine absurd hz (not_le.2 ((pi_norm_lt_iff one_pos).2 fun i => ?_))
  have h0 : z i ≠ 0 := fun h0 => h ⟨i, Or.inl h0⟩
  have h1 : z i ≠ 1 := fun h1 => h ⟨i, Or.inr h1⟩
  have h0' : (0 : ℝ) < z i := lt_of_le_of_ne (z i).2.1 fun he => h0 (Subtype.ext he.symm)
  have h1' : (z i : ℝ) < 1 := lt_of_le_of_ne (z i).2.2 fun he => h1 (Subtype.ext he)
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> simp only [centered] <;> linarith

def cubePoint (y : Fin m → ℝ) : Fin m → I := fun i => projIcc 0 1 zero_le_one ((y i + 1) / 2)

theorem continuous_cubePoint : Continuous (cubePoint : (Fin m → ℝ) → Fin m → I) :=
  continuous_pi fun i => continuous_projIcc.comp
    (((continuous_apply i).add continuous_const).div_const 2)

theorem cubePoint_centered (z : Fin m → I) : cubePoint (centered z) = z := by
  funext i
  have h : (centered z i + 1) / 2 = z i := by
    simp only [centered]
    ring
  rw [cubePoint, h, projIcc_val]

theorem centered_cubePoint {y : Fin m → ℝ} (hy : ‖y‖ ≤ 1) : centered (cubePoint y) = y := by
  funext i
  have h := (norm_le_pi_norm y i).trans hy
  rw [Real.norm_eq_abs, abs_le] at h
  have hm : (y i + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
  simp only [centered, cubePoint, projIcc_of_mem zero_le_one hm]
  ring

def stretch (q : ℝ × (Fin m → I)) : Fin m → I :=
  cubePoint ((max (1 / 2) (max (1 - q.1) ‖centered q.2‖))⁻¹ • centered q.2)

theorem continuous_stretch : Continuous (stretch : ℝ × (Fin m → I) → Fin m → I) := by
  have h : Continuous fun q : ℝ × (Fin m → I) => centered q.2 :=
    continuous_centered.comp continuous_snd
  have hd : Continuous fun q : ℝ × (Fin m → I) =>
      max (1 / 2 : ℝ) (max (1 - q.1) ‖centered q.2‖) :=
    continuous_const.max ((continuous_const.sub continuous_fst).max h.norm)
  exact continuous_cubePoint.comp ((hd.inv₀ fun q =>
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)).ne').smul h)

theorem stretch_zero (z : Fin m → I) : stretch (0, z) = z := by
  have h : max (1 / 2 : ℝ) (max (1 - 0) ‖centered z‖) = 1 := by
    rw [sub_zero, max_eq_left (norm_centered_le z), max_eq_right (by norm_num)]
  rw [stretch, h, inv_one, one_smul, cubePoint_centered]

theorem stretch_of_mem {z : Fin m → I} (hz : z ∈ Cube.boundary (Fin m)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    stretch (ρ, z) = z := by
  have h : max (1 / 2 : ℝ) (max (1 - ρ) ‖centered z‖) = 1 := by
    rw [norm_centered_of_mem hz, max_eq_right (by linarith : 1 - ρ ≤ 1),
      max_eq_right (by norm_num)]
  rw [stretch, h, inv_one, one_smul, cubePoint_centered]

theorem stretch_mem_boundary {z : Fin m → I} {ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    (hz : 1 - ρ ≤ ‖centered z‖) : stretch (ρ, z) ∈ Cube.boundary (Fin m) := by
  have h : max (1 / 2 : ℝ) (max (1 - ρ) ‖centered z‖) = ‖centered z‖ := by
    rw [max_eq_right hz, max_eq_right (by linarith)]
  have h0 : (0 : ℝ) < ‖centered z‖ := by linarith
  have hn : ‖‖centered z‖⁻¹ • centered z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  refine mem_boundary_of_norm (le_of_eq ?_)
  rw [stretch, h, centered_cubePoint hn.le, hn]

theorem centered_stretch_of_le {z : Fin m → I} {ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    (hz : ‖centered z‖ ≤ 1 - ρ) : centered (stretch (ρ, z)) = (1 - ρ)⁻¹ • centered z := by
  have h : max (1 / 2 : ℝ) (max (1 - ρ) ‖centered z‖) = 1 - ρ := by
    rw [max_eq_left hz, max_eq_right (by linarith)]
  have h0 : (0 : ℝ) < 1 - ρ := by linarith
  refine (congrArg centered (show stretch (ρ, z) = cubePoint ((1 - ρ)⁻¹ • centered z) by
    rw [stretch, h])).trans (centered_cubePoint ?_)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0, mul_one]
  exact hz

theorem homotopicRel_stretch (v : C(Fin m → I, Y)) {a : ℝ} (ha : 0 ≤ a) :
    HomotopicRel (v.comp ⟨fun z => stretch (a, z),
      continuous_stretch.comp (Continuous.prodMk_right a)⟩) v (Cube.boundary (Fin m)) := by
  refine HomotopicRel.symm ⟨⟨⟨fun q => v (stretch ((q.1 : ℝ) * a, q.2)), ?_⟩, fun z => ?_,
    fun z => ?_⟩, fun t z hz => ?_⟩
  · exact v.continuous.comp (continuous_stretch.comp
      (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk continuous_snd))
  · change v (stretch (0 * a, z)) = v z
    rw [zero_mul, stretch_zero]
  · change v (stretch (1 * a, z)) = v (stretch (a, z))
    rw [one_mul]
  · change v (stretch ((t : ℝ) * a, z)) = v z
    rw [stretch_of_mem hz (mul_nonneg t.2.1 ha)]

def collarWeight (z : Fin m → I) : I :=
  projIcc 0 1 zero_le_one (4 * (3 / 4 - ‖centered z‖))

theorem continuous_collarWeight : Continuous (collarWeight : (Fin m → I) → I) :=
  continuous_projIcc.comp (continuous_const.mul
    (continuous_const.sub continuous_centered.norm))

theorem collarWeight_of_mem {z : Fin m → I} (hz : z ∈ Cube.boundary (Fin m)) :
    collarWeight z = 0 :=
  projIcc_of_le_left _ (by rw [norm_centered_of_mem hz]; norm_num)

theorem collarWeight_of_le {z : Fin m → I} (hz : ‖centered z‖ ≤ 1 / 2) : collarWeight z = 1 :=
  projIcc_of_right_le _ (by linarith)

theorem compresses_of_collar {f : C(X, Y)}
    (h : ∀ (m : ℕ) (u : C(Cube.boundary (Fin m), X)) (v : C(Fin m → I, Y)),
      (∀ z, 1 / 2 ≤ ‖centered z‖ → ∀ hz : stretch (1 / 2, z) ∈ Cube.boundary (Fin m),
        v z = f (u ⟨stretch (1 / 2, z), hz⟩)) →
      ∃ w : C(Fin m → I, X), (∀ z : Cube.boundary (Fin m), w z = u z) ∧
        HomotopicRel (f.comp w) v (Cube.boundary (Fin m))) : Compresses f := by
  intro m u v hv
  obtain ⟨w, hw, hH⟩ := h m u (v.comp ⟨fun z => stretch (1 / 2, z),
    continuous_stretch.comp (Continuous.prodMk_right (1 / 2))⟩) fun z _ hz => hv ⟨_, hz⟩
  exact ⟨w, hw, hH.trans (homotopicRel_stretch v (by norm_num))⟩

theorem continuous_dite_le {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W] {r : Z → ℝ}
    (hr : Continuous r) {a : ℝ} {φ : Z → W} (hφ : Continuous φ) {ψ : {z // a ≤ r z} → W}
    (hψ : Continuous ψ) (h : ∀ z (hz : a ≤ r z), r z = a → ψ ⟨z, hz⟩ = φ z) :
    Continuous fun z => if hz : a ≤ r z then ψ ⟨z, hz⟩ else φ z := by
  set F : Z → W := fun z => if hz : a ≤ r z then ψ ⟨z, hz⟩ else φ z with hF
  have h1 : ContinuousOn F {z | a ≤ r z} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hψ.congr fun z => ?_
    change ψ z = dite (a ≤ r z.1) (fun h => ψ ⟨z.1, h⟩) fun _ => φ z.1
    rw [dite_eq_left z.2]
  have h2 : ContinuousOn F {z | r z ≤ a} := by
    refine hφ.continuousOn.congr fun z hz => ?_
    by_cases hz' : a ≤ r z
    · exact (dite_eq_left hz').trans (h z hz' (le_antisymm hz hz'))
    · exact dite_eq_right hz'
  have h3 := h1.union_of_isClosed h2 (isClosed_le continuous_const hr)
    (isClosed_le hr continuous_const)
  rw [← continuousOn_univ]
  exact h3.mono fun z _ => le_total a (r z)

def radialPoint (z : Fin m → I) : Fin m → I :=
  cubePoint ((max (1 / 4) ‖centered z‖)⁻¹ • centered z)

theorem continuous_radialPoint : Continuous (radialPoint : (Fin m → I) → Fin m → I) := by
  have hd : Continuous fun z : Fin m → I => max (1 / 4 : ℝ) ‖centered z‖ :=
    continuous_const.max continuous_centered.norm
  exact continuous_cubePoint.comp ((hd.inv₀ fun z =>
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (le_max_left _ _)).ne').smul
      continuous_centered)

theorem radialPoint_mem {z : Fin m → I} (hz : 1 / 4 ≤ ‖centered z‖) :
    radialPoint z ∈ Cube.boundary (Fin m) := by
  have h0 : (0 : ℝ) < ‖centered z‖ := by linarith
  have hn : ‖‖centered z‖⁻¹ • centered z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  refine mem_boundary_of_norm (le_of_eq ?_)
  rw [radialPoint, max_eq_right hz, centered_cubePoint hn.le, hn]

theorem radialPoint_of_mem {z : Fin m → I} (hz : z ∈ Cube.boundary (Fin m)) :
    radialPoint z = z := by
  rw [radialPoint, norm_centered_of_mem hz, max_eq_right (by norm_num), inv_one, one_smul,
    cubePoint_centered]

theorem stretch_eq_radialPoint {z : Fin m → I} (hz : 1 / 2 ≤ ‖centered z‖) :
    stretch (1 / 2, z) = radialPoint z := by
  have h1 : max (1 / 2 : ℝ) (max (1 - 1 / 2) ‖centered z‖) = ‖centered z‖ := by
    rw [max_eq_right (show 1 - 1 / 2 ≤ ‖centered z‖ by linarith), max_eq_right hz]
  rw [stretch, radialPoint, h1, max_eq_right (by linarith : (1 : ℝ) / 4 ≤ ‖centered z‖)]

theorem radialPoint_stretch {z : Fin m → I} (hz : 1 / 4 ≤ ‖centered z‖)
    (hz' : ‖centered z‖ ≤ 1 / 2) : radialPoint (stretch (1 / 2, z)) = radialPoint z := by
  have h0 : (0 : ℝ) < ‖centered z‖ := by linarith
  have h1 : centered (stretch (1 / 2, z)) = (2 : ℝ) • centered z := by
    rw [centered_stretch_of_le le_rfl (by linarith)]
    norm_num
  have h2 : ‖(2 : ℝ) • centered z‖ = 2 * ‖centered z‖ := by
    rw [norm_smul, Real.norm_ofNat]
  rw [radialPoint, radialPoint, h1, h2, max_eq_right (by linarith : (1 : ℝ) / 4 ≤ 2 * _),
    max_eq_right hz, smul_smul]
  congr 2
  field_simp

theorem Compresses.of_homotopic {f g : C(X, Y)} (hf : Compresses f) (h : Homotopic f g) :
    Compresses g := by
  obtain ⟨K⟩ := h
  refine compresses_of_collar fun m u v hv => ?_
  let τ : ℝ → I := projIcc 0 1 zero_le_one
  have hτ : Continuous τ := continuous_projIcc
  have hτ0 : ∀ t ≤ 0, τ t = 0 := fun t ht => projIcc_of_le_left _ ht
  have hτ1 : ∀ t : ℝ, 1 ≤ t → τ t = 1 := fun t ht => projIcc_of_right_le _ ht
  let r : (Fin m → I) → ℝ := fun z => ‖centered z‖
  have hr : Continuous r := continuous_centered.norm
  have hr1 : ∀ z : Cube.boundary (Fin m), r z = 1 := fun z => norm_centered_of_mem z.2
  let P : {z : Fin m → I // 1 / 4 ≤ r z} → Cube.boundary (Fin m) := fun z =>
    ⟨radialPoint z.1, radialPoint_mem z.2⟩
  have hP : Continuous P := (continuous_radialPoint.comp continuous_subtype_val).subtype_mk _
  have hPmem : ∀ z : Cube.boundary (Fin m), ∀ h, P ⟨z, h⟩ = z := fun z h =>
    Subtype.ext (radialPoint_of_mem z.2)
  have hstr : ∀ z, 1 / 2 ≤ r z → stretch (1 / 2, z) ∈ Cube.boundary (Fin m) := fun z hz =>
    stretch_mem_boundary le_rfl (by change 1 - 1 / 2 ≤ r z; linarith)
  have hvP : ∀ z (hz : 1 / 2 ≤ r z), v z = g (u (P ⟨z, le_trans (by norm_num) hz⟩)) := by
    intro z hz
    refine (hv z hz (hstr z hz)).trans (congrArg (fun a => g (u a)) (Subtype.ext ?_))
    exact stretch_eq_radialPoint hz
  have hout : ∀ {Z : Type} [TopologicalSpace Z] (a : ℝ) (ha : 1 / 4 ≤ a) (t : Z × (Fin m → I) → ℝ),
      Continuous t → Continuous fun q : {q : Z × (Fin m → I) // a ≤ r q.2} =>
        K (τ (t q.1), u (P ⟨q.1.2, ha.trans q.2⟩)) := by
    intro Z _ a ha t ht
    exact K.continuous.comp ((hτ.comp (ht.comp continuous_subtype_val)).prodMk
      (u.continuous.comp (hP.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))))
  let v₂ : (Fin m → I) → Y := fun z =>
    if hz : 1 / 2 ≤ r z then K (τ (2 - 2 * r z), u (P ⟨z, le_trans (by norm_num) hz⟩)) else v z
  have hv₂ : Continuous v₂ := by
    have hψ := (hout (Z := Unit) (1 / 2) (by norm_num) (fun q => 2 - 2 * r q.2)
      (continuous_const.sub (continuous_const.mul (hr.comp continuous_snd)))).comp
      (f := fun z : {z // 1 / 2 ≤ r z} => (⟨((), z.1), z.2⟩ :
        {q : Unit × (Fin m → I) // 1 / 2 ≤ r q.2}))
      ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)
    refine continuous_dite_le hr v.continuous hψ fun z hz he => ?_
    change K (τ (2 - 2 * r z), _) = v z
    rw [hτ1 _ (by rw [he]; norm_num), hvP z hz]
    exact K.apply_one _
  have hv₂b : ∀ z : Cube.boundary (Fin m), v₂ z = f (u z) := by
    intro z
    have h : 1 / 2 ≤ r z := by
      rw [hr1]
      norm_num
    change (if hz : 1 / 2 ≤ r z then _ else _) = _
    rw [dite_eq_left h, hτ0 _ (by rw [hr1]; norm_num), hPmem]
    exact K.apply_zero _
  obtain ⟨w, hw, ⟨H⟩⟩ := hf m u ⟨v₂, hv₂⟩ hv₂b
  refine ⟨w, hw, ?_⟩
  let D : C(Fin m → I, Y) → (Fin m → I) → Y := fun φ z =>
    if hz : 1 / 2 ≤ r z then K (τ (2 * r z - 1), u (P ⟨z, le_trans (by norm_num) hz⟩))
    else φ (stretch (1 / 2, z))
  have hD : ∀ {Z : Type} [TopologicalSpace Z] (φ : Z × (Fin m → I) → Y), Continuous φ →
      (∀ t, ∀ z : Cube.boundary (Fin m), φ (t, z) = f (u z)) →
      Continuous fun q : Z × (Fin m → I) =>
        if hz : 1 / 2 ≤ r q.2 then
          K (τ (2 * r q.2 - 1), u (P ⟨q.2, le_trans (by norm_num) hz⟩))
        else φ (q.1, stretch (1 / 2, q.2)) := by
    intro Z _ φ hφ hb
    refine continuous_dite_le (r := fun q : Z × (Fin m → I) => r q.2) (hr.comp continuous_snd)
      (hφ.comp (continuous_fst.prodMk (continuous_stretch.comp
        (continuous_const.prodMk continuous_snd))))
      (hout (1 / 2) (by norm_num) (fun q => 2 * r q.2 - 1)
        ((continuous_const.mul (hr.comp continuous_snd)).sub continuous_const))
      fun q hz he => ?_
    change _ = φ (q.1, stretch (1 / 2, q.2))
    rw [hτ0 _ (by rw [he]; norm_num), hb q.1 ⟨_, hstr q.2 hz⟩]
    refine (K.apply_zero _).trans (congrArg (fun a => f (u a)) (Subtype.ext ?_))
    exact (stretch_eq_radialPoint hz).symm
  have hfw : ∀ z : Cube.boundary (Fin m), (f.comp w) z = f (u z) := fun z =>
    congrArg f (hw z)
  have hDc : ∀ φ : C(Fin m → I, Y), (∀ z : Cube.boundary (Fin m), φ z = f (u z)) →
      Continuous (D φ) := fun φ hφ =>
    (hD (Z := Unit) (fun q => φ q.2) (φ.continuous.comp continuous_snd) fun _ => hφ).comp
      (Continuous.prodMk_right ())
  have hDb : ∀ φ : C(Fin m → I, Y), ∀ z : Cube.boundary (Fin m), D φ z = g (u z) := by
    intro φ z
    have h : 1 / 2 ≤ r z := by
      rw [hr1]
      norm_num
    change (if hz : 1 / 2 ≤ r z then _ else _) = _
    rw [dite_eq_left h, hτ1 _ (by rw [hr1]; norm_num), hPmem]
    exact K.apply_one _
  let D₁ : C(Fin m → I, Y) := ⟨D (f.comp w), hDc _ hfw⟩
  let D₂ : C(Fin m → I, Y) := ⟨D ⟨v₂, hv₂⟩, hDc _ hv₂b⟩
  have h1 : HomotopicRel (g.comp w) D₁ (Cube.boundary (Fin m)) := by
    refine ⟨⟨⟨fun q => K (τ (max (1 - (q.1 : ℝ)) (2 * r q.2 - 1)),
      w (stretch ((q.1 : ℝ) / 2, q.2))), ?_⟩, fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩
    · refine K.continuous.comp ((hτ.comp ?_).prodMk (w.continuous.comp
        (continuous_stretch.comp (((continuous_subtype_val.comp continuous_fst).div_const 2).prodMk
          continuous_snd))))
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).max
        ((continuous_const.mul (hr.comp continuous_snd)).sub continuous_const)
    · change K (τ (max (1 - 0) (2 * r z - 1)), w (stretch (0 / 2, z))) = g (w z)
      rw [zero_div, stretch_zero, hτ1 _ (le_max_of_le_left (by norm_num))]
      exact K.apply_one _
    · change K (τ (max (1 - 1) (2 * r z - 1)), w (stretch (1 / 2, z))) =
        D (f.comp w) z
      rw [sub_self]
      by_cases hz : 1 / 2 ≤ r z
      · change _ = if h : 1 / 2 ≤ r z then _ else _
        rw [dite_eq_left hz, max_eq_right (by linarith), hw ⟨_, hstr z hz⟩]
        exact congrArg (fun a => K (τ (2 * r z - 1), u a))
          (Subtype.ext (stretch_eq_radialPoint hz))
      · change _ = if h : 1 / 2 ≤ r z then _ else _
        rw [dite_eq_right hz, max_eq_left (by linarith [not_le.1 hz]), hτ0 0 le_rfl]
        exact K.apply_zero _
    · change K (τ (max (1 - (t : ℝ)) (2 * r z - 1)), w (stretch ((t : ℝ) / 2, z))) = g (w z)
      have h1 : r z = 1 := hr1 ⟨z, hz⟩
      rw [stretch_of_mem hz (div_nonneg t.2.1 two_pos.le),
        hτ1 _ (le_max_of_le_right (by rw [h1]; norm_num))]
      exact K.apply_one _
  have h2 : HomotopicRel D₁ D₂ (Cube.boundary (Fin m)) := by
    have hHb : ∀ t : I, ∀ z : Cube.boundary (Fin m), H (t, z) = f (u z) := fun t z =>
      (H.eq_fst t z.2).trans (hfw z)
    refine ⟨⟨⟨_, hD (Z := I) (fun q => H q) H.continuous hHb⟩, fun z => ?_, fun z => ?_⟩,
      fun t z hz => ?_⟩
    · change (if h : 1 / 2 ≤ r z then _ else H (0, stretch (1 / 2, z))) = D (f.comp w) z
      rw [H.apply_zero]
    · change (if h : 1 / 2 ≤ r z then _ else H (1, stretch (1 / 2, z))) = D ⟨v₂, hv₂⟩ z
      rw [H.apply_one]
    · have h : 1 / 2 ≤ r z := by
        rw [hr1 ⟨z, hz⟩]
        norm_num
      change (if h : 1 / 2 ≤ r z then _ else _) = D (f.comp w) z
      change _ = if h : 1 / 2 ≤ r z then _ else _
      rw [dite_eq_left h, dite_eq_left h]
  have h3 : HomotopicRel D₂ (v.comp ⟨fun z => stretch (1 / 2, z),
      continuous_stretch.comp (Continuous.prodMk_right (1 / 2))⟩) (Cube.boundary (Fin m)) := by
    let T : I × (Fin m → I) → ℝ := fun q => max (q.1 : ℝ) (max (2 - 4 * r q.2) (2 * r q.2 - 1))
    have hT : Continuous T := (continuous_subtype_val.comp continuous_fst).max
      ((continuous_const.sub (continuous_const.mul (hr.comp continuous_snd))).max
        ((continuous_const.mul (hr.comp continuous_snd)).sub continuous_const))
    let E : I × (Fin m → I) → Y := fun q =>
      if hz : 1 / 4 ≤ r q.2 then K (τ (T q), u (P ⟨q.2, hz⟩)) else v (stretch (1 / 2, q.2))
    have hr2 : ∀ z, 1 / 4 ≤ r z → r z ≤ 1 / 2 → r (stretch (1 / 2, z)) = 2 * r z := by
      intro z _ h2
      change ‖centered (stretch (1 / 2, z))‖ = 2 * r z
      rw [centered_stretch_of_le le_rfl (by change r z ≤ 1 - 1 / 2; linarith), norm_smul,
        show ‖((1 : ℝ) - 1 / 2)⁻¹‖ = 2 by norm_num]
    have hv1 : ∀ z (h1 : 1 / 4 ≤ r z), r z ≤ 1 / 2 →
        v (stretch (1 / 2, z)) = g (u (P ⟨z, h1⟩)) := by
      intro z h1 h2
      have h3 : 1 / 2 ≤ r (stretch (1 / 2, z)) := by
        rw [hr2 z h1 h2]
        linarith
      rw [hvP _ h3]
      exact congrArg (fun a => g (u a)) (Subtype.ext (radialPoint_stretch h1 h2))
    have hE : Continuous E := by
      refine continuous_dite_le (r := fun q : I × (Fin m → I) => r q.2) (hr.comp continuous_snd)
        (v.continuous.comp (continuous_stretch.comp (continuous_const.prodMk continuous_snd)))
        (hout (1 / 4) le_rfl T hT) fun q hz he => ?_
      have h1 : 1 ≤ T q := le_max_of_le_right (le_max_of_le_left (by rw [he]; norm_num))
      change _ = v (stretch (1 / 2, q.2))
      rw [hτ1 _ h1, hv1 q.2 hz (by rw [he]; norm_num)]
      exact K.apply_one _
    refine ⟨⟨⟨E, hE⟩, fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩
    · change E (0, z) = D ⟨v₂, hv₂⟩ z
      by_cases hz : 1 / 2 ≤ r z
      · have h4 : 1 / 4 ≤ r z := le_trans (by norm_num) hz
        have hT0 : T (0, z) = 2 * r z - 1 := by
          change max (0 : ℝ) (max (2 - 4 * r z) (2 * r z - 1)) = 2 * r z - 1
          rw [max_eq_right (show 2 - 4 * r z ≤ 2 * r z - 1 by linarith),
            max_eq_right (by linarith)]
        change (if h : 1 / 4 ≤ r z then _ else _) = if h : 1 / 2 ≤ r z then _ else _
        rw [dite_eq_left h4, dite_eq_left hz, hT0]
      have hz' : r z ≤ 1 / 2 := (not_le.1 hz).le
      change _ = if h : 1 / 2 ≤ r z then _ else v₂ (stretch (1 / 2, z))
      rw [dite_eq_right hz]
      by_cases h4 : 1 / 4 ≤ r z
      · have h5 : 1 / 2 ≤ r (stretch (1 / 2, z)) := by
          rw [hr2 z h4 hz']
          linarith
        have hT0 : T (0, z) = 2 - 2 * r (stretch (1 / 2, z)) := by
          change max (0 : ℝ) (max (2 - 4 * r z) (2 * r z - 1)) = _
          rw [hr2 z h4 hz', max_eq_left (show 2 * r z - 1 ≤ 2 - 4 * r z by linarith),
            max_eq_right (by linarith)]
          ring
        change (if h : 1 / 4 ≤ r z then _ else _) =
          if h : 1 / 2 ≤ r (stretch (1 / 2, z)) then _ else _
        rw [dite_eq_left h4, dite_eq_left h5, hT0]
        exact congrArg (fun a => K (τ (2 - 2 * r (stretch (1 / 2, z))), u a))
          (Subtype.ext (radialPoint_stretch h4 hz').symm)
      · have h5 : ¬1 / 2 ≤ r (stretch (1 / 2, z)) := by
          have h6 : r (stretch (1 / 2, z)) = 2 * r z := by
            change ‖centered (stretch (1 / 2, z))‖ = 2 * r z
            rw [centered_stretch_of_le le_rfl (by change r z ≤ 1 - 1 / 2; linarith), norm_smul,
              show ‖((1 : ℝ) - 1 / 2)⁻¹‖ = 2 by norm_num]
          rw [h6]
          intro h7
          exact h4 (by linarith)
        change (if h : 1 / 4 ≤ r z then _ else _) =
          if h : 1 / 2 ≤ r (stretch (1 / 2, z)) then _ else _
        rw [dite_eq_right h4, dite_eq_right h5]
    · change E (1, z) = v (stretch (1 / 2, z))
      by_cases h4 : 1 / 4 ≤ r z
      · have h1 : 1 ≤ T (1, z) := le_max_left _ _
        change (if h : 1 / 4 ≤ r z then _ else _) = _
        rw [dite_eq_left h4, hτ1 _ h1]
        refine (K.apply_one _).trans ?_
        by_cases hz : r z ≤ 1 / 2
        · exact (hv1 z h4 hz).symm
        have hz' : 1 / 2 ≤ r z := (not_le.1 hz).le
        rw [stretch_eq_radialPoint hz']
        have h5 := radialPoint_mem h4
        rw [show v (radialPoint z) = g (u (P ⟨z, h4⟩)) from ?_]
        have h6 : 1 / 2 ≤ r (radialPoint z) := by
          rw [show r (radialPoint z) = 1 from hr1 ⟨_, h5⟩]
          norm_num
        rw [hvP _ h6]
        exact congrArg (fun a => g (u a)) (Subtype.ext (radialPoint_of_mem h5))
      · change (if h : 1 / 4 ≤ r z then _ else _) = _
        rw [dite_eq_right h4]
    · have h1 : r z = 1 := hr1 ⟨z, hz⟩
      have h4 : 1 / 4 ≤ r z := by
        rw [h1]
        norm_num
      have h2 : 1 / 2 ≤ r z := by
        rw [h1]
        norm_num
      have hT1 : 1 ≤ T (t, z) :=
        le_max_of_le_right (le_max_of_le_right (by change 1 ≤ 2 * r z - 1; rw [h1]; norm_num))
      change E (t, z) = D ⟨v₂, hv₂⟩ z
      change (if h : 1 / 4 ≤ r z then _ else _) = if h : 1 / 2 ≤ r z then _ else _
      rw [dite_eq_left h4, dite_eq_left h2, hτ1 _ hT1,
        hτ1 (2 * r z - 1) (by rw [h1]; norm_num)]
  exact h1.trans (h2.trans (h3.trans (homotopicRel_stretch v (by norm_num))))

theorem Compresses.comp {W : Type*} [TopologicalSpace W] {f : C(X, Y)} {g : C(Y, W)}
    (hg : Compresses g) (hf : Compresses f) : Compresses (ContinuousMap.comp g f) := by
  intro m u v hv
  obtain ⟨w₁, hw₁, H₁⟩ := hg m (ContinuousMap.comp f u) v hv
  obtain ⟨w, hw, ⟨H⟩⟩ := hf m u w₁ hw₁
  refine ⟨w, hw, HomotopicRel.trans ⟨⟨ContinuousMap.comp g H.toContinuousMap, fun z => ?_,
    fun z => ?_⟩, fun t z hz => ?_⟩ H₁⟩
  · change g (H (0, z)) = g (f (w z))
    rw [H.apply_zero]
    rfl
  · change g (H (1, z)) = g (w₁ z)
    rw [H.apply_one]
  · change g (H (t, z)) = g (f (w z))
    rw [H.eq_fst t hz]
    rfl

theorem Compresses.congr_homeomorph {f : C(X, Y)} (hf : Compresses f) (e : X ≃ₜ X')
    (e' : Y ≃ₜ Y') {f' : C(X', Y')} (h : ∀ x, f' (e x) = e' (f x)) : Compresses f' := by
  intro m u v hv
  have hv' : ∀ z : Cube.boundary (Fin m),
      (ContinuousMap.comp (e'.symm : C(Y', Y)) v) z =
        f ((ContinuousMap.comp (e.symm : C(X', X)) u) z) := by
    intro z
    change e'.symm (v z) = f (e.symm (u z))
    rw [hv z, e'.symm_apply_eq, ← h, e.apply_symm_apply]
  obtain ⟨w, hw, hH⟩ := hf m _ _ hv'
  refine ⟨ContinuousMap.comp (e : C(X, X')) w, fun z => ?_, ?_⟩
  · change e (w z) = u z
    rw [hw z]
    exact e.apply_symm_apply _
  obtain ⟨H⟩ := hH
  refine ⟨⟨(ContinuousMap.comp (e' : C(Y, Y')) H.toContinuousMap), fun z => ?_, fun z => ?_⟩,
    fun t z hz => ?_⟩
  · change e' (H (0, z)) = f' (e (w z))
    rw [H.apply_zero, h]
    rfl
  · change e' (H (1, z)) = v z
    rw [H.apply_one]
    exact e'.apply_symm_apply _
  · change e' (H (t, z)) = f' (e (w z))
    rw [H.eq_fst t hz, h]
    rfl

theorem Compresses.isWeakHomotopyEquivalence {f : C(X, Y)} (hf : Compresses f) :
    IsWeakHomotopyEquivalence f := by
  have hpath : ∀ (u : C(Cube.boundary (Fin 0), X)) (y : Y), ∃ x : X, Joined (f x) y := by
    intro u y
    have he : ∀ z : Cube.boundary (Fin 0), False := fun z => by
      obtain ⟨i, _⟩ := z.2
      exact i.elim0
    obtain ⟨w, -, ⟨H⟩⟩ := hf 0 u (ContinuousMap.const _ y) fun z => (he z).elim
    refine ⟨w 0, ⟨⟨⟨fun t => H (t, 0), H.continuous.comp (Continuous.prodMk_left 0)⟩, ?_, ?_⟩⟩⟩
    · exact H.apply_zero 0
    · exact H.apply_one 0
  refine ⟨⟨?_, ?_⟩, fun m x => ⟨?_, ?_⟩⟩
  · rintro ⟨a⟩ ⟨b⟩ hab
    refine Quotient.sound ?_
    change Joined a b
    obtain ⟨γ⟩ : Joined (f a) (f b) := Quotient.exact hab
    have hb : Continuous fun z : Cube.boundary (Fin 1) => decide ((z : Fin 1 → I) 0 = 1) := by
      refine continuous_bool_rng true |>.2 ⟨?_, ?_⟩
      · have h : (fun z : Cube.boundary (Fin 1) => decide ((z : Fin 1 → I) 0 = 1)) ⁻¹' {true} =
            {z : Cube.boundary (Fin 1) | z.1 0 = 1} := by
          ext z
          exact decide_eq_true_iff
        rw [h]
        exact isClosed_eq ((continuous_apply 0).comp continuous_subtype_val) continuous_const
      · have h : (fun z : Cube.boundary (Fin 1) => decide ((z : Fin 1 → I) 0 = 1)) ⁻¹' {true} =
            {z : Cube.boundary (Fin 1) | (1 / 2 : ℝ) < (z.1 0 : ℝ)} := by
          ext z
          refine decide_eq_true_iff.trans ?_
          obtain ⟨i, hi⟩ := z.2
          rw [Subsingleton.elim i 0] at hi
          change z.1 0 = 1 ↔ (1 / 2 : ℝ) < (z.1 0 : ℝ)
          rcases hi with hi | hi <;> rw [hi] <;> norm_num
        rw [h]
        exact isOpen_lt continuous_const
          (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val))
    let u : C(Cube.boundary (Fin 1), X) :=
      ⟨fun z => cond (decide ((z : Fin 1 → I) 0 = 1)) b a,
        (continuous_of_discreteTopology (f := fun c : Bool => cond c b a)).comp hb⟩
    let v : C(Fin 1 → I, Y) := ⟨fun z => γ (z 0), γ.continuous.comp (continuous_apply 0)⟩
    have hv : ∀ z : Cube.boundary (Fin 1), v z = f (u z) := by
      intro z
      obtain ⟨i, hi⟩ := z.2
      rw [Subsingleton.elim i 0] at hi
      change γ ((z : Fin 1 → I) 0) = f (cond (decide ((z : Fin 1 → I) 0 = 1)) b a)
      rcases hi with hi | hi
      · rw [hi, γ.source, decide_eq_false zero_ne_one]
        rfl
      · rw [hi, γ.target, decide_eq_true rfl]
        rfl
    obtain ⟨w, hw, -⟩ := hf 1 u v hv
    have h0 : (fun _ : Fin 1 => (0 : I)) ∈ Cube.boundary (Fin 1) := ⟨0, Or.inl rfl⟩
    have h1 : (fun _ : Fin 1 => (1 : I)) ∈ Cube.boundary (Fin 1) := ⟨0, Or.inr rfl⟩
    refine ⟨⟨⟨fun t => w fun _ => t, w.continuous.comp (continuous_pi fun _ => continuous_id)⟩,
      ?_, ?_⟩⟩
    · refine (hw ⟨_, h0⟩).trans ?_
      change cond (decide ((0 : I) = 1)) b a = a
      rw [decide_eq_false zero_ne_one]
      rfl
    · refine (hw ⟨_, h1⟩).trans ?_
      change cond (decide ((1 : I) = 1)) b a = b
      rw [decide_eq_true rfl]
      rfl
  · rintro ⟨y⟩
    by_cases hX : Nonempty X
    · obtain ⟨x0⟩ := hX
      obtain ⟨x, hx⟩ := hpath (ContinuousMap.const _ x0) y
      exact ⟨.mk x, Quotient.sound hx⟩
    · have : IsEmpty X := not_nonempty_iff.1 hX
      have he : IsEmpty (Cube.boundary (Fin 0)) := ⟨fun z => by
        obtain ⟨i, _⟩ := z.2
        exact i.elim0⟩
      obtain ⟨x, hx⟩ := hpath ⟨fun z => (he.false z).elim, continuous_of_discreteTopology⟩ y
      exact (this.false x).elim
  · intro a b hab
    induction a using Quotient.inductionOn with
    | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
    refine Quotient.sound ?_
    obtain ⟨H⟩ : GenLoop.Homotopic (Novikov.Serre.genLoopMap f x a)
        (Novikov.Serre.genLoopMap f x b) := Quotient.exact hab
    let tl : (Fin (m + 2) → I) → Fin (m + 1) → I := fun z => Fin.tail z
    have htl : Continuous tl := continuous_pi fun i => continuous_apply i.succ
    have htail : ∀ z : Fin (m + 2) → I, z ∈ Cube.boundary (Fin (m + 2)) →
        z 0 ≠ 0 → z 0 ≠ 1 → tl z ∈ Cube.boundary (Fin (m + 1)) := by
      rintro z ⟨i, hi⟩ h0 h1
      induction i using Fin.cases with
      | zero => exact (hi.elim h0 h1).elim
      | succ j => exact ⟨j, hi⟩
    have hab' : ∀ s ∈ Cube.boundary (Fin (m + 1)), a s = x ∧ b s = x := fun s hs =>
      ⟨a.2 s hs, b.2 s hs⟩
    let u : C(Cube.boundary (Fin (m + 2)), X) :=
      ⟨fun z => if ((z : Fin (m + 2) → I) 0 : ℝ) ≤ 1 / 2 then a (tl z) else b (tl z), by
        refine Continuous.if_le (a.1.continuous.comp (htl.comp continuous_subtype_val))
          (b.1.continuous.comp (htl.comp continuous_subtype_val))
          (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val))
          continuous_const fun z hz => ?_
        have hs := htail z.1 z.2 (fun h => by rw [h] at hz; norm_num at hz)
          (fun h => by rw [h] at hz; norm_num at hz)
        exact (hab' _ hs).1.trans (hab' _ hs).2.symm⟩
    let v : C(Fin (m + 2) → I, Y) := ⟨fun z => H (z 0, tl z),
      H.continuous.comp ((continuous_apply 0).prodMk htl)⟩
    have hv : ∀ z : Cube.boundary (Fin (m + 2)), v z = f (u z) := by
      intro z
      change H (z.1 0, tl z.1) =
        f (if (z.1 0 : ℝ) ≤ 1 / 2 then a (tl z.1) else b (tl z.1))
      by_cases h0 : z.1 0 = 0
      · rw [h0, H.apply_zero, ite_eq_left (by norm_num)]
        rfl
      by_cases h1 : z.1 0 = 1
      · rw [h1, H.apply_one, ite_eq_right (by norm_num)]
        rfl
      have hs := htail z.1 z.2 h0 h1
      rw [H.eq_fst _ hs]
      change f (a (tl z.1)) = _
      split_ifs
      · rfl
      · rw [(hab' _ hs).1, (hab' _ hs).2]
    obtain ⟨w, hw, -⟩ := hf (m + 2) u v hv
    have hcons : Continuous fun q : I × (Fin (m + 1) → I) =>
        (Fin.cons q.1 q.2 : Fin (m + 2) → I) := by
      refine continuous_pi fun i => ?_
      induction i using Fin.cases with
      | zero =>
        change Continuous fun q : I × (Fin (m + 1) → I) => q.1
        exact continuous_fst
      | succ j =>
        change Continuous fun q : I × (Fin (m + 1) → I) => q.2 j
        exact (continuous_apply j).comp continuous_snd
    have hb : ∀ (t : I) (s : Fin (m + 1) → I), (t = 0 ∨ t = 1 ∨ s ∈ Cube.boundary (Fin (m + 1))) →
        (Fin.cons t s : Fin (m + 2) → I) ∈ Cube.boundary (Fin (m + 2)) := by
      rintro t s (h | h | ⟨i, hi⟩)
      · exact ⟨0, Or.inl h⟩
      · exact ⟨0, Or.inr h⟩
      · exact ⟨i.succ, by simpa using hi⟩
    have hval : ∀ (t : I) (s : Fin (m + 1) → I) (h), w (Fin.cons t s) =
        if (t : ℝ) ≤ 1 / 2 then a s else b s := fun t s h => by
      refine (hw ⟨_, h⟩).trans ?_
      change (if (t : ℝ) ≤ 1 / 2 then a (Fin.tail (α := fun _ => I) (Fin.cons t s))
        else b (Fin.tail (α := fun _ => I) (Fin.cons t s))) = _
      rw [Fin.tail_cons]
    refine ⟨⟨⟨⟨fun q => w (Fin.cons q.1 q.2), w.continuous.comp hcons⟩, fun s => ?_,
      fun s => ?_⟩, fun t s hs => ?_⟩⟩
    · change w (Fin.cons 0 s) = a s
      rw [hval 0 s (hb _ _ (Or.inl rfl)), ite_eq_left (by norm_num)]
    · change w (Fin.cons 1 s) = b s
      rw [hval 1 s (hb _ _ (Or.inr (Or.inl rfl))), ite_eq_right (by norm_num)]
    · change w (Fin.cons t s) = a s
      rw [hval t s (hb _ _ (Or.inr (Or.inr hs)))]
      split_ifs
      · rfl
      · rw [(hab' s hs).1, (hab' s hs).2]
  · intro c
    induction c using Quotient.inductionOn with
    | h c =>
    obtain ⟨w, hw, hH⟩ := hf (m + 1) (ContinuousMap.const _ x) c.1 fun z => c.2 z.1 z.2
    let w' : GenLoop (Fin (m + 1)) X x := ⟨w, fun z hz => hw ⟨z, hz⟩⟩
    exact ⟨⟦w'⟧, Quotient.sound hH⟩

end Novikov.WallSurgery.Smale
