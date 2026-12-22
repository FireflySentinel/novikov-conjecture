module

public import Novikov.SmoothCobordism.Whitney.GlobalFlow
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Novikov.Engulfing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Flow

variable [FiniteDimensional ℝ E] {ρ : E → ℝ} {w : E}

structure DirectionalFlow (ρ : E → ℝ) (w : E) where
  map : E → ℝ → E
  smooth : ContDiff ℝ ∞ (uncurry map)
  zero : ∀ x, map x 0 = x
  deriv : ∀ x t, HasDerivAt (map x) (ρ (map x t) • w) t
  unique : ∀ α : ℝ → E, (∀ t, HasDerivAt α (ρ (α t) • w) t) → ∀ t, α t = map (α 0) t

theorem nonempty_directionalFlow (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (w : E) :
    Nonempty (DirectionalFlow ρ w) := by
  have hf : ContDiff ℝ ∞ fun x => ρ x • w := hρ.smul contDiff_const
  have hfc : HasCompactSupport fun x => ρ x • w := hc.smul_right
  obtain ⟨Φ, h1, h2, h3⟩ := SmoothCobordism.Whitney.exists_global_flow hf hfc
  obtain ⟨K, hK⟩ := (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).lipschitzWith_of_hasCompactSupport
    hfc one_ne_zero
  refine ⟨⟨Φ, h1, h2, h3, fun α hα t => ?_⟩⟩
  have := ODE_solution_unique_univ (v := fun _ x => ρ x • w) (s := fun _ => univ) (K := K)
    (t₀ := 0) (f := α) (g := Φ (α 0)) (fun _ => hK.lipschitzOnWith)
    (fun t => ⟨hα t, mem_univ _⟩) (fun t => ⟨h3 (α 0) t, mem_univ _⟩) (h2 (α 0)).symm
  exact congrFun this t

namespace DirectionalFlow

variable (Φ : DirectionalFlow ρ w)

omit [FiniteDimensional ℝ E] in
theorem map_of_zero {x : E} (h : ρ x = 0) (t : ℝ) : Φ.map x t = x := by
  have := Φ.unique (fun _ => x) (fun s => by simpa [h] using hasDerivAt_const s x) t
  exact this.symm

omit [FiniteDimensional ℝ E] in
theorem map_add (x : E) (s t : ℝ) : Φ.map (Φ.map x s) t = Φ.map x (s + t) := by
  have := Φ.unique (fun u => Φ.map x (s + u))
    (fun u => HasDerivAt.comp_const_add s u (Φ.deriv x (s + u))) t
  rw [add_zero] at this
  exact this.symm

omit [FiniteDimensional ℝ E] in
theorem map_neg_map (x : E) (t : ℝ) : Φ.map (Φ.map x t) (-t) = x := by
  rw [Φ.map_add, add_neg_cancel, Φ.zero]

omit [FiniteDimensional ℝ E] in
theorem map_map_neg (x : E) (t : ℝ) : Φ.map (Φ.map x (-t)) t = x := by
  rw [Φ.map_add, neg_add_cancel, Φ.zero]

omit [FiniteDimensional ℝ E] in
theorem map_mem {U : Set E} (hU : tsupport ρ ⊆ U) {x : E} (hx : x ∈ U) (t : ℝ) :
    Φ.map x t ∈ U := by
  by_cases h : Φ.map x t ∈ tsupport ρ
  · exact hU h
  have h0 := image_eq_zero_of_notMem_tsupport h
  have := Φ.map_neg_map x t
  rw [Φ.map_of_zero h0] at this
  rwa [this]

omit [FiniteDimensional ℝ E] in
theorem exists_push (hρ0 : ∀ x, 0 ≤ ρ x) (hρc : Continuous ρ) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ w = 1)
    {C K O : Set E} {μ : E → ℝ} (hC : IsCompact C) (hμc : Continuous μ) (hμ0 : ∀ x ∈ C, 0 ≤ μ x)
    (hseg : ∀ x ∈ C, ∀ θ ∈ Icc 0 (μ x), x - θ • w ∈ C ∧ μ (x - θ • w) = μ x - θ)
    (hK : ∀ k ∈ K, ∀ θ : ℝ, k + θ • w ∈ C → k + θ • w ∈ K) (hKO : K ⊆ O) (hO : IsOpen O)
    (hbase : ∀ x ∈ C, ρ (x - μ x • w) = 0 ∧ x - μ x • w ∈ O)
    (hpos : ∀ x ∈ C, x ∉ K → 0 < μ x → 0 < ρ x) :
    ∃ T0 : ℝ, 0 < T0 ∧ ∀ T, T0 ≤ T → ∀ x ∈ C, Φ.map x (-T) ∈ O := by
  set A : Set (E × ℝ) := {p | p.1 ∈ C ∧ p.2 ∈ Icc 0 (μ p.1)} with hA
  have Ac : IsCompact A := by
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hμc.continuousOn
    refine (hC.prod (isCompact_Icc (a := (0 : ℝ)) (b := M))).of_isClosed_subset ?_ ?_
    · exact (hC.isClosed.preimage continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd (hμc.comp continuous_fst)))
    · rintro ⟨x, θ⟩ ⟨hx, hθ⟩
      exact ⟨hx, hθ.1, hθ.2.trans ((le_abs_self _).trans (hM x hx))⟩
  have seg : Continuous fun p : E × ℝ => p.1 - p.2 • w :=
    continuous_fst.sub (continuous_snd.smul continuous_const)
  set B := A ∩ (fun p : E × ℝ => p.1 - p.2 • w) ⁻¹' Oᶜ with hB
  have Bc : IsCompact B := Ac.inter_right (hO.isClosed_compl.preimage seg)
  set D := Prod.fst '' B with hD
  have Dc : IsCompact D := Bc.image continuous_fst
  have DC : D ⊆ C := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp.1.1
  have DK : ∀ x ∈ D, x ∉ K := by
    rintro _ ⟨⟨x, θ⟩, ⟨⟨hx, hθ⟩, hbad⟩, rfl⟩ hxK
    have h1 := (hseg x hx θ hθ).1
    have e : x - θ • w = x + (-θ) • w := by rw [neg_smul, sub_eq_add_neg]
    change x - θ • w ∉ O at hbad
    exact hbad (hKO (by rw [e]; exact hK x hxK (-θ) (by rw [← e]; exact h1)))
  obtain ⟨η, η0, hη⟩ : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ D, ∀ θ ∈ Icc 0 (μ x), μ x - θ ≤ η →
      x - θ • w ∈ O := by
    set B' := {p : E × ℝ | p.1 ∈ D ∧ p.2 ∈ Icc 0 (μ p.1)} ∩
      (fun p : E × ℝ => p.1 - p.2 • w) ⁻¹' Oᶜ with hB'
    have B'c : IsCompact B' := by
      refine (Ac.of_isClosed_subset ?_ fun p hp => ⟨DC hp.1.1, hp.1.2⟩)
      refine IsClosed.inter ?_ (hO.isClosed_compl.preimage seg)
      exact (Dc.isClosed.preimage continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd (hμc.comp continuous_fst)))
    rcases B'.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun x hx θ hθ _ => by_contra fun hn => ?_⟩
      have : (x, θ) ∈ B' := ⟨⟨hx, hθ⟩, hn⟩
      rw [h] at this
      exact this
    obtain ⟨p, hp, hmin⟩ := B'c.exists_isMinOn h
      ((hμc.comp continuous_fst).sub continuous_snd).continuousOn
    have hpos' : 0 < μ p.1 - p.2 := by
      refine (sub_nonneg.2 hp.1.2.2).lt_of_ne fun e => hp.2 ?_
      have e' : p.2 = μ p.1 := by linarith
      change p.1 - p.2 • w ∈ O
      rw [e']
      exact (hbase p.1 (DC hp.1.1)).2
    refine ⟨(μ p.1 - p.2) / 2, half_pos hpos', fun x hx θ hθ hle => by_contra fun hn => ?_⟩
    have := hmin (show (x, θ) ∈ B' from ⟨⟨hx, hθ⟩, hn⟩)
    change μ p.1 - p.2 ≤ μ x - θ at this
    linarith
  set S := (fun p : E × ℝ => p.1 - p.2 • w) '' {p : E × ℝ | p.1 ∈ D ∧ p.2 ∈ Icc 0 (μ p.1 - η)}
    with hS
  have Sc : IsCompact S := by
    refine IsCompact.image (Ac.of_isClosed_subset ?_ fun p hp =>
      ⟨DC hp.1, hp.2.1, hp.2.2.trans (by linarith)⟩) seg
    exact (Dc.isClosed.preimage continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd ((hμc.comp continuous_fst).sub continuous_const)))
  have Spos : ∀ y ∈ S, 0 < ρ y := by
    rintro _ ⟨⟨x, θ⟩, ⟨hx, hθ⟩, rfl⟩
    have hθ' : θ ∈ Icc 0 (μ x) := ⟨hθ.1, hθ.2.trans (by linarith)⟩
    obtain ⟨h1, h2⟩ := hseg x (DC hx) θ hθ'
    refine hpos _ h1 (fun hk => DK x hx ?_) (by have := hθ.2; change θ ≤ μ x - η at this; linarith)
    have e : x - θ • w + θ • w = x := sub_add_cancel _ _
    exact e ▸ hK _ hk θ (e.symm ▸ DC hx)
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ S, r ≤ ρ y := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy => by rw [h] at hy; exact hy.elim⟩
    obtain ⟨y, hy, hmin⟩ := Sc.exists_isMinOn h hρc.continuousOn
    exact ⟨ρ y, Spos y hy, fun z hz => hmin hz⟩
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hμc.continuousOn
  refine ⟨(|M| + 1) / r, div_pos (by positivity) r0, fun T hT x hx => ?_⟩
  have T0 : 0 < T := (div_pos (by positivity) r0).trans_le hT
  set a : ℝ → ℝ := fun t => -ℓ (Φ.map x (-t) - x) with ha
  have line : ∀ t, Φ.map x t = x + ℓ (Φ.map x t - x) • w := by
    intro t
    have key : ∀ s, HasDerivAt (fun s => Φ.map x s - x - ℓ (Φ.map x s - x) • w) 0 s := by
      intro s
      have h1 := (Φ.deriv x s).sub_const x
      have h2 := (ℓ.hasFDerivAt.comp_hasDerivAt s h1).smul_const w
      have h3 := h1.sub h2
      rw [map_smul, hℓ, smul_eq_mul, mul_one, sub_self] at h3
      exact h3
    have := is_const_of_deriv_eq_zero (fun s => (key s).differentiableAt) (fun s => (key s).deriv)
      t 0
    simp only [Φ.zero, sub_self, map_zero, zero_smul] at this
    rw [sub_eq_zero, sub_eq_iff_eq_add'] at this
    exact this
  have path : ∀ t, Φ.map x (-t) = x - a t • w := by
    intro t
    rw [ha]
    simp only [neg_smul, sub_neg_eq_add]
    exact line (-t)
  have ad : ∀ t, HasDerivAt a (ρ (Φ.map x (-t))) t := by
    intro t
    have h1 := ((Φ.deriv x (-t)).scomp t (hasDerivAt_neg t)).sub_const x
    have h2 := (ℓ.hasFDerivAt.comp_hasDerivAt t h1).neg
    rw [map_smul, map_smul, hℓ, smul_eq_mul, smul_eq_mul, mul_one, neg_one_mul, neg_neg] at h2
    exact h2
  have acont : Continuous a := continuous_iff_continuousAt.2 fun t => (ad t).continuousAt
  have amono : Monotone a := monotone_of_deriv_nonneg (fun t => (ad t).differentiableAt)
    fun t => (ad t).deriv ▸ hρ0 _
  have a0 : a 0 = 0 := by simp [ha, Φ.zero]
  have abound : ∀ t, 0 ≤ t → a t ≤ μ x := by
    intro t t0
    by_contra hn
    push Not at hn
    obtain ⟨s, hs, hsμ⟩ := intermediate_value_Icc t0 acont.continuousOn
      (show μ x ∈ Icc (a 0) (a t) from ⟨by rw [a0]; exact hμ0 x hx, hn.le⟩)
    have hb := (hbase x hx).1
    have h1 : Φ.map x (-s) = x - μ x • w := by rw [path, hsμ]
    have h2 := Φ.map_map_neg x s
    rw [h1, Φ.map_of_zero hb] at h2
    have h3 : ρ x = 0 := by rwa [h2] at hb
    have h4 : a t = 0 := by rw [ha]; simp [Φ.map_of_zero h3]
    have := hμ0 x hx
    linarith
  have anonneg : 0 ≤ a T := a0 ▸ amono T0.le
  have aT := abound T T0.le
  rw [path]
  by_cases hxD : x ∈ D
  swap
  · by_contra hn
    exact hxD ⟨(x, a T), ⟨⟨hx, anonneg, aT⟩, hn⟩, rfl⟩
  by_cases hnear : μ x - a T ≤ η
  · exact hη x hxD (a T) ⟨anonneg, aT⟩ hnear
  push Not at hnear
  have hderiv : ∀ t ∈ Icc 0 T, r ≤ ρ (Φ.map x (-t)) := by
    intro t ht
    refine hr _ ⟨(x, a t), ⟨hxD, a0 ▸ amono ht.1, ?_⟩, (path t).symm⟩
    have := amono ht.2
    change a t ≤ μ x - η
    linarith
  have := (convex_Icc (0 : ℝ) T).mul_sub_le_image_sub_of_le_deriv (f := a) acont.continuousOn
    (fun t _ => (ad t).differentiableAt.differentiableWithinAt)
    (C := r) (fun t ht => by rw [(ad t).deriv]; exact hderiv t (interior_subset ht))
    0 (left_mem_Icc.2 T0.le) T (right_mem_Icc.2 T0.le) T0.le
  rw [a0, sub_zero, sub_zero] at this
  have hrT : |M| + 1 ≤ r * T := by rwa [div_le_iff₀' r0] at hT
  have := hM x hx
  rw [Real.norm_eq_abs] at this
  have := le_abs_self (μ x)
  have := le_abs_self M
  linarith

end DirectionalFlow

end Flow

section General

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M]

variable (I M) in
structure Motion where
  toFun : ℝ → M → M
  invFun : ℝ → M → M
  smooth_toFun : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry toFun)
  smooth_invFun : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry invFun)
  left_inv : ∀ t x, invFun t (toFun t x) = x
  right_inv : ∀ t x, toFun t (invFun t x) = x
  toFun_zero : ∀ x, toFun 0 x = x
  support : Set M
  isCompact_support : IsCompact support
  toFun_of_notMem : ∀ t x, x ∉ support → toFun t x = x

namespace Motion

def refl : Motion I M where
  toFun _ x := x
  invFun _ x := x
  smooth_toFun := contMDiff_snd
  smooth_invFun := contMDiff_snd
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  toFun_zero _ := rfl
  support := ∅
  isCompact_support := isCompact_empty
  toFun_of_notMem _ _ _ := rfl

def trans (F G : Motion I M) : Motion I M where
  toFun t x := G.toFun t (F.toFun t x)
  invFun t y := F.invFun t (G.invFun t y)
  smooth_toFun := G.smooth_toFun.comp (contMDiff_fst.prodMk F.smooth_toFun)
  smooth_invFun := F.smooth_invFun.comp (contMDiff_fst.prodMk G.smooth_invFun)
  left_inv t x := by rw [G.left_inv, F.left_inv]
  right_inv t x := by rw [F.right_inv, G.right_inv]
  toFun_zero x := by rw [F.toFun_zero, G.toFun_zero]
  support := F.support ∪ G.support
  isCompact_support := F.isCompact_support.union G.isCompact_support
  toFun_of_notMem t x hx := by
    rw [mem_union, not_or] at hx
    rw [F.toFun_of_notMem t x hx.1, G.toFun_of_notMem t x hx.2]

def homeomorph (F : Motion I M) : M ≃ₜ M where
  toFun := F.toFun 1
  invFun := F.invFun 1
  left_inv := F.left_inv 1
  right_inv := F.right_inv 1
  continuous_toFun := F.smooth_toFun.continuous.comp (Continuous.prodMk_right 1)
  continuous_invFun := F.smooth_invFun.continuous.comp (Continuous.prodMk_right 1)

def Fixes (F : Motion I M) (C : Set M) : Prop := ∀ t, ∀ x ∈ C, F.toFun t x = x

theorem fixes_refl (C : Set M) : (refl : Motion I M).Fixes C := fun _ _ _ => rfl

theorem Fixes.trans {F G : Motion I M} {C : Set M} (hF : F.Fixes C) (hG : G.Fixes C) :
    (F.trans G).Fixes C := fun t x hx => by
  change G.toFun t (F.toFun t x) = x
  rw [hF t x hx, hG t x hx]

theorem Fixes.homeomorph_apply {F : Motion I M} {C : Set M} (hF : F.Fixes C) {x : M}
    (hx : x ∈ C) : F.homeomorph x = x := hF 1 x hx

theorem image_trans (F G : Motion I M) (V : Set M) :
    (F.trans G).homeomorph '' V = G.homeomorph '' (F.homeomorph '' V) := by
  rw [image_image]
  rfl

theorem image_refl (V : Set M) : (refl : Motion I M).homeomorph '' V = V := by
  change (fun x => x) '' V = V
  exact image_id' V

def symm (F : Motion I M) : Motion I M where
  toFun := F.invFun
  invFun := F.toFun
  smooth_toFun := F.smooth_invFun
  smooth_invFun := F.smooth_toFun
  left_inv := F.right_inv
  right_inv := F.left_inv
  toFun_zero x := by
    have h := F.left_inv 0 x
    rwa [F.toFun_zero] at h
  support := F.support
  isCompact_support := F.isCompact_support
  toFun_of_notMem t x hx := by
    have h := F.left_inv t x
    rwa [F.toFun_of_notMem t x hx] at h

theorem apply_of_notMem (F : Motion I M) {x : M} (hx : x ∉ F.support) :
    F.homeomorph x = x := F.toFun_of_notMem 1 x hx

end Motion

end General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

open Classical in
def chartLift (x0 : M) (f : E → E) (x : M) : M :=
  if x ∈ (chartAt E x0).source then (chartAt E x0).symm (f (chartAt E x0 x)) else x

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem chartLift_of_mem {x0 x : M} {f : E → E} (h : x ∈ (chartAt E x0).source) :
    chartLift x0 f x = (chartAt E x0).symm (f (chartAt E x0 x)) := ite_eq_left h

omit [FiniteDimensional ℝ E] in
theorem exists_chart_motion (x0 : M) {ρ : E → ℝ} {w : E} (Φ : DirectionalFlow ρ w)
    (hc : HasCompactSupport ρ) (hsub : tsupport ρ ⊆ (chartAt E x0).target) (T : ℝ) :
    ∃ F : Motion 𝓘(ℝ, E) M, (∀ t x, F.toFun t x = chartLift x0 (fun y => Φ.map y (t * T)) x) ∧
      (∀ x ∈ (chartAt E x0).source,
        F.homeomorph x = (chartAt E x0).symm (Φ.map (chartAt E x0 x) T)) ∧
      (∀ x ∈ (chartAt E x0).source, F.homeomorph.symm x =
        (chartAt E x0).symm (Φ.map (chartAt E x0 x) (-T))) ∧
      ∀ x, (x ∈ (chartAt E x0).source → ρ (chartAt E x0 x) = 0) → ∀ t, F.toFun t x = x := by
  set φ := chartAt E x0 with hφ
  set K := φ.symm '' tsupport ρ with hK
  have Kc : IsCompact K := hc.image_of_continuousOn (φ.continuousOn_symm.mono hsub)
  have Ksub : K ⊆ φ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact φ.map_target (hsub hy)
  have tsub : ∀ x ∈ φ.source, ∀ s, Φ.map (φ x) s ∈ φ.target := fun x hx s =>
    Φ.map_mem hsub (φ.map_source hx) s
  have off : ∀ s : ℝ, ∀ x, x ∉ K → chartLift x0 (fun y => Φ.map y s) x = x := by
    intro s x hx
    by_cases h : x ∈ φ.source
    swap
    · exact ite_eq_right h
    rw [chartLift_of_mem h]
    have h0 : ρ (φ x) = 0 := image_eq_zero_of_notMem_tsupport fun ht =>
      hx ⟨_, ht, φ.left_inv h⟩
    rw [← hφ, Φ.map_of_zero h0, φ.left_inv h]
  have smooth : ∀ c : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (uncurry fun t x => chartLift x0 (fun y => Φ.map y (t * c)) x) := by
    intro c p
    by_cases h : p.2 ∈ φ.source
    · have ho : IsOpen (univ ×ˢ φ.source : Set (ℝ × M)) := isOpen_univ.prod φ.open_source
      have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
          (fun q : ℝ × M => φ.symm (Φ.map (φ q.2) (q.1 * c))) (univ ×ˢ φ.source) := by
        have a : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
            (fun q : ℝ × M => φ q.2) (univ ×ˢ φ.source) :=
          (contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := x0)).comp contMDiff_snd.contMDiffOn
            fun q hq => hq.2
        have b : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × M => q.1 * c) (univ ×ˢ φ.source) :=
          ((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).contMDiffOn
        have d : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
            (fun q : ℝ × M => Φ.map (φ q.2) (q.1 * c)) (univ ×ˢ φ.source) := by
          have m : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ (uncurry Φ.map) := by
            rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
            exact Φ.smooth.contMDiff
          exact m.comp_contMDiffOn (a.prodMk b)
        exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := x0)).comp d fun q hq =>
          tsub q.2 hq.2 _
      refine (h1.contMDiffAt (ho.mem_nhds ⟨mem_univ _, h⟩)).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds ⟨mem_univ _, h⟩] with q hq
      change chartLift x0 (fun y => Φ.map y (q.1 * c)) q.2 = _
      exact chartLift_of_mem hq.2
    · have hK' : p.2 ∉ K := fun hk => h (Ksub hk)
      have ho : IsOpen (univ ×ˢ Kᶜ : Set (ℝ × M)) := isOpen_univ.prod Kc.isClosed.isOpen_compl
      refine (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E)) (n := ∞) p).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds ⟨mem_univ _, hK'⟩] with q hq
      exact off _ q.2 hq.2
  have comp : ∀ s s' : ℝ, s' + s = 0 → ∀ x,
      chartLift x0 (fun y => Φ.map y s) (chartLift x0 (fun y => Φ.map y s') x) = x := by
    intro s s' hs x
    by_cases h : x ∈ φ.source
    · have h' := tsub x h s'
      rw [chartLift_of_mem h, chartLift_of_mem (φ.map_target h')]
      simp only [← hφ]
      rw [φ.right_inv h', Φ.map_add, hs, Φ.zero, φ.left_inv h]
    · have e : ∀ u, chartLift x0 (fun y => Φ.map y u) x = x := fun u => ite_eq_right h
      rw [e, e]
  refine ⟨⟨fun t x => chartLift x0 (fun y => Φ.map y (t * T)) x,
    fun t x => chartLift x0 (fun y => Φ.map y (t * -T)) x, smooth T, smooth (-T), ?_, ?_, ?_,
    K, Kc, ?_⟩, fun _ _ => rfl, ?_, ?_, ?_⟩
  · exact fun t x => comp _ _ (by ring) x
  · exact fun t x => comp _ _ (by ring) x
  · intro x
    by_cases h : x ∈ φ.source
    · simp only [chartLift_of_mem h, zero_mul, Φ.zero]
      exact φ.left_inv h
    · exact ite_eq_right h
  · exact fun t x hx => off _ x hx
  · intro x hx
    change chartLift x0 (fun y => Φ.map y (1 * T)) x = _
    rw [chartLift_of_mem hx, one_mul]
  · intro x hx
    change chartLift x0 (fun y => Φ.map y (1 * -T)) x = _
    rw [chartLift_of_mem hx, one_mul]
  · intro x hx t
    change chartLift x0 (fun y => Φ.map y (t * T)) x = x
    by_cases h : x ∈ φ.source
    · rw [chartLift_of_mem h, ← hφ, Φ.map_of_zero (hx h), φ.left_inv h]
    · exact ite_eq_right h

structure IsMotionClass (𝔐 : Motion 𝓘(ℝ, E) M → Prop) : Prop where
  refl : 𝔐 Motion.refl
  trans : ∀ F G, 𝔐 F → 𝔐 G → 𝔐 (F.trans G)
  chart : ∀ (x0 : M) (ρ : E → ℝ) (w : E) (Φ : DirectionalFlow ρ w), HasCompactSupport ρ →
    tsupport ρ ⊆ (chartAt E x0).target → ∀ (T : ℝ) (F : Motion 𝓘(ℝ, E) M),
      (∀ t x, F.toFun t x = chartLift x0 (fun y => Φ.map y (t * T)) x) → 𝔐 F

end Novikov.Engulfing
