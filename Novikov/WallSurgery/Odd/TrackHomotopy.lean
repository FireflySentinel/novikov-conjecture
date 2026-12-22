module

public import Novikov.WallSurgery.Odd.TrackCollision
public import Novikov.WallSurgery.Odd.TrackRetraction
public import Novikov.WallSurgery.Odd.TrackPerturbImmersion
public import Novikov.WallSurgery.Odd.TrackPerturbCollision
public import Novikov.WallSurgery.Odd.TrackPerturbRegular
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module MeasureTheory
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

variable {k : ℕ} {ι : Type} {Ω : Type*} [TopologicalSpace Ω]
  [ChartedSpace (Fin (2 * k + 1) → ℝ) Ω] [IsManifold 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Ω]

local notation "S" => HandleSphere (k + 1)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "V" => Fin (2 * k + 1) → ℝ

theorem exists_generic_homotopy [Finite ι] [T2Space Ω] [SecondCountableTopology Ω] [Nonempty Ω]
    (G : ι → ℝ × (S × F₁) → Ω)
    (hG : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V) ∞ (G i))
    (hGi : ∀ (i : ι) (t : ℝ) (p : S × F₁),
      Injective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, V) (fun p => G i (t, p)) p))
    (h0 : Injective fun x : ι × S => G x.1 (0, (x.2, 0)))
    (h1 : Injective fun x : ι × S => G x.1 (1, (x.2, 0))) :
    ∃ H : ι → C(unitInterval × (ℝ × (S × F₁)), Ω),
      (∀ i q, H i (0, q) = G i q) ∧
      (∀ i s q, q.1 ∉ Ioo (0 : ℝ) 1 → H i (s, q) = G i q) ∧
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V) ∞ fun q => H i (1, q)) ∧
      (∀ i t p, Injective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, V) (fun p => H i (1, (t, p))) p)) ∧
      {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ∃ x y : ι × S, x ≠ y ∧
        H x.1 (1, (t, (x.2, 0))) = H y.1 (1, (t, (y.2, 0)))}.Finite ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x y x' y' : ι × S, x ≠ y →
        H x.1 (1, (t, (x.2, 0))) = H y.1 (1, (t, (y.2, 0))) → x' ≠ y' →
        H x'.1 (1, (t, (x'.2, 0))) = H y'.1 (1, (t, (y'.2, 0))) →
          x' = x ∧ y' = y ∨ x' = y ∧ y' = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ι × S, x ≠ y →
        H x.1 (1, (t, (x.2, 0))) = H y.1 (1, (t, (y.2, 0))) →
          Bijective fun v : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
          (show Fin (2 * k + 1) → ℝ from
            mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V)
              (fun q => H x.1 (1, q)) (t, (x.2, 0)) (v.1, (v.2.1, 0))) -
          (show Fin (2 * k + 1) → ℝ from
            mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V)
              (fun q => H y.1 (1, q)) (t, (y.2, 0)) (v.1, (v.2.2, 0))) := by
  classical
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have := Fintype.ofFinite ι
  obtain ⟨A⟩ : Nonempty (SmoothCobordism.Whitney.Ambient V Ω) :=
    SmoothCobordism.Whitney.nonempty_ambient V Ω
  have hslice₀ (i : ι) (t : ℝ) (a : S) :
      Injective (mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, V) (fun b => G i (t, (b, 0))) a) :=
    injective_mfderiv_tubeCore (G i) (hG i) t a (hGi i t (a, 0))
  obtain ⟨ε, hε0, hε4, hε⟩ := exists_collision_margin G hG hslice₀ h0 h1
  let β : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - ε / 2, 1 / 2 - ε / 4, by linarith, by linarith⟩
  have β1 (t : ℝ) (ht : t ∈ Icc (ε / 2) (1 - ε / 2)) : β t = 1 := by
    refine β.one_of_mem_closedBall ?_
    rw [mem_closedBall, Real.dist_eq, abs_le]
    change -(1 / 2 - ε / 2) ≤ t - 1 / 2 ∧ t - 1 / 2 ≤ 1 / 2 - ε / 2
    constructor <;> linarith [ht.1, ht.2]
  have β0 (t : ℝ) (ht : t ∉ Ioo (ε / 8) (1 - ε / 8)) : β t = 0 := by
    refine β.zero_of_le_dist ?_
    change 1 / 2 - ε / 4 ≤ dist t (1 / 2)
    rw [Real.dist_eq, le_abs]
    rcases not_and_or.1 ht with h | h
    · exact Or.inr (by linarith [not_lt.1 h])
    · exact Or.inl (by linarith [not_lt.1 h])
  let ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (k + 1))) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have ρ1 : ρ 0 = 1 :=
    ρ.one_of_mem_closedBall (mem_closedBall_self (show (0 : ℝ) ≤ 1 / 2 by norm_num))
  have ρ0 (b : EuclideanSpace ℝ (Fin (k + 1))) (hb : 1 ≤ ‖b‖) : ρ b = 0 :=
    ρ.zero_of_le_dist (by rwa [dist_zero_right])
  let c (q : ℝ × (S × F₁)) : ℝ := β q.1 * ρ q.2.2
  have hcs : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, ℝ) ∞ c :=
    (β.contDiff.contMDiff.comp contMDiff_fst).mul
      (ρ.contDiff.contMDiff.comp (contMDiff_snd.comp contMDiff_snd))
  have coff (q : ℝ × (S × F₁)) (h : q.1 ∉ Ioo (ε / 8) (1 - ε / 8) ∨ 1 ≤ ‖q.2.2‖) : c q = 0 := by
    change β q.1 * ρ q.2.2 = 0
    rcases h with h | h
    · rw [β0 _ h, zero_mul]
    · rw [ρ0 _ h, mul_zero]
  have coff' (q : ℝ × (S × F₁)) (h : q.1 ∉ Icc (0 : ℝ) 1 ∨ 1 ≤ ‖q.2.2‖) : c q = 0 :=
    coff q (h.imp_left fun h' h'' => h' ⟨by linarith [h''.1], by linarith [h''.2]⟩)
  let w (θ : CubicParameter ι k A.N) (i : ι) (q : ℝ × (S × F₁)) := perturbation A G c θ i q
  have hw := contMDiff_perturbation A G c hG hcs
  have w0 (i q) : w 0 i q = A.e (G i q) := perturbation_zero A G c i q
  have woff (θ : CubicParameter ι k A.N) (i q)
      (h : q.1 ∉ Ioo (ε / 8) (1 - ε / 8) ∨ 1 ≤ ‖q.2.2‖) : w θ i q = A.e (G i q) :=
    perturbation_of_eq_zero A G c θ i q (coff q h)
  obtain ⟨W, hWo, hAW, hret, hWs⟩ := exists_isOpen_surjective_mfderiv_retract A
  have good := eventually_perturbation_immersion A G c hG hcs hGi W hWo hAW hret
  have bdiag := eventually_perturbation_diagonal A G c hG hcs hslice₀
  have bmid := eventually_perturbation_collision A G c hG hcs hslice₀ hε0 hε
  obtain ⟨r₀, hr₀, hall⟩ := Metric.eventually_nhds_iff_ball.1 (good.and (bdiag.and bmid))
  let K (θ : CubicParameter ι k A.N) (i : ι) (q : ℝ × (S × F₁)) : Ω := A.retract (w θ i q)
  have hwW (θ) (hθ : θ ∈ ball (0 : CubicParameter ι k A.N) r₀) (i q) : w θ i q ∈ W := by
    by_cases h₁ : q.1 ∈ Icc (0 : ℝ) 1
    swap
    · rw [woff θ i q (Or.inl fun h => h₁ ⟨le_trans (by linarith) h.1.le,
        le_trans h.2.le (by linarith)⟩)]
      exact hAW _
    by_cases h₂ : ‖q.2.2‖ ≤ 1
    · exact ((hall θ hθ).1 i q.1 h₁ q.2 ⟨mem_univ _, mem_closedBall_zero_iff.2 h₂⟩).1
    · rw [woff θ i q (Or.inr (not_le.1 h₂).le)]
      exact hAW _
  have hKs (θ) (hθ : θ ∈ ball (0 : CubicParameter ι k A.N) r₀) (i q) :
      ContMDiffAt (𝓘(ℝ, CubicParameter ι k A.N).prod (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)))
        𝓘(ℝ, V) ∞ (fun y => K y.1 i y.2) (θ, q) :=
    (hret _ (hwW θ hθ i q)).comp (θ, q) (hw i (θ, q))
  have hKq (θ) (hθ : θ ∈ ball (0 : CubicParameter ι k A.N) r₀) (i) :
      ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (K θ i) :=
    fun q => (hKs θ hθ i q).comp q (contMDiffAt_const.prodMk contMDiffAt_id)
  have hI (t : ℝ) (ht : t ∈ Ioo (ε / 2) (1 - ε / 2)) : t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_trans (by linarith) ht.1.le, le_trans ht.2.le (by linarith)⟩
  have hc1 (t : ℝ) (ht : t ∈ Ioo (ε / 2) (1 - ε / 2)) (a : S) : c (t, (a, 0)) = 1 := by
    change β t * ρ 0 = 1
    rw [β1 t ⟨ht.1.le, ht.2.le⟩, ρ1, one_mul]
  have hsub (θ) (hθ : θ ∈ ball (0 : CubicParameter ι k A.N) r₀) (i : ι) (t : ℝ)
      (ht : t ∈ Ioo (ε / 2) (1 - ε / 2)) (a : S) :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, V) A.retract (w θ i (t, (a, 0))) ∧
        Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, V) A.retract
          (w θ i (t, (a, 0)))) := by
    have hv : w θ i (t, (a, 0)) ∈ W := ((hall θ hθ).1 i t (hI t ht) (a, 0)
      ⟨mem_univ _, mem_closedBall_self zero_le_one⟩).1
    exact ⟨(hret _ hv).mdifferentiableAt hne, hWs _ hv⟩
  obtain ⟨T, hT⟩ := (isCompact_univ : IsCompact (univ : Set (HandleSphere (k + 1)))
    ).elim_finite_subcover
    (fun a : HandleSphere (k + 1) => (extChartAt (𝓡 (k + 1 - 1)) a).source)
    (fun a => isOpen_extChartAt_source a)
    fun a _ => mem_iUnion.2 ⟨a, mem_extChartAt_source a⟩
  have hT' (a : HandleSphere (k + 1)) : ∃ c ∈ (T : Set (HandleSphere (k + 1))),
      a ∈ (extChartAt (𝓡 (k + 1 - 1)) c).source := by
    obtain ⟨c, hc, h⟩ := mem_iUnion₂.1 (hT (mem_univ a))
    exact ⟨c, hc, h⟩
  obtain ⟨Z, hZ, hZU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun c : Ω =>
      (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) c).source) fun c => isOpen_extChartAt_source c
  have hZ' (y : Ω) :
      ∃ c ∈ Z, y ∈ (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) c).source := by
    have h : y ∈ ⋃ c ∈ Z, (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) c).source := by
      rw [hZU]
      exact mem_iUnion.2 ⟨y, mem_extChartAt_source _⟩
    obtain ⟨c, hc, h⟩ := mem_iUnion₂.1 h
    exact ⟨c, hc, h⟩
  have : Countable Z := hZ.to_subtype
  have : Countable (T : Set (HandleSphere (k + 1))) := T.finite_toSet.countable.to_subtype
  obtain ⟨θ, hθ, h2, h3, h4⟩ := exists_isPatchRegular_parameter A G c hr₀ hc1 hKs hsub
    (T : Set S) Z
  obtain ⟨hfin, huniq, htr⟩ := finite_and_unique_and_transverse (κ := K θ) (hKq θ hθ) hT' hZ'
    h2 h3 h4 (fun t ht x y hxy e => (hall θ hθ).2.2 (t, x, y) ⟨ht, mem_univ _⟩ hxy e)
    (fun t ht x => (hall θ hθ).2.1 (t, x) ⟨ht, mem_univ _⟩)
  have dK := injective_mfderiv_retract_perturbation A G c hGi coff' θ (hKq θ hθ)
    fun i t ht p hp => ((hall θ hθ).1 i t ht p hp).2
  let Hm (i : ι) (y : unitInterval × (ℝ × (S × F₁))) : Ω := K ((y.1 : ℝ) • θ) i y.2
  have hsθ (s : unitInterval) : (s : ℝ) • θ ∈ ball (0 : CubicParameter ι k A.N) r₀ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg s.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt (mem_ball_zero_iff.1 hθ)
  have hHm (i : ι) : Continuous (Hm i) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    have c : Continuous fun y : unitInterval × (ℝ × (HandleSphere (k + 1) ×
        EuclideanSpace ℝ (Fin (k + 1)))) => (((y.1 : ℝ) • θ), y.2) :=
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk continuous_snd
    exact ((hKs _ (hsθ y.1) i y.2).continuousAt).comp (f := fun y : unitInterval × (ℝ ×
      (S × F₁)) => (((y.1 : ℝ) • θ), y.2)) c.continuousAt
  have H1 (i q) : Hm i (1, q) = K θ i q := by
    change K (((1 : unitInterval) : ℝ) • θ) i q = _
    rw [Set.Icc.coe_one, one_smul]
  have H1e (i : ι) : (fun q => Hm i (1, q)) = K θ i := funext fun q => H1 i q
  have hcoreval (t : ℝ) (x y : ι × S)
      (e : Hm x.1 (1, (t, (x.2, 0))) = Hm y.1 (1, (t, (y.2, 0)))) :
      K θ x.1 (t, (x.2, 0)) = K θ y.1 (t, (y.2, 0)) := by
    rwa [H1, H1] at e
  refine ⟨fun i => ⟨Hm i, hHm i⟩, fun i q => ?_, fun i s q hq => ?_, fun i => ?_, fun i t pt => ?_,
    ?_, fun t ht x y x' y' hxy e hxy' e' => huniq t ht x y x' y' hxy (hcoreval t x y e) hxy'
      (hcoreval t x' y' e'), fun t ht x y hxy e => ?_⟩
  · change K (((0 : unitInterval) : ℝ) • θ) i q = G i q
    rw [Set.Icc.coe_zero, zero_smul]
    change A.retract (w 0 i q) = G i q
    rw [w0, A.retract_e]
  · change A.retract (w ((s : ℝ) • θ) i q) = G i q
    rw [woff _ i q (Or.inl fun c => hq ⟨lt_trans (by linarith) c.1, lt_trans c.2 (by linarith)⟩),
      A.retract_e]
  · change ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V) ∞ (fun q => Hm i (1, q))
    rw [H1e]
    exact hKq θ hθ i
  · change Injective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, V) (fun p => Hm i (1, (t, p))) pt)
    have e : (fun p => Hm i (1, (t, p))) = fun p => K θ i (t, p) := funext fun p => H1 i _
    rw [e]
    exact dK i t pt
  · refine hfin.subset fun t ht => ?_
    obtain ⟨ht, x, y, hxy, e⟩ := ht
    exact ⟨ht, x, y, hxy, hcoreval t x y e⟩
  · have e₁ := hcoreval t x y e
    change Bijective fun v : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
      (show Fin (2 * k + 1) → ℝ from
        mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V)
          (fun q => Hm x.1 (1, q)) (t, (x.2, 0)) (v.1, (v.2.1, 0))) -
      (show Fin (2 * k + 1) → ℝ from
        mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V)
          (fun q => Hm y.1 (1, q)) (t, (y.2, 0)) (v.1, (v.2.2, 0)))
    rw [H1e x.1, H1e y.1]
    exact htr t ht x y hxy e₁

end Novikov.WallSurgery.Odd
