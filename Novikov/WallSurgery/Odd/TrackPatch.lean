module

public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.SmoothCobordism.Whitney.Ambient
public import OAI.AlgebraicTopology.GeneralPosition.Parametric
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module MeasureTheory
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.SmoothCobordism.Slide (ManifoldInterior)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

variable {k m r : ℕ} {ι : Type} {Ω : Type*} [TopologicalSpace Ω]
  [ChartedSpace (Fin (2 * k + 1) → ℝ) Ω] [IsManifold 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Ω]

def patchPoint (x₀ : Fin m → ι × HandleSphere (k + 1))
    (u : ℝ × (Fin m → EuclideanSpace ℝ (Fin (k + 1 - 1)))) (l : Fin m) :
    ι × HandleSphere (k + 1) :=
  ((x₀ l).1, (extChartAt (𝓡 (k + 1 - 1)) (x₀ l).2).symm (u.2 l))

def patchValue (κ : ι → ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) → Ω)
    (x₀ : Fin m → ι × HandleSphere (k + 1))
    (u : ℝ × (Fin m → EuclideanSpace ℝ (Fin (k + 1 - 1)))) (l : Fin m) : Ω :=
  κ (patchPoint x₀ u l).1 (u.1, ((patchPoint x₀ u l).2, 0))

def patchMap (κ : ι → ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) → Ω)
    (x₀ : Fin m → ι × HandleSphere (k + 1)) (z : Fin r → Ω) (p q : Fin r → Fin m)
    (u : ℝ × (Fin m → EuclideanSpace ℝ (Fin (k + 1 - 1)))) (e : Fin r) : Fin (2 * k + 1) → ℝ :=
  extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z e) (patchValue κ x₀ u (p e)) -
    extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z e) (patchValue κ x₀ u (q e))

structure IsPatchPoint (ε : ℝ)
    (κ : ι → ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) → Ω)
    (x₀ : Fin m → ι × HandleSphere (k + 1)) (z : Fin r → Ω) (p q : Fin r → Fin m)
    (u : ℝ × (Fin m → EuclideanSpace ℝ (Fin (k + 1 - 1)))) : Prop where
  time : u.1 ∈ Ioo (ε / 2) (1 - ε / 2)
  target : ∀ l, u.2 l ∈ (extChartAt (𝓡 (k + 1 - 1)) (x₀ l).2).target
  injective : Injective (patchPoint x₀ u)
  source : ∀ e, patchValue κ x₀ u (p e) ∈ (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z e)).source ∧
    patchValue κ x₀ u (q e) ∈ (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z e)).source

theorem mdifferentiableAt_extChartAt_isInvertible (x c : Ω)
    (hx : x ∈ (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) c).source) :
    MDifferentiableAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
        (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) c) x ∧
      (mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
        (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) c) x).IsInvertible := by
  have h : x ∈ (chartAt (Fin (2 * k + 1) → ℝ) c).source := by
    rwa [← extChartAt_source 𝓘(ℝ, Fin (2 * k + 1) → ℝ)]
  exact ⟨(contMDiffAt_extChartAt' (I := 𝓘(ℝ, Fin (2 * k + 1) → ℝ)) (n := ∞) h
    ).mdifferentiableAt (by simp), isInvertible_mfderiv_extChartAt hx⟩

theorem contDiffAt_patchMap_family {Par : Type*} [NormedAddCommGroup Par] [NormedSpace ℝ Par]
    (κ : Par → ι → ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) → Ω)
    (x₀ : Fin m → ι × HandleSphere (k + 1)) (z : Fin r → Ω) (p q : Fin r → Fin m)
    (u : ℝ × (Fin m → EuclideanSpace ℝ (Fin (k + 1 - 1)))) (θ : Par)
    (hκ : ∀ i q, ContMDiffAt (𝓘(ℝ, Par).prod (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)))
      𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (fun y => κ y.1 i y.2) (θ, q))
    (htg : ∀ l, u.2 l ∈ (extChartAt (𝓡 (k + 1 - 1)) (x₀ l).2).target)
    (hsrc : ∀ e, patchValue (κ θ) x₀ u (p e) ∈
        (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z e)).source ∧
      patchValue (κ θ) x₀ u (q e) ∈ (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z e)).source) :
    ContDiffAt ℝ ∞ (fun y : (ℝ × (Fin m → EuclideanSpace ℝ (Fin (k + 1 - 1)))) × Par =>
      patchMap (κ y.2) x₀ z p q y.1) (u, θ) := by
  have one (l : Fin m) (e : Fin r) (hs : patchValue (κ θ) x₀ u l ∈
      (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z e)).source) :
      ContDiffAt ℝ ∞ (fun y : (ℝ × (Fin m → EuclideanSpace ℝ (Fin (k + 1 - 1)))) × Par =>
        extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z e) (patchValue (κ y.2) x₀ y.1 l)) (u, θ) := by
    refine contMDiffAt_iff_contDiffAt.1 ?_
    have hu : ContDiff ℝ ∞ fun y : (ℝ × (Fin m → EuclideanSpace ℝ (Fin (k + 1 - 1)))) × Par =>
        y.1.2 l := contDiff_pi.1 (contDiff_snd.comp contDiff_fst) l
    have hψ : ContMDiffAt 𝓘(ℝ, (ℝ × (Fin m → EuclideanSpace ℝ (Fin (k + 1 - 1)))) × Par)
        (𝓡 (k + 1 - 1)) ∞
        (fun y => (extChartAt (𝓡 (k + 1 - 1)) (x₀ l).2).symm (y.1.2 l)) (u, θ) :=
      ((contMDiffOn_extChartAt_symm (I := 𝓡 (k + 1 - 1)) (n := ∞) (x₀ l).2).contMDiffAt
        ((isOpen_extChartAt_target _).mem_nhds (htg l))).comp (u, θ) (hu.contMDiff (u, θ))
    have hΨ : ContMDiffAt 𝓘(ℝ, (ℝ × (Fin m → EuclideanSpace ℝ (Fin (k + 1 - 1)))) × Par)
        (𝓘(ℝ, Par).prod (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k))) ∞
        (fun y => (y.2, (y.1.1, ((patchPoint x₀ y.1 l).2,
          (0 : EuclideanSpace ℝ (Fin (k + 1))))))) (u, θ) :=
      (contDiff_snd.contMDiff (u, θ)).prodMk
        (((contDiff_fst.comp contDiff_fst).contMDiff (u, θ)).prodMk
          (hψ.prodMk contMDiffAt_const))
    exact (contMDiffAt_extChartAt' (I := 𝓘(ℝ, Fin (2 * k + 1) → ℝ))
      (by rwa [← extChartAt_source 𝓘(ℝ, Fin (2 * k + 1) → ℝ)])).comp (u, θ)
        ((hκ (patchPoint x₀ u l).1 _).comp (u, θ) hΨ)
  exact contDiffAt_pi.2 fun e => (one _ e (hsrc e).1).sub (one _ e (hsrc e).2)

theorem ae_surjective_patchMap [Finite ι] {Par : Type*} [NormedAddCommGroup Par]
    [NormedSpace ℝ Par] [FiniteDimensional ℝ Par] [MeasurableSpace Par] [BorelSpace Par]
    (μ : Measure Par) [μ.IsAddHaarMeasure]
    (A : SmoothCobordism.Whitney.Ambient (Fin (2 * k + 1) → ℝ) Ω)
    (base : ι → ℝ → HandleSphere (k + 1) → EuclideanSpace ℝ (Fin A.N))
    (Nv : ι → HandleSphere (k + 1) → Par →L[ℝ] EuclideanSpace ℝ (Fin A.N))
    (κ : Par → ι → ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) → Ω)
    (B : Set Par) (ε : ℝ)
    (hκ : ∀ θ ∈ B, ∀ i q, ContMDiffAt (𝓘(ℝ, Par).prod (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)))
      𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (fun y => κ y.1 i y.2) (θ, q))
    (hcore : ∀ θ i t, t ∈ Ioo (ε / 2) (1 - ε / 2) → ∀ a,
      κ θ i (t, (a, 0)) = A.retract (base i t a + Nv i a θ))
    (hret : ∀ θ ∈ B, ∀ i t, t ∈ Ioo (ε / 2) (1 - ε / 2) → ∀ a,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) A.retract
          (base i t a + Nv i a θ) ∧
        Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
          A.retract (base i t a + Nv i a θ)))
    (hint : ∀ x : Fin m → ι × HandleSphere (k + 1), Injective x →
      ∀ y : Fin m → EuclideanSpace ℝ (Fin A.N), ∃ s : Par, ∀ l, Nv (x l).1 (x l).2 s = y l)
    (x₀ : Fin m → ι × HandleSphere (k + 1)) (z : Fin r → Ω) (p q : Fin r → Fin m)
    (hq : Injective q) (hpq : ∀ e e', p e ≠ q e') (hdim : 1 + m * k ≤ r * (2 * k + 1)) :
    ∀ᵐ θ ∂μ, θ ∈ B → ∀ u, IsPatchPoint ε (κ θ) x₀ z p q u → patchMap (κ θ) x₀ z p q u = 0 →
      Surjective (fderiv ℝ (patchMap (κ θ) x₀ z p q) u) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let g : (ℝ × (Fin m → EuclideanSpace ℝ (Fin (k + 1 - 1)))) × Par → Fin r → Fin (2 * k + 1) → ℝ :=
    fun y => patchMap (κ y.2) x₀ z p q y.1
  have key : ∀ᵐ θ ∂μ, ∀ u, (u, θ) ∈ {y | y.2 ∈ B ∧ IsPatchPoint ε (κ y.2) x₀ z p q y.1} →
      g (u, θ) = 0 → Surjective (fderiv ℝ (fun u' => g (u', θ)) u) := by
    refine OAI.AlgebraicTopology.GeneralPosition.ae_slices_regular μ ?_ g fun y hy _ => ?_
    · rw [finrank_prod, finrank_self, finrank_pi_fintype, finrank_pi_fintype]
      simp only [finrank_euclideanSpace_fin, finrank_pi_fintype, finrank_self, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.add_sub_cancel]
      exact hdim
    obtain ⟨u, θ⟩ := y
    obtain ⟨hθ, hu⟩ := hy
    have hsm : ContDiffAt ℝ ∞ g (u, θ) :=
      contDiffAt_patchMap_family κ x₀ z p q u θ (hκ θ hθ) hu.target hu.source
    refine ⟨hsm.of_le (by exact_mod_cast le_top), ?_⟩
    let x (l : Fin m) := patchPoint x₀ u l
    let v (l : Fin m) := base (x l).1 u.1 (x l).2 + Nv (x l).1 (x l).2 θ
    let h (e : Fin r) : EuclideanSpace ℝ (Fin A.N) → Fin (2 * k + 1) → ℝ :=
      fun w => extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z e) (A.retract w)
    have val (θ' : Par) (l : Fin m) : patchValue (κ θ') x₀ u l =
        A.retract (base (x l).1 u.1 (x l).2 + Nv (x l).1 (x l).2 θ') :=
      hcore θ' _ _ hu.time _
    have hh (e : Fin r) (l : Fin m) (hs : patchValue (κ θ) x₀ u l ∈
        (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z e)).source) :
        DifferentiableAt ℝ (h e) (v l) ∧ Surjective (fderiv ℝ (h e) (v l)) := by
      obtain ⟨hr, hsur⟩ := hret θ hθ (x l).1 u.1 hu.time (x l).2
      rw [val] at hs
      obtain ⟨hc, hci⟩ := mdifferentiableAt_extChartAt_isInvertible _ (z e) hs
      have hm := hc.comp (v l) hr
      refine ⟨mdifferentiableAt_iff_differentiableAt.1 hm, ?_⟩
      have e' : fderiv ℝ (h e) (v l) = (mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
          𝓘(ℝ, Fin (2 * k + 1) → ℝ) (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z e))
          (A.retract (v l))).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
            𝓘(ℝ, Fin (2 * k + 1) → ℝ) A.retract (v l)) :=
        mfderiv_eq_fderiv.symm.trans (mfderiv_comp (v l) hc hr)
      rw [e']
      exact hci.bijective.surjective.comp hsur
    let L (l : Fin m) := Nv (x l).1 (x l).2
    let D₁ (e : Fin r) := fderiv ℝ (h e) (v (p e))
    let D₂ (e : Fin r) := fderiv ℝ (h e) (v (q e))
    have hθd : HasFDerivAt (fun θ' => g (u, θ'))
        (ContinuousLinearMap.pi fun e => (D₁ e).comp (L (p e)) - (D₂ e).comp (L (q e))) θ := by
      refine hasFDerivAt_pi.2 fun e => ?_
      have one (l : Fin m) (hs : patchValue (κ θ) x₀ u l ∈
          (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z e)).source) :
          HasFDerivAt (fun θ' => h e (base (x l).1 u.1 (x l).2 + L l θ'))
            ((fderiv ℝ (h e) (v l)).comp (L l)) θ := by
        have h₁ : HasFDerivAt (h e) (fderiv ℝ (h e) (v l)) (base (x l).1 u.1 (x l).2 + L l θ) :=
          (hh e l hs).1.hasFDerivAt
        exact h₁.comp θ ((L l).hasFDerivAt.const_add _)
      have eq (θ' : Par) : g (u, θ') e =
          h e (base (x (p e)).1 u.1 (x (p e)).2 + L (p e) θ') -
            h e (base (x (q e)).1 u.1 (x (q e)).2 + L (q e) θ') := by
        change extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z e) (patchValue (κ θ') x₀ u (p e)) -
          extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z e) (patchValue (κ θ') x₀ u (q e)) = _
        rw [val, val]
      exact ((one (p e) (hu.source e).1).sub (one (q e) (hu.source e).2)).congr_of_eventuallyEq
        (Eventually.of_forall eq)
    have hθs : Surjective (fderiv ℝ (fun θ' => g (u, θ')) θ) := by
      rw [hθd.fderiv]
      intro w
      have R (e : Fin r) := (hh e (q e) (hu.source e).2).2 (w e)
      choose R hR using R
      obtain ⟨δ, hδ⟩ := hint x hu.injective (Function.extend q (fun e => -R e) 0)
      refine ⟨δ, funext fun e => ?_⟩
      change D₁ e (L (p e) δ) - D₂ e (L (q e) δ) = w e
      rw [show L (p e) δ = _ from hδ (p e), show L (q e) δ = _ from hδ (q e), hq.extend_apply,
        Function.extend_apply' _ _ _ (fun ⟨e', he'⟩ => hpq e e' he'.symm), Pi.zero_apply,
        map_zero, map_neg, zero_sub, neg_neg]
      exact hR e
    have hd := (hsm.differentiableAt hne).hasFDerivAt.comp θ (hasFDerivAt_prodMk_right (𝕜 := ℝ) u θ)
    intro w
    obtain ⟨δ, hδ⟩ := hθs w
    refine ⟨(0, δ), ?_⟩
    rw [← hδ]
    exact DFunLike.congr_fun hd.fderiv.symm δ
  filter_upwards [key] with θ hθ hθB u hu
  exact hθ u ⟨hθB, hu⟩

omit [IsManifold 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Ω] in
theorem exists_isPatchPoint {κ : ι → ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) →
    Ω}
    {ε : ℝ} {T : Set (HandleSphere (k + 1))}
    (hT : ∀ a, ∃ c ∈ T, a ∈ (extChartAt (𝓡 (k + 1 - 1)) c).source) {Z : Set Ω}
    (hZ : ∀ y : Ω, ∃ c ∈ Z, y ∈ (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) c).source)
    (p q : Fin r → Fin m) (x : Fin m → ι × HandleSphere (k + 1)) (hx : Injective x) (t : ℝ)
    (ht : t ∈ Ioo (ε / 2) (1 - ε / 2))
    (e : ∀ j, κ (x (p j)).1 (t, ((x (p j)).2, 0)) = κ (x (q j)).1 (t, ((x (q j)).2, 0))) :
    ∃ (x₀ : Fin m → ι × T) (z : Fin r → Z) (u : ℝ × (Fin m → EuclideanSpace ℝ (Fin (k + 1 - 1)))),
      IsPatchPoint ε κ (fun l => ((x₀ l).1, ((x₀ l).2 : HandleSphere (k + 1)))) (fun j => (z j).1)
          p q u ∧
        u.1 = t ∧ patchPoint (fun l => ((x₀ l).1, ((x₀ l).2 : HandleSphere (k + 1)))) u = x ∧
        (∀ l, u.2 l = extChartAt (𝓡 (k + 1 - 1)) ((x₀ l).2 : HandleSphere (k + 1)) (x l).2) ∧
        patchMap κ (fun l => ((x₀ l).1, ((x₀ l).2 : HandleSphere (k + 1)))) (fun j => (z j).1)
          p q u = 0 := by
  have hc (l : Fin m) : ∃ a : T, (x l).2 ∈ (extChartAt (𝓡 (k + 1 - 1))
      (a : HandleSphere (k + 1))).source := by
    obtain ⟨a, ha, h⟩ := hT (x l).2
    exact ⟨⟨a, ha⟩, h⟩
  choose a ha using hc
  have hz (j : Fin r) : ∃ c : Z, κ (x (p j)).1 (t, ((x (p j)).2, 0)) ∈
      (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) c.1).source := by
    obtain ⟨c, hc, h⟩ := hZ (κ (x (p j)).1 (t, ((x (p j)).2, 0)))
    exact ⟨⟨c, hc⟩, h⟩
  choose z hz using hz
  let u : ℝ × (Fin m → EuclideanSpace ℝ (Fin (k + 1 - 1))) :=
    (t, fun l => extChartAt (𝓡 (k + 1 - 1)) (a l : HandleSphere (k + 1)) (x l).2)
  have hpts : patchPoint (fun l => ((x l).1, (a l : HandleSphere (k + 1)))) u = x := funext fun l =>
    Prod.ext rfl ((extChartAt (𝓡 (k + 1 - 1)) (a l : HandleSphere (k + 1))).left_inv (ha l))
  have value (l : Fin m) : patchValue κ (fun l => ((x l).1, (a l : HandleSphere (k + 1)))) u l =
      κ (x l).1 (t, ((x l).2, 0)) := by
    change κ (patchPoint _ u l).1 (t, ((patchPoint _ u l).2, 0)) = _
    rw [congrFun hpts l]
  refine ⟨fun l => ((x l).1, a l), z, u, ⟨ht, fun l => PartialEquiv.map_source _ (ha l),
    by rw [hpts]; exact hx, fun j => ?_⟩, rfl, hpts, fun _ => rfl, funext fun j => ?_⟩
  · rw [value, value, ← e j]
    exact ⟨hz j, hz j⟩
  · change extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z j).1 (patchValue κ _ u (p j)) -
      extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z j).1 (patchValue κ _ u (q j)) = 0
    rw [value, value, e j, sub_self]

theorem not_surjective_of_patch (hlt : 1 + m * k < r * (2 * k + 1))
    (f : (ℝ × (Fin m → EuclideanSpace ℝ (Fin (k + 1 - 1)))) →L[ℝ] (Fin r → Fin (2 * k + 1) → ℝ))
    (hf : Surjective f) : False := by
  have h := LinearMap.finrank_le_finrank_of_surjective (f := f.toLinearMap) hf
  rw [finrank_prod, finrank_self, finrank_pi_fintype, finrank_pi_fintype] at h
  simp only [finrank_euclideanSpace_fin, finrank_pi_fintype, finrank_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.add_sub_cancel] at h
  omega

def IsPatchRegular (ε : ℝ) (κ : ι → ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) → Ω)
    (T : Set (HandleSphere (k + 1))) (Z : Set Ω) (p q : Fin r → Fin m) : Prop :=
  ∀ (x₀ : Fin m → ι × T) (z : Fin r → Z) (u),
    IsPatchPoint ε κ (fun l => ((x₀ l).1, ((x₀ l).2 : HandleSphere (k + 1)))) (fun j => (z j).1)
      p q u →
    patchMap κ (fun l => ((x₀ l).1, ((x₀ l).2 : HandleSphere (k + 1)))) (fun j => (z j).1) p q u
      = 0 →
    Surjective (fderiv ℝ (patchMap κ (fun l => ((x₀ l).1, ((x₀ l).2 : HandleSphere (k + 1))))
      (fun j => (z j).1) p q) u)

variable {κ : ι → ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) → Ω} {ε : ℝ}
  {T : Set (HandleSphere (k + 1))} {Z : Set Ω}

theorem contDiffAt_patchMap
    (hκ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (κ i))
    (x₀ : Fin m → ι × HandleSphere (k + 1)) (z : Fin r → Ω) (p q : Fin r → Fin m)
    (u : ℝ × (Fin m → EuclideanSpace ℝ (Fin (k + 1 - 1))))
    (hu : IsPatchPoint ε κ x₀ z p q u) : ContDiffAt ℝ ∞ (patchMap κ x₀ z p q) u := by
  have h := contDiffAt_patchMap_family (Par := ℝ) (fun _ => κ) x₀ z p q u 0
    (fun i _ => ((hκ i).comp contMDiff_snd).contMDiffAt)
    hu.target hu.source
  exact h.comp u ((contDiff_prodMk_left (𝕜 := ℝ) (0 : ℝ)).contDiffAt)

theorem hasMFDerivAt_patchInclusion (c : HandleSphere (k + 1)) (t : ℝ)
    (a : EuclideanSpace ℝ (Fin (k + 1 - 1)))
    (ha : a ∈ (extChartAt (𝓡 (k + 1 - 1)) c).target) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1 - 1))))
      (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k))
      (fun v : ℝ × EuclideanSpace ℝ (Fin (k + 1 - 1)) =>
        (v.1, ((extChartAt (𝓡 (k + 1 - 1)) c).symm v.2,
          (0 : EuclideanSpace ℝ (Fin (k + 1)))))) (t, a)
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (k + 1 - 1)))).prod
        (((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1 - 1))) (𝓡 (k + 1 - 1))
          (extChartAt (𝓡 (k + 1 - 1)) c).symm a).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (k + 1 - 1))))).prod 0)) := by
  have h : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1 - 1))) (𝓡 (k + 1 - 1))
      (extChartAt (𝓡 (k + 1 - 1)) c).symm a
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1 - 1))) (𝓡 (k + 1 - 1))
        (extChartAt (𝓡 (k + 1 - 1)) c).symm a) :=
    (((contMDiffOn_extChartAt_symm (I := 𝓡 (k + 1 - 1)) (n := ∞) c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds ha)).mdifferentiableAt (by simp)).hasMFDerivAt
  exact (hasMFDerivAt_fst (x := (t, a))).prodMk
    ((h.comp (t, a) (hasMFDerivAt_snd (x := (t, a)))).prodMk
      (hasMFDerivAt_const (0 : EuclideanSpace ℝ (Fin (k + 1))) (t, a)))

theorem bijective_sub_mfderiv_of_patch
    (hκ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (κ i))
    (x₀ : Fin 2 → ι × HandleSphere (k + 1)) (z : Fin 1 → Ω)
    (u : ℝ × (Fin 2 → EuclideanSpace ℝ (Fin (k + 1 - 1))))
    (hu : IsPatchPoint ε κ x₀ z (fun _ => 0) (fun _ => 1) u)
    (hz : patchMap κ x₀ z (fun _ => 0) (fun _ => 1) u = 0)
    (hs : Surjective (fderiv ℝ (patchMap κ x₀ z (fun _ => 0) (fun _ => 1)) u))
    (t : ℝ) (x y : ι × HandleSphere (k + 1)) (hut : u.1 = t) (hx : patchPoint x₀ u 0 = x)
    (hy : patchPoint x₀ u 1 = y) :
    Bijective fun v : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
      (show Fin (2 * k + 1) → ℝ from
        mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (κ x.1)
          (t, (x.2, 0)) (v.1, (v.2.1, 0))) -
      (show Fin (2 * k + 1) → ℝ from
        mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (κ y.1)
          (t, (y.2, 0)) (v.1, (v.2.2, 0))) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  subst hut hx hy
  let ψ (l : Fin 2) := (extChartAt (𝓡 (k + 1 - 1)) (x₀ l).2).symm
  let c := extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z 0)
  have hψ (l : Fin 2) : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1 - 1))) (𝓡 (k + 1 - 1))
      (ψ l) (u.2 l)).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 (k + 1 - 1)) (hu.target l)
    rwa [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] at h
  let A' (l : Fin 2) : EuclideanSpace ℝ (Fin (k + 1 - 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (k + 1 - 1)) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1 - 1))) (𝓡 (k + 1 - 1)) (ψ l) (u.2 l)
  let DK (l : Fin 2) : (ℝ × EuclideanSpace ℝ (Fin (k + 1 - 1)) ×
      EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] (Fin (2 * k + 1) → ℝ) :=
    mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
      (κ (patchPoint x₀ u l).1) (u.1, ((patchPoint x₀ u l).2, 0))
  let Dc (l : Fin 2) : (Fin (2 * k + 1) → ℝ) →L[ℝ] (Fin (2 * k + 1) → ℝ) :=
    mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) c (patchValue κ x₀ u l)
  have hsl (l : Fin 2) (hs : patchValue κ x₀ u l ∈ c.source) :
      HasFDerivAt (fun v : ℝ × EuclideanSpace ℝ (Fin (k + 1 - 1)) =>
          c (κ (x₀ l).1 (v.1, (ψ l v.2, 0))))
        ((Dc l).comp ((DK l).comp ((ContinuousLinearMap.fst ℝ ℝ _).prod
          (((A' l).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod 0)))) (u.1, u.2 l) := by
    have hinc := hasMFDerivAt_patchInclusion (x₀ l).2 u.1 (u.2 l) (hu.target l)
    have hK' : HasMFDerivAt (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
        (κ (x₀ l).1) (u.1, ((patchPoint x₀ u l).2, 0)) (DK l) :=
      ((hκ _).mdifferentiableAt hne).hasMFDerivAt
    have hc' : HasMFDerivAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) c
        (κ (x₀ l).1 (u.1, ((patchPoint x₀ u l).2, 0))) (Dc l) :=
      (mdifferentiableAt_extChartAt_isInvertible _ _ hs).1.hasMFDerivAt
    have h := hc'.comp (u.1, u.2 l) (hK'.comp (u.1, u.2 l) hinc)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.hasFDerivAt
  have hsr := hu.source 0
  have hg' : HasFDerivAt (patchMap κ x₀ z (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1))
      (ContinuousLinearMap.pi fun _ : Fin 1 =>
        ((Dc 0).comp ((DK 0).comp ((ContinuousLinearMap.fst ℝ ℝ _).prod
            (((A' 0).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod 0)))).comp
          ((ContinuousLinearMap.fst ℝ ℝ _).prod ((ContinuousLinearMap.proj 0).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → EuclideanSpace ℝ (Fin (k + 1 - 1)))))) -
        ((Dc 1).comp ((DK 1).comp ((ContinuousLinearMap.fst ℝ ℝ _).prod
            (((A' 1).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod 0)))).comp
          ((ContinuousLinearMap.fst ℝ ℝ _).prod ((ContinuousLinearMap.proj 1).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → EuclideanSpace ℝ (Fin (k + 1 - 1))))))) u := by
    refine hasFDerivAt_pi.2 fun j => ?_
    have pr (l : Fin 2) : HasFDerivAt (fun u' : ℝ × (Fin 2 → EuclideanSpace ℝ (Fin (k + 1 - 1))) =>
        (u'.1, u'.2 l)) ((ContinuousLinearMap.fst ℝ ℝ _).prod ((ContinuousLinearMap.proj l).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → EuclideanSpace ℝ (Fin (k + 1 - 1)))))) u :=
      hasFDerivAt_fst.prodMk
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 =>
          EuclideanSpace ℝ (Fin (k + 1 - 1))) l).hasFDerivAt.comp u hasFDerivAt_snd)
    have j0 : j = 0 := Subsingleton.elim _ _
    subst j0
    exact ((hsl 0 hsr.1).comp u (pr 0)).sub ((hsl 1 hsr.2).comp u (pr 1))
  rw [hg'.fderiv] at hs
  have same : patchValue κ x₀ u 0 = patchValue κ x₀ u 1 := by
    have h := congrFun hz 0
    change c (patchValue κ x₀ u 0) - c (patchValue κ x₀ u 1) = 0 at h
    exact c.injOn hsr.1 hsr.2 (sub_eq_zero.1 h)
  have hDc : Dc 1 = Dc 0 := by
    change mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) c (patchValue κ x₀ u 1) =
      mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) c (patchValue κ x₀ u 0)
    rw [same]
  have hci : (Dc 0).IsInvertible := (mdifferentiableAt_extChartAt_isInvertible _ _ hsr.1).2
  let T₀ : (ℝ × EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1 - 1))) →
      Fin (2 * k + 1) → ℝ := fun v => DK 0 (v.1, (v.2.1, 0)) - DK 1 (v.1, (v.2.2, 0))
  have surj : Surjective T₀ := by
    intro v
    obtain ⟨a, ha⟩ := hs fun _ => Dc 0 v
    refine ⟨(a.1, A' 0 (a.2 0), A' 1 (a.2 1)), hci.injective ?_⟩
    have h := congrFun ha 0
    change Dc 0 (DK 0 (a.1, (A' 0 (a.2 0), 0))) -
      Dc 1 (DK 1 (a.1, (A' 1 (a.2 1), 0))) = Dc 0 v at h
    change Dc 0 (DK 0 (a.1, (A' 0 (a.2 0), 0)) - DK 1 (a.1, (A' 1 (a.2 1), 0))) = Dc 0 v
    rw [map_sub, ← h, hDc]
  let TL : (ℝ × EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1 - 1))) →ₗ[ℝ]
      Fin (2 * k + 1) → ℝ :=
    (DK 0).toLinearMap ∘ₗ (LinearMap.fst ℝ ℝ _).prod
        (((LinearMap.fst ℝ _ _) ∘ₗ LinearMap.snd ℝ ℝ _).prod 0) -
      (DK 1).toLinearMap ∘ₗ (LinearMap.fst ℝ ℝ _).prod
        (((LinearMap.snd ℝ _ _) ∘ₗ LinearMap.snd ℝ ℝ _).prod 0)
  have hr : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (k + 1 - 1)) ×
      EuclideanSpace ℝ (Fin (k + 1 - 1))) = finrank ℝ (Fin (2 * k + 1) → ℝ) := by
    rw [finrank_prod, finrank_prod, finrank_self, finrank_euclideanSpace_fin, finrank_fin_fun]
    omega
  have bij : Bijective TL :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).2 surj, surj⟩
  exact bij

theorem finite_and_unique_and_transverse [Finite ι]
    (hκ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (κ i))
    [T2Space Ω]
    (hT : ∀ a, ∃ c ∈ T, a ∈ (extChartAt (𝓡 (k + 1 - 1)) c).source)
    (hZ : ∀ y : Ω, ∃ c ∈ Z, y ∈ (extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) c).source)
    (h2 : IsPatchRegular (m := 2) (r := 1) ε κ T Z (fun _ => 0) fun _ => 1)
    (h3 : IsPatchRegular (m := 3) (r := 2) ε κ T Z (fun _ => 0) Fin.succ)
    (h4 : IsPatchRegular (m := 4) (r := 2) ε κ T Z ![0, 2] ![1, 3])
    [TopologicalSpace ι] [DiscreteTopology ι]
    (hmid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ι × HandleSphere (k + 1), x ≠ y →
      κ x.1 (t, (x.2, 0)) = κ y.1 (t, (y.2, 0)) → t ∈ Ioo (ε / 2) (1 - ε / 2))
    (hdiag : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ι × HandleSphere (k + 1),
      ∀ᶠ w in 𝓝 ((t, x, x) : ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))),
        κ w.2.1.1 (w.1, (w.2.1.2, 0)) = κ w.2.2.1 (w.1, (w.2.2.2, 0)) → w.2.1 = w.2.2) :
    {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ∃ x y : ι × HandleSphere (k + 1), x ≠ y ∧
        κ x.1 (t, (x.2, 0)) = κ y.1 (t, (y.2, 0))}.Finite ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x y x' y' : ι × HandleSphere (k + 1), x ≠ y →
        κ x.1 (t, (x.2, 0)) = κ y.1 (t, (y.2, 0)) → x' ≠ y' →
        κ x'.1 (t, (x'.2, 0)) = κ y'.1 (t, (y'.2, 0)) → x' = x ∧ y' = y ∨ x' = y ∧ y' = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ι × HandleSphere (k + 1), x ≠ y →
        κ x.1 (t, (x.2, 0)) = κ y.1 (t, (y.2, 0)) →
          Bijective fun v : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
            (show Fin (2 * k + 1) → ℝ from
              mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (κ x.1)
                (t, (x.2, 0)) (v.1, (v.2.1, 0))) -
            (show Fin (2 * k + 1) → ℝ from
              mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (κ y.1)
                (t, (y.2, 0)) (v.1, (v.2.2, 0))) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let core (t : ℝ) (x : ι × HandleSphere (k + 1)) := κ x.1 (t, (x.2, 0))
  have double (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x y : ι × HandleSphere (k + 1)) (hxy : x ≠ y)
      (e : core t x = core t y) :=
    exists_isPatchPoint (κ := κ) hT hZ (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) ![x, y]
      (by
        intro i j h
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact absurd h hxy
          | exact absurd h.symm hxy)
      t (hmid t ht x y hxy e) (fun _ => e)
  have triple (t : ℝ) (ht : t ∈ Ioo (ε / 2) (1 - ε / 2)) (a b c : ι × HandleSphere (k + 1))
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (e₁ : core t a = core t b)
      (e₂ : core t a = core t c) : False := by
    have hx : Injective ![a, b, c] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h hab
        | exact absurd h.symm hab
        | exact absurd h hac
        | exact absurd h.symm hac
        | exact absurd h hbc
        | exact absurd h.symm hbc
    obtain ⟨x₀, z, u, hu, -, -, -, hg⟩ := exists_isPatchPoint (κ := κ) hT hZ (fun _ : Fin 2 => 0)
      Fin.succ ![a, b, c] hx t ht (fun j => by fin_cases j <;> assumption)
    exact not_surjective_of_patch (by omega) _ (h3 x₀ z u hu hg)
  have quad (t : ℝ) (ht : t ∈ Ioo (ε / 2) (1 - ε / 2)) (a b c d : ι × HandleSphere (k + 1))
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (e₁ : core t a = core t b) (e₂ : core t c = core t d) : False := by
    have hx : Injective ![a, b, c, d] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h hab
        | exact absurd h.symm hab
        | exact absurd h hac
        | exact absurd h.symm hac
        | exact absurd h had
        | exact absurd h.symm had
        | exact absurd h hbc
        | exact absurd h.symm hbc
        | exact absurd h hbd
        | exact absurd h.symm hbd
        | exact absurd h hcd
        | exact absurd h.symm hcd
    obtain ⟨x₀, z, u, hu, -, -, -, hg⟩ := exists_isPatchPoint (κ := κ) hT hZ ![0, 2] ![1, 3]
      ![a, b, c, d] hx t ht (fun j => by fin_cases j <;> assumption)
    exact not_surjective_of_patch (by omega) _ (h4 x₀ z u hu hg)
  refine ⟨?_, fun t ht x y x' y' hxy e₁ hxy' e₂ => ?_, fun t ht x y hxy e => ?_⟩
  rotate_left
  · have m := hmid t ht x y hxy e₁
    by_cases h₁ : x' = x
    · subst h₁
      by_cases h₂ : y' = y
      · exact Or.inl ⟨rfl, h₂⟩
      exact (triple t m x' y y' hxy hxy' (Ne.symm h₂) e₁ e₂).elim
    by_cases h₂ : x' = y
    · subst h₂
      by_cases h₃ : y' = x
      · exact Or.inr ⟨rfl, h₃⟩
      exact (triple t m x' x y' hxy.symm hxy' (Ne.symm h₃) e₁.symm e₂).elim
    by_cases h₃ : y' = x
    · subst h₃
      exact (triple t m y' y x' hxy (Ne.symm h₁) (Ne.symm h₂) e₁ e₂.symm).elim
    by_cases h₄ : y' = y
    · subst h₄
      exact (triple t m y' x x' hxy.symm (Ne.symm h₂) (Ne.symm h₁) e₁.symm e₂.symm).elim
    exact (quad t m x y x' y' hxy (Ne.symm h₁) (Ne.symm h₃) (Ne.symm h₂) (Ne.symm h₄) hxy'
      e₁ e₂).elim
  · obtain ⟨x₀, z, u, hu, hut, hpts, -, hg⟩ := double t ht x y hxy e
    exact bijective_sub_mfderiv_of_patch hκ _ _ u hu hg (h2 x₀ z u hu hg) t x y hut
      (congrFun hpts 0) (congrFun hpts 1)
  · let E : Set (ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))) :=
      {w | w.1 ∈ Icc (0 : ℝ) 1 ∧ w.2.1 ≠ w.2.2 ∧ core w.1 w.2.1 = core w.1 w.2.2}
    have hcc : Continuous fun w : ℝ × (ι × HandleSphere (k + 1)) => core w.1 w.2 := by
      have c : Continuous fun w : (ℝ × HandleSphere (k + 1)) × ι => core w.1.1 (w.2, w.1.2) :=
        continuous_prod_of_discrete_right.2 fun i =>
          (hκ i).continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
      exact c.comp ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
        (continuous_fst.comp continuous_snd))
    have hEc : IsCompact E := by
      let N : Set (ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))) :=
        interior {w | core w.1 w.2.1 = core w.1 w.2.2 → w.2.1 = w.2.2}
      have eE : E = (Icc (0 : ℝ) 1 ×ˢ univ) ∩ {w | core w.1 w.2.1 = core w.1 w.2.2} ∩ Nᶜ := by
        ext w
        constructor
        · rintro ⟨ht, hxy, e⟩
          exact ⟨⟨⟨ht, mem_univ _⟩, e⟩, fun h => hxy (interior_subset
            (s := {w : ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1)) |
              core w.1 w.2.1 = core w.1 w.2.2 → w.2.1 = w.2.2}) h e)⟩
        · rintro ⟨⟨⟨ht, -⟩, e⟩, hN⟩
          refine ⟨ht, fun h => hN ?_, e⟩
          obtain ⟨t, x, y⟩ := w
          obtain rfl : x = y := h
          exact mem_interior_iff_mem_nhds.2 ((hdiag t ht x).mono fun w hw => hw)
      rw [eE]
      refine ((isCompact_Icc.prod isCompact_univ).inter_right (isClosed_eq ?_ ?_)).inter_right
        isOpen_interior.isClosed_compl
      · exact hcc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      · exact hcc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have iso : ∀ w₀ ∈ E, ∀ᶠ w' in 𝓝 w₀, w' ∈ E → w' = w₀ := by
      rintro ⟨t, x, y⟩ ⟨ht, hxy, e⟩
      obtain ⟨x₀, z, u, hu, hut, hpts, hchart, hg⟩ := double t ht x y hxy e
      have hs := h2 x₀ z u hu hg
      have hsm := contDiffAt_patchMap hκ _ _ _ _ u hu
      have hr : finrank ℝ (ℝ × (Fin 2 → EuclideanSpace ℝ (Fin (k + 1 - 1)))) =
          finrank ℝ (Fin 1 → Fin (2 * k + 1) → ℝ) := by
        rw [finrank_prod, finrank_self, finrank_pi_fintype, finrank_pi_fintype]
        simp only [finrank_euclideanSpace_fin, finrank_pi_fintype, finrank_self, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.add_sub_cancel]
        omega
      set Φ := patchMap κ (fun l => ((x₀ l).1, ((x₀ l).2 : HandleSphere (k + 1))))
        (fun j => (z j).1) (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) with hΦ
      have bij : Bijective (fderiv ℝ Φ u) :=
        ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
          (f := (fderiv ℝ Φ u).toLinearMap)).2 hs, hs⟩
      let Le := (LinearEquiv.ofBijective (fderiv ℝ Φ u).toLinearMap bij).toContinuousLinearEquiv
      have hd : HasFDerivAt Φ (Le : (ℝ × (Fin 2 → EuclideanSpace ℝ (Fin (k + 1 - 1)))) →L[ℝ]
          Fin 1 → Fin (2 * k + 1) → ℝ) u := (hsm.differentiableAt hne).hasFDerivAt
      set P := hsm.toOpenPartialHomeomorph Φ hd hne with hP
      have hmem : P.source ∈ 𝓝 u :=
        P.open_source.mem_nhds (hsm.mem_toOpenPartialHomeomorph_source hd hne)
      let back (w' : ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))) :
          ℝ × (Fin 2 → EuclideanSpace ℝ (Fin (k + 1 - 1))) :=
        (w'.1, ![extChartAt (𝓡 (k + 1 - 1)) ((x₀ 0).2 : HandleSphere (k + 1)) w'.2.1.2,
          extChartAt (𝓡 (k + 1 - 1)) ((x₀ 1).2 : HandleSphere (k + 1)) w'.2.2.2])
      have hb0 : back (t, x, y) = u := by
        refine Prod.ext hut.symm (funext fun l => ?_)
        fin_cases l
        · exact (hchart 0).symm
        · exact (hchart 1).symm
      have src (l : Fin 2) : (![x, y] l).2 ∈ (extChartAt (𝓡 (k + 1 - 1))
          ((x₀ l).2 : HandleSphere (k + 1))).source := by
        have h := hu.target l
        have e := congrArg Prod.snd (congrFun hpts l)
        rw [← e]
        exact PartialEquiv.map_target _ h
      have c₀ : ContinuousAt (fun w' : ℝ × (ι × HandleSphere (k + 1)) ×
          (ι × HandleSphere (k + 1)) => w'.2.1.2) (t, x, y) := by fun_prop
      have c₁ : ContinuousAt (fun w' : ℝ × (ι × HandleSphere (k + 1)) ×
          (ι × HandleSphere (k + 1)) => w'.2.2.2) (t, x, y) := by fun_prop
      have hbc : ContinuousAt back (t, x, y) := by
        refine continuousAt_fst.prodMk (continuousAt_pi.2 fun l => ?_)
        fin_cases l
        · exact ContinuousAt.comp (g := extChartAt (𝓡 (k + 1 - 1))
            ((x₀ 0).2 : HandleSphere (k + 1))) (f := fun w' : ℝ × (ι × HandleSphere (k + 1)) ×
              (ι × HandleSphere (k + 1)) => w'.2.1.2) (x := (t, x, y))
            (continuousAt_extChartAt' (src 0)) c₀
        · exact ContinuousAt.comp (g := extChartAt (𝓡 (k + 1 - 1))
            ((x₀ 1).2 : HandleSphere (k + 1))) (f := fun w' : ℝ × (ι × HandleSphere (k + 1)) ×
              (ι × HandleSphere (k + 1)) => w'.2.2.2) (x := (t, x, y))
            (continuousAt_extChartAt' (src 1)) c₁
      have h₁ : ∀ᶠ w' in 𝓝 ((t, x, y) : ℝ × (ι × HandleSphere (k + 1)) ×
          (ι × HandleSphere (k + 1))), back w' ∈ P.source :=
        hbc.preimage_mem_nhds (hb0.symm ▸ hmem)
      have h₂ : ∀ᶠ w' in 𝓝 ((t, x, y) : ℝ × (ι × HandleSphere (k + 1)) ×
          (ι × HandleSphere (k + 1))), w'.2.1.2 ∈ (extChartAt (𝓡 (k + 1 - 1))
            ((x₀ 0).2 : HandleSphere (k + 1))).source ∧ w'.2.2.2 ∈ (extChartAt (𝓡 (k + 1 - 1))
            ((x₀ 1).2 : HandleSphere (k + 1))).source :=
        Filter.Eventually.and (c₀.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds (src 0)))
          (c₁.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds (src 1)))
      have h₃ : ∀ᶠ w' in 𝓝 ((t, x, y) : ℝ × (ι × HandleSphere (k + 1)) ×
          (ι × HandleSphere (k + 1))), w'.2.1.1 = x.1 ∧ w'.2.2.1 = y.1 := by
        have o (i : ι) : IsOpen ({i} : Set ι) := isOpen_discrete _
        have d₀ : ContinuousAt (fun w' : ℝ × (ι × HandleSphere (k + 1)) ×
            (ι × HandleSphere (k + 1)) => w'.2.1.1) (t, x, y) := by fun_prop
        have d₁ : ContinuousAt (fun w' : ℝ × (ι × HandleSphere (k + 1)) ×
            (ι × HandleSphere (k + 1)) => w'.2.2.1) (t, x, y) := by fun_prop
        exact Filter.Eventually.and (d₀.preimage_mem_nhds ((o _).mem_nhds (mem_singleton x.1)))
          (d₁.preimage_mem_nhds ((o _).mem_nhds (mem_singleton y.1)))
      filter_upwards [h₁, h₂, h₃] with w' hw₁ hw₂ hw₃ hwE
      obtain ⟨t', x', y'⟩ := w'
      have ex : patchPoint (fun l => ((x₀ l).1, ((x₀ l).2 : HandleSphere (k + 1))))
          (back (t', x', y')) = ![x', y'] := by
        have f0 : (x₀ 0).1 = x.1 := congrArg Prod.fst (congrFun hpts 0)
        have f1 : (x₀ 1).1 = y.1 := congrArg Prod.fst (congrFun hpts 1)
        funext l
        fin_cases l
        · exact Prod.ext (f0.trans hw₃.1.symm) (PartialEquiv.left_inv _ hw₂.1)
        · exact Prod.ext (f1.trans hw₃.2.symm) (PartialEquiv.left_inv _ hw₂.2)
      have hz : Φ (back (t', x', y')) = 0 := by
        funext j
        have value (l : Fin 2) : patchValue κ (fun l => ((x₀ l).1,
              ((x₀ l).2 : HandleSphere (k + 1)))) (back (t', x', y')) l = core t' (![x', y'] l) :=
                  by
          change κ (patchPoint _ (back (t', x', y')) l).1
            (t', ((patchPoint _ (back (t', x', y')) l).2, 0)) = _
          rw [congrFun ex l]
        change extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z j).1
            (patchValue κ _ (back (t', x', y')) 0) -
          extChartAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (z j).1
            (patchValue κ _ (back (t', x', y')) 1) = 0
        rw [value, value]
        exact sub_eq_zero.2 (congrArg _ hwE.2.2)
      have eu : back (t', x', y') = u :=
        P.injOn hw₁ (hsm.mem_toOpenPartialHomeomorph_source hd hne) (hz.trans hg.symm)
      have et : t' = t := (congrArg Prod.fst eu).trans hut
      have ep := ex.symm.trans (eu ▸ hpts)
      exact Prod.ext et (Prod.ext (congrFun ep 0) (congrFun ep 1))
    have hfin : E.Finite := by
      choose U hU hUE using fun w (hw : w ∈ E) => eventually_iff_exists_mem.1 (iso w hw)
      obtain ⟨s, hs⟩ := hEc.elim_nhds_subcover' (fun w hw => U w hw) hU
      refine (s.finite_toSet.image Subtype.val).subset fun w hw => ?_
      obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 (hs hw)
      exact ⟨v, hv, (hUE v.1 v.2 w h hw).symm⟩
    refine (hfin.image Prod.fst).subset fun t ht => ?_
    obtain ⟨ht, x, y, hxy, e⟩ := ht
    exact ⟨(t, x, y), ⟨ht, hxy, e⟩, rfl⟩

end Novikov.WallSurgery.Odd
