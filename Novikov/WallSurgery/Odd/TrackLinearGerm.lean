module

public import Novikov.WallSurgery.Odd.TrackDefs
public import Novikov.WallSurgery.Odd.FingerModel
public import Novikov.WallSurgery.Odd.FingerStraightGerm
public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.WallSurgery.Odd.TrackGermIsotopy

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

theorem fderiv_eq_of_eventuallyEq_comp_of_injective_mfderiv {E E' H' M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
    {f g : E → M} {φ : E → E} {D : E →L[ℝ] E}
    (hfd : MDifferentiableAt 𝓘(ℝ, E) J f 0) (hfi : Injective (mfderiv 𝓘(ℝ, E) J f 0))
    (hφd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ 0) (hφ0 : φ 0 = 0) (hev : g =ᶠ[𝓝 0] f ∘ φ)
    (hD : ∀ v, (show E →L[ℝ] E' from mfderiv 𝓘(ℝ, E) J g 0) v =
      (show E →L[ℝ] E' from mfderiv 𝓘(ℝ, E) J f 0) (D v)) :
    fderiv ℝ φ 0 = D := by
  have h₃ : HasMFDerivAt 𝓘(ℝ, E) J f (φ 0) (mfderiv 𝓘(ℝ, E) J f 0) := by
    rw [hφ0]
    exact hfd.hasMFDerivAt
  have h₄ := (h₃.comp (0 : E) hφd.hasMFDerivAt).congr_of_eventuallyEq hev
  refine ContinuousLinearMap.ext fun v => hfi ?_
  have h₅ := DFunLike.congr_fun h₄.mfderiv v
  rw [mfderiv_eq_fderiv] at h₅
  exact h₅.symm.trans (hD v)

section

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

theorem exists_linearGermTrack
    (P : DegreeOneNormalMap.{u} w U A ξ k z) {ι : Type} [Fintype ι]
    (h : ι → FramedTube U P.map k) (hh : P.IsTubeSystem h) (i : ι) (b : Bool)
    (Θ : FingerSpace k → P.manifold)
    (hΘs : ContMDiff 𝓘(ℝ, FingerSpace k) (manifoldModel (2 * k + 1)) ∞ Θ)
    (c₀ : FingerSpace k) (C : F₂ →L[ℝ] FingerSpace k) (B : F₁ →L[ℝ] FingerSpace k) {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hcore : ∀ y : F₂, ‖y‖ ≤ r₀ → (h i (capSphere' b y, 0)).1.1 = Θ (c₀ + C y))
    (horient : ∃ D : (F₂ × F₁) →L[ℝ] (F₂ × F₁), 0 < D.det ∧ ∀ v : F₂ × F₁,
      (show (F₂ × F₁) →L[ℝ] (Fin (2 * k + 1) → ℝ) from
        mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1))
          (fun q : F₂ × F₁ => Θ (c₀ + C q.1 + B q.2)) 0) v =
      (show (F₂ × F₁) →L[ℝ] (Fin (2 * k + 1) → ℝ) from
        mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1))
          (fun q : F₂ × F₁ => (h i (capPar b q)).1.1) 0) (D v)) :
    ∃ Ξ : ℝ × (HandleSphere (k + 1) × F₁) → HandleSphere (k + 1) × F₁,
      ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) (tubeModel (k + 1) k) ∞ Ξ ∧
      (∀ τ, IsLocalDiffeomorph (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ fun p => Ξ (τ, p)) ∧
      (∀ p, Ξ (0, p) = p) ∧ (∀ τ a, Ξ (τ, (a, 0)) = (a, 0)) ∧
      (∀ τ a v, a ∉ capSphere' b '' closedBall (0 : F₂) r₀ → Ξ (τ, (a, v)) = (a, v)) ∧
      ∃ ρ > 0, ∀ (y : F₂) (v : F₁), ‖y‖ ≤ ρ → ‖v‖ ≤ ρ →
        (h i (Ξ (1, (capSphere' b y, v)))).1.1 = Θ (c₀ + C y + B v) := by
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set H : HandleSphere (k + 1) × F₁ → P.manifold := fun p => (h i p).1.1 with hH
  have hHloc : IsLocalDiffeomorph (Normal.tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞ H :=
    (hh.framed i).isSmoothOpenEmbedding.isLocalDiffeomorph
  set f : F₂ × F₁ → P.manifold := fun x => H (capPar b x) with hf
  set g : F₂ × F₁ → P.manifold := fun x => Θ (c₀ + C x.1 + B x.2) with hg
  have hgs : ContMDiff 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1)) ∞ g := by
    have ha : ContDiff ℝ ∞ fun x : F₂ × F₁ => c₀ + C x.1 + B x.2 :=
      (contDiff_const.add (C.contDiff.comp contDiff_fst)).add (B.contDiff.comp contDiff_snd)
    exact hΘs.comp ha.contMDiff
  have hfg : ∀ y : F₂, ‖y‖ ≤ r₀ → g (y, 0) = f (y, 0) := by
    intro y hy
    change Θ (c₀ + C y + B 0) = (h i (capSphere' b y, 0)).1.1
    rw [map_zero, add_zero, hcore y hy]
  set p₀ : HandleSphere (k + 1) × F₁ := capPar b 0 with hp₀
  set e := (hHloc p₀).localInverse with he
  have hes : H p₀ ∈ e.source := (hHloc p₀).localInverse_mem_source
  have het : p₀ ∈ e.target := (hHloc p₀).localInverse_mem_target
  have hleft : ∀ q ∈ e.target, e (H q) = q := fun q hq => (hHloc p₀).localInverse_left_inv hq
  have hright : ∀ x ∈ e.source, H (e x) = x := fun x hx => (hHloc p₀).localInverse_right_inv hx
  have hg0 : g 0 = H p₀ := hfg 0 (by rw [norm_zero]; exact hr₀.le)
  set W : Set (F₂ × F₁) := {x | g x ∈ e.source ∧ e (g x) ∈ capDomain (m := k) b} with hW
  have hWo : IsOpen W := by
    have h₁ : IsOpen (e.source ∩ e ⁻¹' capDomain (m := k) b) :=
      e.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage e.open_source (isOpen_capDomain b)
    exact h₁.preimage hgs.continuous
  have h0W : (0 : F₂ × F₁) ∈ W := by
    refine ⟨hg0 ▸ hes, ?_⟩
    rw [hg0, hleft _ het]
    exact capPar_mem_capDomain b 0
  set φ : F₂ × F₁ → F₂ × F₁ := fun x => capCoord b (e (g x)) with hφ
  have hφm : ∀ x ∈ W, ContMDiffAt 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, F₂ × F₁) ∞ φ x := by
    intro x hx
    have h₁ : ContMDiffAt (manifoldModel (2 * k + 1)) (Normal.tubeModel (k + 1) k) ∞ e (g x) :=
      e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hx.1)
    have h₂ : ContMDiffAt (Normal.tubeModel (k + 1) k) 𝓘(ℝ, F₂ × F₁) ∞ (capCoord (d := k) (m := k) b) (e (g x)) :=
      (contMDiffOn_capCoord b).contMDiffAt ((isOpen_capDomain b).mem_nhds hx.2)
    exact h₂.comp x (h₁.comp x (hgs x))
  have hfφ : ∀ x ∈ W, f (φ x) = g x := by
    intro x hx
    change H (capPar b (capCoord b (e (g x)))) = g x
    rw [capPar_capCoord hx.2, hright _ hx.1]
  have hφ0 : φ 0 = 0 := by
    change capCoord b (e (g 0)) = 0
    rw [hg0, hleft _ het, hp₀, capCoord_capPar]
  obtain ⟨r₁, hr₁, h1W⟩ := Metric.isOpen_iff.1 hWo 0 h0W
  have htar : IsOpen (capPar (d := k) (m := k) b ⁻¹' e.target) :=
    e.open_target.preimage (contMDiff_capPar b).continuous
  obtain ⟨r₂, hr₂, h2W⟩ := Metric.isOpen_iff.1 htar 0 het
  set r₃ := min (min r₁ r₂) r₀ with hr₃
  have hr₃0 : 0 < r₃ := lt_min (lt_min hr₁ hr₂) hr₀
  have hφs : ContDiffOn ℝ ∞ φ (ball 0 r₃) := fun x hx =>
    (hφm x (h1W (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
      hx))).contDiffAt.contDiffWithinAt
  have hφc : ∀ y : F₂, ‖y‖ < r₃ → φ (y, 0) = (y, 0) := by
    intro y hy
    have hy' : (y, (0 : F₁)) ∈ ball (0 : F₂ × F₁) r₂ := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    change capCoord b (e (g (y, 0))) = (y, 0)
    have hle : ‖y‖ ≤ r₀ := hy.le.trans (min_le_right _ _)
    rw [hfg y hle]
    change capCoord b (e (H (capPar b (y, 0)))) = (y, 0)
    rw [hleft _ (h2W hy'), capCoord_capPar]
  have hcp : ∀ x : F₂ × F₁, MDifferentiableAt 𝓘(ℝ, F₂ × F₁) (Normal.tubeModel (k + 1) k)
      (capPar b) x := fun x => (contMDiff_capPar b x).mdifferentiableAt n
  have hcc : ∀ p ∈ capDomain (m := k) b, MDifferentiableAt (Normal.tubeModel (k + 1) k)
      𝓘(ℝ, F₂ × F₁) (capCoord (d := k) (m := k) b) p := fun p hp =>
    ((contMDiffOn_capCoord b).contMDiffAt ((isOpen_capDomain b).mem_nhds hp)).mdifferentiableAt n
  have hcpi : ∀ x : F₂ × F₁, Injective
      (mfderiv 𝓘(ℝ, F₂ × F₁) (Normal.tubeModel (k + 1) k) (capPar b) x) := by
    intro x u v huv
    have h₁ := mfderiv_comp x (hcc _ (capPar_mem_capDomain b x)) (hcp x)
    have h₂ : capCoord (d := k) (m := k) b ∘ capPar b = id := funext fun y => capCoord_capPar b y
    rw [h₂, mfderiv_id] at h₁
    have h₃ := fun y => DFunLike.congr_fun h₁ y
    exact (h₃ u).trans ((congrArg _ huv).trans (h₃ v).symm)
  have hcci : ∀ p ∈ capDomain (m := k) b, Injective
      (mfderiv (Normal.tubeModel (k + 1) k) 𝓘(ℝ, F₂ × F₁) (capCoord (d := k) (m := k) b) p) := by
    intro p hp u v huv
    have h₁ := mfderiv_comp p (hcp (capCoord b p)) (hcc p hp)
    have h₂ : capPar (d := k) (m := k) b ∘ capCoord (d := k) (m := k) b =ᶠ[𝓝 p] id := by
      filter_upwards [(isOpen_capDomain b).mem_nhds hp] with q hq
      exact capPar_capCoord hq
    rw [h₂.mfderiv_eq, mfderiv_id] at h₁
    have h₃ := fun y => DFunLike.congr_fun h₁ y
    exact (h₃ u).trans ((congrArg _ huv).trans (h₃ v).symm)
  have hHd : ∀ p, MDifferentiableAt (Normal.tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) H p :=
    fun p => (hHloc p).mdifferentiableAt n
  have hHi : ∀ p, Injective
      (mfderiv (Normal.tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) H p) := fun p =>
    ((hHloc p).mfderivToContinuousLinearEquiv n).injective
  have hdet : 0 < (fderiv ℝ φ 0).det := by
    obtain ⟨D, hD, hDg⟩ := horient
    have hfd : MDifferentiableAt 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1)) f 0 :=
      (hHd _).comp 0 (hcp 0)
    have hfi : Injective (mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1)) f 0) := by
      have h₁ := mfderiv_comp (0 : F₂ × F₁) (hHd (capPar b 0)) (hcp 0)
      change mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1)) f 0 = _ at h₁
      rw [h₁]
      exact (hHi _).comp (hcpi 0)
    have hφd : MDifferentiableAt 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, F₂ × F₁) φ 0 :=
      (hφm 0 h0W).mdifferentiableAt n
    have hev : g =ᶠ[𝓝 0] f ∘ φ := by
      filter_upwards [hWo.mem_nhds h0W] with x hx
      exact (hfφ x hx).symm
    have h₂ : fderiv ℝ φ 0 = D :=
      fderiv_eq_of_eventuallyEq_comp_of_injective_mfderiv hfd hfi hφd hφ0 hev hDg
    rw [h₂]
    exact hD
  obtain ⟨ψ, hψs, hψ0, hψi, hψo, hψc, ρ, hρ, hψ1⟩ :=
    exists_isotopy_germ_of_prod (V := F₂) (W := F₁) hr₃0 hφs hφc hdet hr₀
  classical
  set Ψ : ℝ × (HandleSphere (k + 1) × F₁) → HandleSphere (k + 1) × F₁ := fun q =>
    if q.2 ∈ capDomain (m := k) b then capPar b (ψ (q.1, capCoord b q.2)) else q.2 with hΨ
  have hΨin : ∀ τ, ∀ p ∈ capDomain (m := k) b, Ψ (τ, p) = capPar b (ψ (τ, capCoord b p)) :=
    fun τ p hp => ite_eq_left hp
  set Z : Set (HandleSphere (k + 1) × F₁) := capPar b '' closedBall (0 : F₂ × F₁) r₀ with hZ
  have hZc : IsClosed Z :=
    ((isCompact_closedBall _ _).image (contMDiff_capPar b).continuous).isClosed
  have hZd : Z ⊆ capDomain (m := k) b := by
    rintro _ ⟨x, -, rfl⟩
    exact capPar_mem_capDomain b x
  have hΨout : ∀ τ, ∀ p ∉ Z, Ψ (τ, p) = p := by
    intro τ p hp
    by_cases hd : p ∈ capDomain (m := k) b
    · have hx : r₀ ≤ ‖capCoord b p‖ := by
        by_contra hc
        exact hp ⟨capCoord b p, mem_closedBall_zero_iff.2 (le_of_not_ge hc), capPar_capCoord hd⟩
      rw [hΨin τ p hd, hψo τ _ hx, capPar_capCoord hd]
    · exact ite_eq_right hd
  have hψm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F₂ × F₁)) 𝓘(ℝ, F₂ × F₁) ∞ ψ := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hψs.contMDiff
  have hΨs : ContMDiff (𝓘(ℝ, ℝ).prod (Normal.tubeModel (k + 1) k)) (Normal.tubeModel (k + 1) k)
      ∞ Ψ := by
    intro q
    by_cases hq : q.2 ∈ capDomain (m := k) b
    · have h₁ : ContMDiffAt (𝓘(ℝ, ℝ).prod (Normal.tubeModel (k + 1) k))
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F₂ × F₁)) ∞ (fun q => (q.1, capCoord b q.2)) q :=
        contMDiffAt_fst.prodMk (((contMDiffOn_capCoord b).contMDiffAt
          ((isOpen_capDomain b).mem_nhds hq)).comp q contMDiffAt_snd)
      have h₂ : ContMDiffAt (𝓘(ℝ, ℝ).prod (Normal.tubeModel (k + 1) k))
          (Normal.tubeModel (k + 1) k) ∞ (fun q => capPar b (ψ (q.1, capCoord b q.2))) q :=
        (contMDiff_capPar b _).comp q ((hψm _).comp q h₁)
      refine h₂.congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_capDomain b).preimage continuous_snd).mem_nhds hq] with r hr
      exact hΨin r.1 r.2 hr
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hZc.isOpen_compl.preimage continuous_snd).mem_nhds
        (fun h => hq (hZd h))] with r hr
      exact hΨout r.1 r.2 hr
  have hslice : ∀ τ, ContMDiff (Normal.tubeModel (k + 1) k) (Normal.tubeModel (k + 1) k) ∞
      fun p => Ψ (τ, p) := fun τ => hΨs.comp (contMDiff_const.prodMk contMDiff_id)
  have hΨi : ∀ τ p, Injective (mfderiv (Normal.tubeModel (k + 1) k) (Normal.tubeModel (k + 1) k)
      (fun p => Ψ (τ, p)) p) := by
    intro τ p
    by_cases hp : p ∈ capDomain (m := k) b
    · have hsd : Differentiable ℝ fun x => ψ (τ, x) :=
        (hψs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      have hψd : MDifferentiableAt 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, F₂ × F₁) (fun x => ψ (τ, x))
          (capCoord (d := k) (m := k) b p) := (hsd _).mdifferentiableAt
      have h₃ : (fun q => Ψ (τ, q)) =ᶠ[𝓝 p]
          capPar b ∘ ((fun x => ψ (τ, x)) ∘ capCoord (d := k) (m := k) b) := by
        filter_upwards [(isOpen_capDomain b).mem_nhds hp] with q hq
        exact hΨin τ q hq
      have h₄ := ((hcp _).hasMFDerivAt.comp p
        (hψd.hasMFDerivAt.comp p (hcc p hp).hasMFDerivAt)).congr_of_eventuallyEq h₃
      have h₅ : Injective (mfderiv 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, F₂ × F₁) (fun x => ψ (τ, x))
          (capCoord (d := k) (m := k) b p)) := by
        rw [mfderiv_eq_fderiv]
        exact hψi τ _
      rw [h₄.mfderiv]
      exact (hcpi _).comp (h₅.comp (hcci p hp))
    · have h₃ : (fun q => Ψ (τ, q)) =ᶠ[𝓝 p] id := by
        filter_upwards [hZc.isOpen_compl.mem_nhds (fun h => hp (hZd h))] with q hq
        exact hΨout τ q hq
      rw [((hasMFDerivAt_id p).congr_of_eventuallyEq h₃).mfderiv]
      exact injective_id
  have hΨ0 : ∀ p, Ψ (0, p) = p := by
    intro p
    by_cases hp : p ∈ capDomain (m := k) b
    · rw [hΨin 0 p hp, hψ0, capPar_capCoord hp]
    · exact ite_eq_right hp
  have hΨcore : ∀ τ a, Ψ (τ, (a, 0)) = (a, 0) := by
    intro τ a
    by_cases hp : (a, (0 : F₁)) ∈ capDomain (m := k) b
    · have e₁ : capCoord (d := k) (m := k) b (a, (0 : F₁)) =
          ((capCoord (d := k) (m := k) b (a, (0 : F₁))).1, 0) := rfl
      rw [hΨin τ _ hp, e₁, hψc, ← e₁, capPar_capCoord hp]
    · exact ite_eq_right hp
  have hΨloc : ∀ τ, IsLocalDiffeomorph (Normal.tubeModel (k + 1) k) (Normal.tubeModel (k + 1) k) ∞
      fun p => Ψ (τ, p) := by
    intro τ
    refine isLocalDiffeomorph_of_bijective_mfderiv (hslice τ) (fun p => ?_)
      fun p => BoundarylessManifold.isInteriorPoint
    exact ⟨hΨi τ p, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv (Normal.tubeModel (k + 1) k) (Normal.tubeModel (k + 1) k)
        (fun p => Ψ (τ, p)) p).toLinearMap) rfl).1 (hΨi τ p)⟩
  refine ⟨Ψ, hΨs, hΨloc, hΨ0, hΨcore, fun τ a v ha => ?_, min ρ (r₃ / 2),
    lt_min hρ (half_pos hr₃0), fun y v hy hv => ?_⟩
  · refine hΨout τ _ ?_
    rintro ⟨x, hx, hxe⟩
    refine ha ⟨x.1, mem_closedBall_zero_iff.2 ((norm_fst_le x).trans
      (mem_closedBall_zero_iff.1 hx)), ?_⟩
    exact congrArg Prod.fst hxe
  · have hx : ‖(y, v)‖ ≤ min ρ (r₃ / 2) := max_le hy hv
    have hxW : (y, v) ∈ W := h1W (mem_ball_zero_iff.2 (lt_of_le_of_lt
      (hx.trans (min_le_right _ _)) (lt_of_lt_of_le (half_lt_self hr₃0)
        ((min_le_left _ _).trans (min_le_left _ _)))))
    have hp : capPar b (y, v) = (capSphere' b y, v) := rfl
    have e₁ : Ψ (1, (capSphere' b y, v)) = capPar b (φ (y, v)) := by
      rw [← hp, hΨin 1 _ (capPar_mem_capDomain b _), capCoord_capPar,
        hψ1 _ (hx.trans (min_le_left _ _))]
    change H (Ψ (1, (capSphere' b y, v))) = g (y, v)
    rw [e₁]
    exact hfφ _ hxW

end

end Novikov.WallSurgery.Odd
