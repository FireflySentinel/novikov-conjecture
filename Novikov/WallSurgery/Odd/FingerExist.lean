module

public import Novikov.WallSurgery.Odd.FingerTube
public import Novikov.WallSurgery.Odd.Relations
public import Novikov.SmoothCobordism.HandleSlide.Point

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open scoped Manifold ContDiff RealInnerProductSpace NNReal

namespace Novikov.WallSurgery.Odd

universe u v

theorem eventually_notMem_tube {M E X : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace X] (G : X × E → M)
    (hG : Continuous G) {A : Set X} (hA : IsCompact A) {K : Set M} (hK : IsClosed K)
    (h : ∀ a ∈ A, G (a, 0) ∉ K) :
    ∀ᶠ κ in 𝓝 (0 : ℝ), ∀ a ∈ A, ∀ v : E, ‖v‖ ≤ κ → G (a, v) ∉ K := by
  have h1 : ∀ᶠ v in 𝓝 (0 : E), ∀ a ∈ A, G (a, v) ∉ K := by
    refine hA.eventually_forall_of_forall_eventually fun a ha => ?_
    have h2 : Continuous fun q : E × X => G (q.2, q.1) :=
      hG.comp (continuous_snd.prodMk continuous_fst)
    exact h2.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds (show G (((0 : E), a).2, ((0 : E), a).1) ∈ Kᶜ from h a ha))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Iio_mem_nhds hε] with κ hκ a ha v hv
  exact hb (by rw [dist_zero_right]; exact hv.trans_lt hκ) a ha

section Sphere

variable {k : ℕ}

theorem capSphere_injective (b : Bool) : Injective (capSphere' (d := k) b) := by
  intro x y h
  have h1 := congrArg (fun s => (capCoord (d := k) (m := k) b (s, 0)).1) h
  have e : ∀ z : EuclideanSpace ℝ (Fin k),
      (capCoord (d := k) (m := k) b (capSphere' b z, 0)).1 = z := fun z =>
    congrArg Prod.fst (capCoord_capPar (d := k) (m := k) b (z, 0))
  rwa [e, e] at h1

theorem capSphere_capCoord {b : Bool} {p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))}
    (hp : p ∈ capDomain (m := k) b) : capSphere' b (capCoord b p).1 = p.1 :=
  congrArg Prod.fst (capPar_capCoord (d := k) (m := k) hp)

theorem capCoord_fst_capSphere (b : Bool) (z : EuclideanSpace ℝ (Fin k))
    (v : EuclideanSpace ℝ (Fin (k + 1))) : (capCoord b (capSphere' (d := k) b z, v)).1 = z :=
  congrArg Prod.fst (capCoord_capPar (d := k) (m := k) b (z, v))

theorem capSphere_mem_capDomain (b : Bool) (z : EuclideanSpace ℝ (Fin k))
    (v : EuclideanSpace ℝ (Fin (k + 1))) :
    (capSphere' (d := k) b z, v) ∈ capDomain (m := k) b :=
  capPar_mem_capDomain b (z, v)

theorem exists_norm_one_capSphere (hk : 2 ≤ k) (b : Bool) :
    ∃ e : EuclideanSpace ℝ (Fin k), ‖e‖ = 1 ∧ capSphere' b e = basePoint k := by
  refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp, Subtype.ext ?_⟩
  have h1 : stereo k 1 (EuclideanSpace.single ⟨0, by omega⟩ 1) =
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1))) := by
    have h2 : coordinateInclusion k (k + 1) (EuclideanSpace.single ⟨0, by omega⟩ 1) =
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1))) := by
      ext i
      change (if h : (i : ℕ) < k then
        (EuclideanSpace.single (⟨0, by omega⟩ : Fin k) (1 : ℝ)) ⟨i, h⟩ else 0) =
          (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) i
      by_cases h : (i : ℕ) < k
      · rw [dite_eq_left h, PiLp.single_apply, PiLp.single_apply]
        simp only [Fin.ext_iff, Fin.val_zero]
      · have h3 : i ≠ 0 := fun h3 => h (by rw [h3, Fin.val_zero]; omega)
        rw [dite_eq_right h, PiLp.single_apply, ite_eq_right h3]
    rw [stereo, h2, PiLp.norm_single, norm_one]
    norm_num
    module
  change capSign k b (stereo k 1 _) = EuclideanSpace.single 0 1
  rw [h1]
  cases b
  · rfl
  · change lastFlip k _ = _
    rw [lastFlip_apply]
    have h4 : lastCoord k (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1))) = 0 := by
      change (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) (Fin.last k) = 0
      rw [PiLp.single_apply, ite_eq_right]
      intro h
      have := congrArg Fin.val h
      rw [Fin.val_last, Fin.val_zero] at this
      omega
    rw [h4, mul_zero, zero_smul, sub_zero]

end Sphere

section Setting

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "w" => (1 : π →* ℤˣ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z}

def chartBase (g : FramedTube U P.map k) (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ]
    EuclideanSpace ℝ (Fin (k + 1))) (σ : ℝ) (x1 z1 : EuclideanSpace ℝ (Fin k))
    (v : FingerSpace k) : P.manifold :=
  (g (chartTube ℓ (chartShift σ x1 z1 v))).1.1

def fingerNear (σ : ℝ) (x1 z1 : EuclideanSpace ℝ (Fin k)) (g : FramedTube U P.map k)
    (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) : Set P.manifold :=
  chartBase g ℓ σ x1 z1 '' {v | ‖v.1‖ ≤ 1 ∧ |v.2.1 - fingerHeight v.1| ≤ 1 / 4 ∧ ‖v.2.2‖ ≤ 1 / 4}

def germBall (b : Bool) (c : EuclideanSpace ℝ (Fin k)) (ρ : ℝ) : Set (HandleSphere (k + 1)) :=
  {s | (s, (0 : EuclideanSpace ℝ (Fin (k + 1)))) ∈ capDomain (m := k) b ∧
    ‖(capCoord (d := k) (m := k) b (s, 0)).1 - c‖ < ρ}

theorem isOpen_germBall (b : Bool) (c : F₂) (ρ : ℝ) : IsOpen (germBall (k := k) b c ρ) := by
  have h0 : Continuous fun s : S => (s, (0 : F₁)) := continuous_id.prodMk continuous_const
  have h1 : ContinuousOn (fun p : S × F₁ => ‖(capCoord (d := k) (m := k) b p).1 - c‖)
      (capDomain (m := k) b) :=
    ((continuous_fst.comp_continuousOn (contMDiffOn_capCoord (d := k) (m := k) b).continuousOn).sub
      continuousOn_const).norm
  have h2 := (h1.isOpen_inter_preimage (isOpen_capDomain b) (isOpen_Iio (a := ρ))).preimage h0
  exact h2

structure IsStraightened (f H : ι → FramedTube U P.map k) (i j : ι) (a : π)
    (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)) (r : ℝ) : Prop where
  pos : 0 < r
  germ : ∀ (x : EuclideanSpace ℝ (Fin k)) (v : EuclideanSpace ℝ (Fin (k + 1))), ‖x‖ < r → ‖v‖ < r →
    H j (capSphere' true x, v) = a⁻¹ • f i (capSphere' false (m v).2, ℓ (x, (m v).1 - 3))
  core : ∀ l, l ≠ j → ∀ s, H l (s, 0) = f l (s, 0)
  near : ∀ (z : EuclideanSpace ℝ (Fin k)) (v : EuclideanSpace ℝ (Fin (k + 1))), ‖z‖ ≤ 1 → ‖v‖ < r →
    H i (capSphere' false z, v) = f i (capSphere' false z, v)

structure IsFingerParameters (f H : ι → FramedTube U P.map k) (i j : ι)
    (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)) (r : ℝ)
    (x1 z1 : EuclideanSpace ℝ (Fin k)) (σ κ : ℝ) : Prop where
  σpos : 0 < σ
  σlt : σ < 1 / 4
  x1lt : ‖x1‖ + σ < 1 / 4
  z1lt : ‖z1‖ + σ < 1 / 4
  x1r : ‖x1‖ + σ < r
  κpos : 0 < κ
  κr : κ < r
  κσ : κ < σ / 2
  planes : ∀ v : FingerSpace k, (∃ l s, (H l (s, 0)).1.1 = chartBase (f i) ℓ σ x1 z1 v) ↔
    v ∈ planeX k ∪ planeZ k
  dom : ∀ p, p ∈ capDomain (m := k) true → ‖(capCoord true p).1 - x1‖ < σ * squash 2 →
    germParam m κ p ∈ chartOmega σ x1 z1
  small : ∀ p, p ∈ capDomain (m := k) true → ‖(capCoord true p).1 - x1‖ < σ * squash 2 →
    |(chartShiftInv σ x1 z1 (germParam m κ p)).2.1| ≤ 1 / 4 ∧
      ‖(chartShiftInv σ x1 z1 (germParam m κ p)).2.2‖ ≤ 1 / 4
  far : ∀ p, p ∈ capDomain (m := k) true → σ * squash (3 / 2) ≤ ‖(capCoord true p).1 - x1‖ →
    ‖(capCoord true p).1 - x1‖ < σ * squash 2 →
    1 ≤ ‖(chartShiftInv σ x1 z1 (germParam m κ p)).1‖
  other : ∀ l, l ≠ j → ∀ s v, ‖v‖ ≤ κ → (H l (s, v)).1.1 ∉ fingerNear σ x1 z1 (f i) ℓ
  outer : ∀ s v, ‖v‖ ≤ κ → s ∉ germBall (k := k) true x1 (σ * squash (3 / 2)) →
    (H j (s, v)).1.1 ∉ fingerNear σ x1 z1 (f i) ℓ
  meridian : ∀ l v, ‖v‖ ≤ κ → (H l (basePoint k, v)).1.1 ∉
    chartBase (f i) ℓ σ x1 z1 '' fingerBox k
  parallel : ∀ l s v, ‖v‖ ≤ κ → (l = j → s ∉ germBall (k := k) true x1 (σ * squash 11)) →
    (l = i → s ∉ germBall (k := k) false z1 (σ * squash 11)) →
    (H l (s, v)).1.1 ∉ chartBase (f i) ℓ σ x1 z1 '' fingerBox k

end Setting

end Novikov.WallSurgery.Odd
