module

public import Novikov.WallSurgery.Odd.FingerDegree

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open scoped RealInnerProductSpace Classical

namespace Novikov.WallSurgery.Odd

universe w'

variable {k : ℕ}

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

def capStretch (c : EuclideanSpace ℝ (Fin k)) (ρ : ℝ) (s : HandleSphere (k + 1)) :
    EuclideanSpace ℝ (Fin k) :=
  ballStretch (ρ⁻¹ • ((capCoord (d := k) (m := k) true (s, 0)).1 - c))

theorem flat_chart_sub (hk : 1 ≤ k) {X : Type w'} [TopologicalSpace X] (e : C(flatRegion k, X))
    (he : IsEmbedding e) {t0 : ℝ} (y0 : F₂) (ht : -(1 / 4) ≤ t0) (ht' : t0 < 0) (c : F₂) (ρ : ℝ)
    (hρ : 0 < ρ) (f₁ f₂ : C(S, X))
    (heq : ∀ s ∉ capSphere' (d := k) true '' closedBall c (ρ * squash 11), f₁ s = f₂ s)
    (h1 : ∀ s ∈ germBall (k := k) true c ρ,
      f₁ s = e ⟨_, flatUp_mem (y0 := y0) ht ht' (capStretch c ρ s)⟩)
    (h2 : ∀ s ∈ germBall (k := k) true c ρ,
      f₂ s = e ⟨_, flatDown_mem (y0 := y0) ht ht' (capStretch c ρ s)⟩) :
    (sphereImage f₁ : Homology ℤ X k) - sphereImage f₂ = sphereImage (e.comp flatSection) := by
  have hv1 : Continuous fun x : F₂ => (x, t0 + fingerHeight x, y0) :=
    continuous_id.prodMk ((continuous_const.add contDiff_fingerHeight.continuous).prodMk
      continuous_const)
  have hv2 : Continuous fun x : F₂ => (x, t0 - 20 * bumpTen x, y0) :=
    continuous_id.prodMk ((continuous_const.sub (continuous_const.mul continuous_bumpTen)).prodMk
      continuous_const)
  obtain ⟨w1, hw1d⟩ : ∃ w1 : F₂ → S, ∀ x, w1 x = flatRetract ⟨_, flatUp_mem (y0 := y0) ht ht' x⟩ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨w2, hw2d⟩ : ∃ w2 : F₂ → S, ∀ x,
      w2 x = flatRetract ⟨_, flatDown_mem (y0 := y0) ht ht' x⟩ := ⟨_, fun _ => rfl⟩
  have hw1 : Continuous w1 := by
    rw [funext hw1d]
    exact (flatRetract (k := k)).continuous.comp (hv1.subtype_mk _)
  have hw2 : Continuous w2 := by
    rw [funext hw2d]
    exact (flatRetract (k := k)).continuous.comp (hv2.subtype_mk _)
  have hf1 : ∀ x, 2 ≤ ‖x‖ → w1 x = poleSphere k := fun x hx =>
    (hw1d x).trans (flatRetract_far _ hx)
  have hf2 : ∀ x, 2 ≤ ‖x‖ → w2 x = poleSphere k := fun x hx =>
    (hw2d x).trans (flatRetract_far _ hx)
  have hdeg := sphereImage_flat hk ht ht' w1 w2 (y0 := y0) hw1d hw2d hw1 hw2 hf1 hf2 c ρ hρ
  have hcap : ∀ (w : F₂ → S) (hw : Continuous w) (hf : ∀ x, 2 ≤ ‖x‖ → w x = poleSphere k)
      (s : S), s ∈ germBall (k := k) true c ρ →
      capSphereMap true w (poleSphere k) hw hf c ρ hρ s = w (capStretch c ρ s) := by
    intro w hw hf s hs
    change capMap true w (poleSphere k) c ρ s = _
    rw [capMap, ite_eq_left hs]
    rfl
  have hq : ∀ s ∉ capSphere' (d := k) true '' closedBall c (ρ * squash 11),
      capSphereMap true w1 (poleSphere k) hw1 hf1 c ρ hρ s =
        capSphereMap true w2 (poleSphere k) hw2 hf2 c ρ hρ s := by
    intro s hn
    change capMap true w1 (poleSphere k) c ρ s = capMap true w2 (poleSphere k) c ρ s
    unfold capMap
    split_ifs with h
    · have hx : 11 ≤ ‖ballStretch (ρ⁻¹ • ((capCoord (d := k) (m := k) true (s, 0)).1 - c))‖ :=
        le_norm_stretch_of_notMem hρ h hn
      exact (hf1 _ (le_trans (by norm_num) hx)).trans (hf2 _ (le_trans (by norm_num) hx)).symm
    · rfl
  have key := sphereImage_sub_of_chart hk e he flatRetract flatSection
    flatRetract_comp_section flatSection_comp_retract f₁ f₂
    (capSphere' (d := k) true '' closedBall c (ρ * squash 11)) (germBall (k := k) true c ρ)
    (isCompact_coreCap true c _).isClosed (isOpen_germBall true c ρ) (coreCap_subset hρ true c)
    heq (fun s => ⟨_, flatUp_mem (y0 := y0) ht ht' (capStretch c ρ s)⟩)
    (fun s => ⟨_, flatDown_mem (y0 := y0) ht ht' (capStretch c ρ s)⟩) h1 h2
    (capSphereMap true w1 (poleSphere k) hw1 hf1 c ρ hρ)
    (capSphereMap true w2 (poleSphere k) hw2 hf2 c ρ hρ) hq
    (fun s hs => (hcap w1 hw1 hf1 s hs).trans (hw1d _))
    (fun s hs => (hcap w2 hw2 hf2 s hs).trans (hw2d _)) 1 (by rw [one_smul]; exact hdeg)
  rw [key, one_smul]

end Novikov.WallSurgery.Odd
