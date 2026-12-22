module

public import Novikov.WallSurgery.Odd.FingerClasses
public import Novikov.WallSurgery.Odd.FingerCross

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover deckAction)
open scoped RealInnerProductSpace Classical

namespace Novikov.WallSurgery.Odd

universe u v

section Setting

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z} {f H G : ι → FramedTube U P.map k}
  {i j : ι} {a : π} {ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
  {m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)} {r σ κ : ℝ}
  {x1 z1 : EuclideanSpace ℝ (Fin k)} {e' : EuclideanSpace ℝ (Fin k)}

theorem isCompact_fingerBox : IsCompact (fingerBox k) := by
  have hc : IsCompact (closedBall (0 : F₂) 10 ×ˢ Icc (-10 : ℝ) 10 ×ˢ closedBall (0 : F₂) 10) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine hc.of_isClosed_subset ?_ fun v hv =>
    ⟨mem_closedBall_zero_iff.2 hv.1, abs_le.1 hv.2.1, mem_closedBall_zero_iff.2 hv.2.2⟩
  have h1 : Continuous fun v : V => ‖v.1‖ := continuous_fst.norm
  have h2 : Continuous fun v : V => |v.2.1| := (continuous_fst.comp continuous_snd).abs
  have h3 : Continuous fun v : V => ‖v.2.2‖ := (continuous_snd.comp continuous_snd).norm
  exact (isClosed_le h1 continuous_const).inter
    ((isClosed_le h2 continuous_const).inter (isClosed_le h3 continuous_const))

abbrev fingerCut (f H : ι → FramedTube U P.map k) (i : ι)
    (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) (σ : ℝ)
    (x1 z1 : EuclideanSpace ℝ (Fin k)) : Set P.manifold :=
  coreUnion H ∪ chartBase (f i) ℓ σ x1 z1 '' fingerBox k

def meridianSheet (H : ι → FramedTube U P.map k) (κ : ℝ) (l : ι) : C(S, Cover U P.map) :=
  (H l).comp ((⟨capShrink κ 1, (contMDiff_capShrink κ 1).continuous⟩ : C(S × F₁, S × F₁)).comp
    (meridian k))

variable (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e')

include D

def pushedSheet (l : ι) : C(S, Cover U P.map) :=
  ⟨fun s => pushed f H i j a ℓ σ κ x1 z1 e' l 1 s,
    (continuous_pushed D l).comp (continuous_const.prodMk continuous_id :
      Continuous fun s : S => ((1 : ℝ), s))⟩

theorem meridianSheet_notMem (l : ι) (s : S) :
    (meridianSheet H κ l s).1.1 ∈ (fingerCut f H i ℓ σ x1 z1)ᶜ := by
  have hn : ‖capRadial κ 1 (s : F₁)‖ = fingerLam κ := by
    rw [capRadial_one_unit κ (mem_sphere_zero_iff_norm.1 s.2), norm_smul,
      Real.norm_of_nonneg (fingerLam_pos D).le, mem_sphere_zero_iff_norm.1 s.2, mul_one]
  rintro (h | h)
  · exact D.straight.notMem_coreUnion l (basePoint k)
      (b := capRadial κ 1 (s : F₁))
      (norm_ne_zero_iff.1 (by rw [hn]; exact (fingerLam_pos D).ne')) h
  · exact D.param.meridian l _ (hn.le.trans (fingerLam_le D)) h

theorem pushedSheet_notMem (l : ι) (s : S) :
    (pushedSheet D l s).1.1 ∈ (fingerCut f H i ℓ σ x1 z1)ᶜ := by
  rintro (h | h)
  · exact pushed_notMem D l zero_le_one s h
  · exact pushed_notMem_box D l s h

theorem meridian_class_H (l : ι) (h : ∀ s, (((H l).comp (meridian k)) s).1.1 ∈ (coreUnion H)ᶜ) :
    (sphereImage (coverAvoid (coreUnion H) ((H l).comp (meridian k)) h) :
      Homology ℤ (Cover U (offMap P.map (coreUnion H))) k) =
      Homology.map ℤ (coverRestrict (U := U) (φ := P.map)
        (subset_union_left : coreUnion H ⊆ fingerCut f H i ℓ σ x1 z1)) k
        (sphereImage (coverAvoid (fingerCut f H i ℓ σ x1 z1) (meridianSheet H κ l)
          (meridianSheet_notMem D l))) := by
  rw [map_coverRestrict_sphereImage]
  have hc : Continuous fun p : unitInterval × S =>
      H l (basePoint k, capRadial κ (p.1 : ℝ) (p.2 : F₁)) := by
    have h1 : Continuous fun p : unitInterval × S => capRadial κ (p.1 : ℝ) (p.2 : F₁) :=
      (continuous_capRadial_time κ).comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    exact (H l).continuous.comp (continuous_const.prodMk h1)
  refine sphereImage_coverAvoid_homotopy (coreUnion H) _ _ _ _
    (fun p => H l (basePoint k, capRadial κ (p.1 : ℝ) (p.2 : F₁))) hc (fun s => ?_)
    (fun s => ?_) fun p => ?_
  · change H l (basePoint k, capRadial κ 0 (s : F₁)) = H l (basePoint k, (s : F₁))
    rw [capRadial_zero]
  · rfl
  · exact D.straight.notMem_coreUnion l (basePoint k)
      (capRadial_time_ne_zero D.param.κpos p.1.2.1 p.1.2.2 (ne_zero_of_mem_unit_sphere p.2))

theorem parallel_class_H (l : ι) (h : ∀ s, (((H l).comp (parallel k)) s).1.1 ∈ (coreUnion H)ᶜ) :
    (sphereImage (coverAvoid (coreUnion H) ((H l).comp (parallel k)) h) :
      Homology ℤ (Cover U (offMap P.map (coreUnion H))) k) =
      Homology.map ℤ (coverRestrict (U := U) (φ := P.map)
        (subset_union_left : coreUnion H ⊆ fingerCut f H i ℓ σ x1 z1)) k
        (sphereImage (coverAvoid (fingerCut f H i ℓ σ x1 z1) (pushedSheet D l)
          (pushedSheet_notMem D l))) := by
  rw [map_coverRestrict_sphereImage]
  have h1 : ∀ s, (parallelSheet H κ l s).1.1 ∈ (coreUnion H)ᶜ := parallelSheet_notMem D l
  have e0 : ((basePoint k).1 : F₁) ≠ 0 := ne_zero_of_mem_unit_sphere (basePoint k)
  refine Eq.trans (b := sphereImage (coverAvoid (coreUnion H) (parallelSheet H κ l) h1)) ?_ ?_
  · have hc : Continuous fun p : unitInterval × S =>
        H l (p.2, capRadial κ (p.1 : ℝ) (basePoint k).1) := by
      have h2 : Continuous fun p : unitInterval × S => capRadial κ (p.1 : ℝ) (basePoint k).1 :=
        (continuous_capRadial_time (k := k) κ).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
      exact (H l).continuous.comp (continuous_snd.prodMk h2)
    refine sphereImage_coverAvoid_homotopy (coreUnion H) _ _ _ _
      (fun p => H l (p.2, capRadial κ (p.1 : ℝ) (basePoint k).1)) hc (fun s => ?_)
      (fun s => ?_) fun p => ?_
    · change H l (s, capRadial κ 0 (basePoint k).1) = H l (s, (basePoint k).1)
      rw [capRadial_zero]
    · rfl
    · exact D.straight.notMem_coreUnion l p.2
        (capRadial_time_ne_zero D.param.κpos p.1.2.1 p.1.2.2 e0)
  · have hc : Continuous fun p : unitInterval × S =>
        pushed f H i j a ℓ σ κ x1 z1 e' l (p.1 : ℝ) p.2 :=
      (continuous_pushed D l).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact sphereImage_coverAvoid_homotopy (coreUnion H) _ _ _ _
      (fun p => pushed f H i j a ℓ σ κ x1 z1 e' l (p.1 : ℝ) p.2) hc
      (fun s => pushed_zero D l s) (fun _ => rfl) fun p => pushed_notMem D l p.1.2.1 p.2

variable (E : IsFingerTubes P f H G i j a ℓ m σ κ x1 z1)

include E

theorem coreUnion_subset_fingerCut : coreUnion G ⊆ fingerCut f H i ℓ σ x1 z1 := by
  intro y hy
  unfold fingerCut
  rw [coreUnion_union_box D E]
  exact Or.inl hy

theorem meridian_eq_G (hk : 2 ≤ k) (l : ι) (s : S) :
    G l (basePoint k, (s : F₁)) = meridianSheet H κ l s := by
  by_cases hl : l = j
  · subst hl
    refine E.outer (basePoint k, (s : F₁)) fun h => ?_
    obtain ⟨e, he, heq⟩ := exists_norm_one_capSphere (k := k) hk true
    change basePoint k ∈ germBall (k := k) true x1 (σ * squash 2) at h
    have h1 := h.2
    rw [← heq, capCoord_fst_capSphere] at h1
    have h2 := norm_le_norm_sub_add e x1
    have h3 := mul_le_of_le_one_right D.offset.σpos.le (squash_lt_one' 2).le
    linarith [D.offset.x1lt]
  · exact E.off l hl (basePoint k, (s : F₁))

end Setting

end Novikov.WallSurgery.Odd
