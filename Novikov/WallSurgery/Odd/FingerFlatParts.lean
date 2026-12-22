module

public import Novikov.WallSurgery.Odd.FingerRelationsCross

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

variable (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e')
  (E : IsFingerTubes P f H G i j a ℓ m σ κ x1 z1)

include D

theorem neg_quarter_le_timeZero : -(1 / 4) ≤ timeZero κ := by
  have hp : (capSphere' (d := k) true x1, (basePoint k).1) ∈ capDomain (m := k) true :=
    capSphere_mem_capDomain true x1 _
  have hX : (capCoord (d := k) (m := k) true (capSphere' true x1, (basePoint k).1)).1 = x1 :=
    capCoord_fst_capSphere true x1 _
  have h := (D.param.small _ hp (by
    rw [hX, sub_self, norm_zero]
    exact mul_pos D.offset.σpos (div_pos two_pos (Real.sqrt_pos.2 (by norm_num))))).1
  have h1 : (chartShiftInv σ x1 z1 (germParam m κ (capSphere' true x1, (basePoint k).1))).2.1 =
      timeZero κ := by
    change fingerTimeInv (m (fiberPoint k κ)).1 = _
    rw [m_fiberPoint D]
    rfl
  rw [h1] at h
  exact (abs_le.1 h).1

theorem pushedSheet_apply (l : ι) (s : S) :
    pushedSheet D l s = pushed f H i j a ℓ σ κ x1 z1 e' l 1 s := rfl

theorem pushedSheet_nearX {s : S} (hs : s ∈ nearX σ κ x1) :
    pushedSheet D j s = sheetX f i a ℓ σ x1 z1 (fingerX σ (fingerLam κ) x1 s,
      timeZero κ - 20 * bumpTen (fingerX σ (fingerLam κ) x1 s), heightZ σ κ z1) := by
  rw [pushedSheet_apply]
  unfold pushed
  rw [ite_eq_left (And.intro rfl hs), pushX, mul_one]

theorem pushedSheet_offX {s : S} (hs : s ∉ nearX σ κ x1) :
    pushedSheet D j s = if j = i ∧ s ∈ nearZ σ z1 then pushZ f i ℓ σ κ x1 z1 e' 1 s
      else parallelSheet H κ j s := by
  rw [pushedSheet_apply]
  unfold pushed
  rw [ite_eq_right (show ¬(j = j ∧ s ∈ nearX σ κ x1) from fun h => hs h.2)]

include E

theorem crossedSheet_apply (l : ι) (s : S) :
    crossedSheet D E l s = if l = i ∧ s ∈ nearZ σ z1 then pushZ f i ℓ σ κ x1 z1 e' 1 s
      else G l (s, (basePoint k).1) := rfl

theorem crossedSheet_nearX {s : S} (hs : s ∈ nearX σ κ x1) :
    crossedSheet D E j s = sheetX f i a ℓ σ x1 z1 (fingerX σ (fingerLam κ) x1 s,
      timeZero κ + fingerHeight (fingerX σ (fingerLam κ) x1 s), heightZ σ κ z1) := by
  rw [crossedSheet_apply,
    ite_eq_right (show ¬(j = i ∧ s ∈ nearZ σ z1) from fun h => germ_disjoint D hs h.2)]
  exact finger_germ D E.inner E.outer hs

theorem crossed_eq_pushed {s : S} (hn : s ∉ coreX σ κ 11 x1) :
    crossedSheet D E j s = pushedSheet D j s := by
  have hσ := D.offset.σpos
  by_cases hs : s ∈ nearX σ κ x1
  · have hx : 11 ≤ ‖fingerX σ (fingerLam κ) x1 s‖ := le_norm_stretch_of_notMem hσ hs hn
    rw [crossedSheet_nearX D E hs, pushedSheet_nearX D hs, bumpTen_zero hx, mul_zero, sub_zero,
      fingerHeight_eq_zero (le_trans (by norm_num) hx), add_zero]
  · rw [crossedSheet_apply, pushedSheet_offX D hs]
    split_ifs with h
    · rfl
    · exact tube_parallel_far D E j s fun _ h' => hs (germ_x1_subset D squash_two_le h')

omit D E

theorem isEmbedding_of_coverForget {M : Type u} [TopologicalSpace M] {φ : C(M, Y)}
    (C : Set M) {T : Type*} [TopologicalSpace T] (e : C(T, Cover U (offMap φ C)))
    (g : T → Cover U φ) (hg : Continuous g) (he : ∀ t, coverForget C (e t) = g t)
    (h : IsEmbedding fun t => (g t).1.1) : IsEmbedding e := by
  have hbase : Continuous (Cover.base U φ) := isLocalHomeomorph_coverBase.continuous
  refine IsEmbedding.of_comp e.continuous (coverForget C).continuous ?_
  have h' : (coverForget C ∘ e) = g := funext he
  rw [h']
  exact IsEmbedding.of_comp hg hbase h

theorem coverForget_injective' {M : Type u} [TopologicalSpace M] {φ : C(M, Y)} (C : Set M)
    (x y : Cover U (offMap φ C)) (h : coverForget C x = coverForget C y) : x = y :=
  Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun q : Cover U φ => q.1.1) h))
    (congrArg (fun q : Cover U φ => q.1.2) h))

end Setting

end Novikov.WallSurgery.Odd
