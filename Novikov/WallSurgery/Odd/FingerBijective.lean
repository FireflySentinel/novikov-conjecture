module

public import Novikov.WallSurgery.Odd.FingerSpheres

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

include D

theorem bijective_fingerCut (F : ι → FramedTube U P.map k)
    (C : Set P.manifold) (hC : C = coreUnion F) (Z : Set V) (hZ : IsClosed Z)
    (hmem : ∀ v, chartBase (f i) ℓ σ x1 z1 v ∈ coreUnion F ↔ v ∈ Z)
    (hsub : C ⊆ fingerCut f H i ℓ σ x1 z1)
    (hu : fingerCut f H i ℓ σ x1 z1 = C ∪ chartBase (f i) ℓ σ x1 z1 '' fingerBox k)
    (model : ∀ {D' X : Type (max u v)} [TopologicalSpace D'] [DiscreteTopology D']
      [TopologicalSpace X] (W : Set X) (_ : IsOpen W) (Φ : C(D' × (Zᶜ : Set V), X))
      (_ : IsOpenEmbedding Φ) (_ : range Φ ∪ W = univ)
      (_ : ∀ p, Φ p ∈ W ↔ (p.2 : V) ∉ fingerBox k) (j' : C(W, X)) (_ : ∀ x, j' x = x.1),
      Bijective (Homology.map ℤ j' k)) :
    Bijective (Homology.map ℤ (coverRestrict (U := U) (φ := P.map) hsub) k) := by
  let : TopologicalSpace π := ⊥
  have : DiscreteTopology π := ⟨rfl⟩
  subst hC
  set Θ : C(V, Cover U P.map) := ⟨sheetZ f i ℓ σ x1 z1, continuous_sheetZ⟩ with hΘd
  have hΘ : IsOpenEmbedding fun v => (Θ v).1.1 :=
    isOpenEmbedding_chartBase D.source D.offset.σpos
  obtain ⟨Φ, hΦ, hcov, hp⟩ := exists_fingerSheets Θ hΘ (coreUnion F) Z hZ hmem
  refine bijective_coverRestrict_of_sheets (coreUnion F) (fingerCut f H i ℓ σ x1 z1) hsub
    (chartBase (f i) ℓ σ x1 z1 '' fingerBox k) hu k fun j' hj' => ?_
  have hB : IsClosed (chartBase (f i) ℓ σ x1 z1 '' fingerBox k) :=
    (isCompact_fingerBox.image hΘ.continuous).isClosed
  have hbase : Continuous fun x : Cover U (offMap P.map (coreUnion F)) => x.1.1.1 :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  exact model _ (hB.isOpen_compl.preimage hbase) Φ hΦ hcov hp j' hj'

omit [Group π] [TopologicalSpace Y] D in
theorem isClosed_planes : IsClosed (planeX k ∪ planeZ k) := by
  have h1 : Continuous fun v : V => v.2.1 := continuous_fst.comp continuous_snd
  have h2 : Continuous fun v : V => v.2.2 := continuous_snd.comp continuous_snd
  exact ((isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const)).union
    ((isClosed_eq continuous_fst continuous_const).inter (isClosed_eq h1 continuous_const))

theorem bijective_fingerCut_H (hk : 2 ≤ k) :
    Bijective (Homology.map ℤ (coverRestrict (U := U) (φ := P.map)
      (subset_union_left : coreUnion H ⊆ fingerCut f H i ℓ σ x1 z1)) k) := by
  refine bijective_fingerCut D H (coreUnion H) rfl (planeX k ∪ planeZ k) isClosed_planes
    (chartBase_mem_coreUnion D) subset_union_left rfl ?_
  intro D' X _ _ _ W hW Φ hΦ hc hp j' hj'
  exact bijective_homology_finger_flat hk W hW Φ hΦ hc hp j' hj'

variable (E : IsFingerTubes P f H G i j a ℓ m σ κ x1 z1)

include E

theorem bijective_fingerCut_G (hk : 2 ≤ k) :
    Bijective (Homology.map ℤ (coverRestrict (U := U) (φ := P.map)
      (coreUnion_subset_fingerCut D E)) k) := by
  have hg : IsClosed (graphX (fingerHeight (k := k)) ∪ planeZ k) := by
    have h1 : Continuous fun v : V => v.2.1 := continuous_fst.comp continuous_snd
    have h2 : Continuous fun v : V => v.2.2 := continuous_snd.comp continuous_snd
    exact ((isClosed_eq h1 (contDiff_fingerHeight.continuous.comp continuous_fst)).inter
      (isClosed_eq h2 continuous_const)).union
      ((isClosed_eq continuous_fst continuous_const).inter (isClosed_eq h1 continuous_const))
  refine bijective_fingerCut D G (coreUnion G) rfl (graphX fingerHeight ∪ planeZ k) hg
    (chartBase_mem_coreUnion_fingers D E) (coreUnion_subset_fingerCut D E)
    (coreUnion_union_box D E) ?_
  intro D' X _ _ _ W hW Φ hΦ hc hp j' hj'
  exact bijective_homology_finger_graph hk isFingerHeight W hW Φ hΦ hc hp j' hj'

end Setting

end Novikov.WallSurgery.Odd
