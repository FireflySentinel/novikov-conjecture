module

public import Novikov.SmoothCobordism.Slide.Moves
public import Novikov.SmoothCobordism.Slide.MorseReverse
public import Novikov.SmoothCobordism.Slide.Orientation
public import Novikov.SmoothCobordism.Slide.NormalOrientation
public import Novikov.SmoothCobordism.Slide.Elimination
import Novikov.SmoothCobordism.Slide.LevelMarking
import Novikov.SmoothCobordism.Slide.CoverHomology
import Novikov.Fibering.CircleCover
import Novikov.SmoothCobordism.Uniqueness
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff ContinuousMap

namespace Novikov.SmoothCobordism

universe u

namespace RelativeCobordism

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

open MorseFunction MorseFunction.GradientLikeField

theorem exists_two_index [ConnectedSpace c.total] (hk : 4 ≤ k) (hc : c.IsHCobordism) :
    ∃ (f : c.MorseFunction) (ξ : f.GradientLikeField), ξ.IsOrdered ∧
      ∀ l, l ≠ 2 → l ≠ 3 → ξ.criticalOfIndex l = ∅ := by
  have : PathConnectedSpace c.total := pathConnectedSpace_total
  have h₁ : StronglyLocallyContractibleSpace (ManifoldHalfSpace (k + 1)) :=
    Slide.stronglyLocallyContractibleSpace_of_convex (s := {v : Fin (k + 1) → ℝ |
      ∀ i : Fin (k + 1), i.val = 0 → 0 ≤ v i}) fun _ hu _ hv _ _ ha hb _ i hi =>
        add_nonneg (mul_nonneg ha (hu i hi)) (mul_nonneg hb (hv i hi))
  have h₂ : StronglyLocallyContractibleSpace (EuclideanHalfSpace 1) :=
    Slide.stronglyLocallyContractibleSpace_of_convex (s := {v : EuclideanSpace ℝ (Fin 1) |
      0 ≤ v 0}) EuclideanHalfSpace.convex
  let H := ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)
  have h₃ : StronglyLocallyContractibleSpace H :=
    inferInstanceAs (StronglyLocallyContractibleSpace
      (ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1))
  have h₄ : StronglyLocallyContractibleSpace (ULift.{u} H) :=
    (Homeomorph.ulift (X := H)).isOpenEmbedding.stronglyLocallyContractibleSpace
  have : StronglyLocallyContractibleSpace c.total :=
    Novikov.Fibering.stronglyLocallyContractibleSpace_of_charts (H := ULift.{u} H) fun y =>
      ⟨(chartAt H y).transHomeomorph (Homeomorph.ulift (X := H)).symm,
        by simp⟩
  obtain ⟨x₀⟩ : Nonempty c.total := PathConnectedSpace.nonempty
  let E := Novikov.Fibering.PathCover x₀
  have : SimplyConnectedSpace E := Novikov.Fibering.simplyConnectedSpace_pathCover
  let p : C(E, c.total) := ⟨fun a => a.1, Novikov.Fibering.continuous_fst_pathCover⟩
  have hp : IsQuotientCoveringMap p (FundamentalGroup c.total x₀) :=
    Novikov.Fibering.isQuotientCoveringMap_pathCover
  have half : ∀ {N : Type u} [TopologicalSpace N] [ConnectedSpace N] (ι : N → c.total)
      (hι : Continuous ι), IsEmbedding ι → (∃ e : N ≃ₕ c.total, ⇑e.toFun = ι) →
      (∀ x : N, Bijective (FundamentalGroup.map ⟨ι, hι⟩ x)) ∧
        ∀ n, Subsingleton (Relative.Homology ℤ (p ⁻¹' range ι) n) := by
    intro N _ _ ι hι hemb ⟨e, he⟩
    subst he
    refine ⟨fun x => Slide.bijective_fundamentalGroup_map_of_homotopyEquiv e x, fun n => ?_⟩
    have : PathConnectedSpace N := by
      obtain ⟨H⟩ := e.left_inv
      have joined : ∀ y : N, Joined (e.invFun (e.toFun y)) y := fun y =>
        ⟨{ toFun := fun t => H (t, y)
           continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
           source' := H.apply_zero y
           target' := H.apply_one y }⟩
      refine ⟨inferInstance, fun a b => ?_⟩
      have h : Joined (e.invFun (e.toFun a)) (e.invFun (e.toFun b)) :=
        ⟨(PathConnectedSpace.somePath (e.toFun a) (e.toFun b)).map e.invFun.continuous⟩
      exact (joined a).symm.trans (h.trans (joined b))
    have : LocallyPathConnectedSpace c.total := inferInstance
    exact Slide.subsingleton_relative_of_homotopyEquiv e hemb p hp n
  have hconn : ∀ (W : CompactManifold.{u} (manifoldModel (k + 1))) (e : W ≃ₕ c.total),
      ConnectedSpace W := by
    intro W e
    obtain ⟨H⟩ := e.left_inv
    have joined : ∀ y : W, Joined (e.invFun (e.toFun y)) y := fun y =>
      ⟨{ toFun := fun t => H (t, y)
         continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
         source' := H.apply_zero y
         target' := H.apply_one y }⟩
    have : PathConnectedSpace W := by
      refine ⟨⟨e.invFun x₀⟩, fun a b => ?_⟩
      have h : Joined (e.invFun (e.toFun a)) (e.invFun (e.toFun b)) :=
        ⟨(PathConnectedSpace.somePath (e.toFun a) (e.toFun b)).map e.invFun.continuous⟩
      exact (joined a).symm.trans (h.trans (joined b))
    infer_instance
  obtain ⟨e₀, he₀⟩ := hc.lower
  obtain ⟨e₁, he₁⟩ := hc.upper
  have := hconn V e₀
  have := hconn V' e₁
  obtain ⟨hπ, hlow⟩ := half c.lower c.lower_isSmoothEmbedding.contMDiff.continuous
    c.lower_isSmoothEmbedding.isEmbedding ⟨e₀, he₀⟩
  obtain ⟨hπ', hupp⟩ := half c.upper c.upper_isSmoothEmbedding.contMDiff.continuous
    c.upper_isSmoothEmbedding.isEmbedding ⟨e₁, he₁⟩
  exact exists_two_index_of_homology hk hπ hπ' p hp (s := 2) le_rfl (by omega)
    (fun i _ => hlow i) fun i _ => hupp i

end RelativeCobordism

namespace Slide

open Whitney RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem exists_marking [ConnectedSpace c.total] {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (hξ : ξ.IsOrdered) {s : ℕ} (hs : s + 4 = k)
    (honly : ∀ l, l ≠ 2 → l ≠ 3 → ξ.criticalOfIndex l = ∅) (x : c.total) :
    ∃ (α β : ℕ) (g : c.MorseFunction) (η : g.GradientLikeField) (m : Marking η 0 s α β x),
      g.criticalPoints = range m.low ∪ range m.high ∧ η.IsOrdered := by
  obtain ⟨g, η, hgc, -, hidx, hnice, -, -⟩ := ξ.exists_nice hξ
  obtain ⟨α, β, ζ, m, hζ, -, -⟩ := exists_marking_of_nice η hnice (r := 0) (by omega : 0 + s + 4 = k)
    x (fun _ => False) fun _ _ h => h.elim
  have hζnice : ζ.IsNice := fun n p hp => hnice n p (hζ n ▸ hp)
  refine ⟨α, β, g, ζ, m, ?_, hζnice.isOrdered⟩
  rw [m.range_low, m.range_high]
  refine Set.ext fun p => ⟨fun hp => ?_, fun hp => hp.elim (fun h => h.1) fun h => h.1⟩
  have h : p ∈ ζ.criticalOfIndex (ζ.index p hp) := ⟨hp, rfl⟩
  by_cases h₂ : ζ.index p hp = 2
  · exact Or.inl ⟨hp, h₂⟩
  by_cases h₃ : ζ.index p hp = 3
  · exact Or.inr ⟨hp, h₃⟩
  rw [hζ, hidx, honly _ h₂ h₃] at h
  exact h.elim

theorem card_eq_of_inverse {π : Type*} [Group π] {α β : ℕ}
    (M : Matrix (Fin α) (Fin β) (MonoidAlgebra ℤ π))
    (N : Matrix (Fin β) (Fin α) (MonoidAlgebra ℤ π)) (h₁ : M * N = 1) (h₂ : N * M = 1) :
    α = β := by
  let ε : MonoidAlgebra ℤ π →+* ℤ := (MonoidAlgebra.lift ℤ ℤ π 1).toRingHom
  have e₁ : M.map ε * N.map ε = 1 := by
    rw [← Matrix.map_mul, h₁, Matrix.map_one ε (map_zero ε) (map_one ε)]
  have e₂ : N.map ε * M.map ε = 1 := by
    rw [← Matrix.map_mul, h₂, Matrix.map_one ε (map_zero ε) (map_one ε)]
  have h := Matrix.trace_mul_comm (M.map ε) (N.map ε)
  rw [e₁, e₂, Matrix.trace_one, Matrix.trace_one] at h
  simpa using h

theorem exists_isPresented (hk : 4 ≤ k) [ConnectedSpace c.total] (hc : c.IsHCobordism)
    (x : c.total) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ (FundamentalGroup c.total x))),
      IsPresented c 0 (k - 4) x A := by
  obtain ⟨f, ξ, hξ, honly⟩ := exists_two_index hk hc
  obtain ⟨α, β, g, η, m, hcrit, hord⟩ := exists_marking hξ (s := k - 4) (by omega) honly x
  obtain ⟨N, h₁, h₂⟩ := m.exists_inverse hc hord hcrit
  obtain rfl : α = β := card_eq_of_inverse _ N h₁ h₂
  exact ⟨α, Matrix.of m.entry, g, η, m, hcrit, hord, rfl⟩

end Slide

end Novikov.SmoothCobordism
