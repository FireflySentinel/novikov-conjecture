module

public import Novikov.WallSurgery.Odd.Reversal
public import Novikov.HomotopySphere.OddSurgery.Representation.Embedding
public import Novikov.WallSurgery.Normal.Pieces
public import Novikov.SmoothCobordism.Basic

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair FramingExtendsIn)
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery
  HandleSphere openUnitBall IsSmoothOpenEmbedding)
open Novikov.HomotopySphere.OddSurgery.Representation (fibreScale)

universe u

variable (k : ℕ)

def dualScale (a : ℝ) : ℝ := min 1 a⁻¹ / 2

theorem dualScale_pos {a : ℝ} (ha : 0 < a) : 0 < dualScale a :=
  half_pos (lt_min one_pos (inv_pos.2 ha))

theorem dualScale_le_half (a : ℝ) : dualScale a ≤ 1 / 2 := by
  unfold dualScale
  linarith [min_le_left (1 : ℝ) a⁻¹]

theorem dualScale_lt_inv {a : ℝ} (ha : 0 < a) : dualScale a < a⁻¹ := by
  have h := min_le_right (1 : ℝ) a⁻¹
  have h' := inv_pos.2 ha
  unfold dualScale
  linarith

def dualFlip : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  if Even k then LinearIsometryEquiv.refl ℝ _ else lastReflection k

def sphereIsometry (L : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) :
    HandleSphere (k + 1) ≃ₘ⟮𝓡 (k + 1 - 1), 𝓡 (k + 1 - 1)⟯ HandleSphere (k + 1) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hm : ∀ (L : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
      (z : HandleSphere (k + 1)), L z.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    fun L z => by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]
  have hs : ∀ L : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
      ContMDiff (𝓡 k) (𝓡 k) ∞
        (Set.codRestrict (fun z : HandleSphere (k + 1) => L z.1) _ (hm L)) := fun L =>
    (L.toContinuousLinearEquiv.contDiff.contMDiff.comp
      contMDiff_coe_sphere).codRestrict_sphere (hm L)
  { toFun := Set.codRestrict (fun z : HandleSphere (k + 1) => L z.1) _ (hm L)
    invFun := Set.codRestrict (fun z : HandleSphere (k + 1) => L.symm z.1) _ (hm L.symm)
    left_inv := fun z => Subtype.ext (L.symm_apply_apply z.1)
    right_inv := fun z => Subtype.ext (L.apply_symm_apply z.1)
    contMDiff_toFun := hs L
    contMDiff_invFun := hs L.symm }

theorem coe_sphereIsometry
    (L : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (z : HandleSphere (k + 1)) : (sphereIsometry k L z).1 = L z.1 := rfl

def beltBall (a : ℝ) (v : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  dualScale a • (Homeomorph.unitBall (dualFlip k v) : EuclideanSpace ℝ (Fin (k + 1)))

theorem beltBall_mem {a : ℝ} (ha : 0 < a) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    beltBall k a v ∈ openUnitBall (k + 1) := by
  change beltBall k a v ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
  have h : ‖(Homeomorph.unitBall (dualFlip k v) : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1 :=
    mem_ball_zero_iff.1 (Homeomorph.unitBall (dualFlip k v)).2
  rw [mem_ball_zero_iff, beltBall, norm_smul, Real.norm_of_nonneg (dualScale_pos ha).le]
  calc dualScale a * ‖(Homeomorph.unitBall (dualFlip k v) : EuclideanSpace ℝ (Fin (k + 1)))‖
      ≤ dualScale a * 1 := mul_le_mul_of_nonneg_left h.le (dualScale_pos ha).le
    _ < 1 := by linarith [dualScale_le_half a]

def beltMap {a : ℝ} (ha : 0 < a)
    (R : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :
    openUnitBall (k + 1) × HandleSphere (k + 1) :=
  (⟨beltBall k a p.2, beltBall_mem k ha p.2⟩, sphereIsometry k R p.1)

theorem beltBall_eq {a : ℝ} (ha : 0 < a) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    beltBall k a v =
      OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin (k + 1))) (dualScale a)
        (dualFlip k v) := by
  have h := dualScale_pos ha
  simp [beltBall, OpenPartialHomeomorph.univBall, h, Homeomorph.unitBall,
    OpenPartialHomeomorph.unitBallBall]
  rfl

theorem isSmoothOpenEmbedding_beltMap {a : ℝ} (ha : 0 < a)
    (R : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) :
    IsSmoothOpenEmbedding ((𝓡 (k + 1 - 1)).prod (𝓡 (k + 1))) ((𝓡 (k + 1)).prod (𝓡 k))
      (beltMap k ha R) := by
  have hr := dualScale_pos ha
  set e := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin (k + 1))) (dualScale a)
    with he
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : e.target = ball 0 (dualScale a) := OpenPartialHomeomorph.univBall_target _ hr
  let Φ : PartialDiffeomorph (𝓡 (k + 1)) (𝓡 (k + 1)) (EuclideanSpace ℝ (Fin (k + 1)))
      (EuclideanSpace ℝ (Fin (k + 1))) ∞ :=
    { toFun := e
      invFun := e.symm
      source := univ
      target := ball 0 (dualScale a)
      map_source' := fun z _ => ht ▸ e.map_source (hs ▸ mem_univ z)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => e.left_inv (hs ▸ mem_univ z)
      right_inv' := fun w hw => e.right_inv (ht.symm ▸ hw)
      open_source := isOpen_univ
      open_target := isOpen_ball
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn }
  let σ := (dualFlip k).toContinuousLinearEquiv.toDiffeomorph
  have hβd : IsLocalDiffeomorph (𝓡 (k + 1)) (𝓡 (k + 1)) ∞ (beltBall k a) := by
    have h : beltBall k a = e ∘ σ := funext fun v => beltBall_eq k ha v
    rw [h]
    intro v
    exact IsLocalDiffeomorphAt.comp (hf := σ.isLocalDiffeomorph v)
      (hg := Φ.isLocalDiffeomorphAt _ _ _ (mem_univ _))
  have hβo : IsOpenEmbedding (beltBall k a) := by
    have h : beltBall k a = e ∘ (dualFlip k) := funext fun v => beltBall_eq k ha v
    rw [h]
    exact (e.isOpenEmbedding hs).comp (dualFlip k).toHomeomorph.isOpenEmbedding
  let β : EuclideanSpace ℝ (Fin (k + 1)) → openUnitBall (k + 1) := fun v =>
    ⟨beltBall k a v, beltBall_mem k ha v⟩
  have hβ : IsLocalDiffeomorph (𝓡 (k + 1)) (𝓡 (k + 1)) ∞ β := fun v =>
    _root_.Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_codRestrict (hβd v) (openUnitBall (k + 1))
      (beltBall_mem k ha)
  have hβo' : IsOpenEmbedding β := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hβo.continuous.subtype_mk _) (fun x y h => hβo.injective (congrArg Subtype.val h))
      fun V hV => ?_
    have h : β '' V = Subtype.val ⁻¹' (beltBall k a '' V) := by
      ext y
      exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, congrArg Subtype.val e⟩,
        fun ⟨x, hx, e⟩ => ⟨x, hx, Subtype.ext e⟩⟩
    rw [h]
    exact (hβo.isOpenMap V hV).preimage continuous_subtype_val
  let c := Diffeomorph.prodComm (𝓡 (k + 1 - 1)) (𝓡 (k + 1)) (HandleSphere (k + 1))
    (EuclideanSpace ℝ (Fin (k + 1))) ∞
  have hm : beltMap k ha R = Prod.map β (sphereIsometry k R) ∘ c := rfl
  rw [hm]
  refine ⟨(hβo'.prodMap (sphereIsometry k R).toHomeomorph.isOpenEmbedding).comp
    c.toHomeomorph.isOpenEmbedding, fun p => ?_⟩
  exact IsLocalDiffeomorphAt.comp (hf := c.isLocalDiffeomorph p)
    (hg := _root_.Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_prodMap (hβ _)
      ((sphereIsometry k R).isLocalDiffeomorph _))

end Novikov.WallSurgery.Odd
