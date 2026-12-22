module

public import Novikov.WallSurgery.Odd.HandleFraming
public import Novikov.WallSurgery.Odd.HandleMayerVietoris

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair sphereSign sphereClass
  FramingExtendsIn)
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)

universe u v

section Spheres

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

abbrev HandleBall : Type := ↥(ball (0 : F₁) 7)

def holeComplement (c : F₁) : Set (HandleBall k) := {x | 1 / 2 < ‖x.1 - c‖}

theorem isOpen_holeComplement (c : F₁) : IsOpen (holeComplement k c) :=
  isOpen_lt continuous_const (continuous_subtype_val.sub continuous_const).norm

theorem holeComplement_union :
    holeComplement k (handleCenter k) ∪ holeComplement k (-handleCenter k) = univ := by
  refine eq_univ_of_forall fun x => ?_
  change 1 / 2 < ‖x.1 - handleCenter k‖ ∨ 1 / 2 < ‖x.1 - -handleCenter k‖
  have h := norm_sub_le_norm_sub_add_norm_sub (handleCenter k) x.1 (-handleCenter k)
  rw [sub_neg_eq_add, sub_neg_eq_add, ← two_smul ℝ (handleCenter k), norm_smul,
    norm_handleCenter, norm_sub_rev (handleCenter k),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [sub_neg_eq_add]
  by_contra hn
  rw [not_or, not_lt, not_lt] at hn
  linarith [hn.1, hn.2]

abbrev HandleFloor : Type :=
  ↥(holeComplement k (handleCenter k) ∩ holeComplement k (-handleCenter k))

theorem floor_zero_mem (x : HandleFloor k) : (x.1.1, (0 : F₂)) ∈ handleDomain k := by
  refine ⟨mem_ball_zero_iff.1 x.1.2, x.2.1, ?_⟩
  have h : 1 / 2 < ‖x.1.1 - -handleCenter k‖ := x.2.2
  rwa [sub_neg_eq_add] at h

def floorInclusion : C(HandleFloor k, handleDomain k) :=
  ⟨fun x => ⟨(x.1.1, 0), floor_zero_mem k x⟩,
    ((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _⟩

def floorMap (g : C(HandleSphere (k + 1), F₁))
    (h : ∀ a, ‖g a‖ < 7 ∧ 1 / 2 < ‖g a - handleCenter k‖ ∧ 1 / 2 < ‖g a + handleCenter k‖) :
    C(HandleSphere (k + 1), HandleFloor k) :=
  ⟨fun a => ⟨⟨g a, mem_ball_zero_iff.2 (h a).1⟩, (h a).2.1, by
    change 1 / 2 < ‖g a - -handleCenter k‖
    rw [sub_neg_eq_add]
    exact (h a).2.2⟩, (g.continuous.subtype_mk _).subtype_mk _⟩

def shiftSphere (c : F₁) (ρ : ℝ) : C(HandleSphere (k + 1), F₁) :=
  ⟨fun a => c + ρ • (a : F₁), continuous_const.add (continuous_subtype_val.const_smul ρ)⟩

theorem floor_mem (c : F₁) (ρ : ℝ) (τ : C(HandleSphere (k + 1) × F₁, handleDomain k))
    (hτ : ∀ q, (τ q).1 = handleTube k c ρ q) (a : HandleSphere (k + 1)) :
    ‖shiftSphere k c ρ a‖ < 7 ∧ 1 / 2 < ‖shiftSphere k c ρ a - handleCenter k‖ ∧
      1 / 2 < ‖shiftSphere k c ρ a + handleCenter k‖ := by
  have h : handleTube k c ρ (a, 0) ∈ handleDomain k := hτ (a, 0) ▸ (τ (a, 0)).2
  rw [handleTube_zero] at h
  exact h

def leftFloor : C(HandleSphere (k + 1), HandleFloor k) :=
  floorMap k (shiftSphere k (handleCenter k) 1) (floor_mem k _ _ (leftTube k) fun _ => rfl)

def rightFloor : C(HandleSphere (k + 1), HandleFloor k) :=
  floorMap k (shiftSphere k (-handleCenter k) 1) (floor_mem k _ _ (rightTube k) fun _ => rfl)

def outerFloor : C(HandleSphere (k + 1), HandleFloor k) :=
  floorMap k (shiftSphere k 0 6) (floor_mem k _ _ (outerTube k) fun _ => rfl)

theorem homotopic_of_segment {X : Type*} [TopologicalSpace X] (c : F₁)
    (f g : C(X, holeComplement k c))
    (h : ∀ (t : unitInterval) a, ‖(1 - (t : ℝ)) • (f a).1.1 + (t : ℝ) • (g a).1.1‖ < 7 ∧
      1 / 2 < ‖(1 - (t : ℝ)) • (f a).1.1 + (t : ℝ) • (g a).1.1 - c‖) : f.Homotopic g := by
  have hf : Continuous fun a => (f a).1.1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp f.continuous)
  have hg : Continuous fun a => (g a).1.1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp g.continuous)
  have ht : Continuous fun p : unitInterval × X => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  refine ⟨{ toFun := fun p => ⟨⟨(1 - (p.1 : ℝ)) • (f p.2).1.1 + (p.1 : ℝ) • (g p.2).1.1,
              mem_ball_zero_iff.2 (h p.1 p.2).1⟩, (h p.1 p.2).2⟩
            continuous_toFun := ((((continuous_const.sub ht).smul (hf.comp continuous_snd)).add
              (ht.smul (hg.comp continuous_snd))).subtype_mk _).subtype_mk _
            map_zero_left := fun a => Subtype.ext (Subtype.ext ?_)
            map_one_left := fun a => Subtype.ext (Subtype.ext ?_) }⟩
  · change (1 - (0 : ℝ)) • (f a).1.1 + (0 : ℝ) • (g a).1.1 = (f a).1.1
    rw [sub_zero, one_smul, zero_smul, add_zero]
  · change (1 - (1 : ℝ)) • (f a).1.1 + (1 : ℝ) • (g a).1.1 = (g a).1.1
    rw [sub_self, one_smul, zero_smul, zero_add]

theorem hole_side (hk : 1 ≤ k) (c : F₁) (hc : ‖c‖ = 3)
    (o l r : C(HandleSphere (k + 1), holeComplement k c))
    (ho : ∀ a, (o a).1.1 = (6 : ℝ) • (a : F₁)) (hl : ∀ a, (l a).1.1 = c + (a : F₁))
    (hr : ∀ a, (r a).1.1 = -c + (a : F₁)) :
    (sphereImage o : Homology ℤ (holeComplement k c) k) = sphereImage l ∧
      (sphereImage r : Homology ℤ (holeComplement k c) k) = 0 := by
  have ha : ∀ a : HandleSphere (k + 1), ‖(a : F₁)‖ = 1 := fun a => mem_sphere_zero_iff_norm.1 a.2
  have h₁ : o.Homotopic l := by
    refine homotopic_of_segment k c o l fun t a => ?_
    have ht := t.2
    have e : (1 - (t : ℝ)) • (o a).1.1 + (t : ℝ) • (l a).1.1 =
        (6 - 5 * (t : ℝ)) • (a : F₁) + (t : ℝ) • c := by
      rw [ho, hl]
      module
    have hp : ‖(6 - 5 * (t : ℝ)) • (a : F₁)‖ = 6 - 5 * (t : ℝ) := by
      rw [norm_smul, ha, mul_one, Real.norm_of_nonneg (by linarith [ht.2])]
    have hq : ∀ s : ℝ, 0 ≤ s → ‖s • c‖ = 3 * s := fun s hs => by
      rw [norm_smul, hc, Real.norm_of_nonneg hs, mul_comm]
    rw [e]
    constructor
    · refine (norm_add_le _ _).trans_lt ?_
      rw [hp, hq _ ht.1]
      linarith [ht.1]
    · have e' : (6 - 5 * (t : ℝ)) • (a : F₁) + (t : ℝ) • c - c =
          (6 - 5 * (t : ℝ)) • (a : F₁) - (1 - (t : ℝ)) • c := by module
      have h := norm_sub_norm_le ((6 - 5 * (t : ℝ)) • (a : F₁)) ((1 - (t : ℝ)) • c)
      rw [hp, hq _ (by linarith [ht.2])] at h
      rw [e']
      linarith [ht.2]
  have hcm : ‖-c + (0 : F₁)‖ < 7 ∧ 1 / 2 < ‖-c + (0 : F₁) - c‖ := by
    rw [add_zero, norm_neg, hc, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul, hc]
    norm_num
  let m : holeComplement k c := ⟨⟨-c + 0, mem_ball_zero_iff.2 hcm.1⟩, hcm.2⟩
  have h₂ : r.Homotopic (ContinuousMap.const _ m) := by
    refine homotopic_of_segment k c r _ fun t a => ?_
    have ht := t.2
    have e : (1 - (t : ℝ)) • (r a).1.1 + (t : ℝ) • ((ContinuousMap.const (HandleSphere (k + 1)) m) a).1.1
        = -c + (1 - (t : ℝ)) • (a : F₁) := by
      change (1 - (t : ℝ)) • (r a).1.1 + (t : ℝ) • (-c + 0) = _
      rw [hr]
      module
    have hp : ‖(1 - (t : ℝ)) • (a : F₁)‖ = 1 - (t : ℝ) := by
      rw [norm_smul, ha, mul_one, Real.norm_of_nonneg (by linarith [ht.2])]
    rw [e]
    constructor
    · refine (norm_add_le _ _).trans_lt ?_
      rw [norm_neg, hc, hp]
      linarith [ht.1]
    · have e' : -c + (1 - (t : ℝ)) • (a : F₁) - c = -((2 : ℝ) • c - (1 - (t : ℝ)) • (a : F₁)) := by
        module
      have h := norm_sub_norm_le ((2 : ℝ) • c) ((1 - (t : ℝ)) • (a : F₁))
      rw [hp, norm_smul, hc, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
      rw [e', norm_neg]
      linarith [ht.1]
  exact ⟨sphereImage_homotopic h₁, (sphereImage_homotopic h₂).trans (sphereImage_const hk m)⟩

theorem sphereImage_outerFloor (hk : 1 ≤ k) :
    (sphereImage (outerFloor k) : Homology ℤ (HandleFloor k) k) =
      sphereImage (leftFloor k) + sphereImage (rightFloor k) := by
  have : ContractibleSpace (HandleBall k) :=
    (convex_ball _ _).contractibleSpace (nonempty_ball.2 (by norm_num))
  have : Subsingleton (Homology ℤ (HandleBall k) (k + 1)) :=
    Chains.subsingleton_of_contractible ℤ k
  set c := handleCenter k with hc
  set iL := handleCoverInterInclusionLeft (holeComplement k c) (holeComplement k (-c))
  set iR := handleCoverInterInclusionRight (holeComplement k c) (holeComplement k (-c))
  have hL := hole_side k hk c (norm_handleCenter k) (iL.comp (outerFloor k))
    (iL.comp (leftFloor k)) (iL.comp (rightFloor k))
    (fun a => zero_add _) (fun a => by
      change c + (1 : ℝ) • (a : F₁) = c + a
      rw [one_smul]) (fun a => by
      change -c + (1 : ℝ) • (a : F₁) = -c + a
      rw [one_smul])
  have hR := hole_side k hk (-c) (by rw [norm_neg, hc, norm_handleCenter]) (iR.comp (outerFloor k))
    (iR.comp (rightFloor k)) (iR.comp (leftFloor k))
    (fun a => zero_add _) (fun a => by
      change -c + (1 : ℝ) • (a : F₁) = -c + a
      rw [one_smul]) (fun a => by
      change c + (1 : ℝ) • (a : F₁) = - -c + a
      rw [one_smul, neg_neg])
  simp only [sphereImage_comp] at hL hR
  refine sub_eq_zero.1 (eq_zero_of_mayerVietoris _ _ (isOpen_holeComplement k c)
    (isOpen_holeComplement k (-c)) (holeComplement_union k) k _ ?_ ?_)
  · change (inducedMap ℤ iL).homologyMap k _ = 0
    rw [map_sub, map_add, hL.1, hL.2, add_zero, sub_self]
  · change (inducedMap ℤ iR).homologyMap k _ = 0
    rw [map_sub, map_add, hR.1, hR.2, zero_add, sub_self]

end Spheres

section Sum

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ} {z : Chains ℤ U.space (2 * k + 1)}
  {ι : Type} [Fintype ι] [DecidableEq ι] {P : DegreeOneNormalMap.{u} w U A ξ k z}
  {f : ι → FramedTube U P.map k} {i j : ι}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "V" => Fin (2 * k + 1) → ℝ

omit [Fintype ι] in
theorem HandleChart.coreClass_sum (hk : 2 ≤ k) (c : HandleChart P f i j) :
    coreClass c.sum = update (coreClass f) j (coreClass f j + coreClass f i) := by
  set g : C(handleDomain k, Cover U P.map) := c.chart
  have key : ∀ (τ : C(HandleSphere (k + 1) × F₁, handleDomain k))
      (s : C(HandleSphere (k + 1), HandleFloor k)),
      τ.comp (coreSphere k) = (floorInclusion k).comp s →
      (sphereImage ((g.comp τ).comp (coreSphere k)) : Homology ℤ (Cover U P.map) k) =
        (inducedMap ℤ (g.comp (floorInclusion k))).homologyMap k (sphereImage s) := by
    intro τ s hτ
    rw [ContinuousMap.comp_assoc, hτ, ← ContinuousMap.comp_assoc, sphereImage_comp]
  have floor : ∀ (τ : C(HandleSphere (k + 1) × F₁, handleDomain k)) (c₀ : F₁) (ρ : ℝ)
      (_ : ∀ q, (τ q).1 = handleTube k c₀ ρ q) (s : C(HandleSphere (k + 1), HandleFloor k))
      (_ : ∀ a, (s a).1.1 = c₀ + ρ • (a : F₁)),
      τ.comp (coreSphere k) = (floorInclusion k).comp s := by
    intro τ c₀ ρ hτ s hs
    refine ContinuousMap.ext fun a => Subtype.ext ?_
    change (τ (a, 0)).1 = ((s a).1.1, 0)
    rw [hτ, handleTube_zero, hs]
  have hl : coreClass f i = (inducedMap ℤ (g.comp (floorInclusion k))).homologyMap k
      (sphereImage (leftFloor k)) := by
    rw [coreClass, c.left]
    exact key _ _ (floor _ _ _ (fun _ => rfl) (leftFloor k) fun _ => rfl)
  have hr : coreClass f j = (inducedMap ℤ (g.comp (floorInclusion k))).homologyMap k
      (sphereImage (rightFloor k)) := by
    rw [coreClass, c.right]
    exact key _ _ (floor _ _ _ (fun _ => rfl) (rightFloor k) fun _ => rfl)
  funext l
  by_cases hl' : l = j
  · rw [hl', update_self, coreClass, show c.sum j = g.comp (outerTube k) from update_self _ _ _,
      key _ _ (floor _ _ _ (fun _ => rfl) (outerFloor k) fun _ => rfl),
      sphereImage_outerFloor k (by omega), map_add, hl, hr]
    exact add_comm _ _
  · rw [update_of_ne hl', coreClass, show c.sum l = f l from update_of_ne hl' _ _]
    rfl

end Sum

end Novikov.WallSurgery.Odd
