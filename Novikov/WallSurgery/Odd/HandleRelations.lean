module

public import Novikov.WallSurgery.Odd.HandleSupport

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

theorem sum_handle_change {R ι H : Type*} [Ring R] [Fintype ι] [DecidableEq ι] {i j : ι}
    [AddCommGroup H] [Module Rᵐᵒᵖ H] (x : ι ⊕ ι → R) (ν ν' : ι ⊕ ι → H)
    (h₁ : ∀ l, ν' (Sum.inl l) = ν (Sum.inl l) - if l = i then ν (Sum.inl j) else 0)
    (h₂ : ∀ l, ν' (Sum.inr l) = ν (Sum.inr l) + if l = j then ν (Sum.inr i) else 0) :
    ∑ t, op (x t) • ν' t =
      ∑ t, op (Sum.elim (update (x ∘ Sum.inl) j (x (Sum.inl j) - x (Sum.inl i)))
        (update (x ∘ Sum.inr) i (x (Sum.inr i) + x (Sum.inr j))) t) • ν t := by
  have e₁ : ∀ l, update (x ∘ Sum.inl) j (x (Sum.inl j) - x (Sum.inl i)) l =
      x (Sum.inl l) - if l = j then x (Sum.inl i) else 0 := by
    intro l
    by_cases hl : l = j
    · rw [hl, update_self, ite_eq_left rfl]
    · rw [update_of_ne hl, ite_eq_right hl, sub_zero]
      rfl
  have e₂ : ∀ l, update (x ∘ Sum.inr) i (x (Sum.inr i) + x (Sum.inr j)) l =
      x (Sum.inr l) + if l = i then x (Sum.inr j) else 0 := by
    intro l
    by_cases hl : l = i
    · rw [hl, update_self, ite_eq_left rfl]
    · rw [update_of_ne hl, ite_eq_right hl, add_zero]
      rfl
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h₁, h₂, e₁, e₂, smul_sub, smul_add,
    op_sub, op_add, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    smul_ite, apply_ite op, ite_smul, op_zero, zero_smul, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem handle_map_sphereImage {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {k : ℕ}
    (g : C(X, Z)) (f : C(HandleSphere (k + 1), X)) :
    Homology.map ℤ g k (sphereImage f) = sphereImage (g.comp f) :=
  (sphereImage_comp g f).symm

section Spheres

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "Sᵏ" => HandleSphere (k + 1)

def parallelMap (c₀ : F₁) (ρ : ℝ) : C(Sᵏ, F₁ × (Fin k → ℝ)) :=
  ⟨fun a => (c₀ + ρ • (a : F₁), rate • waist k (basePoint k)),
    (continuous_const.add (continuous_subtype_val.const_smul ρ)).prodMk continuous_const⟩

theorem parallel_mem (hk : 1 ≤ k) (c₀ : F₁) (ρ : ℝ) (hm : ∀ a : Sᵏ, c₀ + ρ • (a : F₁) ∈ floorBase k)
    (R : Set F₁) (a : Sᵏ) : parallelMap k c₀ ρ a ∈ slab k (floorBase k) R :=
  ⟨hm a, fun _ => waist_basePoint_ne k hk⟩

theorem base_left (a : Sᵏ) : handleCenter k + (1 : ℝ) • (a : F₁) ∈ floorBase k :=
  floor_mem k _ _ (leftTube k) (fun _ => rfl) a

theorem base_right (a : Sᵏ) : -handleCenter k + (1 : ℝ) • (a : F₁) ∈ floorBase k :=
  floor_mem k _ _ (rightTube k) (fun _ => rfl) a

theorem base_outer (a : Sᵏ) : 0 + (6 : ℝ) • (a : F₁) ∈ floorBase k :=
  floor_mem k _ _ (outerTube k) (fun _ => rfl) a

theorem handleTube_parallel (hk : 1 ≤ k) (c₀ : F₁) (ρ : ℝ) (a : Sᵏ) :
    handleTube k c₀ ρ (parallel k a) =
      ((parallelMap k c₀ ρ a).1, WithLp.toLp 2 (parallelMap k c₀ ρ a).2) := by
  change handleTube k c₀ ρ (a, ((basePoint k : Sᵏ) : F₁)) = _
  rw [handleTube_apply, lobe_basePoint k hk, mul_zero, add_zero, map_smul]
  rfl

def wideSphere : C(Sᵏ, offSlice (floorPart k (pantsRegion k)) k) :=
  (toFloor k (pantsRegion k)).comp (intoSet _ _ (wide_mem_pants k))

def narrowSphere : C(Sᵏ, offSlice (floorPart k (pantsRegion k)) k) :=
  (toFloor k (pantsRegion k)).comp (intoSet _ _ (narrow_mem_pants k))

def parallelSphere (hk : 1 ≤ k) (c₀ : F₁) (hm : ∀ a : Sᵏ, c₀ + (1 : ℝ) • (a : F₁) ∈ floorBase k) :
    C(Sᵏ, offSlice (floorPart k (pantsRegion k)) k) :=
  (toFloor k (pantsRegion k)).comp (intoSet _ _ (parallel_mem k hk c₀ 1 hm _))

theorem before_sub_pants : floorPart k (beforeSet k) ⊆ floorPart k (pantsRegion k) :=
  fun _ hx => beforeSet_subset k hx

theorem after_sub_pants : floorPart k (afterSet k) ⊆ floorPart k (pantsRegion k) :=
  fun _ hx => afterSet_subset k hx

theorem wide_before :
    (Homology.map ℤ (sliceInclusion (before_sub_pants k) k) k (sphereImage (wideSphere k)) :
      Homology ℤ _ k) = ellipsoidClass k (beforeSet k) (3 + 1) rate (before_left_mem k) := by
  rw [← before_left_identity]
  exact handle_map_sphereImage _ _

theorem narrow_before (hk : 1 ≤ k) :
    (Homology.map ℤ (sliceInclusion (before_sub_pants k) k) k (sphereImage (narrowSphere k)) :
      Homology ℤ _ k) = ellipsoidClass k (beforeSet k) (-3 + 1) rate (before_right_mem k) := by
  rw [← before_right_identity k hk]
  exact handle_map_sphereImage _ _

theorem narrow_after (hk : 1 ≤ k) :
    (Homology.map ℤ (sliceInclusion (after_sub_pants k) k) k (sphereImage (narrowSphere k)) :
      Homology ℤ _ k) = ellipsoidClass k (afterSet k) (0 + 6) rate (after_outer_mem k) := by
  rw [← after_outer_identity k hk]
  exact handle_map_sphereImage _ _

theorem wide_sub_narrow_after (hk : 2 ≤ k) :
    (Homology.map ℤ (sliceInclusion (after_sub_pants k) k) k
      (sphereImage (wideSphere k) - sphereImage (narrowSphere k)) : Homology ℤ _ k) =
        ellipsoidClass k (afterSet k) (3 + 1) rate (after_left_mem k) := by
  have h₁ : (Homology.map ℤ (sliceInclusion (after_sub_pants k) k) k (sphereImage (wideSphere k)) :
      Homology ℤ _ k) = ellipsoidClass k (afterSet k) (41 / 8) (11 / 8) (after_wide_mem k) :=
    handle_map_sphereImage _ _
  rw [map_sub, h₁, narrow_after k (by omega),
    box_identity k hk (after_wide_mem k) (after_left_mem k) (after_outer_mem k),
    add_sub_cancel_right]

theorem outer_parallel (hk : 1 ≤ k) :
    (Homology.map ℤ (sliceInclusion (after_sub_pants k) k) k
      (sphereImage (parallelSphere k hk _ (base_right k)) +
        sphereImage (parallelSphere k hk _ (base_left k))) : Homology ℤ _ k) =
      sphereImage ((toFloor k (afterSet k)).comp
        (intoSet _ _ (parallel_mem k hk 0 6 (base_outer k) (afterSet k)))) := by
  set lift : C(HandleFloor k, offSlice (floorPart k (afterSet k)) k) :=
    ⟨fun q => ⟨(q, rate • waist k (basePoint k)), fun _ => waist_basePoint_ne k hk⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
  have so : (toFloor k (afterSet k)).comp
      (intoSet _ _ (parallel_mem k hk 0 6 (base_outer k) (afterSet k))) =
        lift.comp (outerFloor k) := rfl
  have sl : (sliceInclusion (after_sub_pants k) k).comp
      (parallelSphere k hk _ (base_left k)) = lift.comp (leftFloor k) := rfl
  have sr : (sliceInclusion (after_sub_pants k) k).comp
      (parallelSphere k hk _ (base_right k)) = lift.comp (rightFloor k) := rfl
  rw [map_add, handle_map_sphereImage, handle_map_sphereImage, sl, sr, so, sphereImage_comp,
    sphereImage_comp, sphereImage_comp, sphereImage_outerFloor k hk, map_add]
  exact add_comm _ _

end Spheres

section Relations

theorem liftOff_coverInclusion {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y]
    {M : Type u} [TopologicalSpace M] {U : UniversalCover π Y} {k : ℕ} {φ : C(M, Y)}
    {C N : Set M} (h : C ⊆ N) (bs : C(HandleSphere (k + 1), Cover U φ))
    (h₁ : ∀ a, (bs a).1.1 ∉ C) (h₂ : ∀ a, (bs a).1.1 ∉ N) :
    liftOff C bs h₁ = (⟨fun x => ⟨(⟨x.1.1.1, fun hx => x.1.1.2 (h hx)⟩, x.1.2), x.2⟩,
      ((((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
        _).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _)⟩ :
        C(Cover U (offMap φ N), Cover U (offMap φ C))).comp (liftOff N bs h₂) :=
  rfl

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ} {z : Chains ℤ U.space (2 * k + 1)}
  {ι : Type} {P : DegreeOneNormalMap.{u} w U A ξ k z} {f : ι → FramedTube U P.map k} {i j : ι}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "Sᵏ" => HandleSphere (k + 1)

theorem HandleChart.liftOff_eq (c : HandleChart P f i j) (C : Set P.manifold) (R : Set F₁)
    (hC : ∀ q : offSlice (floorPart k R) k, (c.chart (sliceDomain _ q)).1.1 ∉ C)
    (g : C(Sᵏ, F₁ × (Fin k → ℝ))) (hm : ∀ a, g a ∈ slab k (floorBase k) R)
    (bs : C(Sᵏ, Cover U P.map)) (hbs : ∀ a, (bs a).1.1 ∉ C)
    (τ : C(Sᵏ × F₁, handleDomain k)) (q : Sᵏ → Sᵏ × F₁)
    (hτ : ∀ a, (τ (q a)).1 = ((g a).1, WithLp.toLp 2 (g a).2))
    (hbsq : ∀ a, bs a = c.chart (τ (q a))) :
    liftOff C bs hbs =
      (c.lift (floorPart k R) C hC).comp ((toFloor k R).comp (intoSet _ g hm)) := by
  have heq : ∀ a, c.chart (sliceDomain (floorPart k R) (toFloor k R (intoSet _ g hm a))) =
      bs a := fun a =>
    (congrArg c.chart (sliceDomain_toFloor k g hm a _ (hτ a) (τ (q a)).2)).trans (hbsq a).symm
  refine ContinuousMap.ext fun a => Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
  · exact (congrArg (fun q : Cover U P.map => q.1.1) (heq a)).symm
  · exact (congrArg (fun q : Cover U P.map => q.1.2) (heq a)).symm

theorem HandleChart.map_lift (c : HandleChart P f i j) {C N : Set P.manifold} (hCN : C ⊆ N)
    {K K' : Set (HandleFloor k)} (h : K ⊆ K')
    (hN : ∀ q : offSlice K' k, (c.chart (sliceDomain _ q)).1.1 ∉ N)
    (hC : ∀ q : offSlice K k, (c.chart (sliceDomain _ q)).1.1 ∉ C) (s : C(Sᵏ, offSlice K' k)) :
    (Homology.map ℤ (coverInclusion (U := U) hCN) k
      (sphereImage ((c.lift K' N hN).comp s)) : Homology ℤ _ k) =
      Homology.map ℤ (c.lift K C hC) k
        (Homology.map ℤ (sliceInclusion h k) k (sphereImage s)) :=
  (handle_map_sphereImage _ _).trans
    ((handle_map_sphereImage ((c.lift K C hC).comp (sliceInclusion h k)) s).symm.trans
      (homologyMap_map_comp (c.lift K C hC) (sliceInclusion h k) k _))

theorem HandleChart.notMem_lift (c : HandleChart P f i j) {C : Set P.manifold}
    {K : Set (HandleFloor k)}
    (hC : ∀ p, (c.chart p).1.1 ∈ C ↔ p.1.2 = 0 ∧ floorPoint p ∈ K) (q : offSlice K k) :
    (c.chart (sliceDomain _ q)).1.1 ∉ C := by
  intro hq
  have h₁ := (hC _).1 hq
  have h₂ : q.1.2 = 0 := (WithLp.toLp_eq_zero 2).1 h₁.1
  exact q.2 h₁.2 h₂

theorem sliceInclusion_toFloor {R R' : Set F₁} (h : floorPart k R ⊆ floorPart k R')
    (g : C(Sᵏ, F₁ × (Fin k → ℝ))) (h₁ : ∀ a, g a ∈ slab k (floorBase k) R')
    (h₂ : ∀ a, g a ∈ slab k (floorBase k) R) :
    (sliceInclusion h k).comp ((toFloor k R').comp (intoSet _ g h₁)) =
      (toFloor k R).comp (intoSet _ g h₂) :=
  rfl

variable [DecidableEq ι]

def HandleChart.classes (c : HandleChart P f i j) (hk : 1 ≤ k) (hf : P.IsTubeSystem f)
    (t : ι ⊕ ι) : Homology ℤ (Cover U (offMap P.map c.support)) k :=
  if h₁ : Sum.elim id id t = i then
    sphereImage ((c.lift _ c.support (c.notMem_lift c.mem_support_iff)).comp
      (Sum.elim (fun _ => wideSphere k) (fun _ => parallelSphere k hk _ (base_left k)) t))
  else if h₂ : Sum.elim id id t = j then
    sphereImage ((c.lift _ c.support (c.notMem_lift c.mem_support_iff)).comp
      (Sum.elim (fun _ => narrowSphere k) (fun _ => parallelSphere k hk _ (base_right k)) t))
  else sphereImage (liftOff c.support (boundarySpheres f t) (c.boundary_notMem_support hf t h₁ h₂))

theorem HandleChart.classes_left_meridian (c : HandleChart P f i j) (hk : 1 ≤ k)
    (hf : P.IsTubeSystem f) : c.classes hk hf (Sum.inl i) =
      sphereImage ((c.lift _ c.support (c.notMem_lift c.mem_support_iff)).comp (wideSphere k)) :=
  dite_eq_left rfl

theorem HandleChart.classes_left_parallel (c : HandleChart P f i j) (hk : 1 ≤ k)
    (hf : P.IsTubeSystem f) : c.classes hk hf (Sum.inr i) =
      sphereImage ((c.lift _ c.support (c.notMem_lift c.mem_support_iff)).comp
        (parallelSphere k hk _ (base_left k))) :=
  dite_eq_left rfl

theorem HandleChart.classes_right_meridian (c : HandleChart P f i j) (hk : 1 ≤ k)
    (hf : P.IsTubeSystem f) (h : i ≠ j) : c.classes hk hf (Sum.inl j) =
      sphereImage ((c.lift _ c.support (c.notMem_lift c.mem_support_iff)).comp
        (narrowSphere k)) :=
  (dite_eq_right (show Sum.elim id id (Sum.inl j : ι ⊕ ι) ≠ i from h.symm)).trans
    (dite_eq_left rfl)

theorem HandleChart.classes_right_parallel (c : HandleChart P f i j) (hk : 1 ≤ k)
    (hf : P.IsTubeSystem f) (h : i ≠ j) : c.classes hk hf (Sum.inr j) =
      sphereImage ((c.lift _ c.support (c.notMem_lift c.mem_support_iff)).comp
        (parallelSphere k hk _ (base_right k))) :=
  (dite_eq_right (show Sum.elim id id (Sum.inr j : ι ⊕ ι) ≠ i from h.symm)).trans
    (dite_eq_left rfl)

theorem HandleChart.classes_other (c : HandleChart P f i j) (hk : 1 ≤ k)
    (hf : P.IsTubeSystem f) (t : ι ⊕ ι) (hti : Sum.elim id id t ≠ i)
    (htj : Sum.elim id id t ≠ j) : c.classes hk hf t =
      sphereImage (liftOff c.support (boundarySpheres f t)
        (c.boundary_notMem_support hf t hti htj)) :=
  (dite_eq_right hti).trans (dite_eq_right htj)

theorem HandleChart.old_classes [Finite ι] [T2Space P.manifold] (c : HandleChart P f i j)
    (hk : 1 ≤ k) (hf : P.IsTubeSystem f) (h : i ≠ j) (t : ι ⊕ ι) :
    (sphereImage (liftOff (coreUnion f) (boundarySpheres f t)
      (hf.boundary_notMem t)) : Homology ℤ _ k) =
        Homology.map ℤ (coverInclusion (U := U) c.coreUnion_sub) k (c.classes hk hf t) := by
  have liftN := c.notMem_lift c.mem_support_iff
  have liftf := c.notMem_lift c.mem_coreUnion_iff
  have left_apply : ∀ q, f i q = c.chart (leftTube k q) := fun q =>
    congrArg (fun t : FramedTube U P.map k => t q) c.left
  have right_apply : ∀ q, f j q = c.chart (rightTube k q) := fun q =>
    congrArg (fun t : FramedTube U P.map k => t q) c.right
  by_cases hti : Sum.elim id id t = i
  · rcases t with l | l
    · obtain rfl : i = l := hti.symm
      rw [c.classes_left_meridian hk hf,
        c.map_lift c.coreUnion_sub (before_sub_pants k) liftN liftf, wide_before, ellipsoidClass,
        handle_map_sphereImage]
      exact congrArg sphereImage (c.liftOff_eq (coreUnion f) (beforeSet k) liftf _
        (before_left_mem k) _ (hf.boundary_notMem _) (leftTube k) (meridian k)
        (fun a => by
          change handleTube k (handleCenter k) 1 (meridian k a) = _
          rw [handleCenter_eq]
          exact handleTube_meridian k 3 1 a) (fun a => left_apply _))
    · obtain rfl : i = l := hti.symm
      rw [c.classes_left_parallel hk hf,
        c.map_lift c.coreUnion_sub (before_sub_pants k) liftN liftf, handle_map_sphereImage,
        handle_map_sphereImage, parallelSphere, sliceInclusion_toFloor (before_sub_pants k)
          _ _ (parallel_mem k hk _ 1 (base_left k) _)]
      exact congrArg sphereImage (c.liftOff_eq (coreUnion f) (beforeSet k) liftf _
        (parallel_mem k hk _ 1 (base_left k) _) _ (hf.boundary_notMem _) (leftTube k)
        (parallel k) (handleTube_parallel k hk _ 1) (fun a => left_apply _))
  by_cases htj : Sum.elim id id t = j
  · rcases t with l | l
    · obtain rfl : j = l := htj.symm
      rw [c.classes_right_meridian hk hf h,
        c.map_lift c.coreUnion_sub (before_sub_pants k) liftN liftf, narrow_before k hk,
        ellipsoidClass, handle_map_sphereImage]
      exact congrArg sphereImage (c.liftOff_eq (coreUnion f) (beforeSet k) liftf _
        (before_right_mem k) _ (hf.boundary_notMem _) (rightTube k) (meridian k)
        (fun a => by
          change handleTube k (-handleCenter k) 1 (meridian k a) = _
          rw [neg_handleCenter_eq]
          exact handleTube_meridian k (-3) 1 a) (fun a => right_apply _))
    · obtain rfl : j = l := htj.symm
      rw [c.classes_right_parallel hk hf h,
        c.map_lift c.coreUnion_sub (before_sub_pants k) liftN liftf, handle_map_sphereImage,
        handle_map_sphereImage, parallelSphere, sliceInclusion_toFloor (before_sub_pants k)
          _ _ (parallel_mem k hk _ 1 (base_right k) _)]
      exact congrArg sphereImage (c.liftOff_eq (coreUnion f) (beforeSet k) liftf _
        (parallel_mem k hk _ 1 (base_right k) _) _ (hf.boundary_notMem _) (rightTube k)
        (parallel k) (handleTube_parallel k hk _ 1) (fun a => right_apply _))
  rw [c.classes_other hk hf t hti htj, handle_map_sphereImage]
  exact congrArg sphereImage (liftOff_coverInclusion c.coreUnion_sub _ _ _)

def HandleChart.newClasses (c : HandleChart P f i j) (hk : 1 ≤ k) (hf : P.IsTubeSystem f) :
    ι ⊕ ι → Homology ℤ (Cover U (offMap P.map c.support)) k :=
  Sum.elim
    (fun l => c.classes hk hf (Sum.inl l) - if l = i then c.classes hk hf (Sum.inl j) else 0)
    (fun l => c.classes hk hf (Sum.inr l) + if l = j then c.classes hk hf (Sum.inr i) else 0)

theorem HandleChart.boundarySpheres_sum (c : HandleChart P f i j) (t : ι ⊕ ι)
    (ht : Sum.elim id id t ≠ j) : boundarySpheres c.sum t = boundarySpheres f t := by
  rcases t with l | l <;> change (c.sum l).comp _ = (f l).comp _ <;>
    rw [show c.sum l = f l from update_of_ne ht _ _]

theorem HandleChart.new_other [Finite ι] [T2Space P.manifold] (c : HandleChart P f i j)
    (hk : 1 ≤ k) (hf : P.IsTubeSystem f) (hg : P.IsTubeSystem c.sum) (t : ι ⊕ ι)
    (hti : Sum.elim id id t ≠ i) (htj : Sum.elim id id t ≠ j) :
    (sphereImage (liftOff (coreUnion c.sum) (boundarySpheres c.sum t)
      (hg.boundary_notMem t)) : Homology ℤ _ k) =
        Homology.map ℤ (coverInclusion (U := U) c.coreUnion_sum_sub) k (c.classes hk hf t) := by
  have off : ∀ a, (boundarySpheres f t a).1.1 ∉ coreUnion c.sum := fun a =>
    c.boundarySpheres_sum t htj ▸ hg.boundary_notMem t a
  have e : liftOff (coreUnion c.sum) (boundarySpheres c.sum t) (hg.boundary_notMem t) =
      liftOff (coreUnion c.sum) (boundarySpheres f t) off := by
    refine ContinuousMap.ext fun a => Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · exact congrArg (fun q : C(Sᵏ, Cover U P.map) => (q a).1.1) (c.boundarySpheres_sum t htj)
    · exact congrArg (fun q : C(Sᵏ, Cover U P.map) => (q a).1.2) (c.boundarySpheres_sum t htj)
  rw [e, c.classes_other hk hf t hti htj, handle_map_sphereImage]
  exact congrArg sphereImage (liftOff_coverInclusion c.coreUnion_sum_sub _ _ _)

theorem HandleChart.new_left [Finite ι] [T2Space P.manifold] (c : HandleChart P f i j)
    (hk : 2 ≤ k) (hf : P.IsTubeSystem f) (hg : P.IsTubeSystem c.sum) (h : i ≠ j) :
    ((sphereImage (liftOff (coreUnion c.sum) (boundarySpheres c.sum (Sum.inl i))
        (hg.boundary_notMem _)) : Homology ℤ _ k) =
      Homology.map ℤ (coverInclusion (U := U) c.coreUnion_sum_sub) k
        (c.classes (by omega) hf (Sum.inl i) - c.classes (by omega) hf (Sum.inl j))) ∧
    (sphereImage (liftOff (coreUnion c.sum) (boundarySpheres c.sum (Sum.inr i))
        (hg.boundary_notMem _)) : Homology ℤ _ k) =
      Homology.map ℤ (coverInclusion (U := U) c.coreUnion_sum_sub) k
        (c.classes (by omega) hf (Sum.inr i)) := by
  have hk1 : 1 ≤ k := by omega
  have liftN := c.notMem_lift c.mem_support_iff
  have liftg := c.notMem_lift (c.mem_coreUnion_sum_iff h)
  have left_apply : ∀ q, f i q = c.chart (leftTube k q) := fun q =>
    congrArg (fun t : FramedTube U P.map k => t q) c.left
  have hgl : c.sum i = f i := update_of_ne h _ _
  constructor
  · have off : ∀ a, (((f i).comp (meridian k)) a).1.1 ∉ coreUnion c.sum := fun a => by
      have := hg.boundary_notMem (Sum.inl i) a
      change ((c.sum i) (meridian k a)).1.1 ∉ _ at this
      rwa [hgl] at this
    have e : liftOff (coreUnion c.sum) (boundarySpheres c.sum (Sum.inl i)) (hg.boundary_notMem _) =
        liftOff (coreUnion c.sum) ((f i).comp (meridian k)) off := by
      refine ContinuousMap.ext fun a => Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · exact congrArg (fun q : FramedTube U P.map k => (q (meridian k a)).1.1) hgl
      · exact congrArg (fun q : FramedTube U P.map k => (q (meridian k a)).1.2) hgl
    rw [e, map_sub, c.classes_left_meridian hk1 hf, c.classes_right_meridian hk1 hf h,
      c.map_lift c.coreUnion_sum_sub (after_sub_pants k) liftN liftg,
      c.map_lift c.coreUnion_sum_sub (after_sub_pants k) liftN liftg, ← map_sub, ← map_sub,
      wide_sub_narrow_after k hk, ellipsoidClass, handle_map_sphereImage]
    exact congrArg sphereImage (c.liftOff_eq (coreUnion c.sum) (afterSet k) liftg _
      (after_left_mem k) _ off (leftTube k) (meridian k)
      (fun a => by
        change handleTube k (handleCenter k) 1 (meridian k a) = _
        rw [handleCenter_eq]
        exact handleTube_meridian k 3 1 a) (fun a => left_apply _))
  · have off : ∀ a, (((f i).comp (parallel k)) a).1.1 ∉ coreUnion c.sum := fun a => by
      have := hg.boundary_notMem (Sum.inr i) a
      change ((c.sum i) (parallel k a)).1.1 ∉ _ at this
      rwa [hgl] at this
    have e : liftOff (coreUnion c.sum) (boundarySpheres c.sum (Sum.inr i)) (hg.boundary_notMem _) =
        liftOff (coreUnion c.sum) ((f i).comp (parallel k)) off := by
      refine ContinuousMap.ext fun a => Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · exact congrArg (fun q : FramedTube U P.map k => (q (parallel k a)).1.1) hgl
      · exact congrArg (fun q : FramedTube U P.map k => (q (parallel k a)).1.2) hgl
    rw [e, c.classes_left_parallel hk1 hf,
      c.map_lift c.coreUnion_sum_sub (after_sub_pants k) liftN liftg, handle_map_sphereImage,
      handle_map_sphereImage, parallelSphere, sliceInclusion_toFloor (after_sub_pants k)
        _ _ (parallel_mem k hk1 _ 1 (base_left k) _)]
    exact congrArg sphereImage (c.liftOff_eq (coreUnion c.sum) (afterSet k) liftg _
      (parallel_mem k hk1 _ 1 (base_left k) _) _ off (leftTube k)
      (parallel k) (handleTube_parallel k hk1 _ 1) (fun a => left_apply _))

theorem HandleChart.new_right [Finite ι] [T2Space P.manifold] (c : HandleChart P f i j)
    (hk : 2 ≤ k) (hf : P.IsTubeSystem f) (hg : P.IsTubeSystem c.sum) (h : i ≠ j) :
    ((sphereImage (liftOff (coreUnion c.sum) (boundarySpheres c.sum (Sum.inl j))
        (hg.boundary_notMem _)) : Homology ℤ _ k) =
      Homology.map ℤ (coverInclusion (U := U) c.coreUnion_sum_sub) k
        (c.classes (by omega) hf (Sum.inl j))) ∧
    (sphereImage (liftOff (coreUnion c.sum) (boundarySpheres c.sum (Sum.inr j))
        (hg.boundary_notMem _)) : Homology ℤ _ k) =
      Homology.map ℤ (coverInclusion (U := U) c.coreUnion_sum_sub) k
        (c.classes (by omega) hf (Sum.inr j) + c.classes (by omega) hf (Sum.inr i)) := by
  have hk1 : 1 ≤ k := by omega
  have liftN := c.notMem_lift c.mem_support_iff
  have liftg := c.notMem_lift (c.mem_coreUnion_sum_iff h)
  have outer_apply : ∀ q, c.sum j q = c.chart (outerTube k q) := fun q =>
    congrArg (fun t : FramedTube U P.map k => t q) (show c.sum j = c.chart.comp (outerTube k) from
      update_self _ _ _)
  constructor
  · rw [c.classes_right_meridian hk1 hf h,
      c.map_lift c.coreUnion_sum_sub (after_sub_pants k) liftN liftg, narrow_after k hk1,
      ellipsoidClass, handle_map_sphereImage]
    exact congrArg sphereImage (c.liftOff_eq (coreUnion c.sum) (afterSet k) liftg _
      (after_outer_mem k) _ (hg.boundary_notMem _) (outerTube k) (meridian k)
      (fun a => by
        change handleTube k 0 6 (meridian k a) = _
        have h0 : (0 : F₁) = axisPoint k 0 := by
          refine PiLp.ext fun m => ?_
          by_cases hm : m = 0 <;> simp [axisPoint, hm]
        rw [h0]
        exact handleTube_meridian k 0 6 a) (fun a => outer_apply _))
  · rw [map_add, c.classes_right_parallel hk1 hf h, c.classes_left_parallel hk1 hf,
      c.map_lift c.coreUnion_sum_sub (after_sub_pants k) liftN liftg,
      c.map_lift c.coreUnion_sum_sub (after_sub_pants k) liftN liftg, ← map_add, ← map_add,
      outer_parallel k hk1, handle_map_sphereImage]
    exact congrArg sphereImage (c.liftOff_eq (coreUnion c.sum) (afterSet k) liftg _
      (parallel_mem k hk1 0 6 (base_outer k) _) _ (hg.boundary_notMem _) (outerTube k)
      (parallel k) (handleTube_parallel k hk1 0 6) (fun a => outer_apply _))

theorem HandleChart.new_classes [Finite ι] [T2Space P.manifold] (c : HandleChart P f i j)
    (hk : 2 ≤ k) (hf : P.IsTubeSystem f) (hg : P.IsTubeSystem c.sum) (h : i ≠ j) (t : ι ⊕ ι) :
    (sphereImage (liftOff (coreUnion c.sum) (boundarySpheres c.sum t)
      (hg.boundary_notMem t)) : Homology ℤ _ k) =
        Homology.map ℤ (coverInclusion (U := U) c.coreUnion_sum_sub) k
          (c.newClasses (by omega) hf t) := by
  have hk1 : 1 ≤ k := by omega
  have e₁ : ∀ l, c.newClasses hk1 hf (Sum.inl l) = c.classes hk1 hf (Sum.inl l) -
      if l = i then c.classes hk1 hf (Sum.inl j) else 0 := fun _ => rfl
  have e₂ : ∀ l, c.newClasses hk1 hf (Sum.inr l) = c.classes hk1 hf (Sum.inr l) +
      if l = j then c.classes hk1 hf (Sum.inr i) else 0 := fun _ => rfl
  rcases t with l | l
  · rw [e₁]
    by_cases hlj : l = j
    · subst l
      rw [ite_eq_right h.symm, sub_zero]
      exact (c.new_right hk hf hg h).1
    by_cases hli : l = i
    · subst l
      rw [ite_eq_left rfl]
      exact (c.new_left hk hf hg h).1
    rw [ite_eq_right hli, sub_zero]
    exact c.new_other hk1 hf hg _ hli hlj
  · rw [e₂]
    by_cases hlj : l = j
    · subst l
      rw [ite_eq_left rfl]
      exact (c.new_right hk hf hg h).2
    rw [ite_eq_right hlj, add_zero]
    by_cases hli : l = i
    · subst l
      exact (c.new_left hk hf hg h).2
    exact c.new_other hk1 hf hg _ hli hlj

omit [DecidableEq ι] in
theorem HandleChart.injective_before_cover [Finite ι] [T2Space P.manifold]
    (c : HandleChart P f i j) (hk : 2 ≤ k) :
    Injective (Homology.map ℤ (coverInclusion (U := U) c.coreUnion_sub) k) :=
  c.injective_coverInclusion c.coreUnion_sub c.isClosed_support c.mem_coreUnion_iff
    c.mem_support_iff (c.support_sub_range fun l _ _ => subset_iUnion (tubeCore f) l)
    (before_sub_pants k) (injective_before k hk (before_sub_pants k))

theorem HandleChart.injective_after_cover [Finite ι] [T2Space P.manifold]
    (c : HandleChart P f i j) (hk : 2 ≤ k) (h : i ≠ j) :
    Injective (Homology.map ℤ (coverInclusion (U := U) c.coreUnion_sum_sub) k) := by
  refine c.injective_coverInclusion c.coreUnion_sum_sub c.isClosed_support
    (c.mem_coreUnion_sum_iff h) c.mem_support_iff
    (c.support_sub_range fun l _ hlj m hm => mem_iUnion.2 ⟨l, ?_⟩) (after_sub_pants k)
    (injective_after k hk (after_sub_pants k))
  rw [show c.sum l = f l from update_of_ne hlj _ _]
  exact hm

theorem HandleChart.mem_relations_sum [Fintype ι] (hk : 2 ≤ k)
    (c : HandleChart P f i j) (hf : P.IsTubeSystem f) (hg : P.IsTubeSystem c.sum) (h : i ≠ j)
    [T2Space P.manifold] (x : ι ⊕ ι → OrientedGroupRing w) :
    x ∈ hg.relations ↔
      Sum.elim (update (x ∘ Sum.inl) j (x (Sum.inl j) - x (Sum.inl i)))
        (update (x ∘ Sum.inr) i (x (Sum.inr i) + x (Sum.inr j))) ∈ hf.relations := by
  have hk1 : 1 ≤ k := by omega
  have key := sum_handle_change (R := OrientedGroupRing w) (i := i) (j := j) x (c.classes hk1 hf)
    (c.newClasses hk1 hf) (fun _ => rfl) (fun _ => rfl)
  generalize Sum.elim (update (x ∘ Sum.inl) j (x (Sum.inl j) - x (Sum.inl i)))
    (update (x ∘ Sum.inr) i (x (Sum.inr i) + x (Sum.inr j))) = y at key ⊢
  have eg : (∑ t, op (x t) • (sphereImage (liftOff (coreUnion c.sum) (boundarySpheres c.sum t)
      (hg.boundary_notMem t)) : Homology ℤ _ k)) =
        Homology.map ℤ (coverInclusion (U := U) c.coreUnion_sum_sub) k
          (∑ t, op (x t) • c.newClasses hk1 hf t) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [c.new_classes hk hf hg h t,
      homologyMap_smul_cover (coverInclusion (U := U) c.coreUnion_sum_sub) fun _ _ => rfl]
  have ef : (∑ t, op (y t) • (sphereImage (liftOff (coreUnion f) (boundarySpheres f t)
      (hf.boundary_notMem t)) : Homology ℤ _ k)) =
        Homology.map ℤ (coverInclusion (U := U) c.coreUnion_sub) k
          (∑ t, op (y t) • c.classes hk1 hf t) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [c.old_classes hk1 hf h t,
      homologyMap_smul_cover (coverInclusion (U := U) c.coreUnion_sub) fun _ _ => rfl]
  rw [DegreeOneNormalMap.IsTubeSystem.relations, DegreeOneNormalMap.IsTubeSystem.relations,
    mem_relationsOff, mem_relationsOff]
  refine (Eq.congr_left eg).trans ?_
  refine Iff.trans ?_ (Eq.congr_left ef).symm
  rw [map_eq_zero_iff _ (c.injective_after_cover hk h),
    map_eq_zero_iff _ (c.injective_before_cover hk), key]

end Relations

end Novikov.WallSurgery.Odd
