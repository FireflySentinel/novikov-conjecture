module

public import Novikov.WallSurgery.Odd.HandleCover
public import Novikov.WallSurgery.Odd.HandleIdentities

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

section Support

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ} {z : Chains ℤ U.space (2 * k + 1)}
  {ι : Type} {P : DegreeOneNormalMap.{u} w U A ξ k z} {f : ι → FramedTube U P.map k} {i j : ι}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

def tubeCore (f : ι → FramedTube U P.map k) (l : ι) : Set P.manifold :=
  range fun a => (f l (a, 0)).1.1

theorem pants_mem_handleDomain {x : F₁} (hx : x ∈ pantsRegion k) :
    (x, (0 : F₂)) ∈ handleDomain k :=
  ⟨lt_of_le_of_lt hx.1 (by norm_num), lt_of_lt_of_le (by norm_num) hx.2.1,
    lt_of_lt_of_le (by norm_num) hx.2.2⟩

def HandleChart.support (c : HandleChart P f i j) : Set P.manifold :=
  range (fun x : pantsRegion k => (c.chart ⟨(x.1, 0), pants_mem_handleDomain x.2⟩).1.1) ∪
    ⋃ l : {l : ι // l ≠ i ∧ l ≠ j}, tubeCore f l.1

theorem HandleChart.isClosed_support [Finite ι] [T2Space P.manifold] (c : HandleChart P f i j) :
    IsClosed c.support := by
  have pcompact : IsCompact (pantsRegion k) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_pantsRegion k)
      ((isBounded_closedBall (x := (0 : F₁)) (r := 6)).subset fun x hx =>
        mem_closedBall_zero_iff.2 hx.1)
  have : CompactSpace (pantsRegion k) := isCompact_iff_compactSpace.1 pcompact
  refine (IsCompact.isClosed ?_).union (isClosed_iUnion_of_finite fun l => ?_)
  · exact isCompact_range (c.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))
  · have : CompactSpace (HandleSphere (k + 1)) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    exact (isCompact_range (continuous_fst.comp (continuous_subtype_val.comp
      ((f l.1).continuous.comp (continuous_id.prodMk continuous_const))))).isClosed

theorem HandleChart.mem_support_iff (c : HandleChart P f i j) (p : handleDomain k) :
    (c.chart p).1.1 ∈ c.support ↔ p.1.2 = 0 ∧ floorPoint p ∈ floorPart k (pantsRegion k) := by
  have he := c.isSmoothOpenEmbedding.isOpenEmbedding
  constructor
  · rintro (⟨x, hx⟩ | hx)
    · have hp := congrArg Subtype.val (he.injective hx)
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hp
      refine ⟨h₂.symm, ?_⟩
      change p.1.1 ∈ pantsRegion k
      rw [← h₁]
      exact x.2
    · obtain ⟨l, a, ha⟩ := mem_iUnion.1 hx
      exact absurd ha.symm (c.avoid l.1 l.2.1 l.2.2 p (a, 0))
  · rintro ⟨h₁, h₂⟩
    exact Or.inl ⟨⟨p.1.1, h₂⟩, congrArg (fun p => (c.chart p).1.1)
      (Subtype.ext (Prod.ext rfl h₁.symm))⟩

theorem HandleChart.mem_tubeCore_iff (c : HandleChart P f i j) (g : FramedTube U P.map k)
    (τ : C(HandleSphere (k + 1) × F₁, handleDomain k)) (c₀ : F₁) {ρ : ℝ} (hρ : 0 < ρ)
    (hτ : ∀ q, (τ q).1 = handleTube k c₀ ρ q) (hg : g = c.chart.comp τ) (p : handleDomain k) :
    (c.chart p).1.1 ∈ range (fun a => (g (a, 0)).1.1) ↔ p.1.2 = 0 ∧ ‖p.1.1 - c₀‖ = ρ := by
  have he := c.isSmoothOpenEmbedding.isOpenEmbedding
  have on_sphere : p ∈ range (fun a => τ (a, 0)) ↔ p.1.2 = 0 ∧ ‖p.1.1 - c₀‖ = ρ := by
    constructor
    · rintro ⟨a, rfl⟩
      dsimp only
      rw [hτ, handleTube_zero]
      refine ⟨rfl, ?_⟩
      change ‖c₀ + ρ • (a : F₁) - c₀‖ = ρ
      rw [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.1 a.2, mul_one,
        Real.norm_of_nonneg hρ.le]
    · rintro ⟨h₁, h₂⟩
      refine ⟨⟨ρ⁻¹ • (p.1.1 - c₀), ?_⟩, Subtype.ext ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, h₂,
          inv_mul_cancel₀ hρ.ne']
      · dsimp only
        rw [hτ, handleTube_zero]
        refine Prod.ext ?_ h₁.symm
        change c₀ + ρ • ρ⁻¹ • (p.1.1 - c₀) = p.1.1
        rw [smul_inv_smul₀ hρ.ne', add_sub_cancel]
  rw [← on_sphere]
  subst hg
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, he.injective ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, congrArg (fun p => (c.chart p).1.1) ha⟩

theorem HandleChart.tubeCore_sub_support (c : HandleChart P f i j) (g : FramedTube U P.map k)
    (τ : C(HandleSphere (k + 1) × F₁, handleDomain k)) (c₀ : F₁) (ρ : ℝ)
    (hτ : ∀ q, (τ q).1 = handleTube k c₀ ρ q) (hg : g = c.chart.comp τ)
    (hm : ∀ a : HandleSphere (k + 1), c₀ + ρ • (a : F₁) ∈ pantsRegion k) :
    (range fun a => (g (a, 0)).1.1) ⊆ c.support := by
  subst hg
  rintro _ ⟨a, rfl⟩
  have h₀ : (τ (a, 0)).1 = (c₀ + ρ • (a : F₁), 0) := by rw [hτ, handleTube_zero]
  refine (c.mem_support_iff (τ (a, 0))).2 ⟨?_, ?_⟩
  · rw [h₀]
  · change (τ (a, 0)).1.1 ∈ pantsRegion k
    rw [h₀]
    exact hm a

theorem left_pants (a : HandleSphere (k + 1)) :
    handleCenter k + (1 : ℝ) • (a : F₁) ∈ pantsRegion k :=
  beforeSet_subset k (Or.inl (by
    rw [add_sub_cancel_left, one_smul, mem_sphere_zero_iff_norm.1 a.2]))

theorem right_pants (a : HandleSphere (k + 1)) :
    -handleCenter k + (1 : ℝ) • (a : F₁) ∈ pantsRegion k :=
  beforeSet_subset k (Or.inr (by
    rw [show -handleCenter k + (1 : ℝ) • (a : F₁) + handleCenter k = (1 : ℝ) • (a : F₁) by abel,
      one_smul, mem_sphere_zero_iff_norm.1 a.2]))

theorem outer_pants (a : HandleSphere (k + 1)) : 0 + (6 : ℝ) • (a : F₁) ∈ pantsRegion k :=
  afterSet_subset k (Or.inr (by
    rw [zero_add, norm_smul, mem_sphere_zero_iff_norm.1 a.2, mul_one,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]))

theorem HandleChart.core_left_sub (c : HandleChart P f i j) : tubeCore f i ⊆ c.support :=
  c.tubeCore_sub_support (f i) (leftTube k) _ _ (fun _ => rfl) c.left left_pants

theorem HandleChart.core_right_sub (c : HandleChart P f i j) : tubeCore f j ⊆ c.support :=
  c.tubeCore_sub_support (f j) (rightTube k) _ _ (fun _ => rfl) c.right right_pants

theorem HandleChart.coreUnion_sub (c : HandleChart P f i j) : coreUnion f ⊆ c.support := by
  refine iUnion_subset fun l => ?_
  by_cases hli : l = i
  · rw [hli]
    exact c.core_left_sub
  by_cases hlj : l = j
  · rw [hlj]
    exact c.core_right_sub
  exact fun m hm => Or.inr (mem_iUnion.2 ⟨⟨l, hli, hlj⟩, hm⟩)

theorem HandleChart.coreUnion_sum_sub [DecidableEq ι] (c : HandleChart P f i j) :
    coreUnion c.sum ⊆ c.support := by
  refine iUnion_subset fun l => ?_
  by_cases hlj : l = j
  · rw [hlj, show c.sum j = c.chart.comp (outerTube k) from update_self _ _ _]
    exact c.tubeCore_sub_support _ (outerTube k) _ _ (fun _ => rfl) rfl outer_pants
  rw [show c.sum l = f l from update_of_ne hlj _ _]
  by_cases hli : l = i
  · rw [hli]
    exact c.core_left_sub
  exact fun m hm => Or.inr (mem_iUnion.2 ⟨⟨l, hli, hlj⟩, hm⟩)

theorem HandleChart.notMem_tubeCore (c : HandleChart P f i j) {l : ι} (hli : l ≠ i) (hlj : l ≠ j)
    (p : handleDomain k) : (c.chart p).1.1 ∉ tubeCore f l := by
  rintro ⟨a, ha⟩
  exact c.avoid l hli hlj p (a, 0) ha.symm

theorem HandleChart.mem_coreUnion_iff (c : HandleChart P f i j) (p : handleDomain k) :
    (c.chart p).1.1 ∈ coreUnion f ↔ p.1.2 = 0 ∧ floorPoint p ∈ floorPart k (beforeSet k) := by
  have mem_left := c.mem_tubeCore_iff (f i) (leftTube k) (handleCenter k) one_pos (fun _ => rfl)
    c.left p
  have mem_right := c.mem_tubeCore_iff (f j) (rightTube k) (-handleCenter k) one_pos
    (fun _ => rfl) c.right p
  change (c.chart p).1.1 ∈ ⋃ l, tubeCore f l ↔ p.1.2 = 0 ∧ (‖p.1.1 - handleCenter k‖ = 1 ∨
    ‖p.1.1 + handleCenter k‖ = 1)
  rw [mem_iUnion, ← sub_neg_eq_add p.1.1]
  constructor
  · rintro ⟨l, hl⟩
    by_cases hli : l = i
    · rw [hli] at hl
      exact ⟨(mem_left.1 hl).1, Or.inl (mem_left.1 hl).2⟩
    by_cases hlj : l = j
    · rw [hlj] at hl
      exact ⟨(mem_right.1 hl).1, Or.inr (mem_right.1 hl).2⟩
    exact absurd hl (c.notMem_tubeCore hli hlj p)
  · rintro ⟨h₁, h₂ | h₂⟩
    · exact ⟨i, mem_left.2 ⟨h₁, h₂⟩⟩
    · exact ⟨j, mem_right.2 ⟨h₁, h₂⟩⟩

theorem HandleChart.mem_coreUnion_sum_iff [DecidableEq ι] (c : HandleChart P f i j) (h : i ≠ j)
    (p : handleDomain k) :
    (c.chart p).1.1 ∈ coreUnion c.sum ↔
      p.1.2 = 0 ∧ floorPoint p ∈ floorPart k (afterSet k) := by
  have mem_left := c.mem_tubeCore_iff (f i) (leftTube k) (handleCenter k) one_pos (fun _ => rfl)
    c.left p
  have mem_outer := c.mem_tubeCore_iff (c.chart.comp (outerTube k)) (outerTube k) 0
    (by norm_num : (0 : ℝ) < 6) (fun _ => rfl) rfl p
  rw [sub_zero] at mem_outer
  have hout : (c.chart p).1.1 ∈ tubeCore c.sum j ↔ p.1.2 = 0 ∧ ‖p.1.1‖ = 6 := by
    rw [tubeCore, show c.sum j = c.chart.comp (outerTube k) from update_self _ _ _]
    exact mem_outer
  have hgl : ∀ l, l ≠ j → tubeCore c.sum l = tubeCore f l := fun l hl => by
    rw [tubeCore, tubeCore, show c.sum l = f l from update_of_ne hl _ _]
  change (c.chart p).1.1 ∈ ⋃ l, tubeCore c.sum l ↔
    p.1.2 = 0 ∧ (‖p.1.1 - handleCenter k‖ = 1 ∨ ‖p.1.1‖ = 6)
  rw [mem_iUnion]
  constructor
  · rintro ⟨l, hl⟩
    by_cases hlj : l = j
    · rw [hlj] at hl
      exact ⟨(hout.1 hl).1, Or.inr (hout.1 hl).2⟩
    rw [hgl l hlj] at hl
    by_cases hli : l = i
    · rw [hli] at hl
      exact ⟨(mem_left.1 hl).1, Or.inl (mem_left.1 hl).2⟩
    exact absurd hl (c.notMem_tubeCore hli hlj p)
  · rintro ⟨h₁, h₂ | h₂⟩
    · refine ⟨i, ?_⟩
      rw [hgl i h]
      exact mem_left.2 ⟨h₁, h₂⟩
    · exact ⟨j, hout.2 ⟨h₁, h₂⟩⟩

theorem HandleChart.support_sub_range (c : HandleChart P f i j) {C : Set P.manifold}
    (hC : ∀ l, l ≠ i → l ≠ j → tubeCore f l ⊆ C) :
    ∀ m ∈ c.support, m ∉ C → m ∈ range fun p => (c.chart p).1.1 := by
  intro m hm hmC
  rcases hm with ⟨x, rfl⟩ | hm
  · exact ⟨_, rfl⟩
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    exact absurd (hC l.1 l.2.1 l.2.2 hl) hmC

theorem HandleChart.boundary_notMem_support (c : HandleChart P f i j) (hf : P.IsTubeSystem f)
    (t : ι ⊕ ι) (hti : Sum.elim id id t ≠ i) (htj : Sum.elim id id t ≠ j)
    (a : HandleSphere (k + 1)) : (boundarySpheres f t a).1.1 ∉ c.support := by
  intro hx
  set l := Sum.elim id id t with hl
  obtain ⟨q, hq'⟩ : ∃ q : HandleSphere (k + 1) × F₁, boundarySpheres f t a = f l q := by
    rcases t with m | m
    · exact ⟨(basePoint k, a.1), rfl⟩
    · exact ⟨(a, (basePoint k).1), rfl⟩
  rcases hx with ⟨y, hy⟩ | hx
  · refine c.avoid l hti htj ⟨(y.1, 0), pants_mem_handleDomain y.2⟩ q ?_
    rw [← hq']
    exact hy
  · obtain ⟨m, b, hb⟩ := mem_iUnion.1 hx
    by_cases hml : m.1 = l
    · exact hf.boundary_notMem t a (mem_iUnion.2 ⟨m.1, b, hb⟩)
    · exact disjoint_left.1 (hf.disjoint hml) ⟨(b, 0), hb⟩ ⟨q, by rw [hq']⟩

end Support

end Novikov.WallSurgery.Odd
