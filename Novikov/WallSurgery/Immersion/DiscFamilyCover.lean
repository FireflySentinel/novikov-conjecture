module

public import Novikov.WallSurgery.Immersion.DiscImmersion

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale

namespace Novikov.WallSurgery

variable {q : ℕ}

def gridCube (s : ℝ) (v : Fin q → ℤ) : Set (𝔼 q) := (GridFace.mk v Finset.univ).set s

def GridOuter (s δ : ℝ) (f : GridFace q) : Prop :=
  ∃ v, f.set s ⊆ gridCube s v ∧ ¬gridCube s v ⊆ closedBall 0 (1 - δ)

def gridDone (s δ : ℝ) (S : Finset (GridFace q)) : Set (𝔼 q) :=
  {y | 1 - δ / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1} ∪
    (⋃ f ∈ {f : GridFace q | f.set s ⊆ closedBall 0 1 ∧ GridOuter s δ f}, f.set s) ∪
      ⋃ f ∈ S, f.set s

theorem mem_gridCube_corner {s : ℝ} (hs : 0 < s) (f : GridFace q) :
    f.set s ⊆ gridCube s f.corner := by
  intro y hy j
  refine ⟨fun _ => ?_, fun h => absurd (Finset.mem_univ j) h⟩
  change y j ∈ Icc (s * f.corner j) (s * f.corner j + s)
  by_cases hj : j ∈ f.free
  · exact (hy j).1 hj
  · rw [(hy j).2 hj]
    exact ⟨le_rfl, le_add_of_nonneg_right hs.le⟩

theorem subset_of_not_gridOuter {s δ : ℝ} (hs : 0 < s) {f : GridFace q}
    (hf : ¬GridOuter s δ f) : f.set s ⊆ closedBall 0 (1 - δ) :=
  (mem_gridCube_corner hs f).trans
    (by_contra fun hc => hf ⟨_, mem_gridCube_corner hs f, hc⟩)

theorem norm_of_mem_gridDone_empty {s δ : ℝ} (hs : 0 < s) (hsδ : s * (q + 1) < δ / 2)
    (hδ : 0 < δ) {y : 𝔼 q} (hy : y ∈ gridDone s δ ∅) : 1 - 3 * δ ≤ ‖y‖ ∧ ‖y‖ ≤ 1 := by
  rcases hy with (hy | hy) | hy
  · exact ⟨by linarith [hy.1], hy.2⟩
  · obtain ⟨f, hf, hyf⟩ := mem_iUnion₂.1 hy
    obtain ⟨hf1, v, hfv, hv⟩ := hf
    obtain ⟨w, hw, hwn⟩ := not_subset.1 hv
    rw [mem_closedBall_zero_iff, not_le] at hwn
    have h1 := GridFace.dist_le hs.le (hfv hyf) hw
    have h2 := norm_sub_norm_le w y
    rw [← dist_eq_norm, dist_comm] at h2
    exact ⟨by linarith, mem_closedBall_zero_iff.1 (hf1 hyf)⟩
  · simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, mem_empty_iff_false] at hy

theorem closedBall_subset_gridDone {s δ : ℝ} (hs : 0 < s) (hsδ : s * (q + 1) < δ / 2)
    {Kin : Finset (GridFace q)}
    (hKin : ∀ f, f ∈ Kin ↔ f.set s ⊆ closedBall 0 1 ∧ ¬GridOuter s δ f) {y : 𝔼 q}
    (hy1 : ‖y‖ ≤ 1) : y ∈ gridDone s δ Kin := by
  classical
  rcases le_or_gt (1 - δ / 2) ‖y‖ with h1 | h1
  · exact Or.inl (Or.inl ⟨h1, hy1⟩)
  obtain ⟨v, hyv⟩ : ∃ v : Fin q → ℤ, y ∈ gridCube s v := by
    refine ⟨fun j => ⌊y j / s⌋, fun j => ⟨fun _ => ?_, fun h => absurd (Finset.mem_univ j) h⟩⟩
    change y j ∈ Icc (s * ⌊y j / s⌋) (s * ⌊y j / s⌋ + s)
    have h2 := (le_div_iff₀ hs).1 (Int.floor_le (y j / s))
    have h3 := (div_lt_iff₀ hs).1 (Int.lt_floor_add_one (y j / s))
    rw [add_mul, one_mul] at h3
    rw [mul_comm]
    exact ⟨h2, h3.le⟩
  have hv1 : (GridFace.mk v Finset.univ).set s ⊆ closedBall 0 1 := by
    intro w hw
    have h2 := GridFace.dist_le hs.le hw hyv
    have h3 := norm_sub_norm_le w y
    rw [← dist_eq_norm] at h3
    rw [mem_closedBall_zero_iff]
    linarith
  by_cases ho : GridOuter s δ (GridFace.mk v Finset.univ)
  · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, ⟨hv1, ho⟩, hyv⟩))
  · exact Or.inr (mem_iUnion₂.2 ⟨_, (hKin _).2 ⟨hv1, ho⟩, hyv⟩)

theorem exists_gridBoundary {s δ : ℝ} (hs : 0 < s) {Kin S : Finset (GridFace q)} {f : GridFace q}
    (hKin : ∀ f, f ∈ Kin ↔ f.set s ⊆ closedBall 0 1 ∧ ¬GridOuter s δ f) (hf : f ∈ Kin)
    (hclos : ∀ g ∈ Kin, g.set s ⊆ f.set s → g.dim < f.dim → g ∈ S) :
    ∃ Bd : Set (𝔼 q), IsCompact Bd ∧ Bd ⊆ gridDone s δ S ∧
      ∀ z ∈ f.set s, z ∉ f.inner s → z ∈ Bd := by
  classical
  have hf1 := ((hKin f).1 hf).1
  have hfin : {g : GridFace q | g.set s ⊆ f.set s ∧ g.dim < f.dim}.Finite :=
    (finite_gridFace (q := q) hs 1).subset fun g hg => hg.1.trans hf1
  refine ⟨⋃ g ∈ {g : GridFace q | g.set s ⊆ f.set s ∧ g.dim < f.dim}, g.set s,
    hfin.isCompact_biUnion fun g _ => g.isCompact_set, ?_, fun z hz hzi => ?_⟩
  · refine iUnion₂_subset fun g hg => ?_
    have hg1 : g.set s ⊆ closedBall 0 1 := hg.1.trans hf1
    by_cases ho : GridOuter s δ g
    · exact fun y hy => Or.inl (Or.inr (mem_iUnion₂.2 ⟨g, ⟨hg1, ho⟩, hy⟩))
    · exact fun y hy => Or.inr (mem_iUnion₂.2
        ⟨g, hclos g ((hKin g).2 ⟨hg1, ho⟩) hg.1 hg.2, hy⟩)
  · obtain ⟨g, hzg, hgf, hgd⟩ := GridFace.exists_boundary_face hs hz hzi
    exact mem_iUnion₂.2 ⟨g, ⟨hgf, hgd⟩, hzg⟩

theorem exists_gridProtection {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) {Kin S : Finset (GridFace q)}
    {f : GridFace q} (hKin : ∀ f, f ∈ Kin ↔ f.set s ⊆ closedBall 0 1 ∧ ¬GridOuter s δ f)
    (hf : f ∈ Kin) (hSK : S ⊆ Kin) (hnot : ∀ g ∈ S, ¬f.set s ⊆ g.set s) :
    ∃ E : Set (𝔼 q), IsClosed E ∧ (∀ z ∈ E, z ∉ f.inner s) ∧ gridDone s δ S ⊆ E ∧
      (∀ z : 𝔼 q, 1 - δ / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 → z ∈ E) ∧
      ∀ g : GridFace q, g.set s ⊆ closedBall 0 1 → ¬f.set s ⊆ g.set s → g.set s ⊆ E := by
  have hfin : {g : GridFace q | g.set s ⊆ closedBall 0 1 ∧ ¬f.set s ⊆ g.set s}.Finite :=
    (finite_gridFace (q := q) hs 1).subset fun g hg => hg.1
  set W : Set (𝔼 q) := {y | 1 - δ / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1} with hW
  have hWc : IsClosed W := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hsub : ∀ g : GridFace q, g.set s ⊆ closedBall 0 1 → ¬f.set s ⊆ g.set s → g.set s ⊆
      W ∪ ⋃ g ∈ {g : GridFace q | g.set s ⊆ closedBall 0 1 ∧ ¬f.set s ⊆ g.set s}, g.set s :=
    fun g hg1 hg2 y hy => Or.inr (mem_iUnion₂.2 ⟨g, ⟨hg1, hg2⟩, hy⟩)
  refine ⟨W ∪ ⋃ g ∈ {g : GridFace q | g.set s ⊆ closedBall 0 1 ∧ ¬f.set s ⊆ g.set s}, g.set s,
    hWc.union (hfin.isClosed_biUnion fun g _ => g.isCompact_set.isClosed), ?_, ?_,
    fun z h1 h2 => Or.inl ⟨h1, h2⟩, hsub⟩
  · rintro z (h1 | h1) hz
    · have h2 := mem_closedBall_zero_iff.1
        (subset_of_not_gridOuter hs ((hKin f).1 hf).2 (f.inner_subset hz))
      linarith [h1.1]
    · obtain ⟨g, hg, hzg⟩ := mem_iUnion₂.1 h1
      exact hg.2 (GridFace.subset_of_mem_inner hs hz hzg)
  · rintro y ((hy | hy) | hy)
    · exact Or.inl hy
    · obtain ⟨g, hg, hyg⟩ := mem_iUnion₂.1 hy
      obtain ⟨hg1, v, hgv, hv⟩ := hg
      exact hsub g hg1 (fun h => ((hKin f).1 hf).2 ⟨v, h.trans hgv, hv⟩) hyg
    · obtain ⟨g, hg, hyg⟩ := mem_iUnion₂.1 hy
      exact hsub g ((hKin g).1 (hSK hg)).1 (hnot g hg) hyg

end Novikov.WallSurgery
