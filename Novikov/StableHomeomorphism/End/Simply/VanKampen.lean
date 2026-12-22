module

public import Novikov.StableHomeomorphism.End.Cut.Defs
public import Novikov.Fibering.ChapterVI.Pi1
public import Novikov.SmoothCobordism.LevelGroup.Complement
public import Novikov.SmoothCobordism.Slide.Sphere

@[expose] public section

noncomputable section

open Set Function Topology Metric
open Novikov.SmoothCobordism
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

theorem simplyConnectedSpace_of_retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (i : C(X, Y)) (r : C(Y, X)) (h : ∀ x, r (i x) = x) :
    SimplyConnectedSpace X := by
  have : PathConnectedSpace X :=
    (show Surjective r from fun x => ⟨i x, h x⟩).pathConnectedSpace r.continuous
  refine simply_connected_iff_paths_homotopic'.mpr ⟨this, fun {x y} p q => ?_⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (p.map i.continuous) (q.map i.continuous)
  exact ⟨{ toFun := fun z => r (H z)
           continuous_toFun := r.continuous.comp H.continuous
           map_zero_left := fun t => (congrArg r (H.apply_zero t)).trans (h _)
           map_one_left := fun t => (congrArg r (H.apply_one t)).trans (h _)
           prop' := fun t s hs => (congrArg r (H.eq_fst t hs)).trans (h _) }⟩

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

namespace Cut

variable (c : Cut m W)

def bicollar (J : Set ℝ) : Set W := c.map '' (univ ×ˢ J)

theorem isOpen_bicollar {J : Set ℝ} (hJ : IsOpen J) : IsOpen (c.bicollar J) :=
  c.smooth.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod hJ)

theorem map_mem_bicollar {J : Set ℝ} (s : c.S) (t : ℝ) : c.map (s, t) ∈ c.bicollar J ↔ t ∈ J := by
  rw [bicollar, c.smooth.isOpenEmbedding.injective.mem_set_image]
  simp

theorem side_union_bicollar {a : ℝ} (ha : a < 0) :
    c.side ∪ c.bicollar (Ioi a) = interior c.side ∪ c.bicollar (Ioi a) := by
  refine Subset.antisymm (union_subset (fun x hx => ?_) subset_union_right)
    (union_subset_union_left _ interior_subset)
  by_cases h : x ∈ interior c.side
  · exact Or.inl h
  · obtain ⟨s, rfl⟩ := c.mem_level hx h
    exact Or.inr ((c.map_mem_bicollar s 0).2 ha)

theorem coside_union_bicollar {b : ℝ} (hb : 0 < b) :
    c.coside ∪ c.bicollar (Iio b) = c.sideᶜ ∪ c.bicollar (Iio b) := by
  refine Subset.antisymm (union_subset (fun x hx => ?_) subset_union_right)
    (union_subset_union_left _ fun x hx h => hx (interior_subset h))
  by_cases h : x ∈ c.side
  · obtain ⟨s, rfl⟩ := c.mem_level h hx
    exact Or.inr ((c.map_mem_bicollar s 0).2 hb)
  · exact Or.inl h

theorem isOpen_side_union_bicollar {a : ℝ} (ha : a < 0) : IsOpen (c.side ∪ c.bicollar (Ioi a)) := by
  rw [c.side_union_bicollar ha]
  exact isOpen_interior.union (c.isOpen_bicollar isOpen_Ioi)

theorem isOpen_coside_union_bicollar {b : ℝ} (hb : 0 < b) : IsOpen (c.coside ∪ c.bicollar (Iio b)) := by
  rw [c.coside_union_bicollar hb]
  exact c.isClosed.isOpen_compl.union (c.isOpen_bicollar isOpen_Iio)

theorem inter_union_bicollar {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (c.side ∪ c.bicollar (Ioi a)) ∩ (c.coside ∪ c.bicollar (Iio b)) = c.bicollar (Ioo a b) := by
  ext x
  by_cases h : x ∈ range c.map
  · obtain ⟨⟨s, t⟩, rfl⟩ := h
    simp only [mem_inter_iff, mem_union, c.mem_side, c.mem_coside, c.map_mem_bicollar, mem_Ioi,
      mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.elim (fun h => by linarith) id, h2.elim (fun h => by linarith) id⟩
    · exact fun h => ⟨Or.inr h.1, Or.inr h.2⟩
  have hover (J : Set ℝ) : x ∉ c.bicollar J := fun ⟨p, _, hp⟩ => h ⟨p, hp⟩
  simp only [mem_inter_iff, mem_union, hover, or_false, iff_false, not_and]
  intro h1 h2
  obtain ⟨s, rfl⟩ := c.mem_level h1 h2
  exact h ⟨(s, 0), rfl⟩

theorem exists_retraction {A B : Set W} (hA : IsClosed A) (hB : IsClosed B) {J : Set ℝ}
    (hcov : ∀ x ∈ c.bicollar J, x ∈ A ∨ x ∈ B) (h0 : ∀ s, c.map (s, 0) ∈ A)
    (hfr : frontier A ⊆ range fun s => c.map (s, 0)) :
    ∃ r : C((A ∪ c.bicollar J : Set W), A), (∀ x (hx : x ∈ A), r ⟨x, Or.inl hx⟩ = ⟨x, hx⟩) ∧
      ∀ y : (A ∪ c.bicollar J : Set W), y.1 ∉ A → (r y).1 ∈ range fun s => c.map (s, 0) := by
  classical
  rcases isEmpty_or_nonempty c.S with hS | hS
  · have hu (x : (A ∪ c.bicollar J : Set W)) : x.1 ∈ A :=
      x.2.resolve_right fun ⟨p, _, _⟩ => hS.false p.1
    exact ⟨⟨fun x => ⟨x.1, hu x⟩, continuous_subtype_val.subtype_mk _⟩, fun _ _ => rfl,
      fun y hy => (hy (hu y)).elim⟩
  have : Nonempty (c.S × ℝ) := ⟨(Classical.arbitrary c.S, 0)⟩
  set e := c.smooth.isOpenEmbedding.toOpenPartialHomeomorph c.map with he
  have hinv (p : c.S × ℝ) : e.symm (c.map p) = p :=
    c.smooth.isOpenEmbedding.toOpenPartialHomeomorph_left_inv c.map
  set g : (A ∪ c.bicollar J : Set W) → W := fun x => if x.1 ∈ A then x.1 else c.map ((e.symm x.1).1, 0)
    with hg
  have hgA (x) : g x ∈ A := by
    by_cases h : x.1 ∈ A
    · simpa only [hg, ite_eq_left h] using h
    · simp only [hg, ite_eq_right h]
      exact h0 _
  have hrange (x : (A ∪ c.bicollar J : Set W)) (hx : x.1 ∈ B) (h : x.1 ∉ A) : x.1 ∈ range c.map := by
    obtain ⟨p, _, hp⟩ := x.2.resolve_left h
    exact ⟨p, hp⟩
  have hsub (x : (A ∪ c.bicollar J : Set W)) : x.1 ∈ A ∨ x.1 ∈ B :=
    x.2.elim Or.inl (hcov _)
  have h1 : ContinuousOn g (Subtype.val ⁻¹' A) :=
    continuous_subtype_val.continuousOn.congr fun x hx => ite_eq_left hx
  have hlevel (x : (A ∪ c.bicollar J : Set W)) (h : x.1 ∈ A) (hcl : x.1 ∈ closure Aᶜ) :
      ∃ s, c.map (s, 0) = x.1 :=
    hfr (by rw [frontier_eq_closure_inter_closure]; exact ⟨subset_closure h, hcl⟩)
  have h2 : ContinuousOn g (Subtype.val ⁻¹' (B ∩ closure Aᶜ)) := by
    have hr (x : (A ∪ c.bicollar J : Set W)) (hx : x ∈ Subtype.val ⁻¹' (B ∩ closure Aᶜ)) :
        x.1 ∈ e.target := by
      rw [he, c.smooth.isOpenEmbedding.toOpenPartialHomeomorph_target]
      by_cases h : x.1 ∈ A
      · obtain ⟨s, hs⟩ := hlevel x h hx.2
        exact ⟨(s, 0), hs⟩
      · exact hrange x hx.1 h
    have h3 : ContinuousOn (fun x : (A ∪ c.bicollar J : Set W) => c.map ((e.symm x.1).1, 0))
        (Subtype.val ⁻¹' (B ∩ closure Aᶜ)) :=
      c.continuous_level.comp_continuousOn (continuous_fst.comp_continuousOn
        (e.continuousOn_symm.comp continuous_subtype_val.continuousOn hr))
    refine h3.congr fun x hx => ?_
    by_cases h : x.1 ∈ A
    · obtain ⟨s, hs⟩ := hlevel x h hx.2
      simp only [hg, ite_eq_left h]
      rw [← hs, hinv]
    · exact ite_eq_right h
  have hcont : Continuous g := by
    have hU : (univ : Set (A ∪ c.bicollar J : Set W)) =
        Subtype.val ⁻¹' A ∪ Subtype.val ⁻¹' (B ∩ closure Aᶜ) := by
      refine (eq_univ_of_forall fun x => ?_).symm
      by_cases h : x.1 ∈ A
      · exact Or.inl h
      · exact Or.inr ⟨(hsub x).resolve_left h, subset_closure h⟩
    rw [← continuousOn_univ, hU]
    exact h1.union_of_isClosed h2 (hA.preimage continuous_subtype_val)
      ((hB.inter isClosed_closure).preimage continuous_subtype_val)
  refine ⟨⟨fun x => ⟨g x, hgA x⟩, hcont.subtype_mk _⟩, fun x hx => Subtype.ext ?_,
    fun y hy => ?_⟩
  · exact ite_eq_left hx
  · exact ⟨_, (ite_eq_right hy).symm⟩

theorem simplyConnectedSpace_of_collar [SimplyConnectedSpace W] [SimplyConnectedSpace c.S] :
    SimplyConnectedSpace (c.side ∪ c.bicollar (Ioi (-1)) : Set W) ∧
      SimplyConnectedSpace (c.coside ∪ c.bicollar (Iio 1) : Set W) := by
  have hU := c.isOpen_side_union_bicollar (a := -1) (by norm_num)
  have hV := c.isOpen_coside_union_bicollar (b := 1) one_pos
  have hcov : (c.side ∪ c.bicollar (Ioi (-1))) ∪ (c.coside ∪ c.bicollar (Iio 1)) = univ := by
    refine eq_univ_of_forall fun x => ?_
    have h : x ∈ c.side ∪ c.coside := by rw [c.side_union_coside]; trivial
    exact h.imp Or.inl Or.inl
  have : SimplyConnectedSpace (Ioo (-1 : ℝ) 1) := by
    have : ContractibleSpace (Ioo (-1 : ℝ) 1) :=
      (convex_Ioo _ _).contractibleSpace ⟨0, by norm_num⟩
    infer_instance
  have : SimplyConnectedSpace (c.S × Ioo (-1 : ℝ) 1) := Novikov.SmoothCobordism.LevelGroup.simplyConnectedSpace_prod
  have hI : SimplyConnectedSpace (c.bicollar (Ioo (-1) 1)) := by
    have hf : IsEmbedding fun p : c.S × Ioo (-1 : ℝ) 1 => c.map (p.1, p.2.1) :=
      c.smooth.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
    have hr : range (fun p : c.S × Ioo (-1 : ℝ) 1 => c.map (p.1, p.2.1)) = c.bicollar (Ioo (-1) 1) := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨(p.1, p.2.1), ⟨trivial, p.2.2⟩, rfl⟩
      · rintro ⟨p, ⟨-, hp⟩, rfl⟩
        exact ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
    exact (hf.toHomeomorph.trans (Homeomorph.setCongr hr)).symm.toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace
      ((c.side ∪ c.bicollar (Ioi (-1))) ∩ (c.coside ∪ c.bicollar (Iio 1)) : Set W) := by
    rw [c.inter_union_bicollar (by norm_num) one_pos]
    exact hI
  refine ⟨Novikov.Fibering.ChapterVI.simplyConnectedSpace_of_cover hU hV hcov, ?_⟩
  have : SimplyConnectedSpace
      ((c.coside ∪ c.bicollar (Iio 1)) ∩ (c.side ∪ c.bicollar (Ioi (-1))) : Set W) := by
    rw [inter_comm]
    infer_instance
  exact Novikov.Fibering.ChapterVI.simplyConnectedSpace_of_cover hV hU
    (by rw [union_comm]; exact hcov)

theorem frontier_side_subset : frontier c.side ⊆ range fun s => c.map (s, 0) :=
  c.frontier_side.subset

theorem frontier_coside_subset : frontier c.coside ⊆ range fun s => c.map (s, 0) := by
  rw [coside, frontier_compl, ← c.frontier_side]
  exact frontier_interior_subset

theorem isSimplyConnected_of_level [SimplyConnectedSpace W] [SimplyConnectedSpace c.S] :
    c.IsSimplyConnected := by
  obtain ⟨hU, hV⟩ := c.simplyConnectedSpace_of_collar
  have h1 (s : c.S) : c.map (s, 0) ∈ c.side := (c.mem_side s 0).2 le_rfl
  have h2 (s : c.S) : c.map (s, 0) ∈ c.coside := (c.mem_coside s 0).2 le_rfl
  have hcov (J : Set ℝ) : ∀ x ∈ c.bicollar J, x ∈ c.side ∨ x ∈ c.coside := fun x _ => by
    change x ∈ c.side ∪ c.coside
    rw [c.side_union_coside]
    trivial
  obtain ⟨r, hr, -⟩ := c.exists_retraction c.isClosed c.isClosed_coside (hcov (Ioi (-1))) h1
    c.frontier_side_subset
  obtain ⟨r', hr', -⟩ := c.exists_retraction c.isClosed_coside c.isClosed
    (fun x hx => (hcov (Iio 1) x hx).symm) h2 c.frontier_coside_subset
  refine ⟨inferInstance, ?_, ?_⟩
  · exact simplyConnectedSpace_of_retract
      ⟨fun x : c.side => (⟨x.1, Or.inl x.2⟩ : (c.side ∪ c.bicollar (Ioi (-1)) : Set W)),
        continuous_subtype_val.subtype_mk _⟩ r fun x => hr x.1 x.2
  · exact simplyConnectedSpace_of_retract
      ⟨fun x : c.coside => (⟨x.1, Or.inl x.2⟩ : (c.coside ∪ c.bicollar (Iio 1) : Set W)),
        continuous_subtype_val.subtype_mk _⟩ r' fun x => hr' x.1 x.2

end Cut

omit [ChartedSpace (Fin (m + 2) → ℝ) W] in
theorem simplyConnectedSpace_of_homeomorph (hm : 4 ≤ m)
    (h : W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ) : SimplyConnectedSpace W := by
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < m + 2)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    Novikov.SmoothCobordism.Slide.simplyConnectedSpace_sphere
      (by rw [finrank_euclideanSpace_fin]; omega)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ) :=
    Novikov.SmoothCobordism.LevelGroup.simplyConnectedSpace_prod
  exact h.toHomotopyEquiv.simplyConnectedSpace

end Novikov.EndCollar
