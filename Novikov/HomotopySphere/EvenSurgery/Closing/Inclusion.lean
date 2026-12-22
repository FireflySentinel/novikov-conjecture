module

public import Novikov.HomotopySphere.EvenSurgery.Closing.Puncture
public import OAI.Topology.LocalHomology

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped unitInterval

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open SmoothCobordism (closedModel CompactManifold)

namespace Disc

universe u

variable {n : ℕ} {M : CompactManifold.{u} (closedModel (n + 1))} (d : Disc M)

theorem subsingleton_relative_point (m : ℕ) (hm : m ≠ n + 1) :
    Subsingleton (Relative.Homology ℚ ({d.toFun 0}ᶜ : Set M) m) := by
  let c : (Fin (n + 1) → ℝ) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    (PiLp.homeomorph 2 fun _ : Fin (n + 1) => ℝ).symm
  let e : C(Fin (n + 1) → ℝ, M) := ⟨d.toFun ∘ c, d.continuous.comp c.continuous⟩
  have he : IsOpenEmbedding e :=
    d.isSmoothOpenEmbedding.isOpenEmbedding.comp c.isOpenEmbedding
  have e0 : e 0 = d.toFun 0 := rfl
  have pre : e ⁻¹' ({d.toFun 0}ᶜ : Set M) =
      OAI.Topology.LocalHomology.puncture (0 : OAI.Topology.LocalHomology.ModelSpace (n + 1)) := by
    ext z
    change e z ≠ d.toFun 0 ↔ z ≠ 0
    rw [← e0]
    exact he.injective.ne_iff
  have cover : range e ∪ ({d.toFun 0}ᶜ : Set M) = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x = d.toFun 0
    · exact Or.inl ⟨0, hx.symm⟩
    · exact Or.inr hx
  have small : Subsingleton (Relative.Homology ℚ (e ⁻¹' ({d.toFun 0}ᶜ : Set M)) m) := by
    rw [pre]
    exact OAI.Topology.LocalHomology.DimensionShift.subsingleton_off_dimension ℚ n m hm
  exact (Relative.excision ℚ e isOpen_compl_singleton he cover m).2.subsingleton

theorem bijective_homology_puncture (k : ℕ) (hk : k < n) :
    Bijective (Homology.map ℚ (Chains.inclusion ({d.toFun 0}ᶜ : Set M)) k) := by
  set U : Set M := {d.toFun 0}ᶜ with hU
  have h₀ := d.subsingleton_relative_point k (by omega)
  have h₁ := d.subsingleton_relative_point (k + 1) (by omega)
  have inj : Injective ((supportedComplex ℚ U).inclusion.homologyMap k) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := ((supportedComplex ℚ U).shortExact.exact_left k x).1 hx
    rw [Subsingleton.elim (α := Relative.Homology ℚ U (k + 1)) y 0, map_zero]
  have surj : Surjective ((supportedComplex ℚ U).inclusion.homologyMap k) := fun z =>
    ((supportedComplex ℚ U).shortExact.exact_middle k z).1
      (Subsingleton.elim (α := Relative.Homology ℚ U k) _ _)
  have e : ⇑(Homology.map ℚ (Chains.inclusion U) k) =
      (supportedComplex ℚ U).inclusion.homologyMap k ∘ Relative.subspaceEquiv ℚ U k :=
    funext fun x => (Relative.inclusion_subspaceEquiv ℚ U k x).symm
  rw [e]
  exact Bijective.comp ⟨inj, surj⟩ (Relative.subspaceEquiv ℚ U k).bijective

theorem center_mem_hole : d.toFun 0 ∈ d.toFun '' ball 0 1 :=
  mem_image_of_mem _ (mem_ball_self one_pos)

def toPunctured : C(d.Exterior, ({d.toFun 0}ᶜ : Set M)) :=
  ⟨fun x => ⟨x.1, fun h => x.2 (h ▸ d.center_mem_hole)⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem inverse_ne_zero {x : M} (hx : x ∈ d.toFun '' closedBall 0 1) (h : x ≠ d.toFun 0) :
    d.inverse x ≠ 0 := by
  obtain ⟨y, _, rfl⟩ := hx
  rw [d.inverse_apply]
  exact fun h0 => h (congrArg d.toFun h0)

theorem apply_inverse {x : M} (hx : x ∈ d.toFun '' closedBall 0 1) :
    d.toFun (d.inverse x) = x := by
  obtain ⟨y, _, rfl⟩ := hx
  rw [d.inverse_apply]

theorem norm_inverse_eq_one (x : d.Exterior) (hx : x.1 ∈ d.toFun '' closedBall 0 1) :
    ‖d.inverse x.1‖ = 1 := by
  obtain ⟨y, hy, e⟩ := hx
  rw [← e, d.inverse_apply]
  exact le_antisymm (mem_closedBall_zero_iff.1 hy) ((d.apply_mem_iff y).1 (e ▸ x.2))

def radialPoint (t : I) (x : M) : M :=
  d.toFun (((1 - (t : ℝ)) + (t : ℝ) * ‖d.inverse x‖⁻¹) • d.inverse x)

theorem radialFactor_pos (t : I) {r : ℝ} (hr : 0 < r) : 0 < (1 - (t : ℝ)) + (t : ℝ) * r⁻¹ := by
  rcases lt_or_eq_of_le t.2.2 with h | h
  · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg t.2.1 (inv_nonneg.2 hr.le))
  · rw [h, sub_self, zero_add, one_mul]
    exact inv_pos.2 hr

open Classical in
def retractionPath (p : I × ({d.toFun 0}ᶜ : Set M)) : M :=
  if p.2.1 ∈ d.toFun '' closedBall 0 1 then d.radialPoint p.1 p.2.1 else p.2.1

theorem retractionPath_outside (t : I) (x : ({d.toFun 0}ᶜ : Set M))
    (h : x.1 ∉ d.toFun '' ball 0 1) : d.retractionPath (t, x) = x.1 := by
  unfold retractionPath
  split_ifs with hc
  · have h1 := d.norm_inverse_eq_one ⟨x.1, h⟩ hc
    change d.toFun _ = x.1
    rw [show ‖d.inverse x.1‖ = 1 from h1, inv_one, mul_one, sub_add_cancel, one_smul,
      d.apply_inverse hc]
  · rfl

theorem continuous_retractionPath : Continuous d.retractionPath := by
  set A : Set (I × ({d.toFun 0}ᶜ : Set M)) := {p | p.2.1 ∈ d.toFun '' closedBall 0 1} with hA
  set B : Set (I × ({d.toFun 0}ᶜ : Set M)) := {p | p.2.1 ∉ d.toFun '' ball 0 1} with hB
  have point : Continuous fun p : I × ({d.toFun 0}ᶜ : Set M) => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have Ac : IsClosed A :=
    ((isCompact_closedBall _ _).image d.continuous).isClosed.preimage point
  have Bc : IsClosed B :=
    (d.isSmoothOpenEmbedding.isOpenEmbedding.isOpenMap _ isOpen_ball).isClosed_compl.preimage
      point
  have cover : A ∪ B = univ := by
    refine eq_univ_of_forall fun p => ?_
    by_cases h : p.2.1 ∈ d.toFun '' ball 0 1
    · exact Or.inl (image_mono ball_subset_closedBall h)
    · exact Or.inr h
  have inv : ContinuousOn (fun p : I × ({d.toFun 0}ᶜ : Set M) => d.inverse p.2.1) A :=
    (d.contMDiffOn_inverse.continuousOn.mono (image_subset_range ..)).comp point.continuousOn
      fun _ hp => hp
  have nz : ∀ p ∈ A, ‖d.inverse p.2.1‖ ≠ 0 := fun p hp =>
    norm_ne_zero_iff.2 (d.inverse_ne_zero hp p.2.2)
  have time : Continuous fun p : I × ({d.toFun 0}ᶜ : Set M) => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have onA : ContinuousOn d.retractionPath A := by
    have h : ContinuousOn (fun p : I × ({d.toFun 0}ᶜ : Set M) => d.radialPoint p.1 p.2.1) A :=
      d.continuous.comp_continuousOn
        (((continuousOn_const.sub time.continuousOn).add
          (time.continuousOn.mul (inv.norm.inv₀ nz))).smul inv)
    exact h.congr fun p hp => by
      unfold retractionPath
      exact ite_eq_left (show p.2.1 ∈ d.toFun '' closedBall 0 1 from hp)
  have onB : ContinuousOn d.retractionPath B :=
    point.continuousOn.congr fun p hp => d.retractionPath_outside p.1 p.2 hp
  rw [← continuousOn_univ, ← cover]
  exact onA.union_of_isClosed onB Ac Bc

theorem retractionPath_ne (p : I × ({d.toFun 0}ᶜ : Set M)) : d.retractionPath p ≠ d.toFun 0 := by
  unfold retractionPath
  split_ifs with h
  · intro e
    have hz := d.inverse_ne_zero h p.2.2
    exact smul_ne_zero (radialFactor_pos p.1 (norm_pos_iff.2 hz)).ne' hz (d.injective e)
  · exact p.2.2

theorem retractionPath_one_mem (x : ({d.toFun 0}ᶜ : Set M)) :
    d.retractionPath (1, x) ∈ (d.toFun '' ball 0 1)ᶜ := by
  unfold retractionPath
  split_ifs with h
  · have hz := d.inverse_ne_zero h x.2
    change d.toFun _ ∈ (d.toFun '' ball 0 1)ᶜ
    rw [d.apply_mem_iff, Set.Icc.coe_one, sub_self, zero_add, one_mul, norm_smul, norm_inv,
      norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  · exact fun hc => h (image_mono ball_subset_closedBall hc)

def retraction : C(({d.toFun 0}ᶜ : Set M), d.Exterior) :=
  ⟨fun x => ⟨d.retractionPath (1, x), d.retractionPath_one_mem x⟩,
    (d.continuous_retractionPath.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem retraction_comp_toPunctured :
    d.retraction.comp d.toPunctured = ContinuousMap.id d.Exterior :=
  ContinuousMap.ext fun x => Subtype.ext (d.retractionPath_outside 1 (d.toPunctured x) x.2)

theorem homotopic_toPunctured_comp_retraction :
    (ContinuousMap.id ({d.toFun 0}ᶜ : Set M)).Homotopic (d.toPunctured.comp d.retraction) := by
  refine ⟨{
    toFun := fun p => ⟨d.retractionPath p, d.retractionPath_ne p⟩
    continuous_toFun := d.continuous_retractionPath.subtype_mk _
    map_zero_left := fun x => Subtype.ext ?_
    map_one_left := fun x => rfl }⟩
  change d.retractionPath (0, x) = x.1
  unfold retractionPath
  split_ifs with h
  · change d.toFun _ = x.1
    rw [Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul, d.apply_inverse h]
  · rfl

theorem bijective_homology_toPunctured (k : ℕ) :
    Bijective (Homology.map ℚ d.toPunctured k) := by
  have left (c : Homology ℚ d.Exterior k) :
      Homology.map ℚ d.retraction k (Homology.map ℚ d.toPunctured k c) = c := by
    have e := LinearMap.congr_fun (Homology.map_comp ℚ d.toPunctured d.retraction k) c
    rw [d.retraction_comp_toPunctured, Homology.map_id] at e
    exact e.symm
  have right (c : Homology ℚ ({d.toFun 0}ᶜ : Set M) k) :
      Homology.map ℚ d.toPunctured k (Homology.map ℚ d.retraction k c) = c := by
    have e := LinearMap.congr_fun (Homology.map_comp ℚ d.retraction d.toPunctured k) c
    rw [← Homology.map_eq_of_homotopic ℚ d.homotopic_toPunctured_comp_retraction,
      Homology.map_id] at e
    exact e.symm
  exact ⟨LeftInverse.injective left, RightInverse.surjective right⟩

def exteriorInclusion : C(d.Exterior, M) := ⟨Subtype.val, continuous_subtype_val⟩

theorem bijective_homology_exteriorInclusion (k : ℕ) (hk : k < n) :
    Bijective (Homology.map ℚ d.exteriorInclusion k) := by
  have e : ⇑(Homology.map ℚ d.exteriorInclusion k) =
      Homology.map ℚ (Chains.inclusion ({d.toFun 0}ᶜ : Set M)) k ∘
        Homology.map ℚ d.toPunctured k :=
    funext fun c => LinearMap.congr_fun
      (Homology.map_comp ℚ d.toPunctured (Chains.inclusion ({d.toFun 0}ᶜ : Set M)) k) c
  rw [e]
  exact (d.bijective_homology_puncture k hk).comp (d.bijective_homology_toPunctured k)

theorem pathConnectedSpace_of_exterior [PathConnectedSpace d.Exterior] : PathConnectedSpace M := by
  have base : d.toFun (EuclideanSpace.single 0 1) ∈ (d.toFun '' ball 0 1)ᶜ :=
    (d.apply_mem_iff _).2 (by simp)
  have join (x : M) : Joined (d.toFun (EuclideanSpace.single 0 1)) x := by
    by_cases h : x ∈ d.toFun '' ball 0 1
    · obtain ⟨y, _, rfl⟩ := h
      exact (PathConnectedSpace.joined (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) y).map
        d.continuous
    · exact (PathConnectedSpace.joined (⟨_, base⟩ : d.Exterior) ⟨x, h⟩).map
        continuous_subtype_val
  exact ⟨⟨d.toFun (EuclideanSpace.single 0 1)⟩, fun x y => (join x).symm.trans (join y)⟩

end Disc

end Novikov.HomotopySphere.EvenSurgery.Closing
