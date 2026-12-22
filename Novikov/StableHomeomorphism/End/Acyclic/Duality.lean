module

public import Novikov.StableHomeomorphism.End.Acyclic.Orientation
public import Novikov.StableHomeomorphism.End.Acyclic.Cohomology
public import Novikov.SmoothCobordism.LevelGroup.Complement
public import Novikov.SmoothCobordism.Slide.Sphere

@[expose] public section

noncomputable section

open Set Function Topology Metric OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.EndCollar

universe u

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]
  (h : W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ)

include h

theorem nonempty_orientationFamily_end (hm : 4 ≤ m) : Nonempty (OrientationFamily W (m + 2)) := by
  have : T2Space W := h.symm.t2Space
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < m + 2)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    Slide.simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ) :=
    LevelGroup.simplyConnectedSpace_prod
  exact nonempty_orientationFamily h

namespace Cut

variable (c : Cut m W) {r : ℝ}

theorem exists_end_compl (hm : 4 ≤ m) (hc : c.IsEnd (fun x => (h x).2) r) (K : Set c.side)
    (hK : IsCompact K) : ∃ L : Set c.side, IsCompact L ∧ K ⊆ L ∧ IsPathConnected Lᶜ := by
  obtain ⟨hr, b, hb⟩ := hc
  have ht : Continuous fun x => (h x).2 := continuous_snd.comp h.continuous
  obtain ⟨b', hb'⟩ := (hK.image (ht.comp continuous_subtype_val)).bddAbove
  set d := max b b' with hd
  refine ⟨{x | (h x.1).2 ≤ d}, ?_, fun x hx => ?_, ?_⟩
  · rw [IsEmbedding.subtypeVal.isCompact_iff]
    have e : Subtype.val '' {x : c.side | (h x.1).2 ≤ d} =
        c.side ∩ h.symm '' (univ ×ˢ Icc r d) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, h y.1, ⟨mem_univ _, hr y.2, hy⟩, h.symm_apply_apply _⟩
      · rintro ⟨hx, z, hz, rfl⟩
        exact ⟨⟨_, hx⟩, by
          change (h (h.symm z)).2 ≤ d
          rw [h.apply_symm_apply]
          exact hz.2.2, rfl⟩
    rw [e]
    exact ((isCompact_univ.prod isCompact_Icc).image h.symm.continuous).inter_left c.isClosed
  · exact (hb' (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · rw [IsInducing.subtypeVal.isPathConnected_iff]
    have e : Subtype.val '' {x : c.side | (h x.1).2 ≤ d}ᶜ = h.symm '' (univ ×ˢ Ioi d) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨h y.1, ⟨mem_univ _, not_le.1 hy⟩, h.symm_apply_apply _⟩
      · rintro ⟨z, hz, rfl⟩
        have h1 : d < (h (h.symm z)).2 := by
          rw [h.apply_symm_apply]
          exact hz.2
        exact ⟨⟨h.symm z, hb ((le_max_left b b').trans h1.le)⟩, not_le.2 h1, rfl⟩
    rw [e]
    have hs : IsPathConnected (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) := by
      have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) := by
        refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < m + 2)
      exact isPathConnected_univ
    have hI : IsPathConnected (Ioi d) :=
      (convex_Ioi d).isPathConnected ⟨d + 1, lt_add_one d⟩
    refine IsPathConnected.image ?_ h.symm.continuous
    obtain ⟨x, -, hx⟩ := hs
    obtain ⟨y, hy, hy'⟩ := hI
    refine ⟨(x, y), ⟨mem_univ _, hy⟩, fun z hz => ?_⟩
    obtain ⟨γ, -⟩ := hx (mem_univ z.1)
    obtain ⟨δ, hδ⟩ := hy' hz.2
    exact ⟨γ.prod δ, fun t => ⟨mem_univ _, hδ t⟩⟩

theorem subsingleton_homology_side (hm : 4 ≤ m) (p : ℕ) (hp : m + 2 < p) :
    Subsingleton (Homology ℤ c.side p) := by
  have : T2Space W := h.symm.t2Space
  obtain ⟨ν⟩ := nonempty_orientationFamily_end h hm
  obtain ⟨O, ρ, hO, hsub, -, hρ, -⟩ := c.exists_levelRetraction
  let := trivialDeck W
  have : ContinuousConstSMul PUnit.{1} W := ⟨fun _ => continuous_id⟩
  have hd : Dual ℤ (trivialDeck_covering W) ν O := dual_open hO
  let i : C(c.side, O) := ⟨fun x => ⟨x.1, hsub x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hi : ρ.comp i = ContinuousMap.id c.side :=
    ContinuousMap.ext fun x => Subtype.ext (hρ (i x) x.2)
  have hO0 : Subsingleton (Homology ℤ O p) := by
    refine ((singularComplex ℤ O).subsingleton_homology_iff p).2 fun z hz => ?_
    cases p with
    | zero => omega
    | succ q =>
      let j : C(O, W) := ⟨Subtype.val, continuous_subtype_val⟩
      obtain ⟨w, hw, e⟩ := hd.vanHo (q + 1) hp (push ℤ j (q + 1) z)
        (push_supportedIn ℤ j (fun x _ => x.2) _ (mem_supportedIn_univ z))
        ((inducedMap ℤ j).maps_cycles hz)
      have hw' : w ∈ (supportedIn ℤ (univ : Set O) (q + 2)).map (push ℤ j (q + 2)) := by
        rw [map_supportedIn ℤ j (n := q + 2) IsInducing.subtypeVal]
        refine supportedComplex_mono (fun x hx => ?_) (q + 2) hw
        exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
      obtain ⟨w', -, rfl⟩ := hw'
      refine ⟨w', injective_push ℤ j Subtype.val_injective (q + 1) ?_⟩
      change push ℤ j (q + 1) (boundary ℤ (q + 1) w') = push ℤ j (q + 1) z
      rw [push_boundary]
      exact e.symm
  refine subsingleton_of_forall_eq 0 fun a => ?_
  have h1 : Homology.map ℤ (ρ.comp i) p a = a := by
    rw [hi, Homology.map_id, LinearMap.id_apply]
  rw [← h1, Homology.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (Homology.map ℤ i p a) 0, map_zero]

omit h in
theorem subsingleton_homology_level (hs : SimplyConnectedSpace c.S) (p : ℕ) (hp : m + 1 < p) :
    Subsingleton (Homology ℤ c.S p) := by
  have := Novikov.HomotopySphere.EvenSurgery.small_of_secondCountable c.S
  let S := Shrink.{0} c.S
  let : TopologicalSpace S := TopologicalSpace.induced (equivShrink c.S).symm inferInstance
  let g : S ≃ₜ c.S := (equivShrink c.S).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : T2Space S := g.symm.t2Space
  have : SimplyConnectedSpace S := g.toHomotopyEquiv.simplyConnectedSpace
  let := chartedSpaceOfHomeomorph (d := m + 1) g
  obtain ⟨ν⟩ := nonempty_orientationFamily (d := m + 1) (Homeomorph.refl S)
  let := trivialDeck S
  have : ContinuousConstSMul PUnit.{1} S := ⟨fun _ => continuous_id⟩
  have hd : Dual ℤ (trivialDeck_covering S) ν univ := dual_univ
  have h0 : Subsingleton (Homology ℤ S p) := by
    refine ((singularComplex ℤ S).subsingleton_homology_iff p).2 fun z hz => ?_
    cases p with
    | zero => omega
    | succ q =>
      obtain ⟨w, -, e⟩ := hd.vanHo (q + 1) hp z (mem_supportedIn_univ _) hz
      exact ⟨w, e.symm⟩
  have hg : (g : C(S, c.S)).comp (g.symm : C(c.S, S)) = ContinuousMap.id c.S :=
    ContinuousMap.ext g.apply_symm_apply
  refine subsingleton_of_forall_eq 0 fun a => ?_
  have h1 : Homology.map ℤ ((g : C(S, c.S)).comp (g.symm : C(c.S, S))) p a = a := by
    rw [hg, Homology.map_id, LinearMap.id_apply]
  rw [← h1, Homology.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (Homology.map ℤ (g.symm : C(c.S, S)) p a) 0, map_zero]

omit h in
def levelHomeomorph [T2Space W] : c.S ≃ₜ c.sideLevel :=
  have he : IsHomeomorph fun s : c.S =>
      (⟨⟨c.map (s, 0), (c.mem_side s 0).2 le_rfl⟩, s, rfl⟩ : c.sideLevel) := by
    refine isHomeomorph_iff_continuous_bijective.2
      ⟨(c.continuous_level.subtype_mk _).subtype_mk _, fun s t h => ?_, fun a => ?_⟩
    · exact c.injective_level (congrArg (fun a : c.sideLevel => (a.1.1 : W)) h)
    · obtain ⟨s, hs⟩ := a.2
      exact ⟨s, Subtype.ext (Subtype.ext hs)⟩
  he.homeomorph _

theorem subsingleton_relative_homology (hm : 4 ≤ m) (hc : c.IsEnd (fun x => (h x).2) r)
    (hs : c.IsSimplyConnected)
    (hlow : ∀ i < m, Subsingleton ((Relative.complex ℤ c.sideLevel).Homology i))
    (i : ℕ) (hi : i ≠ m) : Subsingleton ((Relative.complex ℤ c.sideLevel).Homology i) := by
  have : T2Space W := h.symm.t2Space
  have : SecondCountableTopology W := h.secondCountableTopology
  obtain ⟨hS, hside, -⟩ := hs
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact hlow i hlt
  by_cases htop : m + 2 < i
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
    have h1 : Subsingleton ((singularComplex ℤ c.side).Homology (n + 2)) :=
      c.subsingleton_homology_side h hm _ htop
    have h2 : Subsingleton ((supportedComplex ℤ c.sideLevel).complex.Homology (n + 1)) := by
      have : Subsingleton (Homology ℤ c.S (n + 1)) :=
        c.subsingleton_homology_level hS _ (by omega)
      have : Subsingleton (Homology ℤ c.sideLevel (n + 1)) := by
        set g := c.levelHomeomorph
        have hg : (g : C(c.S, c.sideLevel)).comp (g.symm : C(c.sideLevel, c.S)) =
            ContinuousMap.id c.sideLevel := ContinuousMap.ext g.apply_symm_apply
        refine subsingleton_of_forall_eq 0 fun a => ?_
        have h1 : Homology.map ℤ ((g : C(c.S, c.sideLevel)).comp (g.symm : C(c.sideLevel, c.S)))
            (n + 1) a = a := by
          rw [hg, Homology.map_id, LinearMap.id_apply]
        rw [← h1, Homology.map_comp, LinearMap.comp_apply,
          Subsingleton.elim (Homology.map ℤ (g.symm : C(c.sideLevel, c.S)) (n + 1) a) 0, map_zero]
      exact (Relative.subspaceEquiv ℤ c.sideLevel (n + 1)).symm.injective.subsingleton
    have hc0 := ExactPair.injective_of_subsingleton
      ((supportedComplex ℤ c.sideLevel).shortExact.exact_right (n + 1))
    exact hc0.subsingleton
  obtain ⟨ν⟩ := nonempty_orientationFamily_end h hm
  obtain ⟨μ⟩ := c.nonempty_fundamentalFamily_side ν
  have hends := c.exists_end_compl h hm hc
  have : SecondCountableTopology c.side := inferInstance
  have key (q : ℕ) (hq : i + q = m + 1 + 1)
      (hz : ∀ φ ∈ compactCocycles ℤ (∅ : Set c.side) q,
        φ ∈ compactCoboundaries ℤ (∅ : Set c.side) q) :
      Subsingleton ((Relative.complex ℤ c.sideLevel).Homology i) := by
    obtain ⟨D, -⟩ := exists_absoluteDuality ℤ c.isCollaredManifold_sideLevel μ i q hq
    have : Subsingleton (CompactCohomology ℤ (∅ : Set c.side) q) := by
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).2 (hz φ.1 φ.2)
    exact D.symm.injective.subsingleton
  have : NoncompactSpace c.side := ⟨fun hcpt => by
    obtain ⟨L, -, hL, hpc⟩ := hends univ hcpt
    obtain ⟨x, hx⟩ := hpc.nonempty
    exact hx (hL (mem_univ x))⟩
  rcases (show i = m + 1 ∨ i = m + 2 by omega) with rfl | rfl
  · exact key 1 rfl fun φ hφ => mem_compactCoboundaries_one hends φ hφ
  · refine key 0 rfl fun φ hφ => ?_
    rw [eq_zero_of_compactCocycle_zero φ hφ]
    exact Submodule.zero_mem _

theorem isTorsionFree_relative_homology (hm : 4 ≤ m) (hc : c.IsEnd (fun x => (h x).2) r)
    (hs : c.IsSimplyConnected) :
    Module.IsTorsionFree ℤ ((Relative.complex ℤ c.sideLevel).Homology m) := by
  have : T2Space W := h.symm.t2Space
  have : SecondCountableTopology W := h.secondCountableTopology
  obtain ⟨-, hside, -⟩ := hs
  obtain ⟨ν⟩ := nonempty_orientationFamily_end h hm
  obtain ⟨μ⟩ := c.nonempty_fundamentalFamily_side ν
  obtain ⟨D, -⟩ := exists_absoluteDuality ℤ c.isCollaredManifold_sideLevel μ m 2 rfl
  have : Module.IsTorsionFree ℤ (CompactCohomology ℤ (∅ : Set c.side) 2) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun n x hx => ?_
    refine or_iff_not_imp_left.2 fun hn => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have h1 := (Submodule.Quotient.mk_eq_zero
      ((compactCoboundaries ℤ (∅ : Set c.side) 2).comap
        (compactCocycles ℤ (∅ : Set c.side) 2).subtype)).1
      (show Submodule.Quotient.mk (n • φ) = 0 from hx)
    exact mem_compactCoboundaries_two_of_smul (c.exists_end_compl h hm hc) φ.1 hn h1
  exact D.symm.injective.moduleIsTorsionFree D.symm fun n x => map_smul D.symm n x

end Cut

end Novikov.EndCollar
