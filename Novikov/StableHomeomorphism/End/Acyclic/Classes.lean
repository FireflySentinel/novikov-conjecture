module

public import Novikov.StableHomeomorphism.End.Acyclic.Cochains
public import Novikov.StableHomeomorphism.End.Acyclic.Region
public import Novikov.HomotopySphere.EvenSurgery.Orthogonality

@[expose] public section

noncomputable section

open Set Function Topology Metric OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.LefschetzDuality
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

theorem capAt_push_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p q r : ℕ)
    (h : p + q = r) (f : C(X, Y)) (φ : Cochain ℤ Y q) (c : Chains ℤ X r) :
    capAt ℤ p q r h φ (push ℤ f r c) = push ℤ f p (capAt ℤ p q r h (φ ∘ₗ push ℤ f q) c) := by
  refine LinearMap.congr_fun (show capAt ℤ p q r h φ ∘ₗ push ℤ f r =
    push ℤ f p ∘ₗ capAt ℤ p q r h (φ ∘ₗ push ℤ f q) from Chains.hom_ext fun sg => ?_) c
  simp only [capAt, LinearMap.comp_apply, push_generator, linearExtend_generator, map_smul,
    ContinuousMap.comp_assoc]

theorem isCollaredManifold_empty (M : Type*) [TopologicalSpace M] (n : ℕ)
    [ChartedSpace (Fin (n + 1) → ℝ) M] : IsCollaredManifold n (∅ : Set M) := by
  have he : IsEmpty ((∅ : Set M) × I) := by infer_instance
  let e : ((∅ : Set M)ᶜ : Set M) ≃ₜ M :=
    (Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ M)
  refine ⟨⟨fun p => (p.1 : M), ?_, fun a => a.2.elim, ?_⟩,
    ⟨chartedSpaceOfHomeomorph e⟩, ⟨ChartedSpace.empty _ _⟩⟩
  · exact IsClosedEmbedding.of_continuous_injective_isClosedMap
      (continuous_subtype_val.comp continuous_fst) (fun p => he.elim p) fun s _ => by
        rw [eq_empty_of_isEmpty s, image_empty]
        exact isClosed_empty
  · rw [eq_empty_of_isEmpty {p : (∅ : Set M) × I | (p.2 : ℝ) < 1}, image_empty]
    exact isOpen_empty

namespace Cut

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]
  (h : W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ)

include h

theorem exists_far_classes (hm : 4 ≤ m) (c : Cut m W) {r : ℝ}
    (hc : c.IsEnd (fun x => (h x).2) r)
    (hlow : ∀ i < m, Subsingleton ((Relative.complex ℤ c.sideLevel).Homology i))
    (next : ∀ r', ∃ c' : Cut m W, c'.IsEnd (fun x => (h x).2) r' ∧ c'.IsSimplyConnected ∧
      ∀ i < m, Subsingleton ((Relative.complex ℤ c'.sideLevel).Homology i)) :
    ∃ c' : Cut m W, c'.IsEnd (fun x => (h x).2) r ∧ c'.IsSimplyConnected ∧
      (∀ i < m, Subsingleton ((Relative.complex ℤ c'.sideLevel).Homology i)) ∧
      c'.side ⊆ interior c.side ∧
      ∃ fN : C(c'.S, (c.side ∩ c'.coside : Set W)), (∀ s, (fN s : W) = c'.map (s, 0)) ∧
        ∃ (y : Fin (Module.finrank ℤ ((Relative.complex ℤ c'.sideLevel).Homology m)) →
            Homology ℤ c'.S 2)
          (ρ : Homology ℤ c'.S 2 →ₗ[ℤ]
            Fin (Module.finrank ℤ ((Relative.complex ℤ c'.sideLevel).Homology m)) → ℤ),
          (∀ i, ρ (y i) = Pi.single i 1) ∧ ∀ i, Homology.map ℤ fN 2 (y i) = 0 := by
  have : T2Space W := h.symm.t2Space
  obtain ⟨c', hc', ⟨hs', hlow'⟩, hcol, hcc, hzero⟩ := c.exists_far h hm hc
    (fun c' => c'.IsSimplyConnected ∧
      ∀ i < m, Subsingleton ((Relative.complex ℤ c'.sideLevel).Homology i)) next
  have hsub : c'.side ⊆ c.side := hcc.trans interior_subset
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 2 := ⟨m - 2, by omega⟩
  let j : C(c'.side, c.side) := ⟨Set.inclusion hsub, continuous_inclusion _⟩
  have hmaps : MapsTo j c'.sideLevel (c.beyond c') := by
    rintro x ⟨s, hs⟩ hx
    change c'.map (s, 0) = (x : W) at hs
    change (x : W) ∈ interior c'.side at hx
    rw [← hs, c'.mem_interior_side] at hx
    exact lt_irrefl 0 hx
  set ex := Relative.inducedMap ℤ c'.sideLevel (c.beyond c') j hmaps with hex
  have hq : ex.QuasiIso := c.quasiIso_inclusion_beyond c' hcc hmaps
  let eH (i : ℕ) := LinearEquiv.ofBijective (ex.homologyMap i) (hq i)
  have hB (i : ℕ) (hi : i < q + 2) :
      Subsingleton ((Relative.complex ℤ (c.beyond c')).Homology i) := by
    have := hlow' i hi
    exact (eH i).symm.injective.subsingleton
  have := c'.isTorsionFree_relative_homology h hm hc' hs'
  have := c'.finite_relative_homology h (by omega : 2 ≤ q + 2)
  set b := Module.finBasis ℤ ((Relative.complex ℤ c'.sideLevel).Homology (q + 2)) with hbdef
  have hψ (i) := exists_primitive_of_functional (c.sideLevel_subset_beyond c' hcc) q hlow hB hzero
    ((b.coord i).comp (eH (q + 2)).symm.toLinearMap)
  choose ψ hψA hψB hψl using hψ
  let nS : C(c'.S, c.side) := j.comp
    ⟨fun s => ⟨c'.map (s, 0), (c'.mem_side s 0).2 le_rfl⟩, c'.continuous_level.subtype_mk _⟩
  have hnS : MapsTo nS univ (c.beyond c') := fun s _ hx => by
    change c'.map (s, 0) ∈ interior c'.side at hx
    rw [c'.mem_interior_side] at hx
    exact lt_irrefl 0 hx
  let β (i) : Cochain ℤ c'.S (q + 1) := ψ i ∘ₗ push ℤ nS (q + 1)
  have hβ (i) : coboundary ℤ (q + 1) (β i) = 0 := by
    refine LinearMap.ext fun d => ?_
    change ψ i (push ℤ nS (q + 1) (boundary ℤ (q + 1) d)) = 0
    rw [push_boundary]
    exact hψB i _ (push_supportedIn ℤ nS hnS _ (mem_supportedIn_univ d))
  have hMZ (s : c.S) : c.map (s, 0) ∈ c.side ∩ c'.coside :=
    ⟨(c.mem_side s 0).2 le_rfl,
      fun hx => hcol s 0 ⟨le_rfl, zero_le_one⟩ (interior_subset hx)⟩
  have hNZ (s : c'.S) : c'.map (s, 0) ∈ c.side ∩ c'.coside :=
    ⟨hsub ((c'.mem_side s 0).2 le_rfl), (c'.mem_coside s 0).2 le_rfl⟩
  let fM : C(c.S, (c.side ∩ c'.coside : Set W)) :=
    ⟨fun s => ⟨c.map (s, 0), hMZ s⟩, c.continuous_level.subtype_mk _⟩
  let fN : C(c'.S, (c.side ∩ c'.coside : Set W)) :=
    ⟨fun s => ⟨c'.map (s, 0), hNZ s⟩, c'.continuous_level.subtype_mk _⟩
  obtain ⟨ν⟩ := nonempty_orientationFamily_end h hm
  have hcpt : IsCompact (c.side ∩ c'.coside) := by
    obtain ⟨hcr, -⟩ := hc
    obtain ⟨-, e, he⟩ := hc'
    have ht : Continuous fun x => (h x).2 := continuous_snd.comp h.continuous
    have hK : IsCompact (h ⁻¹' (univ ×ˢ Icc r e)) :=
      h.isCompact_preimage.2 (isCompact_univ.prod isCompact_Icc)
    refine hK.of_isClosed_subset (c.isClosed.inter c'.isClosed_coside)
      fun x hx => ⟨mem_univ _, hcr hx.1, ?_⟩
    by_contra hn
    exact hx.2 (interior_maximal (s := c'.side) (t := {x | e < (h x).2})
      (fun y (hy : e < (h y).2) => he (show e ≤ (h y).2 from le_of_lt hy))
      (isOpen_lt continuous_const ht) (not_le.1 hn))
  obtain ⟨z, a, d, hz, hd⟩ := c.exists_region_fundamentalChain c' ν hcc hcol hcpt fM
    (fun _ => rfl) fN (fun _ => rfl)
  have hdim : 2 + (q + 1) = q + 2 + 1 := by omega
  obtain ⟨D, hD⟩ := exists_lefschetzDuality_relative ℤ
    (isCollaredManifold_empty c'.S (q + 2)) hd 2 (q + 1) hdim
  have hβc (i) : β i ∈ compactCocycles ℤ (∅ : Set c'.S) (q + 1) := by
    refine ⟨?_, hβ i⟩
    rw [Novikov.HomotopySphere.EvenSurgery.compactCochains_empty]
    exact Submodule.mem_top
  have hcast (n : ℕ) (x : Chains ℤ c'.S n) : intCast ℤ n x = x := Finsupp.ext fun _ => rfl
  have hD' (i) : ∃ hcyc : capAt ℤ 2 (q + 1) (q + 2 + 1) hdim (β i) d ∈
      (singularComplex ℤ c'.S).cycles 2,
      D (compactClass ℤ ⟨β i, hβc i⟩) = (singularComplex ℤ c'.S).cycleClass _ hcyc := by
    obtain ⟨hcyc, e⟩ := hD ⟨β i, hβc i⟩
    rw [hcast] at hcyc
    exact ⟨hcyc, e.trans (congrArg ((singularComplex ℤ c'.S).quotientMap 2)
      (Subtype.ext (congrArg (capAt ℤ 2 (q + 1) (q + 2 + 1) hdim (β i)) (hcast _ d))))⟩
  choose hcyc hDβ using hD'
  have hrep (i) : ∃ (z' : Chains ℤ c'.side (q + 2))
      (hz' : (supportedComplex ℤ c'.sideLevel).projection.f (q + 2) z' ∈
        (Relative.complex ℤ c'.sideLevel).cycles (q + 2)),
      (Relative.complex ℤ c'.sideLevel).cycleClass _ hz' = b i := by
    obtain ⟨y, hy, e⟩ := (Relative.complex ℤ c'.sideLevel).exists_representative (q + 2) (b i)
    obtain ⟨z', rfl⟩ := (supportedComplex ℤ c'.sideLevel).shortExact.surjective (q + 2) y
    exact ⟨z', hy, e⟩
  choose z' hz' hz'b using hrep
  let lS : C(c'.S, c'.side) :=
    ⟨fun s => ⟨c'.map (s, 0), (c'.mem_side s 0).2 le_rfl⟩, c'.continuous_level.subtype_mk _⟩
  have hlS : IsInducing lS := by
    refine IsInducing.of_comp lS.continuous continuous_subtype_val ?_
    exact (c'.continuous_level.isClosedEmbedding c'.injective_level).isInducing
  have hrange : range lS = c'.sideLevel := by
    ext x
    exact ⟨fun ⟨s, hs⟩ => ⟨s, congrArg Subtype.val hs⟩, fun ⟨s, hs⟩ => ⟨s, Subtype.ext hs⟩⟩
  have hw (i) : ∃ w : Chains ℤ c'.S (q + 1),
      push ℤ lS (q + 1) w = boundary ℤ (q + 1) (z' i) := by
    have h1 : boundary ℤ (q + 1) (z' i) ∈ (supportedIn ℤ (univ : Set c'.S) (q + 1)).map
        (push ℤ lS (q + 1)) := by
      rw [map_supportedIn ℤ lS (n := q + 1) hlS, image_univ, hrange]
      exact (Subcomplex.projection_mem_cycles _).1 (hz' i)
    obtain ⟨w, -, e⟩ := h1
    exact ⟨w, e⟩
  choose w hwz using hw
  have hwc (i) : boundary ℤ q (w i) = 0 := by
    refine injective_push ℤ lS (fun s t e => c'.injective_level (congrArg Subtype.val e)) q ?_
    rw [push_boundary, hwz, map_zero]
    exact (singularComplex ℤ c'.side).d_sq q (z' i)
  have hev (k) : (compactCoboundaries ℤ (∅ : Set c'.S) (q + 1)).comap
      (compactCocycles ℤ (∅ : Set c'.S) (q + 1)).subtype ≤
        LinearMap.ker ((Module.Dual.eval ℤ _ (w k)).comp
          (compactCocycles ℤ (∅ : Set c'.S) (q + 1)).subtype) := by
    rintro φ ⟨χ, -, e⟩
    change (φ : Cochain ℤ c'.S (q + 1)) (w k) = 0
    change coboundary ℤ q χ = φ.1 at e
    rw [← e]
    change χ (boundary ℤ q (w k)) = 0
    rw [hwc, map_zero]
  let ev (k) : CompactCohomology ℤ (∅ : Set c'.S) (q + 1) →ₗ[ℤ] ℤ :=
    Submodule.liftQ _ _ (hev k)
  have hev' (i k) : ev k (compactClass ℤ ⟨β i, hβc i⟩) = β i (w k) := rfl
  have hpair (i k) : β i (w k) = (Pi.single i 1 : _ → ℤ) k := by
    have h1 : push ℤ nS (q + 1) (w k) = boundary ℤ (q + 1) (push ℤ j (q + 2) (z' k)) := by
      rw [show nS = j.comp lS from rfl, ← push_comp, hwz, push_boundary]
    have h2 : (supportedComplex ℤ (c.beyond c')).projection.f (q + 2)
        (push ℤ j (q + 2) (z' k)) ∈ (Relative.complex ℤ (c.beyond c')).cycles (q + 2) :=
      ex.maps_cycles (hz' k)
    have h3 : (Relative.complex ℤ (c.beyond c')).cycleClass _ h2 = eH (q + 2) (b k) := by
      change _ = ex.homologyMap (q + 2) (b k)
      rw [← hz'b k]
      exact (ex.homologyMap_cycleClass (hz' k)).symm
    change ψ i (push ℤ nS (q + 1) (w k)) = _
    rw [h1, hψl i _ h2, h3]
    change b.coord i ((eH (q + 2)).symm (eH (q + 2) (b k))) = _
    rw [LinearEquiv.symm_apply_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_pi_single, Pi.single_comm]
  let y (i) : Homology ℤ c'.S 2 := D (compactClass ℤ ⟨β i, hβc i⟩)
  let ρ : Homology ℤ c'.S 2 →ₗ[ℤ] _ → ℤ := LinearMap.pi fun k => (ev k).comp D.symm.toLinearMap
  refine ⟨c', hc', hs', hlow', hcc, fN, fun _ => rfl, y, ρ, fun i => funext fun k => ?_,
    fun i => ?_⟩
  · change ev k (D.symm (D (compactClass ℤ ⟨β i, hβc i⟩))) = _
    rw [D.symm_apply_apply, hev', hpair]
  · let v : C((c.side ∩ c'.coside : Set W), c.side) :=
      ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
    set α : Cochain ℤ (c.side ∩ c'.coside : Set W) (q + 1) := ψ i ∘ₗ push ℤ v (q + 1) with hα
    have hv : MapsTo v univ (c.beyond c') := fun x _ => x.2.2
    have hαc : coboundary ℤ (q + 1) α = 0 := by
      refine LinearMap.ext fun e => ?_
      change ψ i (push ℤ v (q + 1) (boundary ℤ (q + 1) e)) = 0
      rw [push_boundary]
      exact hψB i _ (push_supportedIn ℤ v hv _ (mem_supportedIn_univ e))
    have hαM : α ∘ₗ push ℤ fM (q + 1) = 0 := by
      refine LinearMap.ext fun e => ?_
      change ψ i (push ℤ v (q + 1) (push ℤ fM (q + 1) e)) = 0
      rw [push_comp]
      exact hψA i _ (push_supportedIn ℤ (v.comp fM) (A := univ) (U := c.sideLevel) (fun s _ => ⟨s, rfl⟩) _
        (mem_supportedIn_univ e))
    have hαN : α ∘ₗ push ℤ fN (q + 1) = β i := by
      refine LinearMap.ext fun e => ?_
      change ψ i (push ℤ v (q + 1) (push ℤ fN (q + 1) e)) = ψ i (push ℤ nS (q + 1) e)
      rw [push_comp]
      rfl
    have h0 : capAt ℤ 2 (q + 1) (q + 2 + 1) hdim α (push ℤ fM (q + 2 + 1) a) = 0 := by
      rw [capAt_push_eq, hαM]
      have : capAt ℤ 2 (q + 1) (q + 2 + 1) hdim (0 : Cochain ℤ c.S (q + 1)) = 0 :=
        Chains.hom_ext fun sg => by simp [capAt]
      rw [this, LinearMap.zero_apply, map_zero]
    have h1 : push ℤ fN 2 (capAt ℤ 2 (q + 1) (q + 2 + 1) hdim (β i) d) =
        capAt ℤ 2 (q + 1) (q + 2 + 1) hdim α (boundary ℤ (q + 2 + 1) z) := by
      rw [← hαN, ← capAt_push_eq, hz, map_add, h0, zero_add]
    obtain ⟨e, he⟩ := Novikov.HomotopySphere.EvenSurgery.exists_boundary_capAt_boundary
      2 (q + 1) (q + 2 + 1) hdim α hαc z
    have h2 : Homology.map ℤ fN 2 (y i) =
        Homology.map ℤ fN 2 ((singularComplex ℤ c'.S).cycleClass _ (hcyc i)) :=
      congrArg _ (hDβ i)
    rw [h2]
    have h3 := (inducedMap ℤ fN).maps_cycles (hcyc i)
    refine ((inducedMap ℤ fN).homologyMap_cycleClass (hcyc i)).trans
      (((singularComplex ℤ (c.side ∩ c'.coside : Set W)).cycleClass_eq_zero_iff h3).2
        ⟨e, ?_⟩)
    exact (h1.trans he).symm

end Cut

end Novikov.EndCollar
