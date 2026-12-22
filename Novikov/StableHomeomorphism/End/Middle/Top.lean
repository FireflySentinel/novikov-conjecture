module

public import Novikov.StableHomeomorphism.End.Middle.Surgery

@[expose] public section

noncomputable section

open Set Function Topology Metric
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.LefschetzDuality
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

theorem leftInverse_homology_map {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X)) (h : g.comp f = ContinuousMap.id X) (n : ℕ) :
    LeftInverse (Homology.map ℤ g n) (Homology.map ℤ f n) := fun x => by
  have h1 : Homology.map ℤ (g.comp f) n x = x := by rw [h, Homology.map_id, LinearMap.id_apply]
  rwa [Homology.map_comp] at h1

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]
  [IsManifold (closedModel (m + 2)) ∞ W]
  (h : W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ)

include h

namespace Cut

variable (s : Cut m W) {r : ℝ}

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem subsingleton_relative_of_compact (hm : 4 ≤ m) (hsc : s.IsSimplyConnected) (i q : ℕ)
    (hq : i + q = m + 2)
    (hz : ∀ φ ∈ compactCocycles ℤ (∅ : Set s.side) q,
      φ ∈ compactCoboundaries ℤ (∅ : Set s.side) q) :
    Subsingleton ((Relative.complex ℤ s.sideLevel).Homology i) := by
  have : T2Space W := h.symm.t2Space
  have : SecondCountableTopology W := h.secondCountableTopology
  obtain ⟨-, hside, -⟩ := hsc
  obtain ⟨ν⟩ := nonempty_orientationFamily_end h hm
  obtain ⟨μ⟩ := s.nonempty_fundamentalFamily_side ν
  obtain ⟨D, -⟩ := exists_absoluteDuality ℤ s.isCollaredManifold_sideLevel μ i q (by omega)
  have : Subsingleton (CompactCohomology ℤ (∅ : Set s.side) q) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 (hz φ.1 φ.2)
  exact D.symm.injective.subsingleton

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem mem_compactCoboundaries_of_relative (hm : 4 ≤ m) (hsc : s.IsSimplyConnected) (i q : ℕ)
    (hq : i + q = m + 2) [Subsingleton ((Relative.complex ℤ s.sideLevel).Homology i)]
    (φ : Cochain ℤ s.side q) (hφ : φ ∈ compactCocycles ℤ (∅ : Set s.side) q) :
    φ ∈ compactCoboundaries ℤ (∅ : Set s.side) q := by
  have : T2Space W := h.symm.t2Space
  have : SecondCountableTopology W := h.secondCountableTopology
  obtain ⟨-, hside, -⟩ := hsc
  obtain ⟨ν⟩ := nonempty_orientationFamily_end h hm
  obtain ⟨μ⟩ := s.nonempty_fundamentalFamily_side ν
  obtain ⟨D, -⟩ := exists_absoluteDuality ℤ s.isCollaredManifold_sideLevel μ i q (by omega)
  have h0 : (Submodule.Quotient.mk ⟨φ, hφ⟩ : CompactCohomology ℤ (∅ : Set s.side) q) = 0 :=
    D.injective (Subsingleton.elim _ _)
  exact (Submodule.Quotient.mk_eq_zero
    ((compactCoboundaries ℤ (∅ : Set s.side) q).comap
      (compactCocycles ℤ (∅ : Set s.side) q).subtype)).1 h0

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem subsingleton_relative_of_side (hm : 4 ≤ m) (hs : s.IsEnd (fun x => (h x).2) r)
    (hsc : s.IsSimplyConnected) (n : ℕ) (hn : n + 3 ≤ m)
    (hP : ∀ j, 1 ≤ j → j ≤ n + 1 → Module.Projective ℤ (Homology ℤ s.side j))
    (hv : Subsingleton (Homology ℤ s.side (n + 2))) (i : ℕ) (hi : i + n = m) :
    Subsingleton ((Relative.complex ℤ s.sideLevel).Homology i) := by
  have : SimplyConnectedSpace s.side := hsc.2.1
  refine s.subsingleton_relative_of_compact h hm hsc i (n + 2) (by omega) fun φ hφ => ?_
  obtain ⟨π, h₁, h₂⟩ := exists_retraction_boundaries (X := s.side) (n + 1) hP
  have hz (z : Chains ℤ s.side (n + 2)) (hz : boundary ℤ (n + 1) z = 0) : φ z = 0 := by
    obtain ⟨c, hc⟩ : ∃ c : Chains ℤ s.side (n + 3), boundary ℤ (n + 2) c = z :=
      (singularComplex ℤ s.side).subsingleton_homology_iff (n + 2) |>.1 hv
        (show z ∈ (singularComplex ℤ s.side).cycles (n + 2) from hz)
    rw [← hc]
    exact LinearMap.congr_fun (LinearMap.mem_ker.1 hφ.2) c
  obtain ⟨χ, hχ⟩ := exists_primitive_of_cycles (n + 1) π h₁ h₂ φ hz
  exact mem_compactCoboundaries_of_coboundary (s.hasAcyclicEnds_side h hm hs) n (by omega) φ
    hφ.1 χ hχ

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem side_homology (hm : 4 ≤ m) (hs : s.IsEnd (fun x => (h x).2) r)
    (hsc : s.IsSimplyConnected)
    (hlow : ∀ i < m, Subsingleton ((Relative.complex ℤ s.sideLevel).Homology i))
    (i : ℕ) (hi : 1 ≤ i) (him : i + 1 ≤ m) :
    Module.Projective ℤ (Homology ℤ s.side i) ∧
      (3 ≤ i → Subsingleton (Homology ℤ s.side i)) := by
  have : T2Space W := h.symm.t2Space
  have : SecondCountableTopology W := h.secondCountableTopology
  have : SimplyConnectedSpace s.side := hsc.2.1
  have : SecondCountableTopology s.side := inferInstance
  have hco (n : ℕ) (hn : 1 ≤ n) (hnm : n + 2 ≤ m) (φ : Cochain ℤ s.side (n + 2))
      (hφ : coboundary ℤ (n + 2) φ = 0) :
      ∃ χ : Cochain ℤ s.side (n + 1), coboundary ℤ (n + 1) χ = φ := by
    refine exists_coboundary_of_compact (s.hasAcyclicEnds_side h hm hs) n hnm
      (fun ψ hψ => ?_) φ hφ
    have := hlow (m - n) (by omega)
    exact s.mem_compactCoboundaries_of_relative h hm hsc (m - n) (n + 2) (by omega) ψ hψ
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.lt_or_ge i 2 with h2 | h2
    · obtain rfl : i = 1 := by omega
      have := subsingleton_homology_one s.side
      exact ⟨inferInstance, fun h3 => by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
    obtain ⟨π, h₁, h₂⟩ := exists_retraction_boundaries (X := s.side) (n + 1) fun j hj hjn =>
      (ih j (by omega) hj (by omega)).1
    have htf : Module.IsTorsionFree ℤ (Homology ℤ s.side (n + 2)) :=
      isTorsionFree_homology_of_cochain (n + 1) π h₁ h₂
        (hco (n + 1) (by omega) (by omega))
    have hfg : Module.Finite ℤ (Homology ℤ s.side (n + 2)) := by
      refine finite_of_fg ?_
      have := s.fg_homology_level (n + 2)
      exact AddGroup.fg_of_surjective (f := (Homology.map ℤ s.toSide (n + 2)).toAddMonoidHom)
        (s.surjective_homology_toSide h (n + 1) (by omega))
    have hfree : Module.Free ℤ (Homology ℤ s.side (n + 2)) := inferInstance
    refine ⟨inferInstance, fun h3 => ?_⟩
    refine subsingleton_of_forall_eq 0 fun x => ?_
    refine (Module.forall_dual_apply_eq_zero_iff ℤ x).1 fun f => ?_
    have hf := eq_zero_of_dual_homology (n + 1) π h₁ h₂ (hco n (by omega) (by omega)) f
    exact LinearMap.congr_fun hf x

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem subsingleton_relative_middle (hm : 4 ≤ m) (hs : s.IsEnd (fun x => (h x).2) r)
    (hsc : s.IsSimplyConnected) (hP2 : Module.Projective ℤ (Homology ℤ s.side 2))
    (hv : ∀ j, 3 ≤ j → j + 1 ≤ m → Subsingleton (Homology ℤ s.side j))
    (i : ℕ) (hi : i < m) : Subsingleton ((Relative.complex ℤ s.sideLevel).Homology i) := by
  have : T2Space W := h.symm.t2Space
  have : SecondCountableTopology W := h.secondCountableTopology
  have : SimplyConnectedSpace s.side := hsc.2.1
  have : SecondCountableTopology s.side := inferInstance
  rcases Nat.lt_or_ge i 3 with h3 | h3
  · exact s.subsingleton_relative_low h hm hsc i h3
  refine s.subsingleton_relative_of_side h hm hs hsc (m - i) (by omega) (fun j hj hjn => ?_)
    (hv _ (by omega) (by omega)) i (by omega)
  rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | hj3
  · have := subsingleton_homology_one s.side
    infer_instance
  · exact hP2
  · have := hv j hj3 (by omega)
    infer_instance

theorem exists_acyclic_of_surgery (hm : 4 ≤ m) (c : Cut m W)
    (hc : c.IsEnd (fun x => (h x).2) r) (hcsc : c.IsSimplyConnected) (n : ℕ)
    (hn : Module.finrank ℤ (Homology ℤ s.side 2) = n) (hs : s.IsEnd (fun x => (h x).2) r)
    (hsc : s.IsSimplyConnected) (hsub : s.side ⊆ interior c.side)
    (hlow : ∀ i < m, Subsingleton ((Relative.complex ℤ s.sideLevel).Homology i))
    (hzero : ∀ x, Homology.map ℤ (⟨Set.inclusion (hsub.trans interior_subset),
      continuous_inclusion _⟩ : C(s.side, c.side)) 2 x = 0) :
    ∃ t : Cut m W, t.IsEnd (fun x => (h x).2) r ∧ t.IsSimplyConnected ∧
      ∀ i, Subsingleton ((Relative.complex ℤ t.sideLevel).Homology i) := by
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    have : T2Space W := h.symm.t2Space
    have : SecondCountableTopology W := h.secondCountableTopology
    have := simplyConnectedSpace_of_homeomorph hm h
    have : SimplyConnectedSpace s.side := hsc.2.1
    have hP2 : Module.Projective ℤ (Homology ℤ s.side 2) :=
      (s.side_homology h hm hs hsc hlow 2 (by omega) (by omega)).1
    have hfin : Module.Finite ℤ (Homology ℤ s.side 2) := by
      refine finite_of_fg ?_
      have := s.fg_homology_level 2
      exact AddGroup.fg_of_surjective (f := (Homology.map ℤ s.toSide 2).toAddMonoidHom)
        (s.surjective_homology_toSide h 1 (by omega))
    have hfree : Module.Free ℤ (Homology ℤ s.side 2) := inferInstance
    by_cases h0 : n = 0
    · have : Subsingleton (Homology ℤ s.side 2) :=
        (Module.finrank_eq_zero_iff_of_free ℤ _).1 (hn.trans h0)
      have htop : Subsingleton ((Relative.complex ℤ s.sideLevel).Homology m) := by
        refine s.subsingleton_relative_of_side h hm hs hsc 0 (by omega) (fun j hj hj1 => ?_)
          this m rfl
        obtain rfl : j = 1 := by omega
        have := subsingleton_homology_one s.side
        infer_instance
      refine ⟨s, hs, hsc, fun i => ?_⟩
      by_cases hi : i = m
      · exact hi ▸ htop
      · exact s.subsingleton_relative_homology h hm hs hsc hlow i hi
    set b := Module.finBasis ℤ (Homology ℤ s.side 2) with hb
    let i0 : Fin (Module.finrank ℤ (Homology ℤ s.side 2)) := ⟨0, by omega⟩
    set y := b i0 with hy
    have : SimplyConnectedSpace c.S := hcsc.1
    have : SimplyConnectedSpace s.S := hsc.1
    have hcpt : IsCompact (region c s) := by
      obtain ⟨b', hb'⟩ := hs.2
      exact isCompact_region_of_isEnd h c s hc.1 hb'
    obtain ⟨t, hst, htc, htsc, hsurg⟩ := exists_surgery h hm c s hsub hcpt hlow y (hzero y)
    set A : Set t.side := Subtype.val ⁻¹' s.side with hA
    obtain ⟨hvan, a, hgen, ha⟩ := hsurg
    have hst' : s.side ⊆ t.side := hst.trans interior_subset
    let e : s.side ≃ₜ A :=
      { toFun := fun x => ⟨⟨x.1, hst' x.2⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    let β : C(s.side, t.side) := ⟨Set.inclusion hst', continuous_inclusion _⟩
    have heA : (Chains.inclusion A).comp (e : C(s.side, A)) = β := rfl
    have he1 : (e : C(s.side, A)).comp (e.symm : C(A, s.side)) = ContinuousMap.id A :=
      ContinuousMap.ext e.apply_symm_apply
    have he2 : (e.symm : C(A, s.side)).comp (e : C(s.side, A)) = ContinuousMap.id s.side :=
      ContinuousMap.ext e.symm_apply_apply
    have E := (supportedComplex ℤ A).shortExact
    let α (i : ℕ) : Homology ℤ s.side i →ₗ[ℤ] (supportedComplex ℤ A).complex.Homology i :=
      (Relative.subspaceEquiv ℤ A i).toLinearMap ∘ₗ Homology.map ℤ (e : C(s.side, A)) i
    have hαi (i : ℕ) (x : Homology ℤ s.side i) :
        (supportedComplex ℤ A).inclusion.homologyMap i (α i x) = Homology.map ℤ β i x := by
      change (supportedComplex ℤ A).inclusion.homologyMap i
        (Relative.subspaceEquiv ℤ A i (Homology.map ℤ (e : C(s.side, A)) i x)) = _
      rw [Relative.inclusion_subspaceEquiv, ← LinearMap.comp_apply, ← Homology.map_comp, heA]
    have hαs (i : ℕ) : Surjective (α i) := fun w => by
      obtain ⟨v, rfl⟩ := (Relative.subspaceEquiv ℤ A i).surjective w
      refine ⟨Homology.map ℤ (e.symm : C(A, s.side)) i v, ?_⟩
      exact congrArg (Relative.subspaceEquiv ℤ A i) (leftInverse_homology_map _ _ he1 i v)
    have hαinj (i : ℕ) : Injective (α i) := by
      exact (Relative.subspaceEquiv ℤ A i).injective.comp
        (leftInverse_homology_map (e : C(s.side, A)) (e.symm : C(A, s.side)) he2 i).injective
    have hconn : E.connecting 2 a = α 2 y := ha
    have hsurj : Surjective (Homology.map ℤ β 2) := fun x => by
      have := hvan 2 (by omega)
      obtain ⟨w, hw⟩ := (E.exact_middle 2 x).1 (Subsingleton.elim _ _)
      obtain ⟨u, rfl⟩ := hαs 2 w
      exact ⟨u, (hαi 2 u).symm.trans hw⟩
    have hker (u : Homology ℤ s.side 2) (hu : Homology.map ℤ β 2 u = 0) : ∃ k : ℤ, u = k • y := by
      obtain ⟨q, hq⟩ := (E.exact_left 2 (α 2 u)).1 ((hαi 2 u).trans hu)
      obtain ⟨k, rfl⟩ := hgen q
      refine ⟨k, hαinj 2 ?_⟩
      rw [← hq, map_zsmul, hconn, map_zsmul]
    have hy0 : Homology.map ℤ β 2 y = 0 := by
      rw [← hαi, ← hconn]
      exact (E.exact_left 2 _).2 ⟨a, rfl⟩
    have hsv (i : ℕ) (hi : 3 ≤ i) (him : i + 1 ≤ m) : Subsingleton (Homology ℤ s.side i) :=
      (s.side_homology h hm hs hsc hlow i (by omega) him).2 hi
    have htv (i : ℕ) (hi : 3 ≤ i) (him : i + 1 ≤ m) : Subsingleton (Homology ℤ t.side i) := by
      have := hsv i hi him
      refine subsingleton_of_forall_eq 0 fun x => ?_
      have hx : (supportedComplex ℤ A).projection.homologyMap i x = 0 := by
        by_cases h3 : i = 3
        · subst h3
          obtain ⟨k, hk⟩ := hgen ((supportedComplex ℤ A).projection.homologyMap 3 x)
          have h1 : E.connecting 2 ((supportedComplex ℤ A).projection.homologyMap 3 x) = 0 :=
            (E.exact_right 2 _).2 ⟨x, rfl⟩
          rw [hk, map_zsmul, hconn, ← map_zsmul] at h1
          have h2 : k • y = 0 := hαinj 2 (h1.trans (map_zero _).symm)
          have h4 : k = 0 := by
            have h5 := congrArg (b.coord i0) h2
            rwa [map_zsmul, map_zero, hy, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_same, smul_eq_mul, mul_one] at h5
          rw [hk, h4, zero_smul]
        · have := hvan i h3
          exact Subsingleton.elim _ _
      obtain ⟨w, rfl⟩ := (E.exact_middle i x).1 hx
      obtain ⟨u, rfl⟩ := hαs i w
      rw [Subsingleton.elim u 0, map_zero, map_zero]
    set f := Homology.map ℤ β 2 with hf
    let g₀ : Homology ℤ s.side 2 →ₗ[ℤ] Homology ℤ s.side 2 :=
      LinearMap.id - (b.coord i0).smulRight y
    have hg₀ : LinearMap.ker f ≤ LinearMap.ker g₀ := fun u hu => by
      obtain ⟨k, rfl⟩ := hker u hu
      change k • y - b.coord i0 (k • y) • y = 0
      rw [map_zsmul, hy, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_self]
    let g : Homology ℤ t.side 2 →ₗ[ℤ] Homology ℤ s.side 2 :=
      (LinearMap.ker f).liftQ g₀ hg₀ ∘ₗ (f.quotKerEquivOfSurjective hsurj).symm.toLinearMap
    have hg (u : Homology ℤ s.side 2) : g (f u) = g₀ u := by
      have h1 : (f.quotKerEquivOfSurjective hsurj).symm (f u) = Submodule.Quotient.mk u :=
        (LinearEquiv.symm_apply_eq _).2 rfl
      change (LinearMap.ker f).liftQ g₀ hg₀ ((f.quotKerEquivOfSurjective hsurj).symm (f u)) = _
      rw [h1]
      rfl
    have hfg : f ∘ₗ g = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      obtain ⟨u, rfl⟩ := hsurj x
      change f (g (f u)) = f u
      rw [hg]
      change f (u - b.coord i0 u • y) = f u
      rw [map_sub]
      exact (congrArg (f u - ·) ((map_smul f (b.coord i0 u) y).trans
        ((congrArg (b.coord i0 u • ·) hy0).trans (smul_zero _)))).trans (sub_zero _)
    have htP : Module.Projective ℤ (Homology ℤ t.side 2) := Module.Projective.of_split g f hfg
    have htend : t.IsEnd (fun x => (h x).2) r := by
      obtain ⟨b', hb'⟩ := hs.2
      exact ⟨(htc.trans interior_subset).trans hc.1, b', hb'.trans hst'⟩
    have : SimplyConnectedSpace t.S := htsc
    have htsc' : t.IsSimplyConnected := t.isSimplyConnected_of_level
    have htlow (i : ℕ) (hi : i < m) :
        Subsingleton ((Relative.complex ℤ t.sideLevel).Homology i) :=
      t.subsingleton_relative_middle h hm htend htsc' htP htv i hi
    have htzero (x : Homology ℤ t.side 2) :
        Homology.map ℤ (⟨Set.inclusion (htc.trans interior_subset),
          continuous_inclusion _⟩ : C(t.side, c.side)) 2 x = 0 := by
      obtain ⟨u, rfl⟩ := hsurj x
      rw [hf, ← LinearMap.comp_apply, ← Homology.map_comp]
      exact hzero u
    have hlt : Module.finrank ℤ (Homology ℤ t.side 2) < n := by
      have hspan : Submodule.span ℤ
          (range fun j : {j // j ≠ i0} => f (b j.1)) = ⊤ := by
        refine Submodule.eq_top_iff'.2 fun x => ?_
        obtain ⟨u, rfl⟩ := hsurj x
        have h1 : Submodule.span ℤ (range b) ≤ (Submodule.span ℤ
            (range fun j : {j // j ≠ i0} => f (b j.1))).comap f := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨j, rfl⟩
          change f (b j) ∈ Submodule.span ℤ (range fun j : {j // j ≠ i0} => f (b j.1))
          by_cases hj : j = i0
          · rw [hj, ← hy, hy0]
            exact zero_mem _
          · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
        exact h1 (b.span_eq ▸ Submodule.mem_top)
      have h1 := finrank_le_of_span_eq_top hspan
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq] at h1
      omega
    exact ih _ hlt t rfl htend htsc' htc htlow htzero

theorem exists_acyclic (hm : 4 ≤ m)
    (hconn : ∀ r, ∃ c : Cut m W, c.IsEnd (fun x => (h x).2) r ∧ c.IsSimplyConnected ∧
      ∀ i < m, Subsingleton ((Relative.complex ℤ c.sideLevel).Homology i))
    (r : ℝ) :
    ∃ c : Cut m W, c.IsEnd (fun x => (h x).2) r ∧ c.IsSimplyConnected ∧
      ∀ i, Subsingleton ((Relative.complex ℤ c.sideLevel).Homology i) := by
  have : T2Space W := h.symm.t2Space
  have : SecondCountableTopology W := h.secondCountableTopology
  obtain ⟨c, hc, hcsc, -⟩ := hconn r
  obtain ⟨b, hb⟩ := hc.2
  obtain ⟨d, hd, ⟨hdsc, hdlow⟩, hdb, hsub, -⟩ := exists_beyond h c hc (b + 1)
    (fun d => d.IsSimplyConnected ∧
      ∀ i < m, Subsingleton ((Relative.complex ℤ d.sideLevel).Homology i)) hconn
  refine exists_acyclic_of_surgery h d hm c hc hcsc _ rfl hd hdsc hsub hdlow fun x => ?_
  let E : Set W := {y | b < (h y).2}
  have hEc : E ⊆ c.side := fun y (hy : b < (h y).2) => hb (show b ≤ (h y).2 from le_of_lt hy)
  have hdE : d.side ⊆ E := fun y hy => by
    have h1 : b + 1 ≤ (h y).2 := hdb hy
    change b < (h y).2
    linarith
  let i₁ : C(d.side, E) := ⟨Set.inclusion hdE, continuous_inclusion _⟩
  let i₂ : C(E, c.side) := ⟨Set.inclusion hEc, continuous_inclusion _⟩
  have : Subsingleton (Homology ℤ E 2) :=
    subsingleton_homology_over h b 2 (by omega) (by omega)
  change Homology.map ℤ (i₂.comp i₁) 2 x = 0
  rw [Homology.map_comp, LinearMap.comp_apply, Subsingleton.elim (Homology.map ℤ i₁ 2 x) 0,
    map_zero]

end Cut

end Novikov.EndCollar
