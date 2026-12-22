module

public import Novikov.WallSurgery.Tori.Signature.BordismNumber
public import Novikov.IntegralLocalHomologyComparison

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.WallSurgery.Tori

attribute [local instance] ClosedOrientedManifold.charts

theorem relative_cycleClass_eq_zsmul {X : Type} [TopologicalSpace X] (S : Set X) (n : ℕ)
    (a b : Chains ℤ X n) (k : ℤ)
    (ha : (supportedComplex ℤ S).projection.f n a ∈ (Relative.complex ℤ S).cycles n)
    (hb : (supportedComplex ℤ S).projection.f n b ∈ (Relative.complex ℤ S).cycles n)
    (h : a - k • b ∈ LinearMap.range (boundary ℤ n) ⊔ supportedIn ℤ S n) :
    (Relative.complex ℤ S).cycleClass ((supportedComplex ℤ S).projection.f n a) ha =
      k • (Relative.complex ℤ S).cycleClass ((supportedComplex ℤ S).projection.f n b) hb := by
  have e : (supportedComplex ℤ S).projection.f n (a - k • b) =
      (supportedComplex ℤ S).projection.f n a - k • (supportedComplex ℤ S).projection.f n b :=
    (map_sub ((supportedComplex ℤ S).projection.f n) a (k • b)).trans
      (congrArg _ (map_zsmul ((supportedComplex ℤ S).projection.f n) k b))
  have hc : (supportedComplex ℤ S).projection.f n (a - k • b) ∈ (Relative.complex ℤ S).cycles n :=
    e ▸ Submodule.sub_mem _ ha (Submodule.smul_of_tower_mem _ k hb)
  have z := cycleClass_eq_zero_of_mem_range_sup S n _ hc h
  have s : (⟨_, hc⟩ : (Relative.complex ℤ S).cycles n) = ⟨_, ha⟩ - k • ⟨_, hb⟩ := Subtype.ext e
  change (Relative.complex ℤ S).quotientMap n ⟨_, hc⟩ = 0 at z
  rw [s, map_sub, map_zsmul, sub_eq_zero] at z
  exact z

theorem exists_pointClass_equiv {d : ℕ} (M : ClosedOrientedManifold.{0} d) (x : M.space) :
    ∃ E : Relative.Homology ℤ ({x}ᶜ : Set M.space) d ≃ₗ[ℤ] ℤ, E (pointClassOf M x) = 1 := by
  have := M.hausdorff
  obtain ⟨e, he⟩ := M.localOrientation x
  refine ⟨(integralLocalHomologyEquiv M.space x d).symm.trans e, ?_⟩
  have h : pointClassOf M x = integralLocalHomologyEquiv M.space x d
      (localIntegralHomologyMap M.space x d M.fundamentalClass) :=
    (integralLocalHomologyEquiv_projection M.space x d M.fundamentalClass).symm
  rw [h, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact he

theorem quasiIso_openEmbedding_point {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space Y] (f : C(X, Y)) (hf : IsOpenEmbedding f) (x : X)
    (h : MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y)) :
    (Relative.inducedMap ℤ ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) f h).QuasiIso := by
  refine relativeExcision_of_preimage f ?_ h isOpen_compl_singleton hf ?_
  · exact Set.ext fun y => ⟨fun hy e => hy (hf.injective e), fun hy e => hy (congrArg f e)⟩
  · refine eq_univ_of_forall fun z => ?_
    by_cases hz : z = f x
    · exact Or.inl ⟨x, hz.symm⟩
    · exact Or.inr hz

variable {d : ℕ} (M N : ClosedOrientedManifold.{0} d) (U : Set M.space) (hU : IsOpen U)
  (e : C(U, N.space)) (he : IsOpenEmbedding e)

include hU he in
theorem exists_preservesPointClass_unit (u : U) :
    ∃ ε : ℤˣ, PreservesPointClass M N e he.injective u ε := by
  have := M.hausdorff
  have := N.hausdorff
  let val : C(U, M.space) := ⟨Subtype.val, continuous_subtype_val⟩
  have hv : MapsTo val ({u}ᶜ : Set U) ({u.1}ᶜ : Set M.space) := fun _ hy h => hy (Subtype.ext h)
  have hm : MapsTo e ({u}ᶜ : Set U) ({e u}ᶜ : Set N.space) := fun _ hy h => hy (he.injective h)
  let E₁ := LinearEquiv.ofBijective _
    (quasiIso_openEmbedding_point val hU.isOpenEmbedding_subtypeVal u hv d)
  let E₂ := LinearEquiv.ofBijective _ (quasiIso_openEmbedding_point e he u hm d)
  obtain ⟨EM, hEM⟩ := exists_pointClass_equiv M u.1
  obtain ⟨EN, hEN⟩ := exists_pointClass_equiv N (e u)
  set κ := E₁.symm (pointClassOf M u.1) with hκ
  set g : ℤ ≃ₗ[ℤ] ℤ := EM.symm.trans (E₁.symm.trans (E₂.trans EN)) with hg
  have h1 : g 1 = EN (E₂ κ) := by
    have h : EM.symm 1 = pointClassOf M u.1 := by rw [← hEM, EM.symm_apply_apply]
    change EN (E₂ (E₁.symm (EM.symm 1))) = EN (E₂ κ)
    rw [h]
  have unit : IsUnit (g 1) := by
    refine IsUnit.of_mul_eq_one (g.symm 1) ?_
    have h := g.map_smul (g.symm 1) 1
    rw [smul_eq_mul, mul_one, g.apply_symm_apply, smul_eq_mul, mul_comm] at h
    exact h.symm
  refine ⟨unit.unit, κ, E₁.apply_symm_apply _, ?_⟩
  change E₂ κ = g 1 • pointClassOf N (e u)
  apply EN.injective
  rw [map_zsmul, hEN, smul_eq_mul, mul_one, h1]

include hU in
theorem preservesPointClass_unit_unique (hi : Injective e) (u : U)
    (ε ε' : ℤˣ) (h : PreservesPointClass M N e hi u ε) (h' : PreservesPointClass M N e hi u ε') :
    ε = ε' := by
  have := M.hausdorff
  have := N.hausdorff
  obtain ⟨κ, h₁, h₂⟩ := h
  obtain ⟨κ', h₁', h₂'⟩ := h'
  let val : C(U, M.space) := ⟨Subtype.val, continuous_subtype_val⟩
  have hv : MapsTo val ({u}ᶜ : Set U) ({u.1}ᶜ : Set M.space) := fun _ hy h => hy (Subtype.ext h)
  have q := quasiIso_openEmbedding_point val hU.isOpenEmbedding_subtypeVal u hv d
  have e₀ : κ = κ' := q.1 (h₁.trans h₁'.symm)
  obtain ⟨EN, hEN⟩ := exists_pointClass_equiv N (e u)
  have h := congrArg EN (h₂.symm.trans ((congrArg _ e₀).trans h₂'))
  rw [map_zsmul, map_zsmul, hEN, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  exact Units.ext h

theorem PreservesPointClass.of_restrict {d : ℕ} {M N : ClosedOrientedManifold.{0} d}
    {V W : Set M.space} (hVW : V ⊆ W) (e : C(W, N.space)) (he : Injective e) (u : V) (ε : ℤ)
    (h : PreservesPointClass M N (e.comp ⟨inclusion hVW, continuous_inclusion hVW⟩)
      (he.comp (inclusion_injective hVW)) u ε) :
    PreservesPointClass M N e he (inclusion hVW u) ε := by
  obtain ⟨κ, h₁, h₂⟩ := h
  have hm : MapsTo (⟨inclusion hVW, continuous_inclusion hVW⟩ : C(V, W)) ({u}ᶜ : Set V)
      ({inclusion hVW u}ᶜ : Set W) := fun _ hy h => hy (inclusion_injective hVW h)
  refine ⟨(Relative.inducedMap ℤ _ _ _ hm).homologyMap d κ, ?_, ?_⟩
  · exact (relativeInducedMap_comp _ _ hm _ d κ).trans h₁
  · exact (relativeInducedMap_comp _ _ hm _ d κ).trans h₂

theorem exists_preservesPointClass_sign {d : ℕ} (M N : ClosedOrientedManifold.{0} (d + 1))
    (U : Set M.space) (hU : IsOpen U) (hc : IsPreconnected U) (e : C(U, N.space))
    (he : IsOpenEmbedding e) : ∃ ε : ℤˣ, ∀ u : U, PreservesPointClass M N e he.injective u ε := by
  have := M.hausdorff
  have := N.hausdorff
  have := M.compact
  have : PreconnectedSpace U := Subtype.preconnectedSpace hc
  have opens (ε : ℤˣ) : IsOpen {u : U | PreservesPointClass M N e he.injective u ε} := by
    refine isOpen_iff_mem_nhds.2 fun u₀ h₀ => ?_
    obtain ⟨(z : Chains ℤ M.space (d + 1)), hz, hzc⟩ :=
      (singularComplex ℤ M.space).exists_representative (d + 1)
      (integralAbsoluteHomologyEquiv M.space (d + 1) M.fundamentalClass)
    obtain ⟨(w : Chains ℤ N.space (d + 1)), hw, hwc⟩ :=
      (singularComplex ℤ N.space).exists_representative (d + 1)
      (integralAbsoluteHomologyEquiv N.space (d + 1) N.fundamentalClass)
    obtain ⟨K, hK, hu₀, hKU⟩ := exists_compact_subset hU u₀.2
    obtain ⟨z₁, h₁, z₂, h₂, b, hzb⟩ := exists_chain_decomposition U Kᶜ hU
      hK.isClosed.isOpen_compl (eq_univ_of_forall fun x => by
        by_cases hx : x ∈ K
        · exact Or.inl (hKU hx)
        · exact Or.inr hx) (d + 1) z hz
    let val : C(U, M.space) := ⟨Subtype.val, continuous_subtype_val⟩
    have himg : val '' univ = U := by
      rw [image_univ]
      exact Subtype.range_coe
    obtain ⟨s, -, hs⟩ := exists_push_eq val IsInducing.subtypeVal univ (himg.symm ▸ h₁)
    have hz₁ : boundary ℤ d z₁ = -boundary ℤ d z₂ := by
      have h := congrArg (boundary ℤ d) hzb
      rw [show boundary ℤ d z = 0 from hz, map_add, map_add,
        show boundary ℤ d (boundary ℤ (d + 1) b) = 0 from
          (singularComplex ℤ M.space).d_sq d b, add_zero] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hsb : boundary ℤ d s ∈ supportedIn ℤ (val ⁻¹' Kᶜ) d := by
      refine supportedIn_preimage ℤ val IsEmbedding.subtypeVal _ ?_
      rw [push_boundary, hs, hz₁]
      exact Submodule.neg_mem _ ((supportedComplex ℤ Kᶜ).d_mem h₂)
    have near (y : U) (hy : y.1 ∈ interior K) :
        boundary ℤ d s ∈ supportedIn ℤ ({y}ᶜ : Set U) d ∧
          push ℤ val (d + 1) s - z ∈ LinearMap.range (boundary ℤ (d + 1)) ⊔
            supportedIn ℤ ({y.1}ᶜ : Set M.space) (d + 1) := by
      refine ⟨supportedComplex_mono (show val ⁻¹' Kᶜ ⊆ ({y}ᶜ : Set U) from
        subset_compl_singleton_iff.2 fun h => h (interior_subset hy)) _ hsb, ?_⟩
      have h : push ℤ val (d + 1) s - z = boundary ℤ (d + 1) (-b) + -z₂ := by
        rw [hs, hzb, map_neg]
        abel
      rw [h]
      exact Submodule.add_mem_sup ⟨_, rfl⟩ (Submodule.neg_mem _ (supportedComplex_mono
        (show Kᶜ ⊆ ({y.1}ᶜ : Set M.space) from
          subset_compl_singleton_iff.2 fun h => h (interior_subset hy)) _ h₂))
    have h := push_sub_mem_of_preservesPointClass M N hU e he.injective ε u₀ h₀ z hz hzc w hw hwc s
      (near u₀ hu₀).1 (near u₀ hu₀).2
    obtain ⟨_, ⟨τ, rfl⟩, a, ha, hτ⟩ := Submodule.mem_sup.1 h
    set A : Set N.space := ⋃ σ ∈ a.support, range σ with hA
    have hAc : IsClosed A :=
      (a.support.finite_toSet.isCompact_biUnion fun σ _ => isCompact_range σ.continuous).isClosed
    have haA : a ∈ supportedIn ℤ A (d + 1) := fun σ hσ t =>
      mem_biUnion (Finset.mem_coe.1 hσ) (mem_range_self t)
    have hu₀A : e u₀ ∉ A := by
      intro h
      obtain ⟨σ, hσ, t, ht⟩ := mem_iUnion₂.1 h
      exact ha (Finset.mem_coe.2 hσ) t ht
    have o : IsOpen {y : U | y.1 ∈ interior K ∧ e y ∉ A} :=
      (isOpen_interior.preimage continuous_subtype_val).inter (hAc.isOpen_compl.preimage e.continuous)
    refine Filter.mem_of_superset (o.mem_nhds ⟨hu₀, hu₀A⟩) fun y hy => ?_
    obtain ⟨hsy, hsz⟩ := near y hy.1
    have hm : MapsTo e ({y}ᶜ : Set U) ({e y}ᶜ : Set N.space) := fun _ hy h => hy (he.injective h)
    have hv : MapsTo val ({y}ᶜ : Set U) ({y.1}ᶜ : Set M.space) := fun _ hy h => hy (Subtype.ext h)
    have hcyc : (supportedComplex ℤ ({y}ᶜ : Set U)).projection.f (d + 1) s ∈
        (Relative.complex ℤ ({y}ᶜ : Set U)).cycles (d + 1) :=
      (supportedComplex ℤ ({y}ᶜ : Set U)).projection_mem_cycles.mpr hsy
    refine ⟨(Relative.complex ℤ ({y}ᶜ : Set U)).cycleClass _ hcyc, ?_, ?_⟩
    · have hc₁ : (supportedComplex ℤ ({y.1}ᶜ : Set M.space)).projection.f (d + 1)
          (push ℤ val (d + 1) s) ∈ (Relative.complex ℤ ({y.1}ᶜ : Set M.space)).cycles (d + 1) :=
        ChainMap.maps_cycles (Relative.inducedMap ℤ _ _ val hv) hcyc
      have hc₂ : (supportedComplex ℤ ({y.1}ᶜ : Set M.space)).projection.f (d + 1) z ∈
          (Relative.complex ℤ ({y.1}ᶜ : Set M.space)).cycles (d + 1) := ChainMap.maps_cycles _ hz
      refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
      change (Relative.complex ℤ ({y.1}ᶜ : Set M.space)).cycleClass _ hc₁ = _
      have r : pointClassOf M y.1 =
          (Relative.complex ℤ ({y.1}ᶜ : Set M.space)).cycleClass _ hc₂ := by
        unfold pointClassOf
        rw [← hzc]
        exact ChainMap.homologyMap_cycleClass _ _
      rw [r]
      exact (relative_cycleClass_eq_zsmul _ _ _ _ 1 hc₁ hc₂
        (by simpa only [one_smul] using hsz)).trans (one_smul ℤ _)
    · have hc₁ : (supportedComplex ℤ ({e y}ᶜ : Set N.space)).projection.f (d + 1)
          (push ℤ e (d + 1) s) ∈ (Relative.complex ℤ ({e y}ᶜ : Set N.space)).cycles (d + 1) :=
        ChainMap.maps_cycles (Relative.inducedMap ℤ _ _ e hm) hcyc
      have hc₂ : (supportedComplex ℤ ({e y}ᶜ : Set N.space)).projection.f (d + 1) w ∈
          (Relative.complex ℤ ({e y}ᶜ : Set N.space)).cycles (d + 1) := ChainMap.maps_cycles _ hw
      refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
      change (Relative.complex ℤ ({e y}ᶜ : Set N.space)).cycleClass _ hc₁ = _
      have r : pointClassOf N (e y) =
          (Relative.complex ℤ ({e y}ᶜ : Set N.space)).cycleClass _ hc₂ := by
        unfold pointClassOf
        rw [← hwc]
        exact ChainMap.homologyMap_cycleClass _ _
      rw [r]
      refine relative_cycleClass_eq_zsmul _ _ _ _ (ε : ℤ) hc₁ hc₂ ?_
      have q : push ℤ e (d + 1) s - (ε : ℤ) • w = boundary ℤ (d + 1) τ + a := hτ.symm
      rw [q]
      exact Submodule.add_mem_sup ⟨_, rfl⟩
        (supportedComplex_mono (show A ⊆ ({e y}ᶜ : Set N.space) from
          subset_compl_singleton_iff.2 hy.2) _ haA)
  by_cases h : ∃ u : U, PreservesPointClass M N e he.injective u (1 : ℤˣ)
  · have closed : IsClosed {u : U | PreservesPointClass M N e he.injective u (1 : ℤˣ)} := by
      refine ⟨?_⟩
      have c : {u : U | PreservesPointClass M N e he.injective u (1 : ℤˣ)}ᶜ =
          {u : U | PreservesPointClass M N e he.injective u (-1 : ℤˣ)} := by
        ext u
        obtain ⟨ε, hε⟩ := exists_preservesPointClass_unit M N U hU e he u
        refine ⟨fun hu => ?_, fun hu hu' => ?_⟩
        · rcases Int.units_eq_one_or ε with rfl | rfl
          · exact absurd hε hu
          · exact hε
        · exact absurd (preservesPointClass_unit_unique M N U hU e he.injective u 1 (-1) hu' hu)
            (by decide)
      rw [c]
      exact opens _
    refine ⟨1, fun u => ?_⟩
    have t := IsClopen.eq_univ ⟨closed, opens 1⟩ h
    exact (t.symm ▸ mem_univ u :
      u ∈ {u : U | PreservesPointClass M N e he.injective u (1 : ℤˣ)})
  · refine ⟨-1, fun u => ?_⟩
    obtain ⟨ε, hε⟩ := exists_preservesPointClass_unit M N U hU e he u
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact absurd ⟨u, hε⟩ h
    · exact hε

end Novikov.WallSurgery.Tori
