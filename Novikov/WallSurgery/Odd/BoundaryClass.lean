module

public import Novikov.WallSurgery.Odd.Germ
public import Novikov.LefschetzDuality.Manifold

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.SingularHomology.BarycentricSubdivision
open OAI.AlgebraicGeometry.CycleClass.Geometric
open Novikov.LefschetzDuality
open scoped unitInterval

namespace Novikov.WallSurgery.Odd

universe v

section Point

variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}

theorem boundary_mem_of_mem_pointBoundaries {c : Chains ℤ X (n + 1)}
    (h : c ∈ pointBoundaries x n) : boundary ℤ n c ∈ supportedIn ℤ ({x}ᶜ : Set X) n := by
  obtain ⟨_, ⟨w, rfl⟩, s, hs, rfl⟩ := Submodule.mem_sup.1 h
  rw [map_add, show boundary ℤ n (boundary ℤ (n + 1) w) = 0 from (singularComplex ℤ X).d_sq n w,
    zero_add]
  exact (supportedComplex ℤ ({x}ᶜ : Set X)).d_mem hs

theorem mem_pointBoundaries_of_push_mem [T1Space X] {V : Type} [TopologicalSpace V] [T1Space V]
    (j : C(V, X)) (hj : IsOpenEmbedding j) (v : V) {c : Chains ℤ V (n + 1)}
    (h : push ℤ j (n + 1) c ∈ pointBoundaries (j v) n) : c ∈ pointBoundaries v n := by
  have hmaps : MapsTo j {v}ᶜ {j v}ᶜ := fun _ hy e => hy (hj.injective e)
  have hpre : ({v}ᶜ : Set V) = j ⁻¹' ({j v}ᶜ) := by
    ext y
    exact not_congr hj.injective.eq_iff.symm
  have hcov : range j ∪ ({j v}ᶜ : Set X) = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z = j v
    · exact Or.inl ⟨v, hz.symm⟩
    · exact Or.inr hz
  have hq := relativeExcision_of_preimage j hpre hmaps isOpen_compl_singleton hj hcov
  have hc : boundary ℤ n c ∈ supportedIn ℤ ({v}ᶜ : Set V) n := by
    rw [hpre]
    refine supportedIn_preimage ℤ j hj.isEmbedding _ ?_
    rw [push_boundary]
    exact boundary_mem_of_mem_pointBoundaries h
  have hjc : boundary ℤ n (push ℤ j (n + 1) c) ∈ supportedIn ℤ ({j v}ᶜ : Set X) n :=
    boundary_mem_of_mem_pointBoundaries h
  rw [← relativeClass_eq_zero_iff hc]
  refine (hq (n + 1)).1 (Eq.trans ?_ (map_zero _).symm)
  refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
  change relativeClass (push ℤ j (n + 1) c) hjc = 0
  rw [relativeClass_eq_zero_iff]
  exact h

theorem supportedIn_empty_eq_bot (m : ℕ) : supportedIn ℤ (∅ : Set X) m = ⊥ := by
  have hs : {f : SingularSimplex X m | ∀ t, f t ∈ (∅ : Set X)} = ∅ :=
    eq_empty_of_forall_notMem fun f hf => hf (vertex 0)
  change Finsupp.supported ℤ ℤ {f : SingularSimplex X m | ∀ t, f t ∈ (∅ : Set X)} = ⊥
  rw [hs, Finsupp.supported_empty]

end Point

theorem mem_boundaries_of_forall_mem_pointBoundaries {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] {A : Set M} (hA : IsClosed A) (K : ManifoldCollar (TopCat.of M) A) {n : ℕ}
    [ChartedSpace (Fin (n + 1) → ℝ) (↥(Aᶜ))] (u : Chains ℤ M (n + 1))
    (hu : boundary ℤ n u ∈ supportedIn ℤ A n) (h : ∀ x, x ∉ A → u ∈ pointBoundaries x n) :
    u ∈ LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ A (n + 1) := by
  have hcyc : (supportedComplex ℤ A).projection.f (n + 1) u ∈
      (Relative.complex ℤ A).cycles (n + 1) :=
    (supportedComplex ℤ A).projection_mem_cycles.2 hu
  set β := (Relative.complex ℤ A).cycleClass _ hcyc with hβ
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have h21 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let f : C(↥(Aᶜ), M) := ⟨Subtype.val, continuous_subtype_val⟩
  set V : Set (↥(Aᶜ)) := (f ⁻¹' K.lowSet (1 / 2))ᶜ with hV
  have hL : Vᶜ = f ⁻¹' K.lowSet (1 / 2) := compl_compl _
  have hVc : IsCompact V := by
    refine IsEmbedding.subtypeVal.isCompact_iff.mpr ?_
    have e : Subtype.val '' V = (K.lowSet (1 / 2))ᶜ := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, fun h => hx (K.subset_lowSet h2 h)⟩, hx, rfl⟩
    rw [e]
    exact (K.isOpen_lowSet (1 / 2)).isClosed_compl.isCompact
  have hcov : range f ∪ K.lowSet (1 / 2) = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ A
    · exact Or.inr (K.subset_lowSet h2 hx)
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
  have hmf : MapsTo f Vᶜ (K.lowSet (1 / 2)) := fun y hy => by
    rw [hL] at hy
    exact hy
  have hσ := relativeExcision_of_preimage f hL hmf (K.isOpen_lowSet _)
    hA.isOpen_compl.isOpenEmbedding_subtypeVal hcov
  set ρ := (Relative.inducedMap ℤ A (K.lowSet (1 / 2)) (ContinuousMap.id M)
    (K.subset_lowSet h2)).homologyEquiv (K.quasiIso_lowSet h2 h21) (n + 1) with hρ
  obtain ⟨γ, hγ⟩ := (hσ (n + 1)).2 (ρ β)
  have hγ0 : γ = 0 := by
    refine relative_point_ext (n + 1) V hVc γ 0 fun x hx => ?_
    rw [map_zero]
    have hmx : MapsTo f ({x}ᶜ : Set (↥(Aᶜ))) ({x.1}ᶜ : Set M) :=
      fun _ hy e => hy (Subtype.ext e)
    have hcovx : range f ∪ ({x.1}ᶜ : Set M) = univ := by
      refine eq_univ_of_forall fun z => ?_
      by_cases hz : z = x.1
      · exact Or.inl ⟨x, hz.symm⟩
      · exact Or.inr hz
    have hpre : ({x}ᶜ : Set (↥(Aᶜ))) = f ⁻¹' ({x.1}ᶜ) := by
      ext y
      exact not_congr Subtype.ext_iff
    have hq := relativeExcision_of_preimage f hpre hmx isOpen_compl_singleton
      hA.isOpen_compl.isOpenEmbedding_subtypeVal hcovx
    refine (hq (n + 1)).1 (Eq.trans ?_ (map_zero _).symm)
    have hxlow : x.1 ∉ K.lowSet (1 / 2) := hx
    have hlow : MapsTo (ContinuousMap.id M) (K.lowSet (1 / 2)) ({x.1}ᶜ : Set M) :=
      fun y hy (e : y = x.1) => hxlow (e ▸ hy)
    have hVx : MapsTo (ContinuousMap.id (↥(Aᶜ))) Vᶜ ({x}ᶜ : Set (↥(Aᶜ))) :=
      fun y hy (e : y = x) => hy (e ▸ hx)
    have e1 := relativeInducedMap_comp (ContinuousMap.id (↥(Aᶜ))) f hVx hmx (n + 1) γ
    have e2 := relativeInducedMap_comp f (ContinuousMap.id M) hmf hlow (n + 1) γ
    refine e1.trans (Eq.trans ?_ (e2.symm.trans ?_))
    · rfl
    rw [hγ]
    have e3 := relativeInducedMap_comp (ContinuousMap.id M) (ContinuousMap.id M)
      (K.subset_lowSet h2) hlow (n + 1) β
    have e4 : (Relative.inducedMap ℤ (K.lowSet (1 / 2)) ({x.1}ᶜ : Set M) (ContinuousMap.id M)
        hlow).homologyMap (n + 1) (ρ β) = (Relative.inducedMap ℤ A ({x.1}ᶜ : Set M)
          ((ContinuousMap.id M).comp (ContinuousMap.id M))
          (hlow.comp (K.subset_lowSet h2))).homologyMap (n + 1) β := e3
    rw [e4, hβ]
    have hx' : boundary ℤ n u ∈ supportedIn ℤ ({x.1}ᶜ : Set M) n :=
      boundary_mem_of_mem_pointBoundaries (h x.1 x.2)
    refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
    have h0 : relativeClass u hx' = 0 := (relativeClass_eq_zero_iff hx').2 (h x.1 x.2)
    refine (congrArg ((Relative.complex ℤ ({x.1}ᶜ : Set M)).quotientMap (n + 1))
      (Subtype.ext ?_)).trans h0
    change (supportedComplex ℤ ({x.1}ᶜ : Set M)).projection.f (n + 1)
      (push ℤ (ContinuousMap.id M) (n + 1) u) = _
    rw [push_id]
  have hβ0 : β = 0 := by
    apply ρ.injective
    rw [map_zero, ← hγ, hγ0, map_zero]
  obtain ⟨e, he⟩ := decomposition_of_relative_cycleClass_eq_zero A (n + 1) u hcyc hβ0
  exact Submodule.mem_sup.2 ⟨_, ⟨e, rfl⟩, _, he, by abel⟩

theorem edge_sub_germ_mem {W : Type} [TopologicalSpace W] [T2Space W] {A : Set W} {n : ℕ}
    (D : ManifoldCollar.CollaredFundamentalCycle (W := TopCat.of W) (A := A) (n + 1))
    (f : C(NNReal × (Fin (n + 1) → ℝ), W)) (hf : IsOpenEmbedding f)
    (g : C(Fin (n + 1) → ℝ, A)) (hg : ∀ u, (g u).1 = f (0, u))
    (hfA : ∀ t u, f (t, u) ∈ A → t = 0) (k : ℤ)
    (hx : boundary ℤ (n + 1) D.chain ∈ supportedIn ℤ ({f (1 / 4, 0)}ᶜ : Set W) (n + 1))
    (hk : ManifoldCollar.integralRelativeChainClass (W := TopCat.of W) D.chain
        ({f (1 / 4, 0)}ᶜ : Set W) hx =
      k • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 2) → ℝ)) ({f (1 / 4, 0)}ᶜ : Set W)
        (halfCoordinates f) (halfCoordinates_mapsTo f hf.injective)).homologyMap (n + 2)
          (localStandardClass (n + 2))) :
    D.edge - (k * collarSign (n + 1)) • germChain g ∈ pointBoundaries (g 0) n := by
  have hgo := isOpenEmbedding_boundary_of_halfSpace (X := W) f hf g hg hfA
  have hg0 := mapsTo_compl_point g hgo.injective 0
  have hu : D.edge ∈ (singularComplex ℤ A).cycles (n + 1) := by
    change boundary ℤ n D.edge = 0
    apply injective_push ℤ (inclusion A) Subtype.val_injective n
    rw [map_zero, push_boundary, ← D.edge_eq]
    exact (singularComplex ℤ W).d_sq n D.chain
  have hpre : ({0}ᶜ : Set (Fin (n + 1) → ℝ)) = g ⁻¹' ({g 0}ᶜ : Set A) := by
    ext v
    exact ⟨fun hv => hg0 hv, fun hv e => hv (congrArg g e)⟩
  have hcov : range g ∪ ({g 0}ᶜ : Set A) = univ := by
    refine eq_univ_of_forall fun b => ?_
    by_cases hb : b = g 0
    · exact Or.inl ⟨0, hb.symm⟩
    · exact Or.inr hb
  have hq := relativeExcision_of_preimage g hpre hg0 isOpen_compl_singleton hgo hcov
  obtain ⟨y, hy⟩ := (hq (n + 1)).2 (pointClass (n + 1) D.edge hu (g 0))
  set k' : ℤ := RealLocalHomology.Cycles.topEquiv (n + 1) y with hk'
  have hyk : y = k' • localStandardClass (n + 1) := by
    refine (RealLocalHomology.Cycles.topEquiv (n + 1)).injective ?_
    rw [map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hpoint : pointClass (n + 1) D.edge hu (g 0) =
      k' • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) ({g 0}ᶜ : Set A) g
        hg0).homologyMap (n + 1) (localStandardClass (n + 1)) := by
    rw [← hy, hyk, map_zsmul]
  have h3 := integralRelativeChainClass_halfSpace (W := TopCat.of W) f hf g hg hfA hgo.injective
    D.chain D.edge hu D.edge_eq k' hpoint hx
  have hxA : f (1 / 4, 0) ∉ A := notMem_of_halfSpace (X := W) f hfA
  obtain ⟨e, he⟩ := D.localOrientation (f (1 / 4, 0)) hxA
  change e (ManifoldCollar.integralRelativeChainClass (W := TopCat.of W) D.chain
    ({f (1 / 4, 0)}ᶜ : Set W) hx) = 1 at he
  have h4 := congrArg e (hk.symm.trans h3)
  rw [map_zsmul, map_zsmul] at h4
  have h5 := congrArg e hk
  rw [he, map_zsmul, smul_eq_mul] at h5
  have hkk : k = k' * collarSign (n + 1) :=
    mul_right_cancel₀ (right_ne_zero_of_mul (h5 ▸ one_ne_zero)) h4
  have hcs : collarSign (n + 1) * collarSign (n + 1) = 1 := by
    rcases Int.isUnit_iff.1 (isUnit_collarSign (n + 1)) with h | h <;> rw [h] <;> rfl
  have hk'' : k * collarSign (n + 1) = k' := by
    rw [hkk, mul_assoc, hcs, mul_one]
  rw [hk'']
  have hed : boundary ℤ n D.edge ∈ supportedIn ℤ ({g 0}ᶜ : Set A) n := by
    rw [show boundary ℤ n D.edge = 0 from hu]
    exact zero_mem _
  refine mem_pointBoundaries_of_relativeClass_eq k' hed (boundary_germChain g hg0) ?_
  rw [← germClass_eq_relativeClass g hg0]
  refine Eq.trans ?_ hpoint
  exact (ChainMap.homologyMap_cycleClass _ _).symm

theorem exists_endRetraction {A M B : Type} [TopologicalSpace A] [T2Space A]
    [TopologicalSpace M] [CompactSpace M] [TopologicalSpace B] [CompactSpace B]
    (i : C(M, A)) (s : C(B × I, A)) (d : C(B, M)) (t₀ : I) (T : Set I) (hT : IsClosed T)
    (hi : Injective i) (hs : Injective s) (hgl : ∀ b, s (b, t₀) = i (d b))
    (hsi : ∀ p, s p ∈ range i → p.2 = t₀) :
    ∃ r : C(↥(range i ∪ s '' (univ ×ˢ T)), M),
      (∀ y h, r ⟨i y, h⟩ = y) ∧ ∀ p h, p.2 ∈ T → r ⟨s p, h⟩ = d p.1 := by
  set Z : Set A := range i ∪ s '' (univ ×ˢ T) with hZ
  have : CompactSpace ↥(univ ×ˢ T : Set (B × I)) :=
    isCompact_iff_compactSpace.1 (isCompact_univ.prod hT.isCompact)
  have h1 : ∀ y, i y ∈ Z := fun y => Or.inl ⟨y, rfl⟩
  have h2 : ∀ p : ↥(univ ×ˢ T : Set (B × I)), s p.1 ∈ Z := fun p => Or.inr ⟨p.1, p.2, rfl⟩
  let q : C(M ⊕ ↥(univ ×ˢ T : Set (B × I)), Z) :=
    ⟨Sum.elim (fun y => ⟨i y, h1 y⟩) (fun p => ⟨s p.1, h2 p⟩),
      (i.continuous.subtype_mk h1).sumElim
        ((s.continuous.comp continuous_subtype_val).subtype_mk h2)⟩
  have hq : IsQuotientMap q := by
    refine (q.continuous.isClosedMap).isQuotientMap q.continuous ?_
    rintro ⟨z, hz | ⟨p, hp, hpz⟩⟩
    · obtain ⟨y, hy⟩ := hz
      exact ⟨Sum.inl y, Subtype.ext hy⟩
    · exact ⟨Sum.inr ⟨p, hp⟩, Subtype.ext hpz⟩
  let k : C(M ⊕ ↥(univ ×ˢ T : Set (B × I)), M) :=
    ⟨Sum.elim id (fun p => d p.1.1), continuous_id.sumElim
      (d.continuous.comp (continuous_fst.comp continuous_subtype_val))⟩
  have hmix : ∀ y (p : ↥(univ ×ˢ T : Set (B × I))), i y = s p.1 → y = d p.1.1 := by
    intro y p h
    have ht := hsi p.1 ⟨y, h⟩
    have e : p.1 = (p.1.1, t₀) := Prod.ext rfl ht
    rw [e, hgl] at h
    exact hi h
  have hf : FactorsThrough k q := by
    rintro (y | p) (y' | p') h
    · exact hi (congrArg Subtype.val h)
    · exact hmix y p' (congrArg Subtype.val h)
    · exact (hmix y' p (congrArg Subtype.val h).symm).symm
    · exact congrArg (fun p : B × I => d p.1) (hs (congrArg Subtype.val h))
  have hr : ∀ a, hq.lift k hf (q a) = k a := fun a =>
    DFunLike.congr_fun (hq.lift_comp k hf) a
  refine ⟨hq.lift k hf, fun y h => hr (Sum.inl y), fun p h hp => hr (Sum.inr ⟨p, mem_univ _, hp⟩)⟩

theorem push_retraction_sub_germ_mem {A M : Type} [TopologicalSpace A] [T2Space A]
    [TopologicalSpace M] [T1Space M] {n : ℕ} (i : C(M, A)) (V : Set A) (hV : IsOpen V)
    (hiV : ∀ y, i y ∈ V) (r : C(V, M)) (hri : ∀ y, r ⟨i y, hiV y⟩ = y) (x : M)
    (huniq : ∀ p, r p = x → (p : A) = i x) (g : C(Fin (n + 1) → ℝ, M))
    (a : Chains ℤ V (n + 1)) (b e : Chains ℤ A (n + 1))
    (hb : b ∈ supportedIn ℤ ({i x}ᶜ : Set A) (n + 1))
    (he : e - (push ℤ (inclusion V) (n + 1) a + b) ∈ LinearMap.range (boundary ℤ (n + 1)))
    (k : ℤ) (h : e - k • germChain (i.comp g) ∈ pointBoundaries (i x) n) :
    push ℤ r (n + 1) a - k • germChain g ∈ pointBoundaries x n := by
  let g' : C(Fin (n + 1) → ℝ, V) :=
    ⟨fun u => ⟨i (g u), hiV _⟩, (i.continuous.comp g.continuous).subtype_mk _⟩
  have hjg : push ℤ (inclusion V) (n + 1) (germChain g') = germChain (i.comp g) := by
    rw [germChain, germChain, push_comp]
    rfl
  have h1 : push ℤ (inclusion V) (n + 1) (a - k • germChain g') ∈
      pointBoundaries (i x) n := by
    rw [map_sub, map_zsmul, hjg]
    have e1 : push ℤ (inclusion V) (n + 1) a - k • germChain (i.comp g) =
        (e - k • germChain (i.comp g)) - (e - (push ℤ (inclusion V) (n + 1) a + b)) - b := by
      abel
    rw [e1]
    exact sub_mem (sub_mem h (Submodule.mem_sup_left he)) (Submodule.mem_sup_right hb)
  have h2 : a - k • germChain g' ∈ pointBoundaries (⟨i x, hiV x⟩ : V) n :=
    mem_pointBoundaries_of_push_mem (inclusion V) hV.isOpenEmbedding_subtypeVal _ h1
  have h3 := push_mem_pointBoundaries r (x := (⟨i x, hiV x⟩ : V)) (y := x)
    (fun p hp => Subtype.ext (huniq p hp)) h2
  have hrg : push ℤ r (n + 1) (germChain g') = germChain g := by
    rw [germChain, germChain, push_comp]
    exact congrArg (fun m => push ℤ m (n + 1) (modelChain (n + 1)))
      (ContinuousMap.ext fun u => hri (g u))
  rwa [map_sub, map_zsmul, hrg] at h3

theorem exists_bordismChains {n : ℕ} {W MP MQ B : Type} [TopologicalSpace W] [T2Space W]
    [CompactSpace W] [TopologicalSpace MP] [T2Space MP] [CompactSpace MP] [TopologicalSpace MQ]
    [T2Space MQ] [CompactSpace MQ] [TopologicalSpace B] [CompactSpace B]
    (lower : C(MP, W)) (upper : C(MQ, W)) (side : C(B × I, W)) (dP : C(B, MP)) (dQ : C(B, MQ))
    (hlower : Injective lower) (hupper : Injective upper) (hside : Injective side)
    (hdisj : Disjoint (range lower) (range upper))
    (hside0 : ∀ b, side (b, 0) = lower (dP b)) (hside1 : ∀ b, side (b, 1) = upper (dQ b))
    (hsl : ∀ p, side p ∈ range lower → p.2 = 0) (hsu : ∀ p, side p ∈ range upper → p.2 = 1)
    (A : Set W) (hAdef : A = range lower ∪ range side ∪ range upper) (hA : IsClosed A)
    (K : ManifoldCollar (TopCat.of W) A) [ChartedSpace (Fin (n + 1 + 1) → ℝ) (↥(Aᶜ))]
    (o : ∀ x : ↥(Aᶜ), Relative.Homology ℤ ({x}ᶜ : Set (↥(Aᶜ))) (n + 1 + 1))
    (ho : CompatibleLocalClasses (n + 1 + 1) o)
    (hgen : ∀ x, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set (↥(Aᶜ))) (n + 1 + 1) ≃ₗ[ℤ] ℤ,
      e (o x) = 1) :
    ∃ (a : Chains ℤ MQ (n + 1)) (b : Chains ℤ MP (n + 1)),
      boundary ℤ n a ∈ supportedIn ℤ (range dQ) n ∧
      boundary ℤ n b ∈ supportedIn ℤ (range dP) n ∧
      (∀ (Y : Type v) [TopologicalSpace Y] (G : C(W, Y)) (P : C(MP, Y)) (Q : C(MQ, Y)),
        (∀ x, G (lower x) = P x) → (∀ x, G (upper x) = Q x) →
        (∀ c t, G (side (c, t)) = P (dP c)) →
        push ℤ Q (n + 1) a - push ℤ P (n + 1) b ∈ LinearMap.range (boundary ℤ (n + 1))) ∧
      (∀ x, x ∉ range dQ → ∀ g : C(Fin (n + 1) → ℝ, MQ), g 0 = x → MapsTo g {0}ᶜ {x}ᶜ →
        ∀ (f : C(NNReal × (Fin (n + 1) → ℝ), W)) (hf : IsOpenEmbedding f),
        (∀ u, f (0, u) = upper (g u)) → (∀ t u, f (t, u) ∈ A → t = 0) →
        ∀ (hp : f (1 / 4, 0) ∉ A) (k : ℤ),
        ManifoldCollar.pushedClass (W := TopCat.of W) (n + 1) (f (1 / 4, 0)) hp
            (o ⟨f (1 / 4, 0), hp⟩) =
          k • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 2) → ℝ)) ({f (1 / 4, 0)}ᶜ : Set W)
            (halfCoordinates f) (halfCoordinates_mapsTo f hf.injective)).homologyMap (n + 2)
              (localStandardClass (n + 2)) →
        a - k • germChain g ∈ pointBoundaries x n) ∧
      ∀ x, x ∉ range dP → ∀ g : C(Fin (n + 1) → ℝ, MP), g 0 = x → MapsTo g {0}ᶜ {x}ᶜ →
        ∀ (f : C(NNReal × (Fin (n + 1) → ℝ), W)) (hf : IsOpenEmbedding f),
        (∀ u, f (0, u) = lower (g u)) → (∀ t u, f (t, u) ∈ A → t = 0) →
        ∀ (hp : f (1 / 4, 0) ∉ A) (k : ℤ),
        ManifoldCollar.pushedClass (W := TopCat.of W) (n + 1) (f (1 / 4, 0)) hp
            (o ⟨f (1 / 4, 0), hp⟩) =
          k • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 2) → ℝ)) ({f (1 / 4, 0)}ᶜ : Set W)
            (halfCoordinates f) (halfCoordinates_mapsTo f hf.injective)).homologyMap (n + 2)
              (localStandardClass (n + 2)) →
        b - (-k) • germChain g ∈ pointBoundaries x n := by
  obtain ⟨D, hD⟩ := K.exists_collaredFundamentalCycle_of_compatible hA (n + 1) o ho hgen
  have hmL : ∀ x, lower x ∈ A := fun x => by
    rw [hAdef]
    exact Or.inl (Or.inl ⟨x, rfl⟩)
  have hmS : ∀ p, side p ∈ A := fun p => by
    rw [hAdef]
    exact Or.inl (Or.inr ⟨p, rfl⟩)
  have hmU : ∀ x, upper x ∈ A := fun x => by
    rw [hAdef]
    exact Or.inr ⟨x, rfl⟩
  let iL : C(MP, A) := ⟨fun x => ⟨lower x, hmL x⟩, lower.continuous.subtype_mk _⟩
  let iU : C(MQ, A) := ⟨fun x => ⟨upper x, hmU x⟩, upper.continuous.subtype_mk _⟩
  let iS : C(B × I, A) := ⟨fun p => ⟨side p, hmS p⟩, side.continuous.subtype_mk _⟩
  have hiL : Injective iL := fun x y h => hlower (congrArg Subtype.val h)
  have hiU : Injective iU := fun x y h => hupper (congrArg Subtype.val h)
  have hiS : Injective iS := fun x y h => hside (congrArg Subtype.val h)
  have hcases : ∀ p : A, p ∈ range iL ∨ p ∈ range iS ∨ p ∈ range iU := by
    rintro ⟨p, hp⟩
    rw [hAdef] at hp
    rcases hp with (⟨x, hx⟩ | ⟨x, hx⟩) | ⟨x, hx⟩
    · exact Or.inl ⟨x, Subtype.ext hx⟩
    · exact Or.inr (Or.inl ⟨x, Subtype.ext hx⟩)
    · exact Or.inr (Or.inr ⟨x, Subtype.ext hx⟩)
  set low : Set I := {t | (t : ℝ) ≤ 1 / 3} with hlow
  set midQ : Set I := {t | 1 / 3 ≤ (t : ℝ)} with hmidQ
  set high : Set I := {t | 2 / 3 ≤ (t : ℝ)} with hhigh
  set midP : Set I := {t | (t : ℝ) ≤ 2 / 3} with hmidP
  have hlowc : IsClosed low := isClosed_le continuous_subtype_val continuous_const
  have hhighc : IsClosed high := isClosed_le continuous_const continuous_subtype_val
  set VQ : Set A := (range iL ∪ iS '' (univ ×ˢ low))ᶜ with hVQdef
  set VP : Set A := (range iU ∪ iS '' (univ ×ˢ high))ᶜ with hVPdef
  have hVQ : IsOpen VQ := ((isCompact_range iL.continuous).union
    ((isCompact_univ.prod hlowc.isCompact).image iS.continuous)).isClosed.isOpen_compl
  have hVP : IsOpen VP := ((isCompact_range iU.continuous).union
    ((isCompact_univ.prod hhighc.isCompact).image iS.continuous)).isClosed.isOpen_compl
  have hUL : ∀ x y, iU x ≠ iL y := fun x y h =>
    Set.disjoint_left.1 hdisj ⟨y, rfl⟩ ⟨x, congrArg Subtype.val h⟩
  have hSL : ∀ p y, iS p = iL y → p.2 = 0 := fun p y h =>
    hsl p ⟨y, (congrArg Subtype.val h).symm⟩
  have hSU : ∀ p y, iS p = iU y → p.2 = 1 := fun p y h =>
    hsu p ⟨y, (congrArg Subtype.val h).symm⟩
  have h0low : (0 : I) ∈ low := by
    change ((0 : I) : ℝ) ≤ 1 / 3
    rw [Set.Icc.coe_zero]
    norm_num
  have h1high : (1 : I) ∈ high := by
    change 2 / 3 ≤ ((1 : I) : ℝ)
    rw [Set.Icc.coe_one]
    norm_num
  have h1low : (1 : I) ∉ low := by
    change ¬((1 : I) : ℝ) ≤ 1 / 3
    rw [Set.Icc.coe_one]
    norm_num
  have h0high : (0 : I) ∉ high := by
    change ¬2 / 3 ≤ ((0 : I) : ℝ)
    rw [Set.Icc.coe_zero]
    norm_num
  have hUVQ : ∀ y, iU y ∈ VQ := by
    rintro y (⟨x, hx⟩ | ⟨p, ⟨-, hp⟩, hpy⟩)
    · exact hUL y x hx.symm
    · rw [hSU p y hpy] at hp
      exact h1low hp
  have hLVP : ∀ y, iL y ∈ VP := by
    rintro y (⟨x, hx⟩ | ⟨p, ⟨-, hp⟩, hpy⟩)
    · exact hUL x y hx
    · rw [hSL p y hpy] at hp
      exact h0high hp
  have hcov : VQ ∪ VP = univ := by
    refine eq_univ_of_forall fun p => ?_
    rcases hcases p with ⟨y, rfl⟩ | ⟨q, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inr (hLVP y)
    · rcases le_or_gt (q.2 : ℝ) (1 / 3) with h | h
      · refine Or.inr ?_
        rintro (⟨x, hx⟩ | ⟨q', ⟨-, hq'⟩, hqq⟩)
        · have e := hSU q x hx.symm
          rw [e, Set.Icc.coe_one] at h
          norm_num at h
        · rw [hiS hqq] at hq'
          exact absurd (le_trans (show 2 / 3 ≤ (q.2 : ℝ) from hq') h) (by norm_num)
      · refine Or.inl ?_
        rintro (⟨x, hx⟩ | ⟨q', ⟨-, hq'⟩, hqq⟩)
        · have e := hSL q x hx.symm
          rw [e, Set.Icc.coe_zero] at h
          norm_num at h
        · rw [hiS hqq] at hq'
          exact not_le.2 h hq'
    · exact Or.inl (hUVQ y)
  have hmidQc : IsClosed midQ := isClosed_le continuous_const continuous_subtype_val
  have hmidPc : IsClosed midP := isClosed_le continuous_subtype_val continuous_const
  obtain ⟨rQ₀, hrQU, hrQS⟩ := exists_endRetraction iU iS dQ 1 midQ hmidQc hiU hiS
    (fun b => Subtype.ext (hside1 b)) (fun p ⟨y, hy⟩ => hSU p y hy.symm)
  obtain ⟨rP₀, hrPL, hrPS⟩ := exists_endRetraction iL iS dP 0 midP hmidPc hiL hiS
    (fun b => Subtype.ext (hside0 b)) (fun p ⟨y, hy⟩ => hSL p y hy.symm)
  have hZQ : VQ ⊆ range iU ∪ iS '' (univ ×ˢ midQ) := by
    intro p hp
    rcases hcases p with h | ⟨q, rfl⟩ | h
    · exact absurd (Or.inl h) hp
    · refine Or.inr ⟨q, ⟨mem_univ _, ?_⟩, rfl⟩
      by_contra hq
      exact hp (Or.inr ⟨q, ⟨mem_univ _, show (q.2 : ℝ) ≤ 1 / 3 from
        le_of_lt (not_le.1 (show ¬1 / 3 ≤ (q.2 : ℝ) from hq))⟩, rfl⟩)
    · exact Or.inl h
  have hZP : VP ⊆ range iL ∪ iS '' (univ ×ˢ midP) := by
    intro p hp
    rcases hcases p with h | ⟨q, rfl⟩ | h
    · exact Or.inl h
    · refine Or.inr ⟨q, ⟨mem_univ _, ?_⟩, rfl⟩
      by_contra hq
      exact hp (Or.inr ⟨q, ⟨mem_univ _, show 2 / 3 ≤ (q.2 : ℝ) from
        le_of_lt (not_le.1 (show ¬(q.2 : ℝ) ≤ 2 / 3 from hq))⟩, rfl⟩)
    · exact absurd (Or.inl h) hp
  let rQ : C(VQ, MQ) := rQ₀.comp (ContinuousMap.inclusion hZQ)
  let rP : C(VP, MP) := rP₀.comp (ContinuousMap.inclusion hZP)
  have hVQcases : ∀ p : VQ, (∃ y, (p : A) = iU y ∧ rQ p = y) ∨
      ∃ q : B × I, (p : A) = iS q ∧ q.2 ∈ midQ ∧ rQ p = dQ q.1 := by
    rintro ⟨p, hp⟩
    rcases hcases p with h | ⟨q, rfl⟩ | ⟨y, rfl⟩
    · exact absurd (Or.inl h) hp
    · have hq : q.2 ∈ midQ := by
        by_contra hq
        exact hp (Or.inr ⟨q, ⟨mem_univ _, show (q.2 : ℝ) ≤ 1 / 3 from
          le_of_lt (not_le.1 (show ¬1 / 3 ≤ (q.2 : ℝ) from hq))⟩, rfl⟩)
      exact Or.inr ⟨q, rfl, hq, hrQS q (hZQ hp) hq⟩
    · exact Or.inl ⟨y, rfl, hrQU y (hZQ hp)⟩
  have hVPcases : ∀ p : VP, (∃ y, (p : A) = iL y ∧ rP p = y) ∨
      ∃ q : B × I, (p : A) = iS q ∧ q.2 ∈ midP ∧ rP p = dP q.1 := by
    rintro ⟨p, hp⟩
    rcases hcases p with ⟨y, rfl⟩ | ⟨q, rfl⟩ | h
    · exact Or.inl ⟨y, rfl, hrPL y (hZP hp)⟩
    · have hq : q.2 ∈ midP := by
        by_contra hq
        exact hp (Or.inr ⟨q, ⟨mem_univ _, show 2 / 3 ≤ (q.2 : ℝ) from
          le_of_lt (not_le.1 (show ¬(q.2 : ℝ) ≤ 2 / 3 from hq))⟩, rfl⟩)
      exact Or.inr ⟨q, rfl, hq, hrPS q (hZP hp) hq⟩
    · exact absurd (Or.inl h) hp
  have hu : boundary ℤ n D.edge = 0 := by
    apply injective_push ℤ (inclusion A) Subtype.val_injective n
    rw [map_zero, push_boundary, ← D.edge_eq]
    exact (singularComplex ℤ W).d_sq n D.chain
  obtain ⟨j, hj⟩ := eventually_iterate_two ℤ (n := n + 1) (c := D.edge) hVQ hVP
    (by rw [hcov]; exact mem_supportedIn_univ _)
  obtain ⟨α, hα, β, hβ, hαβ⟩ := Submodule.mem_sup.1 hj
  have hsub : D.edge - (α + β) ∈ LinearMap.range (boundary ℤ (n + 1)) := by
    have hrel : (supportedComplex ℤ (∅ : Set A)).projection.f (n + 1) D.edge ∈
        (Relative.complex ℤ (∅ : Set A)).cycles (n + 1) := by
      refine (supportedComplex ℤ (∅ : Set A)).projection_mem_cycles.2 ?_
      change boundary ℤ n D.edge ∈ supportedIn ℤ (∅ : Set A) n
      rw [hu]
      exact zero_mem _
    have h := iterate_homotopic ℤ j hrel
    rwa [supportedIn_empty_eq_bot, sup_bot_eq, ← hαβ] at h
  have hmap : ∀ V : Set A, (supportedIn ℤ (univ : Set V) (n + 1)).map
      (push ℤ (inclusion V) (n + 1)) = supportedIn ℤ V (n + 1) := by
    intro V
    rw [map_supportedIn ℤ (inclusion V) IsInducing.subtypeVal, image_univ]
    exact congrArg (fun S => supportedIn ℤ S (n + 1)) Subtype.range_coe
  obtain ⟨a', -, ha'⟩ : α ∈ (supportedIn ℤ (univ : Set VQ) (n + 1)).map
      (push ℤ (inclusion VQ) (n + 1)) := by
    rw [hmap]
    exact hα
  obtain ⟨b', -, hb'⟩ : β ∈ (supportedIn ℤ (univ : Set VP) (n + 1)).map
      (push ℤ (inclusion VP) (n + 1)) := by
    rw [hmap]
    exact hβ
  have hαβ0 : boundary ℤ n α + boundary ℤ n β = 0 := by
    have h : boundary ℤ n (α + β) = 0 := by
      rw [hαβ, ← iterate_boundary, hu, map_zero]
    rwa [map_add] at h
  have hbd : ∀ (V V' : Set A) (c : Chains ℤ V (n + 1)) (c' : Chains ℤ A (n + 1)),
      c' ∈ supportedIn ℤ V' (n + 1) →
      boundary ℤ n (push ℤ (inclusion V) (n + 1) c) + boundary ℤ n c' = 0 →
      boundary ℤ n c ∈ supportedIn ℤ (inclusion V ⁻¹' V') n := by
    intro V V' c c' hc' h
    refine supportedIn_preimage ℤ (inclusion V) IsEmbedding.subtypeVal _ ?_
    rw [push_boundary, eq_neg_of_add_eq_zero_left h]
    exact neg_mem ((supportedComplex ℤ V').d_mem hc')
  have hcs : collarSign (n + 1) * collarSign (n + 1) = 1 := by
    rcases Int.isUnit_iff.1 (isUnit_collarSign (n + 1)) with h | h <;> rw [h] <;> rfl
  have hloc : ∀ (i : C(Fin (n + 1) → ℝ, A))
      (f : C(NNReal × (Fin (n + 1) → ℝ), W)) (hf : IsOpenEmbedding f),
      (∀ u, (i u).1 = f (0, u)) → (∀ t u, f (t, u) ∈ A → t = 0) →
      ∀ (hp : f (1 / 4, 0) ∉ A) (k : ℤ),
      ManifoldCollar.pushedClass (W := TopCat.of W) (n + 1) (f (1 / 4, 0)) hp
          (o ⟨f (1 / 4, 0), hp⟩) =
        k • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 2) → ℝ)) ({f (1 / 4, 0)}ᶜ : Set W)
          (halfCoordinates f) (halfCoordinates_mapsTo f hf.injective)).homologyMap (n + 2)
            (localStandardClass (n + 2)) →
      D.edge - (k * collarSign (n + 1)) • germChain i ∈ pointBoundaries (i 0) n := by
    intro i f hf hi hfA hp k hk
    exact edge_sub_germ_mem D f hf i hi hfA k
      (ManifoldCollar.integralRelativeChainClass_cycle (W := TopCat.of W) D.chain D.edge
        D.edge_eq _ hp) ((hD _ hp).trans hk)
  refine ⟨collarSign (n + 1) • push ℤ rQ (n + 1) a',
    -(collarSign (n + 1) • push ℤ rP (n + 1) b'), ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_zsmul, ← push_boundary]
    refine Submodule.smul_mem _ _ (push_supportedIn ℤ rQ (A := inclusion VQ ⁻¹' VP)
      (fun p hp => ?_) _ (hbd VQ VP a' β hβ (by rw [ha']; exact hαβ0)))
    rcases hVQcases p with ⟨y, hy, -⟩ | ⟨q, -, -, hr⟩
    · exact absurd (Or.inl ⟨y, hy.symm⟩) hp
    · exact ⟨q.1, hr.symm⟩
  · rw [map_neg, map_zsmul, ← push_boundary]
    refine neg_mem (Submodule.smul_mem _ _ (push_supportedIn ℤ rP (A := inclusion VP ⁻¹' VQ)
      (fun p hp => ?_) _ (hbd VP VQ b' α hα (by rw [hb', add_comm]; exact hαβ0))))
    rcases hVPcases p with ⟨y, hy, -⟩ | ⟨q, -, -, hr⟩
    · exact absurd (Or.inl ⟨y, hy.symm⟩) hp
    · exact ⟨q.1, hr.symm⟩
  · intro Y _ G P Q hGl hGu hGs
    let GA : C(A, Y) := G.comp (inclusion A)
    have hQ : Q.comp rQ = GA.comp (inclusion VQ) := by
      refine ContinuousMap.ext fun p => ?_
      change Q (rQ p) = G (p : A).1
      rcases hVQcases p with ⟨y, hy, hr⟩ | ⟨q, hq, -, hr⟩
      · rw [hr, hy]
        exact (hGu y).symm
      · rw [hr, hq]
        change Q (dQ q.1) = G (side q)
        rw [← hGu, ← hside1, hGs]
        exact (hGs q.1 q.2).symm
    have hP : P.comp rP = GA.comp (inclusion VP) := by
      refine ContinuousMap.ext fun p => ?_
      change P (rP p) = G (p : A).1
      rcases hVPcases p with ⟨y, hy, hr⟩ | ⟨q, hq, -, hr⟩
      · rw [hr, hy]
        exact (hGl y).symm
      · rw [hr, hq]
        exact (hGs q.1 q.2).symm
    have e : push ℤ Q (n + 1) (collarSign (n + 1) • push ℤ rQ (n + 1) a') -
        push ℤ P (n + 1) (-(collarSign (n + 1) • push ℤ rP (n + 1) b')) =
        collarSign (n + 1) • push ℤ GA (n + 1) (α + β) := by
      have h1 : push ℤ Q (n + 1) (push ℤ rQ (n + 1) a') = push ℤ GA (n + 1) α := by
        rw [push_comp, hQ]
        exact (push_comp ℤ (inclusion VQ) GA (n + 1) a').symm.trans (congrArg _ ha')
      have h2 : push ℤ P (n + 1) (push ℤ rP (n + 1) b') = push ℤ GA (n + 1) β := by
        rw [push_comp, hP]
        exact (push_comp ℤ (inclusion VP) GA (n + 1) b').symm.trans (congrArg _ hb')
      rw [map_neg, map_zsmul, map_zsmul, sub_neg_eq_add, ← smul_add, h1, h2, ← map_add]
    rw [e]
    refine Submodule.smul_mem _ _ ?_
    have he : push ℤ GA (n + 1) D.edge ∈ LinearMap.range (boundary ℤ (n + 1)) := by
      refine ⟨push ℤ G (n + 2) D.chain, ?_⟩
      rw [← push_boundary]
      change push ℤ G (n + 1) (boundary ℤ (n + 1) D.chain) = _
      rw [D.edge_eq, push_comp]
    have hd : push ℤ GA (n + 1) (D.edge - (α + β)) ∈ LinearMap.range (boundary ℤ (n + 1)) := by
      obtain ⟨w, hw⟩ := hsub
      exact ⟨push ℤ GA (n + 2) w, by rw [← push_boundary, hw]⟩
    have h := sub_mem he hd
    rwa [map_sub, sub_sub_cancel] at h
  · intro x hx g hg0 _ f hf hfu hfA hp k hk
    have h := hloc (iU.comp g) f hf (fun u => (hfu u).symm) hfA hp k hk
    have hgx : (iU.comp g) 0 = iU x := by
      change iU (g 0) = iU x
      rw [hg0]
    rw [hgx] at h
    have h' := push_retraction_sub_germ_mem iU VQ hVQ hUVQ rQ
      (fun y => hrQU y (hZQ (hUVQ y))) x (fun p hr => by
        rcases hVQcases p with ⟨y, hy, hr'⟩ | ⟨q, -, -, hr'⟩
        · rw [hy, ← hr', hr]
        · exact absurd ⟨q.1, hr'.symm.trans hr⟩ hx) g a' β D.edge
      (supportedComplex_mono (show VP ⊆ ({iU x}ᶜ : Set A) from fun p hp (e : p = iU x) =>
        hp (Or.inl ⟨x, e.symm⟩)) _ hβ) (by rw [ha']; exact hsub) _ h
    have e : collarSign (n + 1) • push ℤ rQ (n + 1) a' - k • germChain g =
        collarSign (n + 1) •
          (push ℤ rQ (n + 1) a' - (k * collarSign (n + 1)) • germChain g) := by
      rw [smul_sub, smul_smul, mul_comm k, ← mul_assoc, hcs, one_mul]
    rw [e]
    exact Submodule.smul_mem _ _ h'
  · intro x hx g hg0 _ f hf hfl hfA hp k hk
    have h := hloc (iL.comp g) f hf (fun u => (hfl u).symm) hfA hp k hk
    have hgx : (iL.comp g) 0 = iL x := by
      change iL (g 0) = iL x
      rw [hg0]
    rw [hgx] at h
    have h' := push_retraction_sub_germ_mem iL VP hVP hLVP rP
      (fun y => hrPL y (hZP (hLVP y))) x (fun p hr => by
        rcases hVPcases p with ⟨y, hy, hr'⟩ | ⟨q, -, -, hr'⟩
        · rw [hy, ← hr', hr]
        · exact absurd ⟨q.1, hr'.symm.trans hr⟩ hx) g b' α D.edge
      (supportedComplex_mono (show VQ ⊆ ({iL x}ᶜ : Set A) from fun p hp (e : p = iL x) =>
        hp (Or.inl ⟨x, e.symm⟩)) _ hα) (by rw [hb', add_comm β α]; exact hsub) _ h
    have e : -(collarSign (n + 1) • push ℤ rP (n + 1) b') - (-k) • germChain g =
        -(collarSign (n + 1) •
          (push ℤ rP (n + 1) b' - (k * collarSign (n + 1)) • germChain g)) := by
      rw [smul_sub, smul_smul, mul_comm k, ← mul_assoc, hcs, one_mul, neg_smul]
      abel
    rw [e]
    exact neg_mem (Submodule.smul_mem _ _ h')

end Novikov.WallSurgery.Odd
