module

public import Novikov.WallSurgery.Odd.SurgeryVanishing
public import Novikov.WallSurgery.Even.ChainLift
public import Novikov.WallSurgery.Odd.MultiSurgery
public import Novikov.WallSurgery.Odd.SurgeryHomology
public import Novikov.WallSurgery.Odd.SurgeryCover
public import Novikov.WallSurgery.Odd.TrivialTube
public import Novikov.WallSurgery.Odd.Transfer
public import Novikov.WallSurgery.Odd.TubeSheets
public import Novikov.WallSurgery.Even.HomotopyEquivalence
public import Novikov.Fibering.Whitehead.Connected

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair sphereClass
  deckAction IsCapDuality kernel_vanishing_of_duality chainInjective_of_injective
  injective_of_injective_relative cohomologyPullback cocyclePullback coneModule coneBoundary
  coneBoundary_boundary chainCycles chainCycles_le_range_of_degree chainPush chainBoundary
  cocycle_coboundary_of_exact_below toEquivariant EquivariantChains underlyingCochain
  underlyingCochain_equivariant equivariantCochainMap projective_equivariantChains
  cohomologyPullback_class homologyMap_cap_absolute injective_and_surjective_of_section
  isCapDuality_of_isFundamentalChain ChainSurjective ChainInjective boundaryMap
  quasiIso_boundaryMap_of_homotopyEquiv surjective_homology_of_chainSurjective
  injective_homology_of_chainInjective exists_homotopyEquiv_of_simplyConnected_cover
  simplyConnectedSpace_cover nonempty_of_isConnectedMap)
open Novikov.SmoothCobordism (HandleSphere SurgeryTube openUnitBall)
open Novikov.HomotopySphere.OddSurgery (Ambient unitDisc tubeCore surjective_of_subsingleton_pair)

universe u v

section Family

variable {π : Type} [Group π] [TopologicalSpace π] [DiscreteTopology π] {ι : Type} [Finite ι]
  [TopologicalSpace ι] [DiscreteTopology ι] {S : Type} [TopologicalSpace S] [CompactSpace S]
  {c : ℕ} {E E' : Type u} [TopologicalSpace E] [T2Space E] [TopologicalSpace E']
  [MulAction π E'] [ContinuousConstSMul π E'] {p : C(E', E)}
  (T : ι → S × Ambient c → E) (lam : ι → C(S × Ambient c, E'))

def familyTube : C(((π × ι) × S) × Ambient c, E') :=
  ⟨fun q => q.1.1.1 • lam q.1.1.2 (q.1.2, q.2), by
    have : ContinuousSMul π E' :=
      ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⟩
    have h : Continuous fun q : ((π × ι) × S) × Ambient c => lam q.1.1.2 (q.1.2, q.2) := by
      have h' : Continuous fun q : ι × (S × Ambient c) => lam q.1 q.2 :=
        continuous_prod_of_discrete_left.2 fun i => (lam i).continuous
      exact h'.comp (((continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact (continuous_fst.comp (continuous_fst.comp continuous_fst)).smul h⟩

omit [Finite ι] [CompactSpace S] [T2Space E] in
theorem isOpenEmbedding_familyTube (hp : IsQuotientCoveringMap p π)
    (hT : ∀ i, IsOpenEmbedding (T i)) (hd : Pairwise fun i j => Disjoint (range (T i))
      (range (T j))) (hlam : ∀ i q, p (lam i q) = T i q) :
    IsOpenEmbedding (familyTube (π := π) lam) := by
  have hsm : ∀ (g : π) x, p (g • x) = p x := fun g x =>
    hp.apply_eq_iff_mem_orbit.2 (MulAction.mem_orbit x g)
  have hopen : ∀ (g : π) (i : ι), IsOpenMap fun q => g • lam i q := by
    intro g i
    have h : IsLocalHomeomorph (p ∘ fun q => g • lam i q) := by
      have e : (p ∘ fun q => g • lam i q) = T i := funext fun q => (hsm _ _).trans (hlam i q)
      rw [e]
      exact (hT i).isLocalHomeomorph
    exact (IsLocalHomeomorph.of_comp h hp.isCoveringMap.isLocalHomeomorph
      ((lam i).continuous.const_smul g)).isOpenMap
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (familyTube lam).continuous ?_ ?_
  · rintro ⟨⟨⟨g, i⟩, s⟩, v⟩ ⟨⟨⟨g', j⟩, s'⟩, v'⟩ h
    change g • lam i (s, v) = g' • lam j (s', v') at h
    have hb := congrArg p h
    rw [hsm, hsm, hlam, hlam] at hb
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) (mem_range_self (s, v)) ⟨(s', v'), hb.symm⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((hT i).injective hb)
    have hg : (g'⁻¹ * g) • lam i (s, v) = lam i (s, v) := by
      rw [mul_smul, h, inv_smul_smul]
    have h1 := Novikov.WallSurgery.Even.eq_one_of_smul_eq hp hg
    obtain rfl : g' = g := inv_mul_eq_one.1 h1
    rfl
  · intro W hW
    have e : familyTube lam '' W = ⋃ a : π × ι, (fun q : S × Ambient c => a.1 • lam a.2 q) ''
        ((fun q : S × Ambient c => (((a, q.1), q.2) : ((π × ι) × S) × Ambient c)) ⁻¹' W) := by
      ext y
      simp only [mem_image, mem_iUnion, mem_preimage, Prod.exists]
      constructor
      · rintro ⟨g, i, s, v, hq, rfl⟩
        exact ⟨g, i, s, v, hq, rfl⟩
      · rintro ⟨g, i, s, v, hq, rfl⟩
        exact ⟨g, i, s, v, hq, rfl⟩
    rw [e]
    exact isOpen_iUnion fun a => hopen a.1 a.2 _
      (hW.preimage ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))

omit [TopologicalSpace π] [DiscreteTopology π] [TopologicalSpace ι] [DiscreteTopology ι]
  [ContinuousConstSMul π E'] in
theorem isOpen_compl_familyCores (hT : ∀ i, Continuous (T i)) :
    IsOpen (p ⁻¹' (⋃ i, range fun s => T i (s, 0)))ᶜ :=
  ((isClosed_iUnion_of_finite fun i => (isCompact_range
    ((hT i).comp (continuous_id.prodMk continuous_const))).isClosed).preimage p.continuous
      ).isOpen_compl

omit [Finite ι] [TopologicalSpace π] [DiscreteTopology π] [TopologicalSpace ι]
  [DiscreteTopology ι] [CompactSpace S] [T2Space E] [ContinuousConstSMul π E'] in
theorem range_familyTube_union (hp : IsQuotientCoveringMap p π)
    (hlam : ∀ i q, p (lam i q) = T i q) :
    range (fun q : ((π × ι) × S) × Ambient c => q.1.1.1 • lam q.1.1.2 (q.1.2, q.2)) ∪
      (p ⁻¹' (⋃ i, range fun s => T i (s, 0)))ᶜ = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ p ⁻¹' (⋃ i, range fun s => T i (s, 0))
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hx
    have h : p x = p (lam i (s, 0)) := by rw [hlam]; exact hs.symm
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 h
    exact Or.inl ⟨(((g, i), s), 0), hg⟩
  · exact Or.inr hx

omit [Finite ι] [TopologicalSpace π] [DiscreteTopology π] [TopologicalSpace ι]
  [DiscreteTopology ι] [CompactSpace S] [T2Space E] [ContinuousConstSMul π E'] in
theorem preimage_compl_familyCores (hp : IsQuotientCoveringMap p π)
    (hT : ∀ i, Injective (T i)) (hd : Pairwise fun i j => Disjoint (range (T i)) (range (T j)))
    (hlam : ∀ i q, p (lam i q) = T i q) :
    (fun q : ((π × ι) × S) × Ambient c => q.1.1.1 • lam q.1.1.2 (q.1.2, q.2)) ⁻¹'
      (p ⁻¹' (⋃ i, range fun s => T i (s, 0)))ᶜ = {q | q.2 ≠ 0} := by
  have hsm : ∀ (g : π) x, p (g • x) = p x := fun g x =>
    hp.apply_eq_iff_mem_orbit.2 (MulAction.mem_orbit x g)
  ext ⟨⟨⟨g, i⟩, s⟩, v⟩
  change p (g • lam i (s, v)) ∉ (⋃ i, range fun s => T i (s, 0)) ↔ v ≠ 0
  rw [hsm, hlam]
  refine not_congr ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, s, by rw [h]⟩⟩
  obtain ⟨j, s', hs⟩ := mem_iUnion.1 h
  obtain rfl : j = i := by
    by_contra hij
    exact disjoint_left.1 (hd hij) ⟨(s', 0), hs⟩ (mem_range_self _)
  exact (congrArg Prod.snd (hT j hs)).symm

end Family

section Helpers

theorem bijective_homology_homeomorph {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    (e : X ≃ₜ Z) (n : ℕ) : Bijective (Homology.map ℤ (e : C(X, Z)) n) := by
  refine Homology.quasiIso_of_homotopy_inverse ℤ (e : C(X, Z)) (e.symm : C(Z, X)) ?_ ?_ n
  · rw [show (e.symm : C(Z, X)).comp (e : C(X, Z)) = ContinuousMap.id _ from
      ContinuousMap.ext e.symm_apply_apply]
  · rw [show (e : C(X, Z)).comp (e.symm : C(Z, X)) = ContinuousMap.id _ from
      ContinuousMap.ext e.apply_symm_apply]

theorem sphereImage_eq_of_homotopic {Z : Type*} [TopologicalSpace Z] {k : ℕ}
    {g g' : C(HandleSphere (k + 1), Z)} (h : g.Homotopic g') :
    sphereImage g = sphereImage g' := by
  change Homology.map ℤ g k (sphereClass k) = Homology.map ℤ g' k (sphereClass k)
  rw [Homology.map_eq_of_homotopic ℤ h]

theorem map_combination_of_equivariant {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v}
    [TopologicalSpace Y] {U : UniversalCover π Y} {M M' : Type u} [TopologicalSpace M]
    [TopologicalSpace M'] {φ : C(M, Y)} {φ' : C(M', Y)} {k : ℕ} {τ : Type*} [Fintype τ]
    (h : C(Cover U φ', Cover U φ)) (heq : ∀ (g : π) x, h (g • x) = g • h x)
    (a : τ → Homology ℤ (Cover U φ') k) (c : τ → OrientedGroupRing w) :
    Homology.map ℤ h k (combination a c) = combination (fun i => Homology.map ℤ h k (a i)) c := by
  rw [combination_apply, combination_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_op_smul_of_equivariant h heq _ _

theorem exists_lift_handleTube {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y]
    (U : UniversalCover π Y) {M : Type u} [TopologicalSpace M] (φ : C(M, Y)) {k : ℕ} (hk : 2 ≤ k)
    (G : C(HandleSphere (k + 1) × Ambient (k + 1), M)) :
    ∃ lam : C(HandleSphere (k + 1) × Ambient (k + 1), Cover U φ), ∀ q, (lam q).1.1 = G q := by
  have : PathConnectedSpace (HandleSphere (k + 1)) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < k + 1)) 0 zero_le_one)
  have : SimplyConnectedSpace (HandleSphere (k + 1)) :=
    Novikov.SmoothCobordism.Slide.simplyConnectedSpace_sphere
      (by rw [finrank_euclideanSpace_fin]; omega)
  have : SimplyConnectedSpace (HandleSphere (k + 1) × Ambient (k + 1)) :=
    Novikov.SmoothCobordism.LevelGroup.simplyConnectedSpace_prod
  have : LocallyPathConnectedSpace (HandleSphere (k + 1)) := by
    have : Fact (Module.finrank ℝ (Ambient (k + 1)) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin k)) _
  have cov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  obtain ⟨s₀⟩ : Nonempty (HandleSphere (k + 1) × Ambient (k + 1)) := inferInstance
  obtain ⟨e, he⟩ := U.isQuotientCoveringMap.surjective (φ (G s₀))
  obtain ⟨l, ⟨-, hl⟩, -⟩ := cov.existsUnique_continuousMap_lifts (φ.comp G) s₀ e he
  have hmem : ∀ q, φ (G q) = U.proj (l q) := fun q => (congrFun hl q).symm
  exact ⟨⟨fun q => ⟨(G q, l q), hmem q⟩, (G.continuous.prodMk l.continuous).subtype_mk _⟩,
    fun _ => rfl⟩

theorem isOpenEmbedding_discTube {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    {S : Type} [TopologicalSpace S] {c : ℕ} {E : Type u} [TopologicalSpace E]
    (T : ι → S × Ambient c → E) (hT : ∀ i, IsOpenEmbedding (T i))
    (hd : Pairwise fun i j => Disjoint (range (T i)) (range (T j))) :
    IsOpenEmbedding fun q : (ι × S) × unitDisc c => T q.1.1 (q.1.2, q.2.1) := by
  have hval : IsOpenEmbedding fun q : S × unitDisc c => ((q.1, q.2.1) : S × Ambient c) :=
    IsOpenEmbedding.id.prodMap isOpen_ball.isOpenEmbedding_subtypeVal
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · have h : Continuous fun q : ι × (S × unitDisc c) => T q.1 (q.2.1, q.2.2.1) :=
      continuous_prod_of_discrete_left.2 fun i => ((hT i).comp hval).continuous
    exact h.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  · rintro ⟨⟨i, s⟩, v⟩ ⟨⟨j, s'⟩, v'⟩ h
    change T i (s, v.1) = T j (s', v'.1) at h
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) (mem_range_self (s, v.1)) ⟨(s', v'.1), h.symm⟩
    obtain ⟨rfl, hv⟩ := Prod.ext_iff.1 ((hT i).injective h)
    obtain rfl : v = v' := Subtype.ext hv
    rfl
  · intro W hW
    have e : (fun q : (ι × S) × unitDisc c => T q.1.1 (q.1.2, q.2.1)) '' W =
        ⋃ i, (fun q : S × unitDisc c => T i (q.1, q.2.1)) ''
          ((fun q : S × unitDisc c => (((i, q.1), q.2) : (ι × S) × unitDisc c)) ⁻¹' W) := by
      ext y
      simp only [mem_image, mem_iUnion, mem_preimage, Prod.exists]
    rw [e]
    exact isOpen_iUnion fun i => ((hT i).comp hval).isOpenMap _
      (hW.preimage ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))

end Helpers

section Result

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]
  [DecidableEq ι]

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

theorem exists_homotopyEquiv_of_tube_surgery (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f)
    (hs : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f)))
    (h : ∀ x : ι → Λ, ∃ y ∈ hf.relations, y ∘ Sum.inl = x) :
    ∃ Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z,
      NormalBordant P.toNormalMap Q.toNormalMap ∧
        ∃ e : ContinuousMap.HomotopyEquiv Q.manifold Y, ⇑e.toFun = Q.map := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hrefl : NormalBordant P.toNormalMap P.toNormalMap := by
    obtain ⟨g, hg, -, -⟩ := exists_adjoin_trivial_tubes hk hP hf 1
    have fr := hg.framed (Sum.inr 0)
    obtain ⟨β, hβ, hFβ⟩ := fr.framed
    let T : SurgeryTube P.manifold (k + 1) k :=
      { dim_eq := by omega
        toFun := fun p => (g (Sum.inr 0) p).1.1
        isSmoothOpenEmbedding := fr.isSmoothOpenEmbedding }
    have hI : InImmersionClass P.framing β T.toFun :=
      ⟨fr.isSmoothOpenEmbedding.isLocalDiffeomorph, β, β.homotopic_self, hβ, hFβ⟩
    obtain ⟨j, V', φ', F', B, s, c, -, G, -⟩ :=
      exists_surgery_of_inImmersionClass (k := 2 * k) P.toNormalMap β T hI
    have hb : NormalBordant P.toNormalMap ⟨V', φ', P.stab + j, F'⟩ := ⟨B, c, ⟨G⟩⟩
    exact hb.trans hb.symm
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let T : Fin (Fintype.card ι) → SurgeryTube P.manifold (k + 1) k := fun i =>
    { dim_eq := by omega
      toFun := fun p => (f (e i) p).1.1
      isSmoothOpenEmbedding := (hf.framed (e i)).isSmoothOpenEmbedding }
  obtain ⟨P', hb, old, new, hold, hnew, hdn, hcov, hiff, hhom⟩ :=
    exists_multiSurgery (n := 2 * k) P.toNormalMap hrefl T
      (fun i j hij => hf.disjoint (e.injective.ne hij)) fun i => (hf.framed (e i)).framed
  have hC : (coreUnion f)ᶜ = (⋃ i, (T i).core)ᶜ :=
    congrArg compl (e.surjective.iUnion_comp fun i => range fun a => (f i (a, 0)).1.1).symm
  let sc := Homeomorph.setCongr hC
  let old₀ : C(↥(coreUnion f)ᶜ, P'.manifold) := old.comp ⟨sc, sc.continuous⟩
  have hold₀ : IsOpenEmbedding old₀ := hold.comp sc.isOpenEmbedding
  have hhom₀ : (P'.map.comp old₀).Homotopic (offMap P.map (coreUnion f)) :=
    hhom.comp (ContinuousMap.Homotopic.refl ⟨sc, sc.continuous⟩)
  have hrange : range old₀ = range old := sc.surjective.range_comp old
  obtain ⟨η, hη1, hη2, hη3⟩ := exists_coverHomeomorph U (φ := offMap P.map (coreUnion f)) (ψ := P'.map)
    hold₀ hhom₀
  obtain ⟨dd, hdd⟩ := nonempty_degreeOneData_of_normalBordant P.toNormalMap P' hb P.degreeOne
    P.isFramingOrientation
  let Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z :=
    { toNormalMap := P', degreeOne := dd, isFramingOrientation := hdd }
  refine ⟨Q, hb, ?_⟩
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hbM := Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base U P.map
  have hbW := Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base U P'.map
  let Tm : ι → HandleSphere (k + 1) × Ambient (k + 1) → P.manifold := fun i p => (f i p).1.1
  have hTm : ∀ i, IsOpenEmbedding (Tm i) := fun i =>
    (hf.framed i).isSmoothOpenEmbedding.isOpenEmbedding
  have hdm : Pairwise fun i j => Disjoint (range (Tm i)) (range (Tm j)) := hf.disjoint
  let tM := familyTube (π := Multiplicative (Fin d → ℤ)) f
  have htM : IsOpenEmbedding tM :=
    isOpenEmbedding_familyTube Tm f hbM hTm hdm fun _ _ => rfl
  let Um : Set (Cover U P.map) := (Cover.base U P.map ⁻¹' coreUnion f)ᶜ
  have hUm : IsOpen Um := isOpen_compl_familyCores Tm fun i => (hTm i).continuous
  have hcm : range tM ∪ Um = univ := range_familyTube_union Tm f hbM fun _ _ => rfl
  have hpm : tM ⁻¹' Um = {q | q.2 ≠ 0} :=
    preimage_compl_familyCores Tm f hbM (fun i => (hTm i).injective) hdm fun _ _ => rfl
  have hjc : Continuous fun x : Cover U (offMap P.map (coreUnion f)) =>
      (⟨(x.1.1.1, x.1.2), x.2⟩ : Cover U P.map) :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  have hkc : Continuous fun y : Um =>
      (⟨(⟨y.1.1.1, y.2⟩, y.1.1.2), y.1.2⟩ : Cover U (offMap P.map (coreUnion f))) := by
    have h₁ : Continuous fun y : Um => Cover.base U P.map y.1 :=
      (Cover.base U P.map).continuous.comp continuous_subtype_val
    have h₂ : Continuous fun y : Um => Cover.map U P.map y.1 :=
      (Cover.map U P.map).continuous.comp continuous_subtype_val
    exact ((h₁.subtype_mk _).prodMk h₂).subtype_mk _
  let jh : Cover U (offMap P.map (coreUnion f)) ≃ₜ Um :=
    { toFun := fun x => ⟨⟨(x.1.1.1, x.1.2), x.2⟩, x.1.1.2⟩
      invFun := fun y => ⟨(⟨y.1.1.1, y.2⟩, y.1.1.2), y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := hjc.subtype_mk _
      continuous_invFun := hkc }
  let jmap : C(Cover U (offMap P.map (coreUnion f)), Cover U P.map) :=
    (Chains.inclusion Um).comp (jh : C(Cover U (offMap P.map (coreUnion f)), Um))
  have hpair : ∀ n < k + 1, Subsingleton
      ((Novikov.HomotopySphere.OddSurgery.pairComplex Um).Homology n) := fun n hn =>
    subsingleton_prodTube_pair htM hUm hcm hpm n hn
  have hjinj : ∀ n < k, Injective (Homology.map ℤ jmap n) := fun n hn => by
    have := hpair (n + 1) (by omega)
    change Injective (Homology.map ℤ
      ((Chains.inclusion Um).comp (jh : C(Cover U (offMap P.map (coreUnion f)), Um))) n)
    rw [Homology.map_comp]
    exact (injective_homology_inclusion_of_subsingleton_pair Um n).comp
      (bijective_homology_homeomorph jh n).1
  let ρ : Ambient (k + 1) ≃ₜ openUnitBall (k + 1) := Homeomorph.unitBall (E := Ambient (k + 1))
  have hρ0 : (ρ 0).1 = 0 := Homeomorph.coe_unitBall_apply_zero
  let βm : HandleSphere (k + 1) × Ambient (k + 1) ≃ₜ
      openUnitBall (k + 1) × HandleSphere (k + 1) :=
    (Homeomorph.prodComm _ _).trans (ρ.prodCongr (Homeomorph.refl _))
  let Tw : ι → HandleSphere (k + 1) × Ambient (k + 1) → P'.manifold := fun i p =>
    new (e.symm i) (βm p)
  have hTw : ∀ i, IsOpenEmbedding (Tw i) := fun i => (hnew _).comp βm.isOpenEmbedding
  have hdw : Pairwise fun i j => Disjoint (range (Tw i)) (range (Tw j)) := fun i j hij =>
    (hdn (e.symm.injective.ne hij)).mono (range_comp_subset_range _ _)
      (range_comp_subset_range _ _)
  choose lamW hlamW using fun i => exists_lift_handleTube U P'.map hk ⟨Tw i, (hTw i).continuous⟩
  have htW : IsOpenEmbedding (familyTube (π := Multiplicative (Fin d → ℤ)) lamW) :=
    isOpenEmbedding_familyTube Tw lamW hbW hTw hdw hlamW
  let Uw : Set (Cover U P'.map) := (Cover.base U P'.map ⁻¹' ⋃ i, range fun s => Tw i (s, 0))ᶜ
  have hUw : IsOpen Uw := isOpen_compl_familyCores Tw fun i => (hTw i).continuous
  have hcw : range (familyTube (π := Multiplicative (Fin d → ℤ)) lamW) ∪ Uw = univ :=
    range_familyTube_union Tw lamW hbW hlamW
  have hpw : familyTube (π := Multiplicative (Fin d → ℤ)) lamW ⁻¹' Uw = {q | q.2 ≠ 0} :=
    preimage_compl_familyCores Tw lamW hbW (fun i => (hTw i).injective) hdw hlamW
  have hcore : (⋃ i, range fun s => Tw i (s, 0))ᶜ = range old₀ := by
    rw [hrange]
    have hzero : ∀ (j : Fin (Fintype.card ι)) (x : openUnitBall (k + 1))
        (y : HandleSphere (k + 1)), (x : Ambient (k + 1)) = 0 →
        new j (x, y) ∈ ⋃ i, range fun s => Tw i (s, 0) := by
      intro j x y hx
      refine mem_iUnion.2 ⟨e j, y, ?_⟩
      change new (e.symm (e j)) (ρ 0, y) = new j (x, y)
      rw [e.symm_apply_apply, show ρ 0 = x from Subtype.ext (hρ0.trans hx.symm)]
    refine Subset.antisymm (fun q hq => ?_) ?_
    · have hc : q ∈ range old ∪ ⋃ i, range (new i) := hcov ▸ mem_univ q
      rcases hc with hc | hc
      · exact hc
      obtain ⟨j, ⟨x, y⟩, rfl⟩ := mem_iUnion.1 hc
      have hx : (x : Ambient (k + 1)) ≠ 0 := fun hx => hq (hzero j x y hx)
      have hn : ‖(x : Ambient (k + 1))‖ ≠ 0 := norm_ne_zero_iff.2 hx
      let dir : HandleSphere (k + 1) := ⟨‖(x : Ambient (k + 1))‖⁻¹ • (x : Ambient (k + 1)), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
      have hy : ‖(x : Ambient (k + 1))‖ • (y : Ambient (k + 1)) ≠ 0 :=
        smul_ne_zero hn (ne_zero_of_mem_unit_sphere y)
      have ha : (T j).toFun (dir, ‖(x : Ambient (k + 1))‖ • (y : Ambient (k + 1))) ∈
          (⋃ i, (T i).core)ᶜ := by
        intro hmem
        obtain ⟨i, s', hs'⟩ := mem_iUnion.1 hmem
        obtain rfl : i = j := by
          by_contra hij
          exact disjoint_left.1 (hf.disjoint (e.injective.ne hij)) ⟨(s', 0), hs'⟩
            (mem_range_self _)
        exact hy (congrArg Prod.snd ((T i).isSmoothOpenEmbedding.isOpenEmbedding.injective hs')).symm
      exact ⟨⟨_, ha⟩, (hiff ⟨_, ha⟩ j x y).2 ⟨hx, dir, (smul_inv_smul₀ hn _).symm, rfl⟩⟩
    · rintro _ ⟨a, rfl⟩ hmem
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hmem
      have h₁ := (hiff a (e.symm i) (ρ 0) s).1 hs.symm
      exact h₁.1 hρ0
  have hW : Cover.base U P'.map ⁻¹' range old₀ = Uw := by
    change _ = (Cover.base U P'.map ⁻¹' ⋃ i, range fun s => Tw i (s, 0))ᶜ
    rw [← preimage_compl, hcore]
  let ηh : Cover U (offMap P.map (coreUnion f)) ≃ₜ Uw := η.trans (Homeomorph.setCongr hW)
  let iη : C(Cover U (offMap P.map (coreUnion f)), Cover U P'.map) :=
    (Chains.inclusion Uw).comp (ηh : C(Cover U (offMap P.map (coreUnion f)), Uw))
  have hiη : ∀ (g : Multiplicative (Fin d → ℤ)) x, iη (g • x) = g • iη x := hη2
  have hηsurj : ∀ n ≤ k, Surjective (Homology.map ℤ iη n) := fun n hn => by
    have : Subsingleton ((Novikov.HomotopySphere.OddSurgery.pairComplex Uw).Homology n) :=
      subsingleton_prodTube_pair htW hUw hcw hpw n (by omega)
    change Surjective (Homology.map ℤ
      ((Chains.inclusion Uw).comp (ηh : C(Cover U (offMap P.map (coreUnion f)), Uw))) n)
    rw [Homology.map_comp]
    exact (surjective_of_subsingleton_pair Uw n).comp (bijective_homology_homeomorph ηh n).2
  let mer : ι → Homology ℤ (Cover U (offMap P.map (coreUnion f))) k := fun i =>
    sphereImage (liftOff (coreUnion f) (boundarySpheres f (.inl i)) (hf.boundary_notMem _))
  let par : ι → Homology ℤ (Cover U (offMap P.map (coreUnion f))) k := fun i =>
    sphereImage (liftOff (coreUnion f) (boundarySpheres f (.inr i)) (hf.boundary_notMem _))
  have hmer : ∀ y : Homology ℤ (Cover U (offMap P.map (coreUnion f))) k,
      Homology.map ℤ jmap k y = 0 → y ∈ LinearMap.range (combination (R := Λ) mer) := by
    intro y hy
    rw [range_combination]
    set y' := Homology.map ℤ (jh : C(Cover U (offMap P.map (coreUnion f)), Um)) k y with hy'
    have h0 : Homology.map ℤ (Chains.inclusion Um) k y' = 0 := by
      rw [hy', ← LinearMap.comp_apply, ← Homology.map_comp]
      exact hy
    have hspan := mem_span_tubeMeridian hk1 (basePoint k) htM hUm hcm hpm y' h0
    have hback : Homology.map ℤ (jh.symm : C(Um, Cover U (offMap P.map (coreUnion f)))) k y' = y := by
      rw [hy', ← LinearMap.comp_apply, ← Homology.map_comp,
        show (jh.symm : C(Um, Cover U (offMap P.map (coreUnion f)))).comp
          (jh : C(Cover U (offMap P.map (coreUnion f)), Um)) = ContinuousMap.id _ from
          ContinuousMap.ext jh.symm_apply_apply, Homology.map_id, LinearMap.id_apply]
    rw [← hback]
    refine Submodule.span_induction (p := fun v _ =>
      Homology.map ℤ (jh.symm : C(Um, Cover U (offMap P.map (coreUnion f)))) k v ∈
        Submodule.span Λᵐᵒᵖ (range mer)) ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun n a _ ha => by rw [map_zsmul]; exact zsmul_mem ha n) hspan
    rintro _ ⟨⟨g, i⟩, rfl⟩
    have hv : ∀ (t : unitInterval) (s : HandleSphere (k + 1)),
        ((1 / 2 : ℝ) + (t : ℝ) / 2) • (s : Ambient (k + 1)) ≠ 0 := fun t s =>
      smul_ne_zero (by have := t.2.1; positivity) (ne_zero_of_mem_unit_sphere s)
    have hm : ∀ (t : unitInterval) (s : HandleSphere (k + 1)),
        g • f i (basePoint k, ((1 / 2 : ℝ) + (t : ℝ) / 2) • (s : Ambient (k + 1))) ∈ Um :=
      fun t s => hf.notMem_coreUnion i (basePoint k) (hv t s)
    have hhom' : ((jh.symm : C(Um, Cover U (offMap P.map (coreUnion f)))).comp
        (tubeMeridian (basePoint k) hpm (g, i))).Homotopic
        ((translate (Multiplicative (Fin d → ℤ)) g).comp
          (liftOff (coreUnion f) (boundarySpheres f (.inl i)) (hf.boundary_notMem _))) := by
      have hc : Continuous fun q : unitInterval × HandleSphere (k + 1) =>
          g • f i (basePoint k, ((1 / 2 : ℝ) + (q.1 : ℝ) / 2) • (q.2 : Ambient (k + 1))) :=
        ((f i).continuous.comp (continuous_const.prodMk (by fun_prop))).const_smul g
      refine ⟨{
        toFun := fun q => jh.symm ⟨_, hm q.1 q.2⟩
        continuous_toFun := jh.symm.continuous.comp (hc.subtype_mk _)
        map_zero_left := fun s => congrArg jh.symm (Subtype.ext ?_)
        map_one_left := fun s => ?_ }⟩
      · change g • f i (basePoint k, ((1 / 2 : ℝ) + (0 : ℝ) / 2) • (s : Ambient (k + 1))) =
          g • f i (basePoint k, (1 / 2 : ℝ) • (s : Ambient (k + 1)))
        rw [zero_div, add_zero]
      · have h1 : ((1 / 2 : ℝ) + ((1 : unitInterval) : ℝ) / 2) • (s : Ambient (k + 1)) =
            (s : Ambient (k + 1)) := by
          rw [Set.Icc.coe_one, add_halves, one_smul]
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
        · change (g • f i (basePoint k, _)).1.1 = (f i (basePoint k, s.1)).1.1
          rw [h1]
          rfl
        · change (g • f i (basePoint k, _)).1.2 = g • (f i (basePoint k, s.1)).1.2
          rw [h1]
          rfl
    have hcls : Homology.map ℤ (jh.symm : C(Um, Cover U (offMap P.map (coreUnion f)))) k
        (Homology.map ℤ (tubeMeridian (basePoint k) hpm (g, i)) k (sphereClass k)) =
        (op (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g⁻¹ 1) : Λ)) • mer i := by
      rw [op_single_smul, one_zsmul, inv_inv]
      exact (map_sphereImage _ _).trans ((sphereImage_eq_of_homotopic hhom').trans
        (map_sphereImage _ _).symm)
    rw [hcls]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  have hcorecls : ∀ i, Homology.map ℤ jmap k (par i) = coreClass f i := by
    intro i
    refine (map_sphereImage jmap _).trans (sphereImage_eq_of_homotopic ?_)
    have hc : Continuous fun q : unitInterval × HandleSphere (k + 1) =>
        f i (q.2, (1 - (q.1 : ℝ)) • (basePoint k).1) :=
      (f i).continuous.comp (continuous_snd.prodMk (by fun_prop))
    refine ⟨{
      toFun := fun q => f i (q.2, (1 - (q.1 : ℝ)) • (basePoint k).1)
      continuous_toFun := hc
      map_zero_left := fun s => ?_
      map_one_left := fun s => ?_ }⟩
    · change f i (s, (1 - (0 : ℝ)) • (basePoint k).1) = _
      rw [sub_zero, one_smul]
      rfl
    · change f i (s, (1 - (1 : ℝ)) • (basePoint k).1) = f i (s, 0)
      rw [sub_self, zero_smul]
  have hparzero : ∀ i, Homology.map ℤ iη k (par i) = 0 := by
    intro i
    have hv : ∀ t : unitInterval,
        (1 - (t : ℝ) / 2) • (basePoint k).1 ≠ (0 : Ambient (k + 1)) := fun t =>
      smul_ne_zero (by have := t.2.2; linarith) (ne_zero_of_mem_unit_sphere (basePoint k))
    have hm : ∀ (t : unitInterval) (s : HandleSphere (k + 1)),
        f i (s, (1 - (t : ℝ) / 2) • (basePoint k).1) ∈ Um := fun t s =>
      hf.notMem_coreUnion i s (hv t)
    have hc : Continuous fun q : unitInterval × HandleSphere (k + 1) =>
        f i (q.2, (1 - (q.1 : ℝ) / 2) • (basePoint k).1) :=
      (f i).continuous.comp (continuous_snd.prodMk (by fun_prop))
    let μ : C(HandleSphere (k + 1), Cover U (offMap P.map (coreUnion f))) :=
      ⟨fun s => jh.symm ⟨_, hm 1 s⟩, jh.symm.continuous.comp
        ((hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _)⟩
    have hμ : (liftOff (coreUnion f) (boundarySpheres f (.inr i))
        (hf.boundary_notMem _)).Homotopic μ := by
      refine ⟨{
        toFun := fun q => jh.symm ⟨_, hm q.1 q.2⟩
        continuous_toFun := jh.symm.continuous.comp (hc.subtype_mk _)
        map_zero_left := fun s => ?_
        map_one_left := fun _ => rfl }⟩
      have h0 : (1 - ((0 : unitInterval) : ℝ) / 2) • (basePoint k).1 = (basePoint k).1 := by
        rw [Set.Icc.coe_zero, zero_div, sub_zero, one_smul]
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · change (f i (s, _)).1.1 = (f i (s, (basePoint k).1)).1.1
        rw [h0]
      · change (f i (s, _)).1.2 = (f i (s, (basePoint k).1)).1.2
        rw [h0]
    have hhalf : ∀ s : HandleSphere (k + 1),
        (1 / 2 : ℝ) • (s : Ambient (k + 1)) ∈ openUnitBall (k + 1) := fun s => by
      change (1 / 2 : ℝ) • (s : Ambient (k + 1)) ∈ ball (0 : Ambient (k + 1)) 1
      rw [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 s.2]
      norm_num
    let ψ : C(HandleSphere (k + 1), Ambient (k + 1)) :=
      ⟨fun s => ρ.symm ⟨_, hhalf s⟩, ρ.symm.continuous.comp
        ((continuous_subtype_val.const_smul (1 / 2 : ℝ)).subtype_mk _)⟩
    let γ : C(HandleSphere (k + 1), Cover U P'.map) :=
      (lamW i).comp ((ContinuousMap.const _ (basePoint k)).prodMk ψ)
    have hbase : ∀ s, Cover.base U P'.map (iη (μ s)) = Cover.base U P'.map (γ s) := by
      intro s
      have h₁ : Cover.base U P'.map (γ s) = Tw i (basePoint k, ψ s) := hlamW i _
      have h₂ : Tw i (basePoint k, ψ s) =
          new (e.symm i) (⟨_, hhalf s⟩, basePoint k) := by
        change new (e.symm i) (ρ (ρ.symm ⟨_, hhalf s⟩), basePoint k) = _
        rw [ρ.apply_symm_apply]
      have h₃ : (1 - ((1 : unitInterval) : ℝ) / 2) = 1 / 2 := by
        rw [Set.Icc.coe_one]
        norm_num
      have ha : (f i (s, (1 / 2 : ℝ) • (basePoint k).1)).1.1 ∈ (coreUnion f)ᶜ :=
        hf.notMem_coreUnion i s (smul_ne_zero (by norm_num)
          (ne_zero_of_mem_unit_sphere (basePoint k)))
      have h₄ : Cover.base U P'.map (iη (μ s)) = old₀ ⟨_, ha⟩ := by
        refine (hη1 (μ s)).trans (congrArg old₀ (Subtype.ext ?_))
        change (f i (s, (1 - ((1 : unitInterval) : ℝ) / 2) • (basePoint k).1)).1.1 =
          (f i (s, (1 / 2 : ℝ) • (basePoint k).1)).1.1
        rw [h₃]
      have hnorm : ‖(1 / 2 : ℝ) • (s : Ambient (k + 1))‖ = 1 / 2 := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 s.2]
        norm_num
      rw [h₄, h₁, h₂]
      refine (hiff (sc ⟨_, ha⟩) (e.symm i) ⟨_, hhalf s⟩ (basePoint k)).2 ⟨?_, s, ?_, ?_⟩
      · exact smul_ne_zero (by norm_num) (ne_zero_of_mem_unit_sphere s)
      · change (1 / 2 : ℝ) • (s : Ambient (k + 1)) =
          ‖(1 / 2 : ℝ) • (s : Ambient (k + 1))‖ • (s : Ambient (k + 1))
        rw [hnorm]
      · change (f i (s, (1 / 2 : ℝ) • (basePoint k).1)).1.1 =
          (f (e (e.symm i)) (s, ‖(1 / 2 : ℝ) • (s : Ambient (k + 1))‖ • (basePoint k).1)).1.1
        rw [e.apply_symm_apply, hnorm]
    have : PathConnectedSpace (HandleSphere (k + 1)) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
        (by
          rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
          exact_mod_cast (by omega : 1 < k + 1)) 0 zero_le_one)
    obtain ⟨g, hg⟩ := hbW.apply_eq_iff_mem_orbit.1 (hbase (basePoint k))
    have hlift : iη.comp μ = (translate (Multiplicative (Fin d → ℤ)) g).comp γ := by
      refine ContinuousMap.ext fun s => ?_
      have h := hbW.isCoveringMap.eq_of_comp_eq (A := HandleSphere (k + 1))
        (g₁ := iη.comp μ) (g₂ := (translate (Multiplicative (Fin d → ℤ)) g).comp γ)
        (iη.comp μ).continuous ((translate _ g).comp γ).continuous
        (funext fun s => by
          change Cover.base U P'.map (iη (μ s)) = Cover.base U P'.map (g • γ s)
          rw [hbase]
          exact (hbW.apply_eq_iff_mem_orbit.2 (MulAction.mem_orbit _ g)).symm)
        (basePoint k) hg.symm
      exact congrFun h s
    have h0 : sphereImage (iη.comp μ) = 0 := by
      rw [hlift]
      exact sphereImage_comp_eq_zero hk1 ψ
        ((translate (Multiplicative (Fin d → ℤ)) g).comp ((lamW i).comp
          ((ContinuousMap.const _ (basePoint k)).prodMk (ContinuousMap.id _))))
    refine (map_sphereImage iη _).trans ?_
    rw [← h0]
    exact sphereImage_eq_of_homotopic ((ContinuousMap.Homotopic.refl iη).comp hμ)
  have hlow : ∀ n ≤ k, ∀ x : Homology ℤ (Cover U P'.map) n,
      Homology.map ℤ (Cover.map U P'.map) n x = 0 → x = 0 := by
    intro n hn x hx
    obtain ⟨y, rfl⟩ := hηsurj n hn x
    have hmapη : ((Cover.map U P'.map).comp iη).Homotopic
        ((Cover.map U P.map).comp jmap) := hη3
    have hPy : Homology.map ℤ (Cover.map U P.map) n (Homology.map ℤ jmap n y) = 0 := by
      rw [← LinearMap.comp_apply, ← Homology.map_comp,
        ← Homology.map_eq_of_homotopic ℤ hmapη, Homology.map_comp]
      exact hx
    rcases lt_or_eq_of_le hn with hn' | rfl
    · have hz : Homology.map ℤ jmap n y = 0 := by
        obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        exact Novikov.Fibering.Whitehead.homology_injective_of_connectedMap U P.map j
          (hj ▸ hP) n (hj ▸ hn') _ hPy
      rw [hjinj n hn' (hz.trans (map_zero _).symm), map_zero]
    have hK : Homology.map ℤ jmap n y ∈ surgeryKernel w U P.map n := hPy
    rw [hs, ← range_combination] at hK
    obtain ⟨c, hc⟩ := hK
    have h₁ : Homology.map ℤ jmap n (y - combination par c) = 0 := by
      rw [map_sub, map_combination_of_equivariant jmap (fun _ _ => rfl),
        show (fun i => Homology.map ℤ jmap n (par i)) = coreClass f from funext hcorecls, hc,
        sub_self]
    obtain ⟨b, hb'⟩ := hmer _ h₁
    obtain ⟨y', hy', hyb⟩ := h b
    have hrel : combination mer (y' ∘ Sum.inl) + combination par (y' ∘ Sum.inr) = 0 := by
      have := (mem_relationsOff y').1 hy'
      rwa [Fintype.sum_sum_type] at this
    rw [hyb] at hrel
    have hy : y = combination par (c - y' ∘ Sum.inr) := by
      rw [map_sub, sub_eq_add_neg, ← eq_neg_of_add_eq_zero_left hrel, hb']
      abel
    rw [hy, map_combination_of_equivariant iη hiη,
      show (fun i => Homology.map ℤ iη n (par i)) = 0 from funext hparzero]
    rw [combination_apply]
    exact Finset.sum_eq_zero fun i _ => smul_zero _
  have hsc : SimplyConnectedSpace (Cover U P'.map) := by
    have hsM : SimplyConnectedSpace (Cover U P.map) :=
      simplyConnectedSpace_cover U P.map fun q hq α => hP q (by omega) α
    let τM : C((ι × HandleSphere (k + 1)) × unitDisc (k + 1), P.manifold) :=
      ⟨_, (isOpenEmbedding_discTube Tm hTm hdm).continuous⟩
    have hτM : IsOpenEmbedding τM := isOpenEmbedding_discTube Tm hTm hdm
    have hcoreM : tubeCore τM = coreUnion f := by
      refine Subset.antisymm ?_ fun q hq => ?_
      · rintro _ ⟨⟨i, s⟩, rfl⟩
        exact mem_iUnion.2 ⟨i, s, rfl⟩
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hq
        exact ⟨(i, s), rfl⟩
    have hsa : SimplyConnectedSpace {x : Cover U P.map | Cover.base U P.map x ∉ tubeCore τM} :=
      simplyConnectedSpace_avoiding hbM.isCoveringMap hτM (by omega)
    have hUm' : {x : Cover U P.map | Cover.base U P.map x ∉ tubeCore τM} = Um := by
      rw [hcoreM]
      rfl
    have hs0 : SimplyConnectedSpace (Cover U (offMap P.map (coreUnion f))) :=
      (jh.trans (Homeomorph.setCongr hUm').symm).toHomotopyEquiv.simplyConnectedSpace
    let τW : C((ι × HandleSphere (k + 1)) × unitDisc (k + 1), P'.manifold) :=
      ⟨_, (isOpenEmbedding_discTube Tw hTw hdw).continuous⟩
    have hτW : IsOpenEmbedding τW := isOpenEmbedding_discTube Tw hTw hdw
    have hcoreW : tubeCore τW = ⋃ i, range fun s => Tw i (s, 0) := by
      refine Subset.antisymm ?_ fun q hq => ?_
      · rintro _ ⟨⟨i, s⟩, rfl⟩
        exact mem_iUnion.2 ⟨i, s, rfl⟩
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hq
        exact ⟨(i, s), rfl⟩
    have hUw' : Uw = {x : Cover U P'.map | Cover.base U P'.map x ∉ tubeCore τW} := by
      rw [hcoreW]
      rfl
    have hsw : SimplyConnectedSpace
        {x : Cover U P'.map | Cover.base U P'.map x ∉ tubeCore τW} :=
      (ηh.trans (Homeomorph.setCongr hUw')).symm.toHomotopyEquiv.simplyConnectedSpace
    have : Nonempty (Cover U P'.map) :=
      (inferInstance : Nonempty {x : Cover U P'.map | Cover.base U P'.map x ∉ tubeCore τW}).map
        Subtype.val
    exact simplyConnectedSpace_of_avoiding hbW.isCoveringMap hτW (by omega)
  exact exists_homotopyEquiv_of_injective_homology hk1 hX Q hsc hlow

end Result

end Novikov.WallSurgery.Odd
