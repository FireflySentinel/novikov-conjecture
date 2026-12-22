module

public import OAI.Topology.SingularHomology.Excision
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

open Set Function Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped unitInterval

namespace Novikov.WallSurgery.Odd

universe u v

theorem quasiIso_relative_of_pairEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) (hg : MapsTo g V U)
    (H : (g.comp f).Homotopy (ContinuousMap.id X)) (hH : ∀ t, ∀ x ∈ U, H (t, x) ∈ U)
    (K : (f.comp g).Homotopy (ContinuousMap.id Y)) (hK : ∀ t, ∀ y ∈ V, K (t, y) ∈ V) :
    (Relative.inducedMap ℤ U V f hf).QuasiIso := by
  refine Relative.quasiIso_of_pair ℤ U V f hf (Homology.quasiIso_of_homotopy_inverse ℤ f g ⟨H⟩ ⟨K⟩)
    (Homology.quasiIso_of_homotopy_inverse ℤ (Relative.restrictMap U V f hf)
      (Relative.restrictMap V U g hg) ⟨?_⟩ ⟨?_⟩)
  · exact
      { toFun := fun z => ⟨H (z.1, z.2.1), hH z.1 z.2.1 z.2.2⟩
        continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (H.apply_zero x.1)
        map_one_left := fun x => Subtype.ext (H.apply_one x.1) }
  · exact
      { toFun := fun z => ⟨K (z.1, z.2.1), hK z.1 z.2.1 z.2.2⟩
        continuous_toFun := (K.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun y => Subtype.ext (K.apply_zero y.1)
        map_one_left := fun y => Subtype.ext (K.apply_one y.1) }

section Sheets

variable {Γ : Type u} [TopologicalSpace Γ] [DiscreteTopology Γ] {C : Type v} [TopologicalSpace C]

def sheetIndex {n : ℕ} (τ : SingularSimplex (Γ × C) n) : Γ := (τ (vertex 0)).1

theorem sheetIndex_eq {n : ℕ} (τ : SingularSimplex (Γ × C) n) (x : Simplex n) :
    (τ x).1 = sheetIndex τ := by
  have : PathConnectedSpace (Simplex n) := inferInstance
  exact PreconnectedSpace.constant inferInstance (continuous_fst.comp τ.continuous)

def sheetInclusion (g : Γ) : C(C, Γ × C) := ⟨fun c => (g, c), continuous_const.prodMk continuous_id⟩

open Classical in
def sheetProjection (g : Γ) (n : ℕ) : Chains ℤ (Γ × C) n →ₗ[ℤ] Chains ℤ C n :=
  linearExtend fun τ =>
    if sheetIndex τ = g then generator (ContinuousMap.snd.comp τ) else 0

omit [DiscreteTopology Γ] in
open Classical in
theorem sheetProjection_generator (g : Γ) {n : ℕ} (τ : SingularSimplex (Γ × C) n) :
    sheetProjection g n (generator τ) =
      if sheetIndex τ = g then generator (ContinuousMap.snd.comp τ) else 0 :=
  linearExtend_generator _ _

theorem sheetIndex_facet {n : ℕ} (τ : SingularSimplex (Γ × C) (n + 1)) (i : Fin (n + 2)) :
    sheetIndex (τ.comp (facet i)) = sheetIndex τ :=
  sheetIndex_eq τ _

theorem sheetProjection_boundary (g : Γ) (n : ℕ) (x : Chains ℤ (Γ × C) (n + 1)) :
    sheetProjection g n (boundary ℤ n x) = boundary ℤ n (sheetProjection g (n + 1) x) := by
  classical
  refine DFunLike.congr_fun (show (sheetProjection g n).comp (boundary ℤ n) =
    (boundary ℤ n).comp (sheetProjection g (n + 1)) from hom_ext fun τ => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, boundary_generator, map_sum,
    sheetProjection_generator]
  simp_rw [map_smul, sheetProjection_generator, sheetIndex_facet]
  split_ifs
  · rw [boundary_generator]
    rfl
  · simp

omit [DiscreteTopology Γ] in
theorem sheetProjection_supported (C₀ : Set C) (g : Γ) (n : ℕ) (x : Chains ℤ (Γ × C) n)
    (hx : x ∈ supportedIn ℤ (Prod.snd ⁻¹' C₀) n) :
    sheetProjection g n x ∈ supportedIn ℤ C₀ n := by
  classical
  refine supported_le (M := (supportedIn ℤ C₀ n).comap (sheetProjection g n)) (fun τ hτ => ?_) hx
  change sheetProjection g n (generator τ) ∈ supportedIn ℤ C₀ n
  rw [sheetProjection_generator]
  split_ifs
  · exact generator_mem_supported fun t => hτ t
  · exact zero_mem _

omit [DiscreteTopology Γ] in
open Classical in
theorem sheetProjection_push (g h : Γ) (n : ℕ) (x : Chains ℤ C n) :
    sheetProjection g n (push ℤ (sheetInclusion h) n x) = if h = g then x else 0 := by
  refine DFunLike.congr_fun (show (sheetProjection g n).comp (push ℤ (sheetInclusion h) n) =
    (if h = g then LinearMap.id else 0) from hom_ext fun τ => ?_) x |>.trans (by
      split_ifs <;> rfl)
  rw [LinearMap.comp_apply, push_generator, sheetProjection_generator]
  change (if h = g then generator τ else 0) = _
  split_ifs <;> rfl

theorem exists_sum_sheetProjection (n : ℕ) (x : Chains ℤ (Γ × C) n) :
    ∃ S : Finset Γ, ∑ g ∈ S, push ℤ (sheetInclusion g) n (sheetProjection g n x) = x := by
  classical
  refine ⟨x.support.image sheetIndex, ?_⟩
  have key : ∀ S : Finset Γ, ∀ y : Chains ℤ (Γ × C) n, (∀ τ ∈ y.support, sheetIndex τ ∈ S) →
      ∑ g ∈ S, push ℤ (sheetInclusion g) n (sheetProjection g n y) = y := by
    intro S y hy
    have one : ∀ τ : SingularSimplex (Γ × C) n, sheetIndex τ ∈ S →
        ∑ g ∈ S, push ℤ (sheetInclusion g) n (sheetProjection g n (generator τ)) =
          generator τ := by
      intro τ hτ
      rw [Finset.sum_eq_single (sheetIndex τ)]
      · rw [sheetProjection_generator, ite_eq_left rfl, push_generator]
        congr 1
        exact ContinuousMap.ext fun t => Prod.ext (sheetIndex_eq τ t).symm rfl
      · intro g _ hg
        rw [sheetProjection_generator, ite_eq_right (Ne.symm hg), map_zero]
      · exact fun h => absurd hτ h
    have e : y = ∑ τ ∈ y.support, y τ • generator τ := by
      conv_lhs => rw [← y.sum_single]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [generator, Finsupp.smul_single_one]
    conv_rhs => rw [e]
    conv_lhs => rw [e]
    simp_rw [map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [← Finset.smul_sum, one τ (hy τ hτ)]
  exact key _ x fun τ hτ => Finset.mem_image_of_mem _ hτ

omit [DiscreteTopology Γ] in
theorem mapsTo_sheetInclusion (C₀ : Set C) (g : Γ) :
    MapsTo (sheetInclusion g) C₀ (Prod.snd ⁻¹' C₀ : Set (Γ × C)) := fun _ h => h

def sheetChain (C₀ : Set C) (g : Γ) :
    ChainMap (Relative.complex ℤ C₀) (Relative.complex ℤ (Prod.snd ⁻¹' C₀ : Set (Γ × C))) :=
  Relative.inducedMap ℤ C₀ (Prod.snd ⁻¹' C₀) (sheetInclusion g) (mapsTo_sheetInclusion C₀ g)

def sheetMap (C₀ : Set C) (n : ℕ) (g : Γ) :
    Relative.Homology ℤ C₀ n →ₗ[ℤ] Relative.Homology ℤ (Prod.snd ⁻¹' C₀ : Set (Γ × C)) n :=
  (sheetChain C₀ g).homologyMap n

omit [DiscreteTopology Γ] in
theorem sheetMap_cycleClass (C₀ : Set C) (n : ℕ) (g : Γ) (c : (Relative.complex ℤ C₀).M n)
    (hc : c ∈ (Relative.complex ℤ C₀).cycles n) :
    sheetMap C₀ n g ((Relative.complex ℤ C₀).cycleClass c hc) =
      (Relative.complex ℤ (Prod.snd ⁻¹' C₀ : Set (Γ × C))).cycleClass ((sheetChain C₀ g).f n c)
        ((sheetChain C₀ g).maps_cycles hc) :=
  ChainMap.homologyMap_cycleClass _ hc

def sheetRetraction (C₀ : Set C) (g : Γ) :
    ChainMap (Relative.complex ℤ (Prod.snd ⁻¹' C₀ : Set (Γ × C))) (Relative.complex ℤ C₀) :=
  Subcomplex.quotientMap (A := supportedComplex ℤ (Prod.snd ⁻¹' C₀ : Set (Γ × C)))
    (F := supportedComplex ℤ C₀)
    (f := ⟨sheetProjection g, sheetProjection_boundary g⟩) (sheetProjection_supported C₀ g)

theorem bijective_sheetSum (C₀ : Set C) (n : ℕ) :
    Bijective (Finsupp.lsum ℤ fun g : Γ => sheetMap C₀ n g) := by
  classical
  set S := supportedComplex ℤ (Prod.snd ⁻¹' C₀ : Set (Γ × C)) with hS
  set S₀ := supportedComplex ℤ C₀ with hS₀
  have retr : ∀ (g : Γ) (c : (Relative.complex ℤ (Prod.snd ⁻¹' C₀ : Set (Γ × C))).M n)
      (hc : c ∈ (Relative.complex ℤ (Prod.snd ⁻¹' C₀ : Set (Γ × C))).cycles n),
      (sheetRetraction C₀ g).homologyMap n
          ((Relative.complex ℤ (Prod.snd ⁻¹' C₀ : Set (Γ × C))).cycleClass c hc) =
        (Relative.complex ℤ C₀).cycleClass ((sheetRetraction C₀ g).f n c)
          ((sheetRetraction C₀ g).maps_cycles hc) :=
    fun g c hc => ChainMap.homologyMap_cycleClass _ hc
  have proj : ∀ g h : Γ, ∀ w : Relative.Homology ℤ C₀ n,
      (sheetRetraction C₀ g).homologyMap n (sheetMap C₀ n h w) = if h = g then w else 0 := by
    intro g h w
    obtain ⟨c, hc, rfl⟩ := (Relative.complex ℤ C₀).exists_representative n w
    obtain ⟨x, rfl⟩ := S₀.shortExact.surjective n c
    rw [sheetMap_cycleClass, retr]
    split_ifs with hg
    · congr 1
      exact congrArg (S₀.projection.f n) ((sheetProjection_push g h n x).trans (ite_eq_left hg))
    · rw [(Relative.complex ℤ C₀).cycleClass_eq_zero_iff]
      have e : (sheetRetraction C₀ g).f n ((sheetChain C₀ h).f n (S₀.projection.f n x)) = 0 :=
        (congrArg (S₀.projection.f n)
          ((sheetProjection_push g h n x).trans (ite_eq_right hg))).trans (map_zero _)
      rw [e]
      exact zero_mem _
  have get : ∀ (f : Γ →₀ Relative.Homology ℤ C₀ n) (g : Γ),
      (sheetRetraction C₀ g).homologyMap n (Finsupp.lsum ℤ (fun g => sheetMap C₀ n g) f) = f g := by
    intro f g
    rw [Finsupp.lsum_apply, Finsupp.sum, map_sum]
    rw [Finset.sum_eq_single g]
    · rw [proj, ite_eq_left rfl]
    · intro h _ hg
      rw [proj, ite_eq_right hg]
    · intro hg
      rw [Finsupp.notMem_support_iff.1 hg, map_zero, map_zero]
  refine ⟨fun a b hab => Finsupp.ext fun g => ?_, fun z => ?_⟩
  · rw [← get a g, ← get b g, hab]
  obtain ⟨c, hc, rfl⟩ := (Relative.complex ℤ (Prod.snd ⁻¹' C₀ : Set (Γ × C))).exists_representative
    n z
  obtain ⟨x, rfl⟩ := S.shortExact.surjective n c
  obtain ⟨T, hT⟩ := exists_sum_sheetProjection n x
  have cyc : ∀ g : Γ, S₀.projection.f n (sheetProjection g n x) ∈
      (Relative.complex ℤ C₀).cycles n := fun g =>
    (sheetRetraction C₀ g).maps_cycles hc
  refine ⟨∑ g ∈ T, Finsupp.single g ((Relative.complex ℤ C₀).cycleClass _ (cyc g)), ?_⟩
  rw [map_sum]
  simp_rw [Finsupp.lsum_single]
  have each : ∀ g : Γ, sheetMap C₀ n g ((Relative.complex ℤ C₀).cycleClass _ (cyc g)) =
      (Relative.complex ℤ (Prod.snd ⁻¹' C₀ : Set (Γ × C))).quotientMap n
        ⟨(sheetChain C₀ g).f n (S₀.projection.f n (sheetProjection g n x)),
          (sheetChain C₀ g).maps_cycles (cyc g)⟩ := fun g => sheetMap_cycleClass C₀ n g _ (cyc g)
  simp_rw [each]
  rw [← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  rw [AddSubmonoidClass.coe_finsetSum]
  change ∑ g ∈ T, S.projection.f n (push ℤ (sheetInclusion g) n (sheetProjection g n x)) =
    S.projection.f n x
  exact (map_sum (S.projection.f n) _ _).symm.trans (congrArg (S.projection.f n) hT)

end Sheets

end Novikov.WallSurgery.Odd
