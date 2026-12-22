module

public import OAI.Topology.SingularHomology.Excision
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.LinearAlgebra.Finsupp.LSum

@[expose] public section

noncomputable section

open Set Function Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.SmoothCobordism.HandleHomology

universe u v

variable {S : Type u} {Y : Type v} [TopologicalSpace S] [DiscreteTopology S] [TopologicalSpace Y]

theorem fst_simplex_eq {n : ℕ} (σ : SingularSimplex (S × Y) n) (t : Simplex n) :
    (σ t).1 = (σ (vertex 0)).1 := by
  exact PreconnectedSpace.constant inferInstance (continuous_fst.comp σ.continuous)

def sheetInclusion (Y : Type v) [TopologicalSpace Y] (s : S) : C(Y, S × Y) :=
  ⟨fun y => (s, y), continuous_const.prodMk continuous_id⟩

open Classical in
def sheetPart (s : S) (n : ℕ) : Chains ℤ (S × Y) n →ₗ[ℤ] Chains ℤ Y n :=
  linearExtend fun σ =>
    if (σ (vertex 0)).1 = s then generator (ContinuousMap.snd.comp σ) else 0

open Classical in
omit [DiscreteTopology S] in
theorem sheetPart_generator (s : S) (n : ℕ) (σ : SingularSimplex (S × Y) n) :
    sheetPart s n (generator σ) =
      if (σ (vertex 0)).1 = s then generator (ContinuousMap.snd.comp σ) else 0 :=
  linearExtend_generator _ σ

def sheetChain (s : S) : ChainMap (singularComplex ℤ (S × Y)) (singularComplex ℤ Y) where
  f n := sheetPart s n
  comm n x := by
    refine DFunLike.congr_fun (show (sheetPart (Y := Y) s n).comp (boundary ℤ (X := S × Y) n) =
      (boundary ℤ (X := Y) n).comp (sheetPart s (n + 1)) from hom_ext fun σ => ?_) x
    classical
    have h (i : Fin (n + 2)) : ((σ.comp (facet i)) (vertex 0)).1 = (σ (vertex 0)).1 :=
      fst_simplex_eq σ _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, boundary_generator, map_sum,
      sheetPart_generator]
    simp only [map_smul, sheetPart_generator, h]
    split
    · rw [boundary_generator]
      rfl
    · simp

omit [DiscreteTopology S] in
theorem sheetPart_push [DecidableEq S] (s t : S) (n : ℕ) (y : Chains ℤ Y n) :
    sheetPart s n (push ℤ (sheetInclusion Y t) n y) = if t = s then y else 0 := by
  have h : (sheetPart (Y := Y) s n).comp (push ℤ (sheetInclusion Y t) n) =
      if t = s then LinearMap.id else 0 := by
    refine hom_ext fun σ => ?_
    rw [LinearMap.comp_apply, push_generator, sheetPart_generator]
    by_cases ht : t = s
    · rw [ite_eq_left ht]
      exact ite_eq_left ht
    · rw [ite_eq_right ht]
      exact ite_eq_right ht
  by_cases ht : t = s
  · rw [ite_eq_left ht] at h ⊢
    exact DFunLike.congr_fun h y
  · rw [ite_eq_right ht] at h ⊢
    exact DFunLike.congr_fun h y

theorem sum_push_sheetPart [DecidableEq S] (n : ℕ) (x : Chains ℤ (S × Y) n) (T : Finset S)
    (hT : ∀ σ ∈ x.support, (σ (vertex 0)).1 ∈ T) :
    ∑ s ∈ T, push ℤ (sheetInclusion Y s) n (sheetPart s n x) = x := by
  have h : ∀ x ∈ supported ℤ {σ : SingularSimplex (S × Y) n | (σ (vertex 0)).1 ∈ T},
      (∑ s ∈ T, (push ℤ (sheetInclusion Y s) n).comp (sheetPart s n)) x = x := by
    intro x hx
    refine (supported_le (M := LinearMap.eqLocus
      (∑ s ∈ T, (push ℤ (sheetInclusion Y s) n).comp (sheetPart s n)) LinearMap.id)
      fun σ hσ => ?_) hx
    change (∑ s ∈ T, (push ℤ (sheetInclusion Y s) n).comp (sheetPart s n)) (generator σ) =
      generator σ
    rw [LinearMap.sum_apply, Finset.sum_eq_single (σ (vertex 0)).1]
    · rw [LinearMap.comp_apply, sheetPart_generator, ite_eq_left rfl, push_generator]
      exact congrArg generator
        (ContinuousMap.ext fun t => Prod.ext (fst_simplex_eq σ t).symm rfl)
    · intro s _ hs
      rw [LinearMap.comp_apply, sheetPart_generator, ite_eq_right (Ne.symm hs), map_zero]
    · exact fun h => (h hσ).elim
  have hx := h x ((Finsupp.mem_supported ℤ x).2 hT)
  rwa [LinearMap.sum_apply] at hx

variable (A : Set Y)

omit [DiscreteTopology S] in
theorem sheetPart_supported (s : S) (n : ℕ) :
    supportedIn ℤ (Prod.snd ⁻¹' A : Set (S × Y)) n ≤
      (supportedIn ℤ A n).comap (sheetPart s n) := by
  refine supported_le fun σ hσ => ?_
  change sheetPart s n (generator σ) ∈ supportedIn ℤ A n
  classical
  rw [sheetPart_generator]
  split
  · exact generator_mem_supported hσ
  · exact zero_mem _

def sheetRelative (s : S) :
    ChainMap (Relative.complex ℤ (Prod.snd ⁻¹' A : Set (S × Y))) (Relative.complex ℤ A) :=
  Subcomplex.quotientMap (A := supportedComplex ℤ (Prod.snd ⁻¹' A : Set (S × Y)))
    (F := supportedComplex ℤ A) (f := sheetChain s) (sheetPart_supported A s)

theorem bijective_sheets (n : ℕ) :
    Bijective (Finsupp.lsum ℤ fun s : S =>
      (Relative.inducedMap ℤ A (Prod.snd ⁻¹' A : Set (S × Y)) (sheetInclusion Y s)
        (fun _ h => h)).homologyMap n) := by
  classical
  set ι := fun s : S => (Relative.inducedMap ℤ A (Prod.snd ⁻¹' A : Set (S × Y))
    (sheetInclusion Y s) (fun _ h => h)).homologyMap n with hι
  have hπι (s t : S) (h : (Relative.complex ℤ A).Homology n) :
      (sheetRelative A s).homologyMap n (ι t h) = if t = s then h else 0 := by
    obtain ⟨c, hc, rfl⟩ := (Relative.complex ℤ A).exists_representative n h
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have e : (sheetRelative A s).f n ((Relative.inducedMap ℤ A (Prod.snd ⁻¹' A : Set (S × Y))
        (sheetInclusion Y t) (fun _ h => h)).f n (Submodule.Quotient.mk y)) =
        if t = s then Submodule.Quotient.mk y else 0 := by
      refine (congrArg (fun z => (Submodule.Quotient.mk z : (Relative.complex ℤ A).M n))
        (sheetPart_push (Y := Y) s t n y)).trans ?_
      split
      · next h => exact congrArg _ (ite_eq_left h)
      · next h => exact (congrArg _ (ite_eq_right h)).trans (Submodule.Quotient.mk_zero _)
    simp only [hι]
    split
    · next h =>
      rw [ite_eq_left h] at e
      exact congrArg ((Relative.complex ℤ A).quotientMap n) (Subtype.ext e)
    · next h =>
      rw [ite_eq_right h] at e
      exact ((Relative.complex ℤ A).cycleClass_eq_zero_iff _).2 (e ▸ zero_mem _)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => Finsupp.ext fun s => ?_
    have h := congrArg ((sheetRelative A s).homologyMap n) hx
    rw [map_zero, Finsupp.lsum_apply, Finsupp.sum, map_sum] at h
    simp only [hπι] at h
    rw [Finset.sum_ite_eq'] at h
    by_cases hs : s ∈ x.support
    · rwa [ite_eq_left hs] at h
    · exact Finsupp.notMem_support_iff.1 hs
  · intro z
    obtain ⟨c, hc, rfl⟩ :=
      (Relative.complex ℤ (Prod.snd ⁻¹' A : Set (S × Y))).exists_representative n z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    set T : Finset S := x.support.image fun σ => (σ (vertex 0)).1 with hT
    have hcyc (s : S) : (Relative.complex ℤ A).cycles n |>.carrier.Mem
        ((sheetRelative A s).f n (Submodule.Quotient.mk x)) :=
      (sheetRelative A s).maps_cycles hc
    let w (s : S) : (Relative.complex ℤ A).Homology n :=
      (Relative.complex ℤ A).cycleClass _ (hcyc s)
    refine ⟨∑ s ∈ T, Finsupp.single s (w s), ?_⟩
    rw [map_sum]
    simp only [Finsupp.lsum_single, w, hι, ChainMap.homologyMap_cycleClass]
    have hx := sum_push_sheetPart n x T fun σ hσ => Finset.mem_image_of_mem _ hσ
    change ∑ s ∈ T, (Relative.complex ℤ (Prod.snd ⁻¹' A : Set (S × Y))).quotientMap n _ = _
    rw [← map_sum]
    refine congrArg ((Relative.complex ℤ (Prod.snd ⁻¹' A : Set (S × Y))).quotientMap n)
      (Subtype.ext ?_)
    rw [AddSubmonoidClass.coe_finsetSum]
    change ∑ s ∈ T, (Submodule.Quotient.mk (push ℤ (sheetInclusion Y s) n (sheetPart s n x)) :
      (Relative.complex ℤ (Prod.snd ⁻¹' A : Set (S × Y))).M n) = Submodule.Quotient.mk x
    conv_rhs => rw [← hx]
    exact (map_sum (supportedIn ℤ (Prod.snd ⁻¹' A : Set (S × Y)) n).mkQ _ T).symm

end Novikov.SmoothCobordism.HandleHomology
