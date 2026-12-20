module

public import Novikov.CollaredFundamentalClass

@[expose] public section

namespace Novikov

noncomputable section

open _root_.CategoryTheory _root_.Set
open OAI.Topology.SingularHomology OAI.AlgebraicGeometry.CycleClass.Geometric

def prismOperator {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (T : ContinuousMap.Homotopy f g) (n : ℕ) : Chains ℤ X n →ₗ[ℤ] Chains ℤ Y (n+1) :=
  (Prism.chainHomotopy ℤ T).h n

theorem prismHomotopy_supportedIn {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (T : ContinuousMap.Homotopy f g) (V : Set X) (S : Set Y)
    (hT : ∀ (t : unitInterval) (x : X), x ∈ V → T (t, x) ∈ S) (n : ℕ)
    (u : Chains ℤ X n) (hu : u ∈ Chains.supportedIn ℤ V n) :
    prismOperator T n u ∈ Chains.supportedIn ℤ S (n+1) := by
  have h : Chains.supportedIn ℤ V n ≤
      (Chains.supportedIn ℤ S (n+1)).comap (prismOperator T n) := by
    refine Finsupp.supported_eq_span_single (R := ℤ) _ |>.le.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨w, hw, rfl⟩
    change prismOperator T n (Chains.generator w) ∈ Chains.supportedIn ℤ S (n+1)
    change (Prism.realization T).evaluate _ (Chains.generator w) ∈ Chains.supportedIn ℤ S (n+1)
    rw [CosemisimplicialSpace.Realization.evaluate_generator]
    refine Chains.push_supportedIn ℤ ((Prism.realization T).act w) (A := univ) (fun p _ => ?_) _
      (Chains.mem_supportedIn_univ _)
    exact hT p.1 (w p.2) (hw p.2)
  exact h hu

theorem prismHomotopy_boundary_cycle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (T : ContinuousMap.Homotopy f g) (n : ℕ) (u : Chains ℤ X n)
    (hu : u ∈ (singularComplex ℤ X).cycles n) :
    Chains.boundary ℤ n (prismOperator T n u) =
      Chains.push ℤ f n u - Chains.push ℤ g n u := by
  have h0 := congrArg (fun c => c.f n) (Prism.chainMap_zero ℤ T)
  have h1 := congrArg (fun c => c.f n) (Prism.chainMap_one ℤ T)
  cases n with
  | zero =>
    refine ((Prism.chainHomotopy ℤ T).comm_zero u).symm.trans ?_
    exact congrArg₂ (· - ·) (DFunLike.congr_fun h0 u) (DFunLike.congr_fun h1 u)
  | succ n =>
    have h := (Prism.chainHomotopy ℤ T).comm_succ n u
    rw [show (singularComplex ℤ X).d n u = 0 from hu, map_zero, add_zero] at h
    refine h.symm.trans ?_
    exact congrArg₂ (· - ·) (DFunLike.congr_fun h0 u) (DFunLike.congr_fun h1 u)

theorem prismHomotopy_boundary {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (T : ContinuousMap.Homotopy f g) (n : ℕ) (u : Chains ℤ X (n+1)) :
    Chains.boundary ℤ (n+1) (prismOperator T (n+1) u) +
        prismOperator T n (Chains.boundary ℤ n u) =
      Chains.push ℤ f (n+1) u - Chains.push ℤ g (n+1) u := by
  have h0 := congrArg (fun c => c.f (n+1)) (Prism.chainMap_zero ℤ T)
  have h1 := congrArg (fun c => c.f (n+1)) (Prism.chainMap_one ℤ T)
  refine ((Prism.chainHomotopy ℤ T).comm_succ n u).symm.trans ?_
  exact congrArg₂ (· - ·) (DFunLike.congr_fun h0 u) (DFunLike.congr_fun h1 u)

theorem relative_cycleClass_eq_zero_of_decomposition {X : Type} [TopologicalSpace X] (U : Set X)
    (n : ℕ) (c : Chains ℤ X n)
    (hc : (Chains.supportedComplex ℤ U).projection.f n c ∈ (Relative.complex ℤ U).cycles n)
    (e : Chains ℤ X (n+1)) (s : Chains ℤ X n) (hs : s ∈ Chains.supportedIn ℤ U n)
    (h : c = Chains.boundary ℤ n e + s) :
    (Relative.complex ℤ U).cycleClass ((Chains.supportedComplex ℤ U).projection.f n c) hc = 0 := by
  rw [Complex.cycleClass_eq_zero_iff]
  refine ⟨(Chains.supportedComplex ℤ U).projection.f (n+1) e, ?_⟩
  refine ((Chains.supportedComplex ℤ U).projection.comm n e).symm.trans ?_
  change (Chains.supportedComplex ℤ U).projection.f n (Chains.boundary ℤ n e) = _
  have h0 : (Chains.supportedComplex ℤ U).projection.f n s = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hs
  rw [h]
  exact ((LinearMap.map_add _ _ _).trans (by rw [h0, add_zero])).symm

theorem decomposition_of_relative_cycleClass_eq_zero {X : Type} [TopologicalSpace X] (U : Set X)
    (n : ℕ) (c : Chains ℤ X n)
    (hc : (Chains.supportedComplex ℤ U).projection.f n c ∈ (Relative.complex ℤ U).cycles n)
    (h : (Relative.complex ℤ U).cycleClass
      ((Chains.supportedComplex ℤ U).projection.f n c) hc = 0) :
    ∃ e : Chains ℤ X (n+1), c - Chains.boundary ℤ n e ∈ Chains.supportedIn ℤ U n := by
  rw [Complex.cycleClass_eq_zero_iff] at h
  obtain ⟨f, hf⟩ := h
  obtain ⟨e, rfl⟩ := (Chains.supportedComplex ℤ U).shortExact.surjective (n+1) f
  refine ⟨e, (Submodule.Quotient.mk_eq_zero _).mp ?_⟩
  change (Chains.supportedComplex ℤ U).projection.f n (c - Chains.boundary ℤ n e) = 0
  refine (LinearMap.map_sub _ _ _).trans (sub_eq_zero.mpr ?_)
  rw [← hf]
  exact (Chains.supportedComplex ℤ U).projection.comm n e

def pointClass {X : Type} [TopologicalSpace X] (n : ℕ) (u : Chains ℤ X n)
    (hu : u ∈ (singularComplex ℤ X).cycles n) (x : X) :
    Relative.Homology ℤ ({x}ᶜ : Set X) n :=
  (Chains.supportedComplex ℤ ({x}ᶜ : Set X)).projection.homologyMap n
    ((singularComplex ℤ X).cycleClass u hu)

theorem relative_point_ext (n : ℕ) {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] (K : Set M) (hK : IsCompact K)
    (a b : Relative.Homology ℤ Kᶜ n)
    (h : ∀ x (hx : x ∈ K),
      (Relative.inducedMap ℤ Kᶜ ({x}ᶜ : Set M) (ContinuousMap.id M)
        (fun y hy (e : y = x) => hy (by rw [e]; exact hx))).homologyMap n a =
      (Relative.inducedMap ℤ Kᶜ ({x}ᶜ : Set M) (ContinuousMap.id M)
        (fun y hy (e : y = x) => hy (by rw [e]; exact hx))).homologyMap n b) : a = b := by
  obtain ⟨a', rfl⟩ := (relativeEquivChains (TopCat.of M) Kᶜ n).surjective a
  obtain ⟨b', rfl⟩ := (relativeEquivChains (TopCat.of M) Kᶜ n).surjective b
  have key (c : LocalHomology.Cycles.relativeSingularHomology (TopCat.of M) Kᶜ n)
      (x : M) (hx : x ∈ K) :
      (Relative.inducedMap ℤ Kᶜ ({x}ᶜ : Set M) (ContinuousMap.id M)
          (fun y hy (e : y = x) => hy (by rw [e]; exact hx))).homologyMap n
            (relativeEquivChains (TopCat.of M) Kᶜ n c) =
        relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) n
          (LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of M) K x hx n c) :=
    (relativeEquivChains_natural (𝟙 (TopCat.of M)) _ n c).symm
  refine congrArg _ (ManifoldCompactSupport.Cycles.realManifold_compactSupport_point_ext n K hK
    (fun x hx => ?_))
  apply (relativeEquivChains (TopCat.of M) ({x}ᶜ : Set M) n).injective
  exact (key a' x hx).symm.trans ((h x hx).trans (key b' x hx))

theorem exists_boundary_of_pointClass_eq (n : ℕ) {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Fin n → ℝ) M] (u v : Chains ℤ M n)
    (hu : u ∈ (singularComplex ℤ M).cycles n) (hv : v ∈ (singularComplex ℤ M).cycles n)
    (h : ∀ x, pointClass n u hu x = pointClass n v hv x) :
    ∃ e : Chains ℤ M (n+1), u = v + Chains.boundary ℤ n e := by
  let U : Set M := (univ : Set M)ᶜ
  have huv : u - v ∈ (singularComplex ℤ M).cycles n := Submodule.sub_mem _ hu hv
  have hz : (Chains.supportedComplex ℤ U).projection.homologyMap n
      ((singularComplex ℤ M).cycleClass u hu) =
      (Chains.supportedComplex ℤ U).projection.homologyMap n
        ((singularComplex ℤ M).cycleClass v hv) := by
    refine relative_point_ext n univ isCompact_univ _ _ (fun x _ => ?_)
    have key (w : Chains ℤ M n) (hw : w ∈ (singularComplex ℤ M).cycles n) :
        (Relative.inducedMap ℤ U ({x}ᶜ : Set M) (ContinuousMap.id M)
            (fun _ hy (_ : _ = x) => hy (mem_univ _))).homologyMap n
          ((Chains.supportedComplex ℤ U).projection.homologyMap n
            ((singularComplex ℤ M).cycleClass w hw)) = pointClass n w hw x := by
      unfold pointClass
      erw [ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass]
      refine congrArg ((Relative.complex ℤ ({x}ᶜ : Set M)).quotientMap n) (Subtype.ext ?_)
      change (Chains.supportedComplex ℤ ({x}ᶜ : Set M)).projection.f n
          (Chains.push ℤ (ContinuousMap.id M) n w) =
        (Chains.supportedComplex ℤ ({x}ᶜ : Set M)).projection.f n w
      rw [push_id]
    exact (key u hu).trans ((h x).trans (key v hv).symm)
  have h0 : (Chains.supportedComplex ℤ U).projection.homologyMap n
      ((singularComplex ℤ M).cycleClass (u - v) huv) = 0 := by
    have hsub : (singularComplex ℤ M).cycleClass (u - v) huv =
        (singularComplex ℤ M).cycleClass u hu - (singularComplex ℤ M).cycleClass v hv := rfl
    rw [hsub, map_sub, hz, sub_self]
  erw [ChainMap.homologyMap_cycleClass] at h0
  obtain ⟨e, he⟩ := decomposition_of_relative_cycleClass_eq_zero U n (u - v) _ h0
  have hbot : Chains.supportedIn ℤ U n = ⊥ := by
    have hs : {f : SingularSimplex M n | ∀ t, f t ∈ U} = ∅ :=
      eq_empty_of_forall_notMem fun f hf => hf (vertex 0) (mem_univ _)
    change Finsupp.supported ℤ ℤ {f : SingularSimplex M n | ∀ t, f t ∈ U} = ⊥
    rw [hs, Finsupp.supported_empty]
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at he
  exact ⟨e, by rw [← he, add_sub_cancel]⟩

end

end Novikov
