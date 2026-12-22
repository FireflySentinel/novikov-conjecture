module

public import OAI.Topology.SingularHomology.Excision
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.RepresentationTheory.Basic

@[expose] public section

noncomputable section

open Set Function Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd.Stabilize

universe u

def Deforms {X : Type*} [TopologicalSpace X] (S T U : Set X) : Prop :=
  ∃ H : C(I × S, S), (∀ x, H (0, x) = x) ∧ (∀ x, (H (1, x) : X) ∈ T) ∧
    (∀ θ (x : S), (x : X) ∈ T → H (θ, x) = x) ∧ ∀ θ (x : S), (x : X) ∈ U → (H (θ, x) : X) ∈ U

theorem quasiIso_of_strongDeformation {Z' Z : Type*} [TopologicalSpace Z'] [TopologicalSpace Z]
    (i : C(Z', Z)) (r : C(Z, Z')) (H : C(I × Z, Z)) (h0 : ∀ z, H (0, z) = z)
    (h1 : ∀ z, H (1, z) = i (r z)) (ri : ∀ z, r (i z) = z) :
    (OAI.Topology.SingularHomology.inducedMap ℤ i).QuasiIso := by
  refine Homology.quasiIso_of_homotopy_inverse ℤ i r ?_ ?_
  · rw [show r.comp i = ContinuousMap.id Z' from ContinuousMap.ext ri]
  · exact (show (ContinuousMap.id Z).Homotopic (i.comp r) from ⟨⟨H, h0, h1⟩⟩).symm

section Cover

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : C(E, X)}

def liftIncl (p : C(E, X)) {S T : Set X} (h : T ⊆ S) : C((p ⁻¹' T : Set E), (p ⁻¹' S : Set E)) :=
  ⟨inclusion (preimage_mono h), continuous_inclusion _⟩

def traceSet (p : C(E, X)) (S U : Set X) : Set (p ⁻¹' S : Set E) :=
  Subtype.val ⁻¹' (p ⁻¹' U)

theorem exists_liftDeformation (hp : IsCoveringMap p) {S T U : Set X} (h : Deforms S T U) :
    ∃ H : C(I × (p ⁻¹' S : Set E), (p ⁻¹' S : Set E)), (∀ e, H (0, e) = e) ∧
      (∀ e, p (H (1, e)).1 ∈ T) ∧ (∀ θ (e : (p ⁻¹' S : Set E)), p e.1 ∈ T → H (θ, e) = e) ∧
      ∀ θ (e : (p ⁻¹' S : Set E)), p e.1 ∈ U → p (H (θ, e)).1 ∈ U := by
  obtain ⟨K, K0, K1, KT, KU⟩ := h
  let q : C((p ⁻¹' S : Set E), S) :=
    ⟨fun e => ⟨p e.1, e.2⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let F : C(I × (p ⁻¹' S : Set E), X) :=
    ⟨fun w => (K (w.1, q w.2)).1,
      continuous_subtype_val.comp (K.continuous.comp (continuous_fst.prodMk
        (q.continuous.comp continuous_snd)))⟩
  let f : C((p ⁻¹' S : Set E), E) := ⟨Subtype.val, continuous_subtype_val⟩
  have F0 : ∀ e, F (0, e) = p (f e) := fun e => congrArg Subtype.val (K0 (q e))
  set L := hp.liftHomotopy F f F0 with hL
  have lifts : ∀ θ e, p (L (θ, e)) = (K (θ, q e)).1 := fun θ e =>
    congrFun (hp.liftHomotopy_lifts F f F0) (θ, e)
  have zero : ∀ e, L (0, e) = e.1 := fun e => hp.liftHomotopy_zero F f F0 e
  have mem : ∀ w, L w ∈ p ⁻¹' S := fun w => by
    change p (L (w.1, w.2)) ∈ S
    rw [lifts]
    exact (K (w.1, q w.2)).2
  refine ⟨⟨fun w => ⟨L w, mem w⟩, L.continuous.subtype_mk _⟩, fun e => Subtype.ext (zero e),
    fun e => ?_, fun θ e he => Subtype.ext ?_, fun θ e he => ?_⟩
  · change p (L (1, e)) ∈ T
    rw [lifts]
    exact K1 (q e)
  · change L (θ, e) = e.1
    have key : (fun t => L (t, e)) = fun _ => e.1 := by
      refine hp.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const (funext fun t => ?_) 0 (zero e)
      change p (L (t, e)) = p e.1
      rw [lifts, KT t (q e) he]
      rfl
    exact congrFun key θ
  · change p (L (θ, e)) ∈ U
    rw [lifts]
    exact KU θ (q e) he

theorem quasiIso_liftIncl (hp : IsCoveringMap p) {S T U : Set X} (hTS : T ⊆ S)
    (h : Deforms S T U) :
    (Relative.inducedMap ℤ (traceSet p T U) (traceSet p S U) (liftIncl p hTS)
      (fun _ he => he)).QuasiIso := by
  obtain ⟨H, H0, H1, HT, HU⟩ := exists_liftDeformation hp h
  let r : C((p ⁻¹' S : Set E), (p ⁻¹' T : Set E)) :=
    ⟨fun e => ⟨(H (1, e)).1, H1 e⟩, (continuous_subtype_val.comp (H.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have ri : ∀ e, r (liftIncl p hTS e) = e := fun e => by
    refine Subtype.ext ?_
    change (H (1, liftIncl p hTS e)).1 = e.1
    rw [HT 1 (liftIncl p hTS e) e.2]
    rfl
  refine Relative.quasiIso_of_pair ℤ _ _ _ _
    (quasiIso_of_strongDeformation (liftIncl p hTS) r H H0 (fun e => Subtype.ext rfl) ri) ?_
  have hUT : ∀ e : (p ⁻¹' S : Set E), e ∈ traceSet p S U → r e ∈ traceSet p T U := fun e he =>
    HU 1 e he
  let r' : C(traceSet p S U, traceSet p T U) :=
    ⟨fun e => ⟨r e.1, hUT e.1 e.2⟩, (r.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let H' : C(I × traceSet p S U, traceSet p S U) :=
    ⟨fun w => ⟨H (w.1, w.2.1), HU w.1 w.2.1 w.2.2⟩,
      (H.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  exact quasiIso_of_strongDeformation
    (Relative.restrictMap (traceSet p T U) (traceSet p S U) (liftIncl p hTS) (fun _ he => he)) r' H'
    (fun e => Subtype.ext (H0 e.1)) (fun e => Subtype.ext (Subtype.ext rfl))
    (fun e => Subtype.ext (ri _))

theorem quasiIso_enlarge (hp : IsCoveringMap p) {S : Set X} {U U' : Set X} (hU : U' ⊆ U)
    (h : Deforms (S ∩ U) (S ∩ U') univ) :
    (Relative.inducedMap ℤ (traceSet p S U') (traceSet p S U) (ContinuousMap.id _)
      (fun _ he => hU he)).QuasiIso := by
  obtain ⟨H, H0, H1, HT, -⟩ := exists_liftDeformation (p := p) hp h
  refine Relative.quasiIso_of_pair ℤ _ _ _ _ (fun n => ?_) ?_
  · change Bijective (Homology.map ℤ (ContinuousMap.id (p ⁻¹' S : Set E)) n)
    rw [Homology.map_id]
    exact bijective_id
  let a : C(traceSet p S U, (p ⁻¹' (S ∩ U) : Set E)) :=
    ⟨fun e => ⟨e.1.1, e.1.2, e.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let b : C((p ⁻¹' (S ∩ U) : Set E), traceSet p S U) :=
    ⟨fun e => ⟨⟨e.1, e.2.1⟩, e.2.2⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have mem : ∀ e : traceSet p S U, (H (1, a e)).1 ∈ p ⁻¹' S ∩ p ⁻¹' U' := fun e => H1 (a e)
  let r : C(traceSet p S U, traceSet p S U') :=
    ⟨fun e => ⟨⟨(H (1, a e)).1, (mem e).1⟩, (mem e).2⟩,
      ((continuous_subtype_val.comp (H.continuous.comp
        (continuous_const.prodMk a.continuous))).subtype_mk _).subtype_mk _⟩
  let K : C(I × traceSet p S U, traceSet p S U) :=
    ⟨fun w => b (H (w.1, a w.2)), b.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (a.continuous.comp continuous_snd)))⟩
  refine quasiIso_of_strongDeformation (Relative.restrictMap (traceSet p S U') (traceSet p S U)
    (ContinuousMap.id _) (fun _ he => hU he)) r K (fun e => ?_) (fun e => ?_) (fun e => ?_)
  · change b (H (0, a e)) = e
    rw [H0]
    rfl
  · rfl
  · refine Subtype.ext (Subtype.ext ?_)
    change (H (1, a ((Relative.restrictMap (traceSet p S U') (traceSet p S U) (ContinuousMap.id _)
      (fun _ he => hU he)) e))).1 = e.1.1
    rw [HT 1 (a ((Relative.restrictMap (traceSet p S U') (traceSet p S U) (ContinuousMap.id _)
      (fun _ he => hU he)) e)) ⟨show p e.1.1 ∈ S from e.1.2, show p e.1.1 ∈ U' from e.2⟩]
    rfl

theorem exists_liftRetraction [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) {K : Set X} (ρ : C(X, X)) (hρ : ∀ x, ρ x ∈ K)
    (hK : ∀ x ∈ K, ρ x = x) [PathConnectedSpace (p ⁻¹' K : Set E)] :
    ∃ r : C(E, (p ⁻¹' K : Set E)), ∀ e : (p ⁻¹' K : Set E), r e.1 = e := by
  obtain ⟨e₀⟩ : Nonempty (p ⁻¹' K : Set E) := PathConnectedSpace.nonempty
  obtain ⟨F, ⟨F0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts (ρ.comp p) e₀.1 e₀.1
    (hK _ e₀.2).symm
  have lifts : ∀ e, p (F e) = ρ (p e) := fun e => congrFun hF e
  have mem : ∀ e, F e ∈ p ⁻¹' K := fun e => by
    change p (F e) ∈ K
    rw [lifts]
    exact hρ _
  refine ⟨⟨fun e => ⟨F e, mem e⟩, F.continuous.subtype_mk _⟩, fun e => Subtype.ext ?_⟩
  have key : (fun e : (p ⁻¹' K : Set E) => F e.1) = Subtype.val := by
    refine hp.eq_of_comp_eq (F.continuous.comp continuous_subtype_val) continuous_subtype_val
      (funext fun a => ?_) e₀ F0
    change p (F a.1) = p a.1
    rw [lifts, hK _ a.2]
  exact congrFun key e

end Cover

end Novikov.WallSurgery.Odd.Stabilize
