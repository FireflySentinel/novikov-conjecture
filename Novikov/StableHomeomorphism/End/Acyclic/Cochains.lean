module

public import Novikov.HomotopySphere.EvenSurgery.Naturality
public import Mathlib.LinearAlgebra.Dual.Defs

@[expose] public section

noncomputable section

open Set Function OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.HomotopySphere.EvenSurgery

namespace Novikov.EndCollar

universe u

variable {X : Type u} [TopologicalSpace X]

theorem exists_primitive_of_relativeCycles (A : Set X) (q : ℕ)
    (hA : ∀ i < q + 2, Subsingleton ((Relative.complex ℤ A).Homology i))
    (φ : Module.Dual ℤ ((Relative.complex ℤ A).M (q + 2)))
    (hφ : ∀ z ∈ (Relative.complex ℤ A).cycles (q + 2), φ z = 0) :
    ∃ ψ : Module.Dual ℤ ((Relative.complex ℤ A).M (q + 1)),
      ∀ c, ψ ((Relative.complex ℤ A).d (q + 1) c) = φ c := by
  let C := Relative.complex ℤ A
  have := projective_relative (R := ℤ) A
  have h0 : Module.Projective ℤ (C.Homology 0) := by
    have := hA 0 (by omega)
    infer_instance
  obtain ⟨t, ht⟩ := exists_retraction_boundaries C (q + 2) h0 (fun i _ hi => hA i hi) (q + 1)
    (by omega)
  have := Module.Projective.of_split (C.boundaries (q + 1)).subtype t (LinearMap.ext ht)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (C.d (q + 1)).rangeRestrict LinearMap.id
    (C.d (q + 1)).surjective_rangeRestrict
  have hs' (y : C.boundaries (q + 1)) : C.d (q + 1) (s y) = y :=
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  refine ⟨(φ.comp s).comp t, fun c => ?_⟩
  have e : t (C.d (q + 1) c) = (C.d (q + 1)).rangeRestrict c := ht ((C.d (q + 1)).rangeRestrict c)
  change φ (s (t (C.d (q + 1) c))) = φ c
  rw [e, ← sub_eq_zero, ← map_sub]
  refine hφ _ ((C.mem_cycles_succ (q + 1) _).2 ?_)
  rw [map_sub, hs']
  exact sub_self _

theorem exists_cocycle_of_functional (B : Set X) (q : ℕ)
    (hB : ∀ i < q + 1, Subsingleton ((Relative.complex ℤ B).Homology i))
    (l : (Relative.complex ℤ B).Homology (q + 1) →ₗ[ℤ] ℤ) :
    ∃ φ : Module.Dual ℤ ((Relative.complex ℤ B).M (q + 1)),
      (∀ c, φ ((Relative.complex ℤ B).d (q + 1) c) = 0) ∧
        ∀ z (hz : z ∈ (Relative.complex ℤ B).cycles (q + 1)),
          φ z = l ((Relative.complex ℤ B).cycleClass z hz) := by
  let C := Relative.complex ℤ B
  have := projective_relative (R := ℤ) B
  have h0 : Module.Projective ℤ (C.Homology 0) := by
    have := hB 0 (by omega)
    infer_instance
  obtain ⟨r, hr⟩ := exists_retraction_cycles C q h0 fun i _ hi => hB i hi
  let cl := (C.boundariesInCycles (q + 1)).mkQ
  refine ⟨l.comp (cl.comp r), fun c => ?_, fun z hz => congrArg (fun w => l (cl w)) (hr ⟨z, hz⟩)⟩
  have hc : C.d (q + 1) c ∈ C.cycles (q + 1) := C.d_mem_cycles (q + 1) c
  have h1 : r (C.d (q + 1) c) = ⟨_, hc⟩ := hr ⟨_, hc⟩
  have h2 : C.cycleClass _ hc = 0 := (C.cycleClass_eq_zero_iff hc).2 ⟨c, rfl⟩
  change l (cl (r (C.d (q + 1) c))) = 0
  rw [h1]
  exact (congrArg l h2).trans (map_zero l)

theorem exists_primitive_of_functional {A B : Set X} (hAB : A ⊆ B) (q : ℕ)
    (hA : ∀ i < q + 2, Subsingleton ((Relative.complex ℤ A).Homology i))
    (hB : ∀ i < q + 2, Subsingleton ((Relative.complex ℤ B).Homology i))
    (hzero : (Relative.inducedMap ℤ A B (ContinuousMap.id X) hAB).homologyMap (q + 2) = 0)
    (l : (Relative.complex ℤ B).Homology (q + 2) →ₗ[ℤ] ℤ) :
    ∃ ψ : Module.Dual ℤ (Chains ℤ X (q + 1)),
      (∀ c ∈ supportedIn ℤ A (q + 1), ψ c = 0) ∧
        (∀ c ∈ supportedIn ℤ B (q + 2), ψ (boundary ℤ (q + 1) c) = 0) ∧
        ∀ c (hc : (supportedComplex ℤ B).projection.f (q + 2) c ∈
          (Relative.complex ℤ B).cycles (q + 2)),
          ψ (boundary ℤ (q + 1) c) = l ((Relative.complex ℤ B).cycleClass _ hc) := by
  obtain ⟨φ, hd, hl⟩ := exists_cocycle_of_functional B (q + 1) hB l
  set ρ := Relative.inducedMap ℤ A B (ContinuousMap.id X) hAB with hρ
  have e (n : ℕ) (c : Chains ℤ X n) :
      ρ.f n ((supportedComplex ℤ A).projection.f n c) =
        (supportedComplex ℤ B).projection.f n c := by
    change (supportedComplex ℤ B).projection.f n (push ℤ (ContinuousMap.id X) n c) = _
    rw [push_id]
  obtain ⟨ψ, hψ⟩ := exists_primitive_of_relativeCycles A q hA (φ.comp (ρ.f (q + 2)))
    fun z hz => by
      have h0 : (Relative.complex ℤ B).cycleClass _ (ρ.maps_cycles hz) = 0 := by
        rw [← ρ.homologyMap_cycleClass hz, hzero, LinearMap.zero_apply]
      change φ (ρ.f (q + 2) z) = 0
      rw [hl _ (ρ.maps_cycles hz), h0, map_zero]
  have key (c : Chains ℤ X (q + 2)) :
      ψ ((supportedComplex ℤ A).projection.f (q + 1) (boundary ℤ (q + 1) c)) =
        φ ((supportedComplex ℤ B).projection.f (q + 2) c) :=
    (hψ _).trans (congrArg φ (e (q + 2) c))
  refine ⟨ψ.comp ((supportedComplex ℤ A).projection.f (q + 1)), fun c hc => ?_, fun c hc => ?_,
    fun c hc => (key c).trans (hl _ hc)⟩
  · have h0 : (supportedComplex ℤ A).projection.f (q + 1) c = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 hc
    change ψ ((supportedComplex ℤ A).projection.f (q + 1) c) = 0
    rw [h0, map_zero]
  · have h0 : (supportedComplex ℤ B).projection.f (q + 2) c = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 hc
    change ψ ((supportedComplex ℤ A).projection.f (q + 1) (boundary ℤ (q + 1) c)) = 0
    rw [key, h0, map_zero]

end Novikov.EndCollar
