module

public import Novikov.WallSurgery.Tori.Tools

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval NNReal Topology.Homotopy

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n : ℕ}

def radialNorm (y : StructureRep k n) (x : y.manifold) : ℝ :=
  ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖

theorem continuous_radialNorm (y : StructureRep k n) : Continuous (radialNorm y) :=
  continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp y.map.continuous))

def outerTarget (k n : ℕ) (a : ℝ) : Set (Target k n) :=
  {z | a < ‖(z.1 : EuclideanSpace ℝ (Fin k))‖}

theorem isOpen_outerTarget (k n : ℕ) (a : ℝ) : IsOpen (outerTarget k n a) :=
  isOpen_lt continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))

theorem exists_outerHomeomorph (y : StructureRep k n) :
    ∃ e : (y.map ⁻¹' outerTarget k n (1 / 2)) ≃ₜ outerTarget k n (1 / 2),
      ∀ x, (e x).1 = y.map x.1 := by
  have hinj : Injective ((outerTarget k n (1 / 2)).restrictPreimage y.map) := by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
    have h' : y.map x = y.map x' := congrArg Subtype.val h
    obtain ⟨a, ha⟩ := exists_collar_eq y hx
    obtain ⟨b, hb⟩ := exists_collar_eq y hx'
    refine Subtype.ext ?_
    change x = x'
    rw [← ha, ← hb]
    refine collar_eq_of_collarPoint_eq y ?_
    rw [← y.collar.map_toFun, ← y.collar.map_toFun, ha, hb, h']
  have hsurj : Surjective ((outerTarget k n (1 / 2)).restrictPreimage y.map) := by
    rintro ⟨z, hz⟩
    obtain ⟨u, -, r, hr, hu⟩ := mem_collarImage_of_lt hz
    choose t ht using fun i => QuotientAddGroup.mk_surjective (z.2 i)
    have h₁ : (0 : ℝ) ≤ 2 * (1 - r) := by linarith [hr.2]
    have h₂ : 2 * (1 - r) < 1 := by linarith [hr.1]
    let a : collarDomain k n ⊤ := ⟨(u, t, ⟨2 * (1 - r), h₁, h₂.le⟩), trivial, h₂⟩
    have ha : (collarPoint a.1 : Target k n) = z := by
      refine Prod.ext (Subtype.ext ?_) (funext ht)
      change (1 - 2 * (1 - r) / 2) • (u : EuclideanSpace ℝ (Fin k)) = z.1
      rw [hu, show 1 - 2 * (1 - r) / 2 = r by ring]
    have e : y.map (y.collar.toFun a) = z := (y.collar.map_toFun a).trans ha
    exact ⟨⟨y.collar.toFun a,
      show y.map (y.collar.toFun a) ∈ outerTarget k n (1 / 2) from e.symm ▸ hz⟩, Subtype.ext e⟩
  exact ⟨(Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed
    y.map.continuous.restrictPreimage
    (y.map.continuous.isClosedMap.restrictPreimage (outerTarget k n (1 / 2))), fun _ => rfl⟩

end Novikov.WallSurgery.Tori
