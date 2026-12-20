module

public import Novikov.OperatorMultiplication
public import Novikov.Projection

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance instRealOperatorTimeIdeal : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

variable (hc : TestMulCongruence R τ α p)

def timeIdeal (S : Set Side) : letI := operatorRing hc; Ideal (OperatorAlgebra R τ α p) := by
  letI := operatorRing hc
  exact {
    carrier := {x | ∃ a : AdmissibleSeries, (∀ s ∈ S, HasSideSupport a.1 s 2) ∧ ofSeries R τ α p a = x}
    zero_mem' := by
      refine ⟨AdmissibleSeries.zero,?_,ofSeries_zero _ _ _ _⟩
      intro s _ m q hq
      simp [AdmissibleSeries.zero,zeroRaw] at hq
    add_mem' := by
      rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a.add b,fun s hs => sumRaw_sideSupport _ _ _ _ (ha s hs) (hb s hs),ofSeries_add _ _ _ _ _ _⟩
    smul_mem' := by
      rintro x _ ⟨b,hb,rfl⟩
      obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p x
      exact ⟨a.mul b,fun s hs => mulRaw_sideSupport_right _ _ _ _ (hb s hs),ofSeries_mul hc a b⟩ }

theorem timeIdeal_isTwoSided (S : Set Side) : letI := operatorRing hc; (timeIdeal hc S).IsTwoSided := by
    let := operatorRing hc
    constructor
    rintro _ x ⟨a,ha,rfl⟩
    obtain ⟨b,rfl⟩ := ofSeries_surjective R τ α p x
    exact ⟨a.mul b,fun s hs => mulRaw_sideSupport_left _ _ _ _ (ha s hs),ofSeries_mul hc a b⟩

theorem mem_timeIdeal_singleton (s : Side) (x : OperatorAlgebra R τ α p) :
    x ∈ timeIdeal hc {s} ↔ ∃ a : AdmissibleSeries, HasSideSupport a.1 s 2 ∧ ofSeries R τ α p a = x := by
  change (∃ a : AdmissibleSeries, (∀ t ∈ ({s} : Set Side), HasSideSupport a.1 t 2) ∧
    ofSeries R τ α p a = x) ↔ _
  simp only [Set.mem_singleton_iff,forall_eq]

theorem timeIdeal_star_mem (hs : TestStarCongruence R τ α p) (s : Side) {x : OperatorAlgebra R τ α p}
    (hx : x ∈ timeIdeal hc {s}) : star x ∈ timeIdeal hc {s.other} := by
  obtain ⟨a,ha,rfl⟩ := (mem_timeIdeal_singleton hc s x).1 hx
  exact (mem_timeIdeal_singleton hc _ _).2 ⟨a.star,starRaw_sideSupport _ _ _ ha,ofSeries_star hs _⟩

theorem projectionIdeal_le_both :
    letI := operatorRing hc
    projectionIdeal (timeIdeal hc {.x}) (timeIdeal hc {.y}) ≤ timeIdeal hc Set.univ := by
  let := operatorRing hc
  apply sup_le
  · apply Ideal.mul_le.mpr
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := (mem_timeIdeal_singleton hc .x _).1 hx
    obtain ⟨b,hb,rfl⟩ := (mem_timeIdeal_singleton hc .y _).1 hy
    refine ⟨a.mul b,?_,ofSeries_mul hc a b⟩
    rintro (_|_) _
    · exact mulRaw_sideSupport_left _ _ _ _ ha
    · exact mulRaw_sideSupport_right _ _ _ _ hb
  · apply Ideal.mul_le.mpr
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := (mem_timeIdeal_singleton hc .y _).1 hx
    obtain ⟨b,hb,rfl⟩ := (mem_timeIdeal_singleton hc .x _).1 hy
    refine ⟨a.mul b,?_,ofSeries_mul hc a b⟩
    rintro (_|_) _
    · exact mulRaw_sideSupport_right _ _ _ _ hb
    · exact mulRaw_sideSupport_left _ _ _ _ ha

end Novikov.PathCalculus
