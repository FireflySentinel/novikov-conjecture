module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.QuasiIso
public import Mathlib.Algebra.Field.Rat

@[expose] public section

noncomputable section

open CategoryTheory

namespace Novikov

universe u

namespace ShortComplex

variable (S : CategoryTheory.ShortComplex (ModuleCat.{u} ℚ))

def cycleClass (a : S.X₂) (ha : S.g a=0) : S.homology :=
  S.homologyπ (S.moduleCatCyclesIso.inv ⟨a,ha⟩)

theorem cycleClass_i (a : S.X₂) (ha : S.g a=0) :
    S.homologyι (cycleClass S a ha) = S.pOpcycles a := by
  have h := ConcreteCategory.congr_hom S.homology_π_ι (S.moduleCatCyclesIso.inv ⟨a,ha⟩)
  have h' := ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles
    (⟨a,ha⟩ : LinearMap.ker S.g.hom)
  change S.homologyι (cycleClass S a ha) = S.pOpcycles (S.iCycles (S.moduleCatCyclesIso.inv ⟨a,ha⟩)) at h
  rw [h]
  exact congrArg S.pOpcycles h'

theorem cycleClass_eq_iff (a b : S.X₂) (ha : S.g a=0) (hb : S.g b=0) :
    cycleClass S a ha = cycleClass S b hb ↔ ∃ x : S.X₁, S.f x = a-b := by
  have hi := (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  exact (hi.eq_iff.symm.trans (by
    rw [cycleClass_i,cycleClass_i]
    exact S.moduleCat_pOpcycles_eq_iff a b))

theorem cycleClass_zero_iff (a : S.X₂) (ha : S.g a=0) :
    cycleClass S a ha = 0 ↔ ∃ x : S.X₁, S.f x = a := by
  have h0 : cycleClass S 0 (map_zero S.g.hom) = 0 := by
    unfold cycleClass
    change S.homologyπ (S.moduleCatCyclesIso.inv 0) = 0
    simp
  rw [← h0,cycleClass_eq_iff,sub_zero]

theorem cycleClass_surjective (b : S.homology) :
    ∃ (a : S.X₂) (ha : S.g a=0), cycleClass S a ha=b := by
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance b
  obtain ⟨x,hx⟩ := (ConcreteCategory.bijective_of_isIso S.moduleCatCyclesIso.inv).2 z
  exact ⟨x.val,x.property,(congrArg S.homologyπ hx).trans hz⟩

variable {S} {T : CategoryTheory.ShortComplex (ModuleCat.{u} ℚ)} (φ : S ⟶ T)

theorem cycle_map (a : S.X₂) (ha : S.g a=0) : T.g (φ.τ₂ a)=0 := by
  have h := ConcreteCategory.congr_hom φ.comm₂₃ a
  change T.g (φ.τ₂ a) = φ.τ₃ (S.g a) at h
  rw [h,ha,map_zero]

theorem cycleClass_map (a : S.X₂) (ha : S.g a=0) :
    CategoryTheory.ShortComplex.homologyMap φ (cycleClass S a ha) =
      cycleClass T (φ.τ₂ a) (cycle_map φ a ha) := by
  have h :
      CategoryTheory.ShortComplex.cyclesMap φ (S.moduleCatCyclesIso.inv ⟨a,ha⟩) =
        T.moduleCatCyclesIso.inv ⟨φ.τ₂ a,cycle_map φ a ha⟩ := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    have hc := ConcreteCategory.congr_hom (CategoryTheory.ShortComplex.cyclesMap_i φ)
      (S.moduleCatCyclesIso.inv ⟨a,ha⟩)
    change T.iCycles (CategoryTheory.ShortComplex.cyclesMap φ (S.moduleCatCyclesIso.inv ⟨a,ha⟩)) =
      φ.τ₂ (S.iCycles (S.moduleCatCyclesIso.inv ⟨a,ha⟩)) at hc
    rw [hc]
    have h₁ := ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles
      (⟨a,ha⟩ : LinearMap.ker S.g.hom)
    have h₂ := ConcreteCategory.congr_hom T.moduleCatCyclesIso_inv_iCycles
      (⟨φ.τ₂ a,cycle_map φ a ha⟩ : LinearMap.ker T.g.hom)
    change S.iCycles (S.moduleCatCyclesIso.inv ⟨a,ha⟩) = a at h₁
    change T.iCycles (T.moduleCatCyclesIso.inv ⟨φ.τ₂ a,cycle_map φ a ha⟩) = φ.τ₂ a at h₂
    rw [h₁,h₂]
  have hc := ConcreteCategory.congr_hom (CategoryTheory.ShortComplex.homologyπ_naturality φ)
    (S.moduleCatCyclesIso.inv ⟨a,ha⟩)
  exact hc.trans (congrArg T.homologyπ h)

theorem quasiIso_boundary_lift [CategoryTheory.ShortComplex.QuasiIso φ]
    (a : S.X₂) (ha : S.g a=0) (ht : ∃ t : T.X₁, T.f t=φ.τ₂ a) :
    ∃ t : S.X₁, S.f t=a := by
  have hz := (cycleClass_zero_iff T (φ.τ₂ a) (cycle_map φ a ha)).mpr ht
  rw [← cycleClass_map φ a ha] at hz
  have h' := (ConcreteCategory.bijective_of_isIso (CategoryTheory.ShortComplex.homologyMap φ)).1
    (hz.trans (map_zero _).symm)
  exact (cycleClass_zero_iff S a ha).mp h'

theorem quasiIso_cycle_lift [CategoryTheory.ShortComplex.QuasiIso φ] (b : T.X₂) (hb : T.g b=0) :
    ∃ a : S.X₂, S.g a=0 ∧ ∃ t : T.X₁, T.f t=b-φ.τ₂ a := by
  obtain ⟨q,hq⟩ := (ConcreteCategory.bijective_of_isIso (CategoryTheory.ShortComplex.homologyMap φ)).2
    (cycleClass T b hb)
  obtain ⟨a,ha,rfl⟩ := cycleClass_surjective S q
  rw [cycleClass_map] at hq
  exact ⟨a,ha,(cycleClass_eq_iff T b (φ.τ₂ a) hb (cycle_map φ a ha)).mp hq.symm⟩

theorem quasiIso_of_cycle_lift
    (hinj : ∀ (a : S.X₂) (_ : S.g a=0),
      (∃ t : T.X₁, T.f t=φ.τ₂ a) → ∃ t : S.X₁, S.f t=a)
    (hsurj : ∀ (b : T.X₂) (_ : T.g b=0),
      ∃ a : S.X₂, S.g a=0 ∧ ∃ t : T.X₁, T.f t=b-φ.τ₂ a) :
    CategoryTheory.ShortComplex.QuasiIso φ := by
  rw [CategoryTheory.ShortComplex.quasiIso_iff]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply (injective_iff_map_eq_zero (CategoryTheory.ShortComplex.homologyMap φ).hom).mpr
    intro q hq
    obtain ⟨a,ha,rfl⟩ := cycleClass_surjective S q
    change CategoryTheory.ShortComplex.homologyMap φ (cycleClass S a ha)=0 at hq
    rw [cycleClass_map] at hq
    exact (cycleClass_zero_iff S a ha).mpr
      (hinj a ha ((cycleClass_zero_iff T _ _).mp hq))
  · intro q
    obtain ⟨b,hb,rfl⟩ := cycleClass_surjective T q
    obtain ⟨a,ha,ht⟩ := hsurj b hb
    refine ⟨cycleClass S a ha,?_⟩
    rw [cycleClass_map]
    exact ((cycleClass_eq_iff T b (φ.τ₂ a) hb (cycle_map φ a ha)).mpr ht).symm

end ShortComplex

end Novikov
