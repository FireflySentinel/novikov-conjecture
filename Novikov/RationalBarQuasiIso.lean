module

public import Novikov.RationalBarAcyclic
public import Novikov.ModuleShortComplexHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Classical DirectSum

namespace Novikov

universe u

variable {K L : HomologicalComplex₂ (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℤ)}
    (φ : K ⟶ L)

private theorem columnV_comp_unit_inv (K : HomologicalComplex₂ (ModuleCat.{u} ℚ)
    (ComplexShape.down ℕ) (ComplexShape.down ℤ)) (n m : ℤ) (p : ℕ)
    (x : TotalColumn K n p) :
    ((((-1:ℤˣ)^p)⁻¹ : ℤˣ) : ℤ) • columnV K n m p x =
      (K.X p).d (n-(p:ℤ)) (m-(p:ℤ)) x := by
  let u : ℤˣ := (-1)^p
  change ((u⁻¹ : ℤˣ) : ℤ) • ((u : ℤ) • (K.X p).d (n-(p:ℤ)) (m-(p:ℤ)) x) = _
  rw [smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

theorem columnV_is_cycle (K : HomologicalComplex₂ (ModuleCat.{u} ℚ)
    (ComplexShape.down ℕ) (ComplexShape.down ℤ)) (n : ℤ) (p : ℕ)
    (x : TotalColumn K n p) :
    columnV K n (n-1) p x=0 ↔ (K.X p).d (n-(p:ℤ)) ((n-1)-(p:ℤ)) x=0 := by
  constructor
  · intro h
    rw [← columnV_comp_unit_inv K n (n-1) p x,h,smul_zero]
  · intro h
    change (((-1:ℤˣ)^p : ℤˣ) : ℤ) • (K.X p).d (n-(p:ℤ)) ((n-1)-(p:ℤ)) x = 0
    rw [h,smul_zero]

theorem columnV_is_boundary (K : HomologicalComplex₂ (ModuleCat.{u} ℚ)
    (ComplexShape.down ℕ) (ComplexShape.down ℤ)) (n : ℤ) (p : ℕ)
    (x : TotalColumn K n p) :
    (∃ t : TotalColumn K (n+1) p, columnV K (n+1) n p t=x) ↔
      ∃ t : TotalColumn K (n+1) p, (K.X p).d ((n+1)-(p:ℤ)) (n-(p:ℤ)) t=x := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨(((-1:ℤˣ)^p:ℤˣ):ℤ) • t,?_⟩
    rw [map_zsmul,← ht]
    rfl
  · rintro ⟨t,ht⟩
    refine ⟨((((-1:ℤˣ)^p)⁻¹:ℤˣ):ℤ) • t,?_⟩
    rw [map_zsmul,columnV_comp_unit_inv,ht]

theorem columnBicomplexMap_verticalQuasiIso (h : ∀ p, QuasiIso (φ.f p)) :
    (columnBicomplexMap φ).IsVerticalQuasiIso := by
  have h₁ (n : ℤ) (p : ℕ) :
      CategoryTheory.ShortComplex.QuasiIso
        ((shortComplexFunctor' (ModuleCat.{u} ℚ) (ComplexShape.down ℤ)
          ((n+1)-(p:ℤ)) (n-(p:ℤ)) ((n-1)-(p:ℤ))).map (φ.f p)) := by
    let hq := h p
    exact (quasiIsoAt_iff' (φ.f p) _ _ _ (by simp; omega) (by simp; omega)).mp inferInstance
  constructor
  · intro n p a ha ht
    change columnV K n (n-1) p a=0 at ha
    change (∃ t : TotalColumn L (n+1) p, columnV L (n+1) n p t=(φ.f p).f (n-(p:ℤ)) a) at ht
    change ∃ t : TotalColumn K (n+1) p, columnV K (n+1) n p t=a
    let ψ := (shortComplexFunctor' (ModuleCat.{u} ℚ) (ComplexShape.down ℤ)
        ((n+1)-(p:ℤ)) (n-(p:ℤ)) ((n-1)-(p:ℤ))).map (φ.f p)
    let hq : CategoryTheory.ShortComplex.QuasiIso ψ := h₁ n p
    exact (columnV_is_boundary K n p a).mpr
      (ShortComplex.quasiIso_boundary_lift ψ
        a ((columnV_is_cycle K n p a).mp ha) ((columnV_is_boundary L n p _).mp ht))
  · intro n p b hb
    change columnV L n (n-1) p b=0 at hb
    let ψ := (shortComplexFunctor' (ModuleCat.{u} ℚ) (ComplexShape.down ℤ)
        ((n+1)-(p:ℤ)) (n-(p:ℤ)) ((n-1)-(p:ℤ))).map (φ.f p)
    let hq : CategoryTheory.ShortComplex.QuasiIso ψ := h₁ n p
    obtain ⟨a,ha,ht⟩ := ShortComplex.quasiIso_cycle_lift ψ b ((columnV_is_cycle L n p b).mp hb)
    exact ⟨a,(columnV_is_cycle K n p a).mpr ha,(columnV_is_boundary L n p _).mpr ht⟩

theorem totalQuasiIso_of_columns (h : ∀ p, QuasiIso (φ.f p)) :
    QuasiIso (HomologicalComplex₂.total.map φ (ComplexShape.down ℤ)) := by
  have hcolumn : QuasiIso (columnBicomplexMap φ).totalMap :=
    (columnBicomplexMap φ).totalMap_quasiIso
      ((columnBicomplexMap φ).isRowQuasiIso_of_vertical (columnBicomplexMap_verticalQuasiIso φ h))
  apply (quasiIso_iff_comp_right _ (columnTotalIso L).hom).mp
  rw [columnTotalIso_natural]
  infer_instance

end Novikov
