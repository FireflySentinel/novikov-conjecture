module

public import Novikov.PuncturedProduct
public import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
public import Mathlib.Topology.Piecewise
public import Mathlib.Algebra.Category.ModuleCat.Products

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex Convexity
open scoped Classical Simplicial BigOperators Topology unitInterval ContinuousMap

namespace Novikov

abbrev puncturedReal := puncturedSpace ℝ

def positivePuncturedReal : Set puncturedReal := {x | 0 < (x : ℝ)}

lemma positivePuncturedReal_clopen : IsClopen positivePuncturedReal := by
  constructor
  · rw [←isOpen_compl_iff]
    have h : positivePuncturedRealᶜ = Set.ofPred (fun x : puncturedReal => (x : ℝ) < 0) := by
      ext x
      change ¬0 < (x : ℝ) ↔ (x : ℝ)<0
      constructor
      · intro h
        exact lt_of_le_of_ne (le_of_not_gt h) x.2
      · exact fun h => not_lt_of_ge h.le
    rw [h]
    exact isOpen_lt continuous_subtype_val continuous_const
  · exact isOpen_lt continuous_const continuous_subtype_val

def puncturedRealSign : C(puncturedReal,Bool) where
  toFun x := if 0 < (x : ℝ) then true else false
  continuous_toFun := Continuous.if (p := fun x : puncturedReal => 0 < (x : ℝ)) (by
    change ∀ x ∈ frontier positivePuncturedReal, true = false
    rw [positivePuncturedReal_clopen.frontier_eq]
    simp) continuous_const continuous_const

def puncturedRealSignPoint : C(Bool,puncturedReal) where
  toFun b := if b then ⟨1,one_ne_zero⟩ else ⟨-1,by norm_num⟩
  continuous_toFun := continuous_of_discreteTopology

lemma puncturedRealSignPoint_positive (x : puncturedReal) (hx : 0 < (x : ℝ)) :
    (puncturedRealSignPoint (puncturedRealSign x) : ℝ) = 1 := by
  simp [puncturedRealSign,puncturedRealSignPoint,hx]

lemma puncturedRealSignPoint_negative (x : puncturedReal) (hx : (x : ℝ) < 0) :
    (puncturedRealSignPoint (puncturedRealSign x) : ℝ) = -1 := by
  simp [puncturedRealSign,puncturedRealSignPoint,not_lt_of_ge hx.le]

def puncturedRealSignHomotopyEquiv : puncturedReal ≃ₕ Bool where
  toFun := puncturedRealSign
  invFun := puncturedRealSignPoint
  left_inv := ⟨{
    toFun := fun t => ⟨(1-(t.1 : ℝ)) * (puncturedRealSignPoint (puncturedRealSign t.2) : ℝ)+(t.1 : ℝ)*(t.2 : ℝ),by
      rcases lt_or_gt_of_ne t.2.2 with h | h
      · rw [puncturedRealSignPoint_negative t.2 h]
        have ht := t.1.2
        have hh : (1-(t.1:ℝ)) * (-1) + (t.1:ℝ)*(t.2:ℝ) < 0 := by
          rcases eq_or_lt_of_le ht.1 with h0 | h0
          · rw [←h0]; norm_num
          · have hh₁ := mul_neg_of_pos_of_neg h0 h
            have hh₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (show (-1:ℝ) ≤ 0 by norm_num)
            linarith
        exact ne_of_lt hh
      · rw [puncturedRealSignPoint_positive t.2 h]
        have ht := t.1.2
        have hh : 0 < (1-(t.1:ℝ)) * (1:ℝ) + (t.1:ℝ)*(t.2:ℝ) := by
          rcases eq_or_lt_of_le ht.1 with h0 | h0
          · rw [←h0]; norm_num
          · have hh₁ := mul_pos h0 h
            have hh₂ := mul_nonneg (sub_nonneg.mpr ht.2) zero_le_one
            linarith
        exact ne_of_gt hh⟩
    continuous_toFun := by fun_prop
    map_zero_left := by intro x; apply Subtype.ext; simp
    map_one_left := by intro x; apply Subtype.ext; simp
  }⟩
  right_inv := by
    have h : puncturedRealSign.comp puncturedRealSignPoint = ContinuousMap.id Bool := by
      ext b
      cases b <;> norm_num [puncturedRealSign,puncturedRealSignPoint]
    simpa only [h] using (show (ContinuousMap.id Bool).Homotopic (ContinuousMap.id Bool) from ⟨ContinuousMap.Homotopy.refl _⟩)

lemma discreteSingularSimplex_constant {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    (n : ℕ) (s : (TopCat.toSSet.obj (TopCat.of D)) _⦋n⦌) (x y : StdSimplex ℝ (Fin (n+1))) :
    (TopCat.of D).toSSetObjEquiv (op ⦋n⦌) s x = (TopCat.of D).toSSetObjEquiv (op ⦋n⦌) s y := by
  let f := (TopCat.of D).toSSetObjEquiv (op ⦋n⦌) s
  exact (isPreconnected_range f.continuous).subsingleton ⟨x,rfl⟩ ⟨y,rfl⟩

instance discreteSingularDimension (D : Type*) [TopologicalSpace D] [DiscreteTopology D] :
    (TopCat.toSSet.obj (TopCat.of D)).HasDimensionLT 1 where
  degenerate_eq_top n hn := by
    cases n with
    | zero => omega
    | succ n =>
      ext s
      constructor
      · intro _
        exact Set.mem_univ _
      · intro _
        let t := (TopCat.toSSet.obj (TopCat.of D)).δ (0 : Fin (n+2)) s
        have h : s = (TopCat.toSSet.obj (TopCat.of D)).σ (0 : Fin (n+1)) t := by
          apply ((TopCat.of D).toSSetObjEquiv (op ⦋n+1⦌)).injective
          apply ContinuousMap.ext
          intro z
          exact discreteSingularSimplex_constant (n+1) s z _
        rw [h]
        exact SSet.σ_mem_degenerate _ _ _

theorem puncturedRealHomologySuccIsZero (n : ℕ) : IsZero (rationalHomology (TopCat.of puncturedReal) (n+1)) :=
  IsZero.of_iso ((TopCat.toSSet.obj (TopCat.of Bool)).isZero_homology_of_hasDimensionLT rationalCoefficient (n+1) 1 (by omega))
    (rationalHomologyEquivOfHomotopy puncturedRealSignHomotopyEquiv (n+1)).toModuleIso

def boolZerothHomotopyEquiv : ZerothHomotopy Bool ≃ Bool where
  toFun := ZerothHomotopy.lift id (fun _ _ p => by
    have h := (isPreconnected_range p.continuous).subsingleton
    exact h ⟨0,p.source⟩ ⟨1,p.target⟩)
  invFun := ZerothHomotopy.mk
  left_inv x := by induction x; rfl
  right_inv _ := rfl

def boolSingularComponentEquiv : (TopCat.toSSet.obj (TopCat.of Bool)).π₀ ≃ Bool :=
  (TopCat.zerothHomotopyEquiv (X := TopCat.of Bool)).symm.trans boolZerothHomotopyEquiv

def boolHomologyZeroEquiv : rationalHomology (TopCat.of Bool) 0 ≃ₗ[ℚ] (Bool → ℚ) := by
  let S := TopCat.toSSet.obj (TopCat.of Bool)
  letI : Fintype S.π₀ := Fintype.ofEquiv Bool boolSingularComponentEquiv.symm
  exact (S.homology₀Iso rationalCoefficient).toLinearEquiv.trans
    ((ModuleCat.coprodIsoDirectSum (fun _ : S.π₀ => rationalCoefficient)).toLinearEquiv.trans
      ((DirectSum.linearEquivFunOnFintype ℚ S.π₀ (fun _ => rationalCoefficient)).trans
        ((LinearEquiv.piCongrRight (fun _ : S.π₀ => ULift.moduleEquiv)).trans
          (LinearEquiv.piCongrLeft ℚ (fun _ : Bool => ℚ) boolSingularComponentEquiv))))

def puncturedRealHomologyZeroEquiv : rationalHomology (TopCat.of puncturedReal) 0 ≃ₗ[ℚ] (Bool → ℚ) :=
  (rationalHomologyEquivOfHomotopy puncturedRealSignHomotopyEquiv 0).trans boolHomologyZeroEquiv

end Novikov
