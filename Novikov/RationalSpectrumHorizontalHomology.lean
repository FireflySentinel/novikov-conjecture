module

public import Novikov.RationalSpectrumBar
public import Novikov.HigherSignature
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped Classical DirectSum

namespace Novikov.RationalSpectrumBicomplex

universe u

variable (A : RationalSpectrumBicomplex.{u})

def horizontalOutDegree (n : ℤ) : ℕ → ℤ
  | 0 => n
  | _+1 => n-1

def horizontalOut (n : ℤ) : (p : ℕ) → A.X n p →ₗ[ℚ] A.X (horizontalOutDegree n p) (p-1)
  | 0 => 0
  | p+1 => A.h n (n-1) p

abbrev HorizontalCycles (n : ℤ) (p : ℕ) :=
  LinearMap.ker (A.horizontalOut n p)

def horizontalBoundary (n : ℤ) (p : ℕ) :
    A.X (n+1) (p+1) →ₗ[ℚ] A.HorizontalCycles n p :=
  (A.h (n+1) n p).codRestrict _ (fun w => by
    apply LinearMap.mem_ker.mpr
    cases p with
    | zero => rfl
    | succ p => exact A.hh (n+1) n (n-1) p w)

abbrev HorizontalRowHomology (n : ℤ) (p : ℕ) :=
  A.HorizontalCycles n p ⧸ LinearMap.range (A.horizontalBoundary n p)

def horizontalShortComplex (n : ℤ) (p : ℕ) : CategoryTheory.ShortComplex (ModuleCat.{u} ℚ) :=
  CategoryTheory.ShortComplex.mk (ModuleCat.ofHom (A.h (n+1) n p))
    (ModuleCat.ofHom (A.horizontalOut n p)) (by
      apply ModuleCat.hom_ext
      ext x
      exact LinearMap.mem_ker.mp (A.horizontalBoundary n p x).property)

attribute [local implicit_reducible] ShortComplex.moduleCatLeftHomologyData

def horizontalShortComplexHomologyEquiv (n : ℤ) (p : ℕ) :
    A.HorizontalRowHomology n p ≃ₗ[ℚ] (A.horizontalShortComplex n p).homology :=
  (A.horizontalShortComplex n p).moduleCatHomologyIso.toLinearEquiv.symm

variable (hv : ∀ n m p, A.v n m p = 0)

include hv in
theorem horizontal_row_cycle_of_total (n : ℤ) (z : A.explicitTotalCycles n) (p : ℕ) :
    z.val p ∈ A.HorizontalCycles n p := by
  apply LinearMap.mem_ker.mpr
  cases p with
  | zero => rfl
  | succ p =>
    have hz := congrArg (fun a : A.Total (n-1) => a p) (LinearMap.mem_ker.mp z.property)
    change A.h n (n-1) p (z.val (p+1)) = 0
    simpa only [A.differential_component, hv, LinearMap.zero_apply, zero_add, DFinsupp.zero_apply] using hz

include hv in
def horizontalCycleSum (n : ℤ) :
    (⨁ p, A.HorizontalCycles n p) →ₗ[ℚ] A.explicitTotalCycles n :=
  (DirectSum.lmap (fun p => (LinearMap.ker (A.horizontalOut n p)).subtype)).codRestrict _
    (fun x => by
      apply LinearMap.mem_ker.mpr
      apply DFinsupp.ext
      intro p
      rw [A.differential_component, hv, LinearMap.zero_apply, zero_add, DFinsupp.zero_apply]
      exact LinearMap.mem_ker.mp (x (p+1)).property)

@[simp]
theorem horizontalCycleSum_apply (n : ℤ) (x : ⨁ p, A.HorizontalCycles n p) (p : ℕ) :
    (A.horizontalCycleSum hv n x).val p = (x p).val := rfl

theorem horizontalCycleSum_bijective (n : ℤ) :
    Function.Bijective (A.horizontalCycleSum hv n) := by
  constructor
  · intro x y h
    apply DFinsupp.ext
    intro p
    apply Subtype.ext
    exact congrArg (fun z : A.explicitTotalCycles n => z.val p) h
  · intro z
    let x : ⨁ p, A.HorizontalCycles n p :=
      DFinsupp.mk z.val.support (fun p => ⟨z.val p.val, A.horizontal_row_cycle_of_total hv n z p.val⟩)
    refine ⟨x, Subtype.ext ?_⟩
    apply DFinsupp.ext
    intro p
    rw [A.horizontalCycleSum_apply]
    unfold x
    rw [DFinsupp.mk_apply]
    split_ifs with hp
    · rfl
    · exact (DFinsupp.notMem_support_iff.mp hp).symm

def horizontalCycleEquiv (n : ℤ) :
    (⨁ p, A.HorizontalCycles n p) ≃ₗ[ℚ] A.explicitTotalCycles n :=
  LinearEquiv.ofBijective (A.horizontalCycleSum hv n) (A.horizontalCycleSum_bijective hv n)

@[simp]
theorem horizontalCycleEquiv_symm_component (n : ℤ) (z : A.explicitTotalCycles n) (p : ℕ) :
    ((A.horizontalCycleEquiv hv n).symm z p).val = z.val p := by
  have h := congrArg (fun w : A.explicitTotalCycles n => w.val p)
    ((A.horizontalCycleEquiv hv n).apply_symm_apply z)
  exact h

def horizontalHomologyClass (n : ℤ) :
    A.explicitTotalCycles n →ₗ[ℚ] ⨁ p, A.HorizontalRowHomology n p :=
  (DirectSum.lmap (fun p => (LinearMap.range (A.horizontalBoundary n p)).mkQ)).comp
    (A.horizontalCycleEquiv hv n).symm.toLinearMap

theorem horizontalHomologyClass_apply (n : ℤ) (z : A.explicitTotalCycles n) (p : ℕ) :
    A.horizontalHomologyClass hv n z p =
      (LinearMap.range (A.horizontalBoundary n p)).mkQ ((A.horizontalCycleEquiv hv n).symm z p) := rfl

theorem horizontalHomologyClass_surjective (n : ℤ) :
    Function.Surjective (A.horizontalHomologyClass hv n) :=
  ((DirectSum.lmap_surjective (fun p => (LinearMap.range (A.horizontalBoundary n p)).mkQ)).mpr (fun p =>
    Submodule.mkQ_surjective (LinearMap.range (A.horizontalBoundary n p)))).comp
    (A.horizontalCycleEquiv hv n).symm.surjective

def horizontalBoundaryInputShift (n : ℤ) :
    (⨁ p, A.X (n+1) (p+1)) →ₗ[ℚ] A.Total (n+1) :=
  DirectSum.toModule ℚ ℕ _ fun p =>
    DirectSum.lof ℚ ℕ (fun q => (A.X (n+1) q : Type u)) (p+1)

@[simp]
theorem horizontalBoundaryInputShift_succ (n : ℤ)
    (w : ⨁ p, A.X (n+1) (p+1)) (p : ℕ) :
    A.horizontalBoundaryInputShift n w (p+1) = w p := by
  induction w using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add]
    change A.horizontalBoundaryInputShift n x (p+1) + A.horizontalBoundaryInputShift n y (p+1) =
      x p + y p
    rw [hx, hy]
  | of q w =>
    change A.horizontalBoundaryInputShift n (DirectSum.lof ℚ ℕ
      (fun q => (A.X (n+1) (q+1) : Type u)) q w) (p+1) =
      (DirectSum.lof ℚ ℕ (fun q => (A.X (n+1) (q+1) : Type u)) q w) p
    rw [horizontalBoundaryInputShift, DirectSum.toModule_lof]
    by_cases h : q = p
    · subst q
      simp
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm (Nat.succ_ne_succ_iff.mpr h)),
        DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]

theorem horizontalHomologyClass_kernel (n : ℤ) :
    LinearMap.ker (A.horizontalHomologyClass hv n) = A.explicitTotalBoundaries n := by
  ext z
  constructor
  · intro hz
    let x := (A.horizontalCycleEquiv hv n).symm z
    have hx (p : ℕ) : x p ∈ LinearMap.range (A.horizontalBoundary n p) := by
      have h := congrArg (fun w : ⨁ p, A.HorizontalRowHomology n p => w p)
        (LinearMap.mem_ker.mp hz)
      rw [A.horizontalHomologyClass_apply] at h
      exact (Submodule.Quotient.mk_eq_zero _).mp h
    have hx' : x ∈ LinearMap.range (DFinsupp.mapRange.linearMap (A.horizontalBoundary n)) := by
      rw [DFinsupp.range_mapRangeLinearMap]
      exact fun p _ => hx p
    obtain ⟨w, hw⟩ := hx'
    refine ⟨A.horizontalBoundaryInputShift n w, Subtype.ext ?_⟩
    ext p
    have e := congrArg (fun s : ⨁ p, A.HorizontalCycles n p => (s p).val) hw
    change A.h (n+1) n p (w p) = (x p).val at e
    change A.differential (n+1) n (A.horizontalBoundaryInputShift n w) p = z.val p
    rw [A.differential_component, hv, LinearMap.zero_apply, zero_add, A.horizontalBoundaryInputShift_succ, e]
    exact A.horizontalCycleEquiv_symm_component hv n z p
  · rintro ⟨w, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext p
    rw [A.horizontalHomologyClass_apply]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨w (p+1), Subtype.ext ?_⟩
    rw [A.horizontalCycleEquiv_symm_component]
    change A.h (n+1) n p (w (p+1)) = A.differential (n+1) n w p
    rw [A.differential_component, hv, LinearMap.zero_apply, zero_add]

def totalHomologyShortComplexIso (n : ℤ) :
    A.totalChainComplex.homology n ≅ (A.totalChainComplex.sc' (n+1) n (n-1)).homology :=
  (homologyFunctorIso' (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) (n+1) n (n-1)
    ((ComplexShape.down ℤ).prev_eq' (by rfl))
    ((ComplexShape.down ℤ).next_eq' (by change n - 1 + 1 = n; omega))).app A.totalChainComplex

include hv in
def horizontalTotalQuotientMap (n : ℤ) :
    (A.explicitTotalCycles n ⧸ A.explicitTotalBoundaries n) →ₗ[ℚ] ⨁ p, A.HorizontalRowHomology n p := by
  let f := A.horizontalHomologyClass hv n
  have wellDefined (x y : A.explicitTotalCycles n)
      (h : (A.explicitTotalBoundaries n).quotientRel x y) : f x = f y := by
    have hq : (A.explicitTotalBoundaries n).mkQ x = (A.explicitTotalBoundaries n).mkQ y := Quotient.sound h
    have hk : x-y ∈ LinearMap.ker f := by
      change x-y ∈ LinearMap.ker (A.horizontalHomologyClass hv n)
      rw [A.horizontalHomologyClass_kernel]
      exact (Submodule.Quotient.eq _).mp hq
    exact eq_of_sub_eq_zero ((map_sub f x y).symm.trans (LinearMap.mem_ker.mp hk))
  refine { toFun := Quotient.lift f wellDefined, map_add' := ?_, map_smul' := ?_ }
  · rintro ⟨x⟩ ⟨y⟩
    exact map_add f x y
  · intro r
    rintro ⟨x⟩
    exact map_smul f r x

theorem horizontalTotalQuotientMap_mk (n : ℤ) (z : A.explicitTotalCycles n) :
    A.horizontalTotalQuotientMap hv n ((A.explicitTotalBoundaries n).mkQ z) =
      A.horizontalHomologyClass hv n z := rfl

theorem horizontalTotalQuotientMap_bijective (n : ℤ) :
    Function.Bijective (A.horizontalTotalQuotientMap hv n) := by
  constructor
  · intro a b h
    obtain ⟨z,rfl⟩ := (A.explicitTotalBoundaries n).mkQ_surjective a
    obtain ⟨w,rfl⟩ := (A.explicitTotalBoundaries n).mkQ_surjective b
    rw [A.horizontalTotalQuotientMap_mk, A.horizontalTotalQuotientMap_mk] at h
    apply (Submodule.Quotient.eq _).mpr
    rw [← A.horizontalHomologyClass_kernel hv n]
    exact LinearMap.mem_ker.mpr (by rw [map_sub, h, sub_self])
  · intro z
    obtain ⟨w,rfl⟩ := A.horizontalHomologyClass_surjective hv n z
    exact ⟨(A.explicitTotalBoundaries n).mkQ w, A.horizontalTotalQuotientMap_mk hv n w⟩

def horizontalTotalHomologyEquiv (n : ℤ) :
    (A.totalChainComplex.homology n : Type u) ≃ₗ[ℚ] ⨁ p, A.HorizontalRowHomology n p :=
  let S := A.totalChainComplex.sc' (n+1) n (n-1)
  let h₁ : (A.totalChainComplex.homology n : Type u) ≃ₗ[ℚ]
      A.explicitTotalCycles n ⧸ A.explicitTotalBoundaries n :=
    (A.totalHomologyShortComplexIso n ≪≫ S.moduleCatHomologyIso).toLinearEquiv
  h₁.trans (LinearEquiv.ofBijective (A.horizontalTotalQuotientMap hv n)
    (A.horizontalTotalQuotientMap_bijective hv n))

def totalCycleClass (n : ℤ) : A.explicitTotalCycles n →ₗ[ℚ] A.totalChainComplex.homology n :=
  (A.totalHomologyShortComplexIso n).inv.hom.comp
    (shortComplexHomologyClass (A.totalChainComplex.sc' (n+1) n (n-1)))

theorem totalCycleClass_surjective (n : ℤ) : Function.Surjective (A.totalCycleClass n) :=
  (A.totalHomologyShortComplexIso n).toLinearEquiv.symm.surjective.comp
    (shortComplexHomologyClass_surjective _)

theorem horizontalTotalHomologyEquiv_class (n : ℤ) (z : A.explicitTotalCycles n) :
    A.horizontalTotalHomologyEquiv hv n (A.totalCycleClass n z) =
      A.horizontalHomologyClass hv n z := by
  let S := A.totalChainComplex.sc' (n+1) n (n-1)
  let e := A.totalHomologyShortComplexIso n
  let k := S.moduleCatHomologyIso
  have h₁ : (e ≪≫ k).toLinearEquiv (A.totalCycleClass n z) = (A.explicitTotalBoundaries n).mkQ z := by
    have he := ConcreteCategory.congr_hom e.inv_hom_id (shortComplexHomologyClass S z)
    change e.hom (e.inv (shortComplexHomologyClass S z)) = shortComplexHomologyClass S z at he
    change k.hom (e.hom (e.inv (shortComplexHomologyClass S z))) = _
    rw [he]
    exact ConcreteCategory.congr_hom k.inv_hom_id ((A.explicitTotalBoundaries n).mkQ z)
  change A.horizontalTotalQuotientMap hv n ((e ≪≫ k).toLinearEquiv (A.totalCycleClass n z)) = _
  exact (congrArg (A.horizontalTotalQuotientMap hv n) h₁).trans
    (A.horizontalTotalQuotientMap_mk hv n z)

variable {A} {B : RationalSpectrumBicomplex.{u}} (f : Map A B)

def Map.horizontalCycleMap (n : ℤ) (p : ℕ) :
    A.HorizontalCycles n p →ₗ[ℚ] B.HorizontalCycles n p :=
  (f.component n p).restrict (fun x hx => by
    apply LinearMap.mem_ker.mpr
    cases p with
    | zero => rfl
    | succ p =>
      change B.h n (n-1) p (f.component n (p+1) x) = 0
      rw [f.comm_h, show A.h n (n-1) p x = 0 from LinearMap.mem_ker.mp hx, map_zero])

def Map.horizontalRowHomologyMap (n : ℤ) (p : ℕ) :
    A.HorizontalRowHomology n p →ₗ[ℚ] B.HorizontalRowHomology n p :=
  (LinearMap.range (A.horizontalBoundary n p)).mapQ
    (LinearMap.range (B.horizontalBoundary n p)) (f.horizontalCycleMap n p)
    (by
      rintro _ ⟨w, rfl⟩
      refine ⟨f.component (n+1) (p+1) w, Subtype.ext ?_⟩
      exact f.comm_h (n+1) n p w)

theorem Map.totalCycleClass_natural (n : ℤ) (z : A.explicitTotalCycles n) :
    homologyMap f.totalMap n (A.totalCycleClass n z) =
      B.totalCycleClass n (f.explicitTotalCycleMap n z) := by
  let e := homologyFunctorIso' (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) (n+1) n (n-1)
    ((ComplexShape.down ℤ).prev_eq' (by rfl))
    ((ComplexShape.down ℤ).next_eq' (by change n - 1 + 1 = n; omega))
  let g := (shortComplexFunctor' (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) (n+1) n (n-1)).map f.totalMap
  have h := e.inv.naturality f.totalMap
  change ShortComplex.homologyMap g ≫ (B.totalHomologyShortComplexIso n).inv =
      (A.totalHomologyShortComplexIso n).inv ≫ homologyMap f.totalMap n at h
  have h' := ConcreteCategory.congr_hom h
    (shortComplexHomologyClass (A.totalChainComplex.sc' (n+1) n (n-1)) z)
  have hclass := shortComplexHomologyClass_natural g z
  change (ShortComplex.homologyMap g) (shortComplexHomologyClass _ z) =
    shortComplexHomologyClass _ (shortComplexCycleMap g z) at hclass
  change (B.totalHomologyShortComplexIso n).inv
      (ShortComplex.homologyMap g (shortComplexHomologyClass _ z)) = _ at h'
  rw [hclass] at h'
  exact h'.symm

variable (hw : ∀ n m p, B.v n m p = 0)

theorem Map.horizontalHomologyClass_natural (n : ℤ) (z : A.explicitTotalCycles n) :
    B.horizontalHomologyClass hw n (f.explicitTotalCycleMap n z) =
      DirectSum.lmap (f.horizontalRowHomologyMap n) (A.horizontalHomologyClass hv n z) := by
  ext p
  rw [B.horizontalHomologyClass_apply]
  change (LinearMap.range (B.horizontalBoundary n p)).mkQ
      ((B.horizontalCycleEquiv hw n).symm (f.explicitTotalCycleMap n z) p) =
    f.horizontalRowHomologyMap n p (A.horizontalHomologyClass hv n z p)
  simp only [A.horizontalHomologyClass_apply, Map.horizontalRowHomologyMap, Submodule.mkQ_apply, Submodule.mapQ_apply]
  congr 1
  apply Subtype.ext
  rw [B.horizontalCycleEquiv_symm_component]
  change (f.totalLinear n z.val) p = f.component n p (((A.horizontalCycleEquiv hv n).symm z p).val)
  rw [A.horizontalCycleEquiv_symm_component]
  exact f.totalLinear_component n z.val p

theorem Map.horizontalTotalHomologyEquiv_natural (n : ℤ) (z : A.totalChainComplex.homology n) :
    B.horizontalTotalHomologyEquiv hw n (homologyMap f.totalMap n z) =
      DirectSum.lmap (f.horizontalRowHomologyMap n) (A.horizontalTotalHomologyEquiv hv n z) := by
  obtain ⟨z, rfl⟩ := A.totalCycleClass_surjective n z
  rw [f.totalCycleClass_natural, B.horizontalTotalHomologyEquiv_class, A.horizontalTotalHomologyEquiv_class]
  exact f.horizontalHomologyClass_natural hv hw n z

end Novikov.RationalSpectrumBicomplex
