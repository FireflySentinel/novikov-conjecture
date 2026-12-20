module

public import Novikov.CohomologyConnectingClass
public import Novikov.HomologyConnectingClass
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Classical

namespace Novikov

universe u

variable (C : CochainComplex (ModuleCat.{u} ℚ) ℕ)
    (D : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ)

abbrev positiveCochainEmbedding := ComplexShape.embeddingUpIntGE 0
abbrev negativeChainEmbedding (n : ℕ) := ComplexShape.embeddingUpIntLE n

variable (F : C.extend positiveCochainEmbedding ⟶ D.extend (negativeChainEmbedding n))

def reverseHomologyMap (p q : ℕ) (h : p+q=n) : C.homology p ⟶ D.homology q :=
  (C.extendHomologyIso positiveCochainEmbedding
    (show positiveCochainEmbedding.f p=(p:ℤ) by simp [positiveCochainEmbedding,ComplexShape.embeddingUpIntGE])).inv ≫
  homologyMap F (p:ℤ) ≫
  (D.extendHomologyIso (negativeChainEmbedding n)
    (show (negativeChainEmbedding n).f q=(p:ℤ) by change (n:ℤ)-q=p; omega)).hom

theorem reverseHomologyMap_on_cycles (p q : ℕ) (h : p+q=n)
    (a : LinearMap.ker (cochainDegreeShortComplex C p).g.hom)
    (b : LinearMap.ker (chainDegreeShortComplex D q).g.hom)
    (hab : (D.extendXIso (negativeChainEmbedding n)
      (show (negativeChainEmbedding n).f q=(p:ℤ) by change (n:ℤ)-q=p; omega)).hom
      (F.f (p:ℤ) ((C.extendXIso positiveCochainEmbedding
        (show positiveCochainEmbedding.f p=(p:ℤ) by simp [positiveCochainEmbedding,ComplexShape.embeddingUpIntGE])).inv a.val))=b.val) :
    reverseHomologyMap C D n F p q h (cochainClass C p a) = chainClass D q b := by
  let ep := positiveCochainEmbedding
  let eq := negativeChainEmbedding n
  have hp : ep.f p=(p:ℤ) := by simp [ep,ComplexShape.embeddingUpIntGE]
  have hq : eq.f q=(p:ℤ) := by change (n:ℤ)-q=p; omega
  have ha : rationalLine a.val ≫ C.d p (p+1)=0 :=
    (rationalLine_comp a.val (C.d p (p+1))).trans
      ((congrArg rationalLine (LinearMap.mem_ker.mp a.property)).trans (rationalLine_zero _))
  have hb : rationalLine b.val ≫ D.d q (q-1)=0 :=
    (rationalLine_comp b.val (D.d q (q-1))).trans
      ((congrArg rationalLine (LinearMap.mem_ker.mp b.property)).trans (rationalLine_zero _))
  let α := C.liftCycles (rationalLine a.val) (p+1) (by simp) ha
  have hn : (ComplexShape.down ℕ).next q=q-1 := by
    cases q with
    | zero => exact ComplexShape.next_eq_self' _ _ (by intro k hk; change k+1=0 at hk; omega)
    | succ q => exact ComplexShape.next_eq' _ (show q+1=(q+1) by rfl)
  let β := D.liftCycles (rationalLine b.val) (q-1) hn hb
  have hc : α ≫ (C.extendCyclesIso ep hp).inv ≫ cyclesMap F (p:ℤ) ≫
        (D.extendCyclesIso eq hq).hom = β := by
    apply (cancel_mono (D.iCycles q)).mp
    simp only [Category.assoc]
    rw [extendCyclesIso_hom_iCycles D eq hq,cyclesMap_i_assoc F (p:ℤ),
      extendCyclesIso_inv_iCycles_assoc C ep hp]
    dsimp only [α,β]
    rw [C.liftCycles_i_assoc,D.liftCycles_i]
    rw [←Category.assoc (rationalLine a.val),rationalLine_comp,
      ←Category.assoc (rationalLine _),rationalLine_comp,rationalLine_comp]
    congr 1
  rw [cochainClass_liftCycles _ _ _ ha,chainClass_liftCycles _ _ _ _ hn hb]
  change ((α ≫ C.homologyπ p) ≫ (C.extendHomologyIso ep hp).inv ≫ homologyMap F (p:ℤ) ≫
    (D.extendHomologyIso eq hq).hom) (ULift.up 1)=(β ≫ D.homologyπ q) (ULift.up 1)
  simp only [Category.assoc]
  rw [homologyπ_extendHomologyIso_inv_assoc C ep hp,homologyπ_naturality_assoc F (p:ℤ),
    homologyπ_extendHomologyIso_hom D eq hq]
  exact ConcreteCategory.congr_hom (by simpa only [Category.assoc] using congrArg (fun h=>h ≫ D.homologyπ q) hc) _


theorem reverseHomologyMap_quasiIso
    (hhom : ∀ p q (h : p+q=n), IsIso (reverseHomologyMap C D n F p q h))
    (hC : ∀ p, n<p → IsZero (C.homology p))
    (hD : ∀ q, n<q → IsZero (D.homology q)) : QuasiIso F := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hi : i<0
  · have hC' : IsZero ((C.extend positiveCochainEmbedding).homology i) :=
      (C.extend_exactAt positiveCochainEmbedding i (fun p h=>by change (0:ℤ)+p=i at h; omega)).isZero_homology
    obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (show 0≤(n:ℤ)-i by omega)
    have hj : (negativeChainEmbedding n).f q=i := by change (n:ℤ)-q=i; omega
    have hD' : IsZero ((D.extend (negativeChainEmbedding n)).homology i) :=
      ((D.extendHomologyIso _ hj).isZero_iff).mpr (hD q (by omega))
    exact hC'.isIso hD' _
  by_cases hj : (n:ℤ) < i
  · have hD' : IsZero ((D.extend (negativeChainEmbedding n)).homology i) :=
      (D.extend_exactAt (negativeChainEmbedding n) i (fun q h=>by change (n:ℤ)-q=i at h; omega)).isZero_homology
    obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
    have hp : positiveCochainEmbedding.f p=(p:ℤ) := by simp [positiveCochainEmbedding,ComplexShape.embeddingUpIntGE]
    have hC' : IsZero ((C.extend positiveCochainEmbedding).homology (p:ℤ)) :=
      ((C.extendHomologyIso _ hp).isZero_iff).mpr (hC p (by omega))
    exact hC'.isIso hD' _
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  let q := n-p
  have h : p+q=n := by dsimp [q]; omega
  have hp : positiveCochainEmbedding.f p=(p:ℤ) := by simp [positiveCochainEmbedding,ComplexShape.embeddingUpIntGE]
  have hq : (negativeChainEmbedding n).f q=(p:ℤ) := by change (n:ℤ)-q=p; omega
  have hh : IsIso ((C.extendHomologyIso _ hp).inv ≫ homologyMap F (p:ℤ) ≫
      (D.extendHomologyIso _ hq).hom) := hhom p q h
  let _ := hh
  have he : homologyMap F (p:ℤ) = (C.extendHomologyIso _ hp).hom ≫
    ((C.extendHomologyIso _ hp).inv ≫ homologyMap F (p:ℤ) ≫
      (D.extendHomologyIso _ hq).hom) ≫ (D.extendHomologyIso _ hq).inv := by simp
  rw [he]
  infer_instance

end Novikov
