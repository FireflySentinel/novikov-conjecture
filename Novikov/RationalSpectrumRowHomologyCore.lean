module

public import Novikov.RationalSpectrumBar

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Classical

namespace Novikov.RationalSpectrumBicomplex

universe u

attribute [local implicit_reducible] ShortComplex.moduleCatLeftHomologyData

private def shortClass (S : ShortComplex (ModuleCat.{u} ℚ)) : LinearMap.ker S.g.hom →ₗ[ℚ] S.homology :=
  S.moduleCatHomologyIso.inv.hom.comp (LinearMap.range S.moduleCatToCycles).mkQ

private theorem shortClass_surjective (S : ShortComplex (ModuleCat.{u} ℚ)) :
    Function.Surjective (shortClass S) :=
  S.moduleCatHomologyIso.toLinearEquiv.symm.surjective.comp (Submodule.mkQ_surjective _)

private theorem shortClass_zero (S : ShortComplex (ModuleCat.{u} ℚ)) (z : LinearMap.ker S.g.hom) :
    shortClass S z = 0 ↔ ∃ t, S.f.hom t = z.val := by
  change S.moduleCatHomologyIso.inv ((LinearMap.range S.moduleCatToCycles).mkQ z) = 0 ↔ _
  constructor
  · intro h
    have h' : (LinearMap.range S.moduleCatToCycles).mkQ z = 0 :=
      S.moduleCatHomologyIso.toLinearEquiv.symm.injective (h.trans (map_zero _).symm)
    obtain ⟨t,ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp h'
    exact ⟨t,congrArg Subtype.val ht⟩
  · rintro ⟨t,h⟩
    rw [show (LinearMap.range S.moduleCatToCycles).mkQ z = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨t,Subtype.ext h⟩,map_zero]

private def shortCycleMap {S T : ShortComplex (ModuleCat.{u} ℚ)} (φ : S ⟶ T) :
    LinearMap.ker S.g.hom →ₗ[ℚ] LinearMap.ker T.g.hom :=
  φ.τ₂.hom.restrict fun a ha => by
    change T.g.hom (φ.τ₂.hom a) = 0
    have h := ConcreteCategory.congr_hom φ.comm₂₃ a
    change T.g.hom (φ.τ₂.hom a) = φ.τ₃.hom (S.g.hom a) at h
    rw [show S.g.hom a = 0 from ha,map_zero] at h
    exact h

private theorem shortClass_eq_morphism (S : ShortComplex (ModuleCat.{u} ℚ))
    (z : LinearMap.ker S.g.hom) :
    shortClass S z = (S.moduleCatCyclesIso.inv ≫ S.homologyπ) z := by
  have h := ConcreteCategory.congr_hom (ShortComplex.moduleCatCyclesIso_inv_π S) z
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem shortClass_natural {S T : ShortComplex (ModuleCat.{u} ℚ)}
    (φ : S ⟶ T) (z : LinearMap.ker S.g.hom) :
    ShortComplex.homologyMap φ (shortClass S z) = shortClass T (shortCycleMap φ z) := by
  have h : S.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ =
      ModuleCat.ofHom (shortCycleMap φ) ≫ T.moduleCatCyclesIso.inv := by
    rw [←cancel_mono T.iCycles]
    simp only [Category.assoc,ShortComplex.cyclesMap_i,ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc,
      ShortComplex.moduleCatCyclesIso_inv_iCycles]
    rfl
  have he : S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ ShortComplex.homologyMap φ =
      ModuleCat.ofHom (shortCycleMap φ) ≫ T.moduleCatCyclesIso.inv ≫ T.homologyπ := by
    rw [ShortComplex.homologyπ_naturality,←Category.assoc,h,Category.assoc]
  rw [shortClass_eq_morphism,shortClass_eq_morphism]
  exact ConcreteCategory.congr_hom he z

variable (A : RationalSpectrumBicomplex.{u})

def rowD (q : ℤ) (p : ℕ) :
    A.VerticalHomology (q+(p+1:ℕ)) (p+1) →ₗ[ℚ] A.VerticalHomology (q+p) p :=
  A.horizontalOnHomology _ _ p (by push_cast; omega)

theorem rowD_mk (q : ℤ) (p : ℕ) (z : A.verticalCycles (q+(p+1:ℕ)) (p+1)) :
    A.rowD q p ((A.verticalBoundaries _ _).mkQ z) =
      (A.verticalBoundaries (q+p) p).mkQ (A.horizontalOnCycles _ _ p (by push_cast; omega) z) := rfl

theorem rowD_squared (q : ℤ) (p : ℕ) (a : A.VerticalHomology (q+(p+1+1:ℕ)) (p+1+1)) :
    A.rowD q p (A.rowD q (p+1) a) = 0 := by
  obtain ⟨z,rfl⟩ := (A.verticalBoundaries _ _).mkQ_surjective a
  rw [A.rowD_mk,A.rowD_mk]
  have h : A.horizontalOnCycles (q+(p+1:ℕ)) (q+p) p (by push_cast; omega)
      (A.horizontalOnCycles (q+(p+1+1:ℕ)) (q+(p+1:ℕ)) (p+1) (by push_cast; omega) z) =
      0 := by
    apply Subtype.ext
    exact A.hh _ _ _ p z.val
  rw [h,map_zero]

abbrev rowComplex (q : ℤ) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ChainComplex.of (fun p => ModuleCat.of ℚ (A.VerticalHomology (q+p) p))
    (fun p => ModuleCat.ofHom (A.rowD q p))
    (fun p => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact A.rowD_squared q p)

theorem rowComplex_d (q : ℤ) (p : ℕ) :
    (A.rowComplex q).d (p+1) p = ModuleCat.ofHom (A.rowD q p) :=
  ChainComplex.of_d
    (fun (r : ℕ) => ModuleCat.of ℚ (A.VerticalHomology (q+r) r))
    (fun r => ModuleCat.ofHom (A.rowD q r)) p

def verticalClass (n : ℤ) (p : ℕ) (a : A.X n p) (ha : A.v n (n-1) p a = 0) :
    A.VerticalHomology n p := (A.verticalBoundaries n p).mkQ ⟨a,ha⟩

theorem verticalClass_eq_zero (n : ℤ) (p : ℕ) (a : A.X n p) (ha : A.v n (n-1) p a = 0) :
    A.verticalClass n p a ha = 0 ↔ ∃ t, A.v (n+1) n p t = a := by
  let z : A.verticalCycles n p := ⟨a,ha⟩
  change (Submodule.Quotient.mk z : A.VerticalHomology n p) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,congrArg Subtype.val h⟩
  · rintro ⟨t,h⟩
    exact ⟨t,Subtype.ext h⟩

theorem horizontalClass_eq_zero_iff (n m : ℤ) (p : ℕ) (hn : n=m+1)
    (a : A.X n (p+1)) (ha : A.v n (n-1) (p+1) a = 0) :
    A.horizontalOnHomology n m p hn (A.verticalClass n (p+1) a ha) = 0 ↔
      ∃ t : A.X n p, A.h n m p a = A.v n m p t := by
  subst n
  change A.verticalClass m p (A.h (m+1) m p a)
    (A.horizontalOnCycles (m+1) m p rfl ⟨a,ha⟩).property = 0 ↔ _
  exact (A.verticalClass_eq_zero _ _ _ _).trans ⟨fun ⟨t,ht⟩ => ⟨t,ht.symm⟩,
    fun ⟨t,ht⟩ => ⟨t,ht.symm⟩⟩

theorem isRowBoundary_iff_horizontalClass (n m : ℤ) (p : ℕ) (hn : n=m+1)
    (a : A.X m p) (ha : A.v m (m-1) p a = 0) :
    A.IsRowBoundary m p a ↔ ∃ w : A.VerticalHomology n (p+1),
      A.horizontalOnHomology n m p hn w = A.verticalClass m p a ha := by
  subst n
  constructor
  · rintro ⟨w,hw,t,ht⟩
    have hw' : A.v (m+1) ((m+1)-1) (p+1) w = 0 := by
      rwa [add_sub_cancel_right]
    refine ⟨A.verticalClass (m+1) (p+1) w hw',?_⟩
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨-t,Subtype.ext ?_⟩
    change A.v (m+1) m p (-t) = A.h (m+1) m p w - a
    rw [map_neg,←ht]
    abel
  · rintro ⟨w,hw⟩
    obtain ⟨z,rfl⟩ := (A.verticalBoundaries _ _).mkQ_surjective w
    have hz : A.v (m+1) ((m+1)-1) (p+1) z.val = 0 := z.property
    rw [add_sub_cancel_right] at hz
    change (A.verticalBoundaries m p).mkQ (A.horizontalOnCycles _ _ p rfl z) =
      (A.verticalBoundaries m p).mkQ ⟨a,ha⟩ at hw
    obtain ⟨t,ht⟩ := (Submodule.Quotient.eq _).mp hw
    refine ⟨z.val,hz,-t,?_⟩
    have ht' : A.v (m+1) m p t = A.h (m+1) m p z.val - a := congrArg Subtype.val ht
    rw [map_neg,ht']
    abel

abbrev rowShortComplex (q : ℤ) (p : ℕ) :=
  (A.rowComplex q).sc' (p+1) p (p-1)

theorem rowShortComplex_f (q : ℤ) (p : ℕ) (x : A.VerticalHomology (q+(p+1:ℕ)) (p+1)) :
    (A.rowShortComplex q p).f.hom x = A.rowD q p x := by
  change ((A.rowComplex q).d (p+1) p).hom x = _
  exact ConcreteCategory.congr_hom (A.rowComplex_d q p) x

theorem rowShortComplex_cycle_iff (q : ℤ) (p : ℕ) (a : A.X (q+p) p)
    (ha : A.v (q+p) (q+p-1) p a = 0) :
    (A.rowShortComplex q p).g.hom (A.verticalClass (q+p) p a ha) = 0 ↔
      A.IsRowCycle (q+p) p a := by
  cases p with
  | zero =>
    change ((A.rowComplex q).d 0 0).hom (A.verticalClass _ _ a ha) = 0 ↔ _
    rw [(A.rowComplex q).shape 0 0 (by decide)]
    change (0 : A.VerticalHomology (q+0) 0 →ₗ[ℚ] A.VerticalHomology (q+0) 0) _ = 0 ↔
      A.v (q+0) (q+0-1) 0 a = 0 ∧ True
    exact ⟨fun _ => ⟨ha,trivial⟩,fun _ => rfl⟩
  | succ p =>
    change ((A.rowComplex q).d (p+1) p).hom (A.verticalClass _ _ a ha) = 0 ↔
      _ ∧ (∃ t, A.h (q+(p+1:ℕ)) ((q+(p+1:ℕ))-1) p a =
        A.v (q+(p+1:ℕ)) ((q+(p+1:ℕ))-1) p t)
    rw [A.rowComplex_d]
    change A.rowD q p (A.verticalClass _ _ a ha) = 0 ↔ _
    have he : q+(p+1:ℕ)-1 = q+p := by push_cast; omega
    constructor
    · intro h
      refine ⟨ha,?_⟩
      rw [he]
      exact (A.horizontalClass_eq_zero_iff _ _ p (by push_cast; omega) a ha).mp h
    · rintro ⟨_,h⟩
      rw [he] at h
      exact (A.horizontalClass_eq_zero_iff _ _ p (by push_cast; omega) a ha).mpr h

private theorem rowShortClass_zero_iff (q : ℤ) (p : ℕ) (a : A.X (q+p) p)
    (ha : A.v (q+p) (q+p-1) p a = 0)
    (h : (A.rowShortComplex q p).g.hom (A.verticalClass (q+p) p a ha) = 0) :
    shortClass (A.rowShortComplex q p) ⟨A.verticalClass (q+p) p a ha,h⟩ = 0 ↔
      A.IsRowBoundary (q+p) p a := by
  rw [shortClass_zero]
  have he := A.isRowBoundary_iff_horizontalClass (q+(p+1:ℕ)) (q+p) p (by push_cast; omega) a ha
  rw [he]
  constructor <;> rintro ⟨w,hw⟩ <;> refine ⟨w,?_⟩
  · change (A.rowShortComplex q p).f.hom w = A.verticalClass (q+p) p a ha at hw
    exact (A.rowShortComplex_f q p w).symm.trans hw
  · exact (A.rowShortComplex_f q p w).trans hw

variable {A} {B : RationalSpectrumBicomplex.{u}} (f : Map A B)

def Map.verticalCycleMap (n : ℤ) (p : ℕ) : A.verticalCycles n p →ₗ[ℚ] B.verticalCycles n p :=
  (f.component n p).restrict fun x hx => by
    change B.v n (n-1) p (f.component n p x) = 0
    rw [f.comm_v,show A.v n (n-1) p x=0 from hx,map_zero]

def Map.verticalHomologyMap (n : ℤ) (p : ℕ) :
    A.VerticalHomology n p →ₗ[ℚ] B.VerticalHomology n p :=
  (A.verticalBoundaries n p).mapQ (B.verticalBoundaries n p) (f.verticalCycleMap n p) (by
    rintro _ ⟨t,rfl⟩
    exact ⟨f.component (n+1) p t,Subtype.ext (f.comm_v (n+1) n p t)⟩)

theorem Map.verticalHomologyMap_mk (n : ℤ) (p : ℕ) (z : A.verticalCycles n p) :
    f.verticalHomologyMap n p ((A.verticalBoundaries n p).mkQ z) =
      (B.verticalBoundaries n p).mkQ (f.verticalCycleMap n p z) := rfl

theorem Map.verticalHomologyMap_rowD (q : ℤ) (p : ℕ) (a : A.VerticalHomology (q+(p+1:ℕ)) (p+1)) :
    f.verticalHomologyMap (q+p) p (A.rowD q p a) =
      B.rowD q p (f.verticalHomologyMap (q+(p+1:ℕ)) (p+1) a) := by
  obtain ⟨z,rfl⟩ := (A.verticalBoundaries _ _).mkQ_surjective a
  rw [A.rowD_mk,f.verticalHomologyMap_mk,f.verticalHomologyMap_mk,B.rowD_mk]
  apply congrArg ((B.verticalBoundaries (q+p) p).mkQ)
  apply Subtype.ext
  exact (f.comm_h _ _ p z.val).symm

def Map.rowMap (q : ℤ) : A.rowComplex q ⟶ B.rowComplex q :=
  ChainComplex.ofHom (fun p => ModuleCat.ofHom (f.verticalHomologyMap (q+p) p))
    (fun p => by
      simp only [ChainComplex.of_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact (f.verticalHomologyMap_rowD q p a).symm)

def Map.rowShortMap (q : ℤ) (p : ℕ) : A.rowShortComplex q p ⟶ B.rowShortComplex q p :=
  (shortComplexFunctor' _ _ (p+1) p (p-1)).map (f.rowMap q)

theorem Map.rowShortMap_quasiIso (q : ℤ) (p : ℕ) (h : QuasiIso (f.rowMap q)) :
    ShortComplex.QuasiIso (f.rowShortMap q p) := by
  have := h
  exact (quasiIsoAt_iff' (f.rowMap q) (p+1) p (p-1)
    (by simp) (by cases p <;> simp)).mp (inferInstance : QuasiIsoAt (f.rowMap q) p)

private theorem Map.rowShortMap_class (q : ℤ) (p : ℕ) (a : A.X (q+p) p)
    (ha : A.v (q+p) (q+p-1) p a = 0)
    (h : (A.rowShortComplex q p).g.hom (A.verticalClass (q+p) p a ha) = 0) :
    ∃ (hb : B.v (q+p) (q+p-1) p (f.component (q+p) p a) = 0)
      (hc : (B.rowShortComplex q p).g.hom
        (B.verticalClass (q+p) p (f.component (q+p) p a) hb) = 0),
      shortCycleMap (f.rowShortMap q p) ⟨A.verticalClass (q+p) p a ha,h⟩ =
        ⟨B.verticalClass (q+p) p (f.component (q+p) p a) hb,hc⟩ := by
  let x := shortCycleMap (f.rowShortMap q p) ⟨A.verticalClass (q+p) p a ha,h⟩
  have hb : B.v (q+p) (q+p-1) p (f.component (q+p) p a) = 0 := by
    rw [f.comm_v,ha,map_zero]
  have he : x.val = B.verticalClass (q+p) p (f.component (q+p) p a) hb := rfl
  exact ⟨hb,he ▸ x.property,Subtype.ext he⟩

theorem Map.isRowQuasiIso_of_rowMap (h : ∀ q, QuasiIso (f.rowMap q)) : f.IsRowQuasiIso := by
  constructor
  · intro n p a ha hb
    obtain ⟨q,rfl⟩ : ∃ q : ℤ, n = q+p := ⟨n-p,by omega⟩
    let φ := f.rowShortMap q p
    have := f.rowShortMap_quasiIso q p (h q)
    have hinj := ((ConcreteCategory.isIso_iff_bijective (ShortComplex.homologyMap φ)).mp
      (inferInstance : IsIso (ShortComplex.homologyMap φ))).1
    have ha' := (A.rowShortComplex_cycle_iff q p a ha.1).mpr ha
    obtain ⟨hb',hb'',he⟩ := f.rowShortMap_class q p a ha.1 ha'
    have hz := (B.rowShortClass_zero_iff q p _ hb' hb'').mpr hb
    have hc := shortClass_natural φ ⟨A.verticalClass (q+p) p a ha.1,ha'⟩
    rw [he,hz] at hc
    exact (A.rowShortClass_zero_iff q p a ha.1 ha').mp
      (hinj (hc.trans (map_zero (ShortComplex.homologyMap φ).hom).symm))
  · intro n p b hb
    obtain ⟨q,rfl⟩ : ∃ q : ℤ, n = q+p := ⟨n-p,by omega⟩
    let φ := f.rowShortMap q p
    have := f.rowShortMap_quasiIso q p (h q)
    have hsurj := ((ConcreteCategory.isIso_iff_bijective (ShortComplex.homologyMap φ)).mp
      (inferInstance : IsIso (ShortComplex.homologyMap φ))).2
    have hb' := (B.rowShortComplex_cycle_iff q p b hb.1).mpr hb
    let z : LinearMap.ker (B.rowShortComplex q p).g.hom := ⟨B.verticalClass (q+p) p b hb.1,hb'⟩
    obtain ⟨y,hy⟩ := hsurj (shortClass _ z)
    obtain ⟨w,rfl⟩ := shortClass_surjective (A.rowShortComplex q p) y
    obtain ⟨a,ha⟩ := (A.verticalBoundaries (q+p) p).mkQ_surjective w.val
    have hc : (A.rowShortComplex q p).g.hom (A.verticalClass (q+p) p a.val a.property) = 0 := by
      change (A.rowShortComplex q p).g.hom ((A.verticalBoundaries (q+p) p).mkQ a) = 0
      rw [ha]
      exact w.property
    have hw : w = ⟨A.verticalClass (q+p) p a.val a.property,hc⟩ := Subtype.ext ha.symm
    have har := (A.rowShortComplex_cycle_iff q p a.val a.property).mp hc
    refine ⟨a.val,har,?_⟩
    obtain ⟨hd,hd',he⟩ := f.rowShortMap_class q p a.val a.property hc
    let z' : LinearMap.ker (B.rowShortComplex q p).g.hom :=
      ⟨B.verticalClass (q+p) p (f.component (q+p) p a.val) hd,hd'⟩
    rw [hw,shortClass_natural,he] at hy
    have hvan : B.v (q+p) (q+p-1) p (b-f.component (q+p) p a.val) = 0 := by
      rw [map_sub,hb.1,hd,sub_zero]
    have hv : (z-z').val = B.verticalClass (q+p) p (b-f.component (q+p) p a.val) hvan := by
      change (B.verticalBoundaries (q+p) p).mkQ ⟨b,hb.1⟩ -
        (B.verticalBoundaries (q+p) p).mkQ ⟨f.component (q+p) p a.val,hd⟩ = _
      rw [←map_sub]
      congr
    have hv' : (B.rowShortComplex q p).g.hom
        (B.verticalClass (q+p) p (b-f.component (q+p) p a.val) hvan) = 0 := by
      rw [←hv]
      exact (z-z').property
    apply (B.rowShortClass_zero_iff q p _ hvan hv').mp
    rw [←show z-z' = ⟨B.verticalClass (q+p) p (b-f.component (q+p) p a.val) hvan,hv'⟩ from Subtype.ext hv,
      map_sub]
    exact sub_eq_zero.mpr hy.symm

theorem Map.totalMap_quasiIso_of_rows (h : ∀ q, QuasiIso (f.rowMap q)) : QuasiIso f.totalMap :=
  f.totalMap_quasiIso (f.isRowQuasiIso_of_rowMap h)

end Novikov.RationalSpectrumBicomplex
