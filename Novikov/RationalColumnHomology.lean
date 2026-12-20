module

public import Novikov.RationalBarQuasiIso
public import Novikov.RationalSpectrumRowHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Classical

namespace Novikov

universe u

variable (K : HomologicalComplex₂ (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℤ))

abbrev columnInnerShortComplex (n : ℤ) (p : ℕ) := (K.X p).sc (n-(p:ℤ))

theorem columnInnerCycle (n : ℤ) (p : ℕ) (a : TotalColumn K n p) :
    (columnInnerShortComplex K n p).g a=0 ↔ (columnBicomplex K).v n (n-1) p a=0 := by
  have h : (ComplexShape.down ℤ).next (n-(p:ℤ))=(n-1)-(p:ℤ) := by
    apply (ComplexShape.down ℤ).next_eq'
    change (n-1)-(p:ℤ)+1=n-(p:ℤ)
    omega
  change (K.X p).d (n-(p:ℤ)) ((ComplexShape.down ℤ).next (n-(p:ℤ))) a=0 ↔ _
  rw [h]
  exact (columnV_is_cycle K n p a).symm

theorem columnInnerBoundary (n : ℤ) (p : ℕ) (a : TotalColumn K n p) :
    (∃ x : (columnInnerShortComplex K n p).X₁, (columnInnerShortComplex K n p).f x=a) ↔
      ∃ x, (columnBicomplex K).v (n+1) n p x=a := by
  have h : (ComplexShape.down ℤ).prev (n-(p:ℤ))=(n+1)-(p:ℤ) := by
    apply (ComplexShape.down ℤ).prev_eq'
    change n-(p:ℤ)+1=(n+1)-(p:ℤ)
    omega
  change (∃ x : (K.X p).X ((ComplexShape.down ℤ).prev (n-(p:ℤ))),
      (K.X p).d ((ComplexShape.down ℤ).prev (n-(p:ℤ))) (n-(p:ℤ)) x=a) ↔ _
  rw [h]
  exact (columnV_is_boundary K n p a).symm

def columnCycleRepresentative (n : ℤ) (p : ℕ) :
    (columnBicomplex K).verticalCycles n p →ₗ[ℚ] (columnInnerShortComplex K n p).homology :=
  let S := columnInnerShortComplex K n p
  S.homologyπ.hom.comp (S.moduleCatCyclesIso.inv.hom.comp
    (((columnBicomplex K).verticalCycles n p).subtype.codRestrict S.g.hom.ker
      (fun a => (columnInnerCycle K n p a.val).mpr a.property)))

theorem columnCycleRepresentative_apply (n : ℤ) (p : ℕ)
    (a : (columnBicomplex K).verticalCycles n p) :
    columnCycleRepresentative K n p a = ShortComplex.cycleClass (columnInnerShortComplex K n p)
      a.val ((columnInnerCycle K n p a.val).mpr a.property) := rfl

theorem columnCycleRepresentative_ker (n : ℤ) (p : ℕ) :
    (columnCycleRepresentative K n p).ker=(columnBicomplex K).verticalBoundaries n p := by
  ext a
  change columnCycleRepresentative K n p a=0 ↔
    ∃ x, (columnBicomplex K).verticalBoundaryMap n p x=a
  have h := ShortComplex.cycleClass_zero_iff (columnInnerShortComplex K n p) a.val
    ((columnInnerCycle K n p a.val).mpr a.property)
  have he := columnCycleRepresentative_apply K n p a
  constructor
  · intro ha
    obtain ⟨x,hx⟩ := (columnInnerBoundary K n p a.val).mp (h.mp (he.symm.trans ha))
    exact ⟨x,Subtype.ext hx⟩
  · rintro ⟨x,hx⟩
    exact he.trans (h.mpr ((columnInnerBoundary K n p a.val).mpr ⟨x,congrArg Subtype.val hx⟩))

theorem columnCycleRepresentative_surjective (n : ℤ) (p : ℕ) :
    Function.Surjective (columnCycleRepresentative K n p) := by
  intro h
  obtain ⟨a,ha,rfl⟩ := ShortComplex.cycleClass_surjective (columnInnerShortComplex K n p) h
  exact ⟨⟨a,(columnInnerCycle K n p a).mp ha⟩,rfl⟩

def columnHomologyEquiv (n : ℤ) (p : ℕ) :
    (columnBicomplex K).VerticalHomology n p ≃ₗ[ℚ] (K.X p).homology (n-(p:ℤ)) :=
  (Submodule.quotEquivOfEq _ _ (columnCycleRepresentative_ker K n p).symm).trans
    ((columnCycleRepresentative K n p).quotKerEquivOfSurjective
      (columnCycleRepresentative_surjective K n p))

theorem columnHomologyEquiv_mk (n : ℤ) (p : ℕ) (a : (columnBicomplex K).verticalCycles n p) :
    columnHomologyEquiv K n p ((columnBicomplex K).verticalBoundaries n p |>.mkQ a) =
      columnCycleRepresentative K n p a := rfl


theorem cycleClass_transportDegree (D : ChainComplex (ModuleCat.{u} ℚ) ℤ) {q r : ℤ}
    (h : q=r) (a : D.X q) (ha : (D.sc q).g a=0)
    (hb : (D.sc r).g ((eqToHom (congrArg D.X h)) a)=0) :
    (eqToHom (congrArg (fun i : ℤ => D.homology i) h)) (ShortComplex.cycleClass (D.sc q) a ha)=
      ShortComplex.cycleClass (D.sc r) ((eqToHom (congrArg D.X h)) a) hb := by
  subst r
  rfl

abbrev columnHorizontalInnerDegreeEq (n : ℤ) (p : ℕ) :
    n-((p+1:ℕ):ℤ)=(n-1)-(p:ℤ) := by omega

theorem columnHomologyEquiv_horizontal (n : ℤ) (p : ℕ)
    (a : (columnBicomplex K).VerticalHomology n (p+1)) :
    columnHomologyEquiv K (n-1) p ((columnBicomplex K).horizontalOnHomology
      n (n-1) p (by omega) a) =
    (eqToHom (congrArg (fun i : ℤ => (K.X p).homology i) (columnHorizontalInnerDegreeEq n p)))
      (homologyMap (K.d (p+1) p) (n-((p+1:ℕ):ℤ)) (columnHomologyEquiv K n (p+1) a)) := by
  obtain ⟨z,rfl⟩ := ((columnBicomplex K).verticalBoundaries n (p+1)).mkQ_surjective a
  change columnHomologyEquiv K (n-1) p
    (((columnBicomplex K).verticalBoundaries (n-1) p).mkQ
      ((columnBicomplex K).horizontalOnCycles n (n-1) p (by omega) z)) = _
  rw [columnHomologyEquiv_mk,columnHomologyEquiv_mk,columnCycleRepresentative_apply,columnCycleRepresentative_apply]
  let q := n-((p+1:ℕ):ℤ)
  let φ := (shortComplexFunctor _ _ q).map (K.d (p+1) p)
  let z' := (columnBicomplex K).horizontalOnCycles n (n-1) p (by omega) z
  have he : (eqToHom (congrArg (K.X p).X (columnHorizontalInnerDegreeEq n p))) (φ.τ₂ z.val) = z'.val := by
    change _ = columnH K n (n-1) p z.val
    rw [columnH_next]
    rfl
  have hb : (columnInnerShortComplex K (n-1) p).g
      ((eqToHom (congrArg (K.X p).X (columnHorizontalInnerDegreeEq n p))) (φ.τ₂ z.val))=0 := by
    rw [he]
    exact (columnInnerCycle K (n-1) p z'.val).mpr z'.property
  let e := columnHorizontalInnerDegreeEq n p
  let hz := (columnInnerCycle K n (p+1) z.val).mpr z.property
  let hz' := (columnInnerCycle K (n-1) p z'.val).mpr z'.property
  have hc := ShortComplex.cycleClass_map φ z.val hz
  have hd := cycleClass_transportDegree (K.X p) e (φ.τ₂ z.val) (ShortComplex.cycle_map φ z.val hz) hb
  have hsame := (ShortComplex.cycleClass_eq_iff (columnInnerShortComplex K (n-1) p) z'.val
    ((eqToHom (congrArg (K.X p).X e)) (φ.τ₂ z.val)) hz' hb).mpr
      ⟨0,(map_zero _).trans (sub_eq_zero.mpr he.symm).symm⟩
  let t := eqToHom (congrArg (fun i : ℤ => (K.X p).homology i) e)
  exact hsame.trans (hd.symm.trans (congrArg (fun x => t x) hc).symm)

variable {K} {L : HomologicalComplex₂ (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℤ)}
    (φ : K ⟶ L)

theorem columnHomologyEquiv_map (n : ℤ) (p : ℕ)
    (a : (columnBicomplex K).VerticalHomology n p) :
    columnHomologyEquiv L n p ((columnBicomplexMap φ).verticalHomologyMap n p a) =
    homologyMap (φ.f p) (n-(p:ℤ)) (columnHomologyEquiv K n p a) := by
  obtain ⟨z,rfl⟩ := ((columnBicomplex K).verticalBoundaries n p).mkQ_surjective a
  rw [RationalSpectrumBicomplex.Map.verticalHomologyMap_mk,columnHomologyEquiv_mk,columnHomologyEquiv_mk,
    columnCycleRepresentative_apply,columnCycleRepresentative_apply]
  exact (ShortComplex.cycleClass_map ((shortComplexFunctor _ _ (n-(p:ℤ))).map (φ.f p)) _ _).symm


theorem columnHomologyEquiv_horizontal' (K : HomologicalComplex₂ (ModuleCat.{u} ℚ)
    (ComplexShape.down ℕ) (ComplexShape.down ℤ)) (n m : ℤ) (p : ℕ) (h : n=m+1)
    (a : (columnBicomplex K).VerticalHomology n (p+1)) :
    columnHomologyEquiv K m p ((columnBicomplex K).horizontalOnHomology n m p h a) =
    (eqToHom (congrArg (fun i : ℤ => (K.X p).homology i) (by omega : n-((p+1:ℕ):ℤ) = m-(p:ℤ))))
      (homologyMap (K.d (p+1) p) (n-((p+1:ℕ):ℤ)) (columnHomologyEquiv K n (p+1) a)) := by
  obtain rfl : m=n-1 := by omega
  exact columnHomologyEquiv_horizontal K n p a

theorem homologyMap_eqToHom_degree {C D : ChainComplex (ModuleCat.{u} ℚ) ℤ} (f : C ⟶ D)
    {n m : ℤ} (h : n=m) :
    eqToHom (congrArg (fun i : ℤ => C.homology i) h) ≫ homologyMap f m =
      homologyMap f n ≫ eqToHom (congrArg (fun i : ℤ => D.homology i) h) := by
  subst m
  simp

def columnHomologicalRowIso (K : HomologicalComplex₂ (ModuleCat.{u} ℚ)
    (ComplexShape.down ℕ) (ComplexShape.down ℤ)) (q : ℤ) :
    (columnBicomplex K).rowComplex q ≅
      ((homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) q).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => (columnHomologyEquiv K (q+p) p).toModuleIso ≪≫
      eqToIso (congrArg (fun i : ℤ => (K.X p).homology i) (by omega : (q+(p:ℤ))-(p:ℤ)=q))) (by
    intro i j hij
    change j+1=i at hij
    subst i
    simp only [RationalSpectrumBicomplex.rowComplex,ChainComplex.of_d]
    let n : ℤ := q + ((j+1:ℕ):ℤ)
    let m : ℤ := q + (j:ℤ)
    have hn : n=m+1 := by dsimp [n,m]; omega
    have h₁ : n-((j+1:ℕ):ℤ)=q := by dsimp [n]; omega
    have h₂ : m-(j:ℤ)=q := by dsimp [m]; omega
    change _ ≫ (homologyMap (K.d (j+1) j) q) = _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change homologyMap (K.d (j+1) j) q
        ((eqToHom (congrArg (fun i : ℤ => (K.X (j+1)).homology i) h₁)) (columnHomologyEquiv K n (j+1) a)) =
      (eqToHom (congrArg (fun i : ℤ => (K.X j).homology i) h₂))
        (columnHomologyEquiv K m j ((columnBicomplex K).horizontalOnHomology n m j hn a))
    rw [columnHomologyEquiv_horizontal' K n m j hn]
    change (eqToHom (congrArg (fun i : ℤ => (K.X (j+1)).homology i) h₁) ≫
      homologyMap (K.d (j+1) j) q) (columnHomologyEquiv K n (j+1) a) = _
    rw [homologyMap_eqToHom_degree (K.d (j+1) j) h₁]
    let F := fun i : ℤ => (K.X j).homology i
    have h₃ : n-((j+1:ℕ):ℤ)=m-(j:ℤ) := by omega
    exact (ConcreteCategory.congr_hom (eqToHom_trans (congrArg F h₃) (congrArg F h₂))
      (homologyMap (K.d (j+1) j) (n-((j+1:ℕ):ℤ)) (columnHomologyEquiv K n (j+1) a))).symm)

theorem columnHomologicalRowIso_natural (q : ℤ) :
    (columnBicomplexMap φ).rowMap q ≫ (columnHomologicalRowIso L q).hom =
      (columnHomologicalRowIso K q).hom ≫
        ((homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) q).mapHomologicalComplex
          (ComplexShape.down ℕ)).map φ := by
  ext1 p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let n : ℤ := q+(p:ℤ)
  have h : n-(p:ℤ)=q := by dsimp [n]; omega
  change (eqToHom (congrArg (fun i : ℤ => (L.X p).homology i) h))
      (columnHomologyEquiv L n p ((columnBicomplexMap φ).verticalHomologyMap n p a)) =
    homologyMap (φ.f p) q
      ((eqToHom (congrArg (fun i : ℤ => (K.X p).homology i) h)) (columnHomologyEquiv K n p a))
  rw [columnHomologyEquiv_map]
  exact ConcreteCategory.congr_hom (homologyMap_eqToHom_degree (φ.f p) h).symm _

theorem totalQuasiIso_of_homologicalRows
    (h : ∀ q, QuasiIso (((homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) q).mapHomologicalComplex
      (ComplexShape.down ℕ)).map φ)) :
    QuasiIso (HomologicalComplex₂.total.map φ (ComplexShape.down ℤ)) := by
  have hrow (q : ℤ) : QuasiIso ((columnBicomplexMap φ).rowMap q) := by
    have hcomp : QuasiIso ((columnBicomplexMap φ).rowMap q ≫ (columnHomologicalRowIso L q).hom) := by
      rw [columnHomologicalRowIso_natural]
      exact quasiIso_comp _ _ (hφ':=h q)
    exact quasiIso_of_comp_right _ (columnHomologicalRowIso L q).hom (hφφ':=hcomp)
  have hc : QuasiIso (HomologicalComplex₂.total.map φ (ComplexShape.down ℤ) ≫
      (columnTotalIso L).hom) := by
    rw [columnTotalIso_natural]
    exact quasiIso_comp _ _ (hφ':=(columnBicomplexMap φ).totalMap_quasiIso_of_rows hrow)
  exact quasiIso_of_comp_right _ (columnTotalIso L).hom (hφφ':=hc)

end Novikov
