module

public import Novikov.RationalBarQuasiIso
public import Novikov.RationalSpectrumRowHomology

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace Novikov

universe u

variable (K : HomologicalComplex₂ (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℤ))

namespace RationalSpectrumBicomplex

variable (A : RationalSpectrumBicomplex.{u}) (hv : ∀ n m p, A.v n m p = 0)

include hv in
theorem verticalBoundaries_eq_bot (n : ℤ) (p : ℕ) :
    A.verticalBoundaries n p = ⊥ := by
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change A.v (n+1) n p x = 0
  rw [hv, LinearMap.zero_apply]

def zeroVerticalHomologyEquiv (n : ℤ) (p : ℕ) :
    A.VerticalHomology n p ≃ₗ[ℚ] A.X n p :=
  ((A.verticalBoundaries n p).quotEquivOfEqBot (A.verticalBoundaries_eq_bot hv n p)).trans
    (LinearEquiv.ofTop _ (by unfold verticalCycles; rw [hv,LinearMap.ker_zero]))

theorem zeroVerticalHomologyEquiv_mk (n : ℤ) (p : ℕ) (x : A.verticalCycles n p) :
    A.zeroVerticalHomologyEquiv hv n p ((A.verticalBoundaries n p).mkQ x) = x.val := by
  unfold zeroVerticalHomologyEquiv
  rw [LinearEquiv.trans_apply, Submodule.mkQ_apply, Submodule.quotEquivOfEqBot_apply_mk]
  rfl

theorem zeroVerticalHomologyEquiv_rowD (q : ℤ) (p : ℕ)
    (x : A.VerticalHomology (q+(p+1:ℕ)) (p+1)) :
    A.zeroVerticalHomologyEquiv hv (q+p) p (A.rowD q p x) =
      A.h (q+(p+1:ℕ)) (q+p) p (A.zeroVerticalHomologyEquiv hv (q+(p+1:ℕ)) (p+1) x) := by
  obtain ⟨z,rfl⟩ := (A.verticalBoundaries _ _).mkQ_surjective x
  rw [A.rowD_mk, A.zeroVerticalHomologyEquiv_mk, A.zeroVerticalHomologyEquiv_mk]
  rfl

variable {A} {B : RationalSpectrumBicomplex.{u}} (f : Map A B) (hw : ∀ n m p, B.v n m p = 0)

theorem Map.zeroVerticalHomologyEquiv_natural (n : ℤ) (p : ℕ) (x : A.VerticalHomology n p) :
    B.zeroVerticalHomologyEquiv hw n p (f.verticalHomologyMap n p x) =
      f.component n p (A.zeroVerticalHomologyEquiv hv n p x) := by
  obtain ⟨z,rfl⟩ := (A.verticalBoundaries _ _).mkQ_surjective x
  rw [f.verticalHomologyMap_mk, B.zeroVerticalHomologyEquiv_mk, A.zeroVerticalHomologyEquiv_mk]
  rfl

end RationalSpectrumBicomplex

open RationalSpectrumBicomplex

theorem columnV_eq_zero (hz : ∀ p n m, (K.X p).d n m = 0) (n m : ℤ) (p : ℕ) :
    (columnBicomplex K).v n m p = 0 := by
  change ((((-1 : ℤˣ)^p) • ((K.X p).d (n-(p:ℤ)) (m-(p:ℤ)))).hom) = 0
  rw [hz, smul_zero]
  rfl

theorem columnH_eval (p : ℕ) (n m q : ℤ) (hn : m=n-1)
    (he₁ : n-((p+1:ℕ):ℤ)=q) (he₂ : m-(p:ℤ)=q) :
    ModuleCat.ofHom ((columnBicomplex K).h n m p) ≫ eqToHom (congrArg ((K.X p).X) he₂) =
      eqToHom (congrArg ((K.X (p+1)).X) he₁) ≫ ((K.d (p+1) p).f q) := by
  subst m
  change ModuleCat.ofHom (columnH K n (n-1) p) ≫ _ = _
  rw [columnH_next]
  unfold columnHorizontal
  cases he₁
  change (((K.d (p+1) p).f (n-((p+1:ℕ):ℤ))) ≫
      eqToHom (congrArg ((K.X p).X) (by omega))) ≫
      eqToHom (congrArg ((K.X p).X) he₂) = _
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans, Category.comp_id]

def columnRowZeroDegreeIso (hz : ∀ p n m, (K.X p).d n m = 0) (q : ℤ) (p : ℕ) :
    ((columnBicomplex K).rowComplex q).X p ≅ (K.X p).X q :=
  ((columnBicomplex K).zeroVerticalHomologyEquiv (columnV_eq_zero K hz) (q+p) p).toModuleIso ≪≫
    eqToIso (congrArg ((K.X p).X) (add_sub_cancel_right q (p:ℤ)))

theorem columnRowZeroDegreeIso_comm (hz : ∀ p n m, (K.X p).d n m = 0) (q : ℤ) (p : ℕ) :
    ((columnBicomplex K).rowComplex q).d (p+1) p ≫ (columnRowZeroDegreeIso K hz q p).hom =
      (columnRowZeroDegreeIso K hz q (p+1)).hom ≫ ((K.d (p+1) p).f q) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let A := columnBicomplex K
  have hd := A.rowShortComplex_f q p x
  change ((A.rowComplex q).d (p+1) p).hom x = A.rowD q p x at hd
  change (columnRowZeroDegreeIso K hz q p).hom (((A.rowComplex q).d (p+1) p).hom x) = _
  rw [hd]
  dsimp only [columnRowZeroDegreeIso, Iso.trans_hom, eqToIso.hom]
  let e := A.zeroVerticalHomologyEquiv (columnV_eq_zero K hz) (q+(p+1:ℕ)) (p+1)
  have hc := ConcreteCategory.congr_hom
    (columnH_eval K p (q+(p+1:ℕ)) (q+p) q (by push_cast; omega)
      (add_sub_cancel_right q ((p+1:ℕ):ℤ)) (add_sub_cancel_right q (p:ℤ))) (e x)
  change (eqToHom (congrArg ((K.X p).X) (add_sub_cancel_right q (p:ℤ))))
      (A.zeroVerticalHomologyEquiv (columnV_eq_zero K hz) (q+p) p (A.rowD q p x)) = _
  rw [A.zeroVerticalHomologyEquiv_rowD]
  exact hc

def columnRowZeroIso (hz : ∀ p n m, (K.X p).d n m = 0) (q : ℤ) :
    (columnBicomplex K).rowComplex q ≅
      ((HomologicalComplex.eval (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) q).mapHomologicalComplex
        (.down ℕ)).obj K :=
  HomologicalComplex.Hom.isoOfComponents (columnRowZeroDegreeIso K hz q) (by
    intro i j h
    have e : i = j+1 := h.symm
    subst i
    exact (columnRowZeroDegreeIso_comm K hz q j).symm)

variable {K} {L : HomologicalComplex₂ (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℤ)}
    (φ : K ⟶ L) (hz : ∀ p n m, (K.X p).d n m = 0) (hw : ∀ p n m, (L.X p).d n m = 0)

theorem columnRowZeroIso_natural (q : ℤ) :
    (columnBicomplexMap φ).rowMap q ≫ (columnRowZeroIso L hw q).hom =
      (columnRowZeroIso K hz q).hom ≫
        ((HomologicalComplex.eval (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) q).mapHomologicalComplex
          (.down ℕ)).map φ := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let A := columnBicomplex K
  let B := columnBicomplex L
  let f := columnBicomplexMap φ
  let e := add_sub_cancel_right q (p:ℤ)
  change eqToHom (congrArg ((L.X p).X) e)
      (B.zeroVerticalHomologyEquiv (columnV_eq_zero L hw) (q+p) p
        (f.verticalHomologyMap (q+p) p x)) =
    (φ.f p).f q
      (eqToHom (congrArg ((K.X p).X) e)
        (A.zeroVerticalHomologyEquiv (columnV_eq_zero K hz) (q+p) p x))
  rw [Map.zeroVerticalHomologyEquiv_natural (f:=f)
    (hv:=columnV_eq_zero K hz) (hw:=columnV_eq_zero L hw)]
  have h {q₁ q₂ : ℤ} (he : q₁=q₂) :
      (φ.f p).f q₁ ≫ eqToHom (congrArg ((L.X p).X) he) =
        eqToHom (congrArg ((K.X p).X) he) ≫ (φ.f p).f q₂ := by
    subst q₂
    simp
  exact ConcreteCategory.congr_hom (h e) _

end Novikov
