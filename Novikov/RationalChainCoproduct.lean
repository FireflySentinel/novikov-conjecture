module

public import Novikov.ModuleShortComplexHomology
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.QuasiIso

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Classical DirectSum

namespace Novikov

universe u v

variable {I : Type u} (X : I → ChainComplex (ModuleCat.{max u v} ℚ) ℤ)

abbrev rationalChainSumTerm (n : ℤ) := ⨁ i, ↑((X i).X n)

def rationalChainSum : ChainComplex (ModuleCat.{max u v} ℚ) ℤ where
  X n := ModuleCat.of ℚ (rationalChainSumTerm X n)
  d n m := ModuleCat.ofHom (DirectSum.lmap (fun i => ((X i).d n m).hom))
  shape n m h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    ext i
    change (X i).d n m (a i)=0
    rw [(X i).shape n m h]
    rfl
  d_comp_d' n m k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    ext i
    change (X i).d m k ((X i).d n m (a i))=0
    exact ConcreteCategory.congr_hom ((X i).d_comp_d n m k) (a i)

def rationalChainSumInclusion (i : I) : X i ⟶ rationalChainSum X where
  f n := ModuleCat.ofHom (DirectSum.lof ℚ I (fun i => ↑((X i).X n)) i)
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact DirectSum.lmap_lof _ _ _

def rationalChainSumCofan : Cofan X :=
  Cofan.mk (rationalChainSum X) (rationalChainSumInclusion X)

def rationalChainSumCofanIsColimit : IsColimit (rationalChainSumCofan X) := by
  apply isColimitOfEval
  intro n
  exact (isColimitMapCoconeCofanMkEquiv (eval _ _ n) X (rationalChainSumInclusion X)).symm
    (ModuleCat.coproductCoconeIsColimit (fun i => (X i).X n))

def rationalChainSumIso : ∐ X ≅ rationalChainSum X :=
  colimit.isoColimitCocone ⟨_,rationalChainSumCofanIsColimit X⟩

@[reassoc (attr := simp)]
theorem rationalChainSumIso_incl (i : I) :
    Sigma.ι X i ≫ (rationalChainSumIso X).hom = rationalChainSumInclusion X i :=
  colimit.isoColimitCocone_ι_hom _ _

variable {X} {Y : I → ChainComplex (ModuleCat.{max u v} ℚ) ℤ}
    (φ : ∀ i, X i ⟶ Y i)

def rationalChainSumMap : rationalChainSum X ⟶ rationalChainSum Y where
  f n := ModuleCat.ofHom (DirectSum.lmap (fun i => ((φ i).f n).hom))
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change rationalChainSumTerm X n at a
    change DirectSum.lmap (fun i => ((Y i).d n m).hom)
        (DirectSum.lmap (fun i => ((φ i).f n).hom) a) =
      DirectSum.lmap (fun i => ((φ i).f m).hom) (DirectSum.lmap (fun i => ((X i).d n m).hom) a)
    apply DFinsupp.ext
    intro i
    change (Y i).d n m ((φ i).f n (a i)) = (φ i).f m ((X i).d n m (a i))
    exact ConcreteCategory.congr_hom ((φ i).comm n m) (a i)

@[reassoc (attr := simp)]
theorem rationalChainSumMap_inclusion (i : I) :
    rationalChainSumInclusion X i ≫ rationalChainSumMap φ =
      φ i ≫ rationalChainSumInclusion Y i := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact DirectSum.lmap_lof _ _ _

theorem rationalChainSumMap_quasiIso (h : ∀ i, QuasiIso (φ i)) :
    QuasiIso (rationalChainSumMap φ) := by
  constructor
  intro n
  apply (quasiIsoAt_iff' (rationalChainSumMap φ) (n+1) n (n-1) (by simp) (by simp)).mpr
  apply ShortComplex.quasiIso_of_cycle_lift
  · intro a ha hta
    obtain ⟨t,ht⟩ := hta
    change rationalChainSumTerm X n at a
    change rationalChainSumTerm Y (n+1) at t
    have hz (i : I) : (X i).d n (n-1) (a i)=0 :=
      congrArg (fun x : rationalChainSumTerm X (n-1) => x i) ha
    have ht' (i : I) : (Y i).d (n+1) n (t i) = (φ i).f n (a i) :=
      congrArg (fun x : rationalChainSumTerm Y n => x i) ht
    have hpre (i : I) : ∃ y : (X i).X (n+1), (X i).d (n+1) n y=a i := by
      let ψ := (shortComplexFunctor' (ModuleCat.{max u v} ℚ) (ComplexShape.down ℤ) (n+1) n (n-1)).map (φ i)
      have hi := h i
      have hψ : CategoryTheory.ShortComplex.QuasiIso ψ :=
        (quasiIsoAt_iff' (φ i) _ _ _ (by simp) (by simp)).mp inferInstance
      exact ShortComplex.quasiIso_boundary_lift ψ (a i) (hz i) ⟨t i,ht' i⟩
    let lift : rationalChainSumTerm X (n+1) := DFinsupp.mk a.support (fun i => (hpre i).choose)
    refine ⟨lift,?_⟩
    change DirectSum.lmap (fun i => ((X i).d (n+1) n).hom) lift=a
    apply DFinsupp.ext
    intro i
    change (X i).d (n+1) n (lift i)=a i
    dsimp only [lift]
    by_cases hi : i ∈ a.support
    · rw [DFinsupp.mk_apply,dite_eq_left hi]
      exact (hpre i).choose_spec
    · rw [DFinsupp.mk_apply,dite_eq_right hi,map_zero,DFinsupp.notMem_support_iff.mp hi]
  · intro b hb
    change rationalChainSumTerm Y n at b
    have hz (i : I) : (Y i).d n (n-1) (b i)=0 :=
      congrArg (fun x : rationalChainSumTerm Y (n-1) => x i) hb
    have hpre (i : I) : ∃ a : (X i).X n, (X i).d n (n-1) a=0 ∧
        ∃ t : (Y i).X (n+1), (Y i).d (n+1) n t=b i-(φ i).f n a := by
      let ψ := (shortComplexFunctor' (ModuleCat.{max u v} ℚ) (ComplexShape.down ℤ) (n+1) n (n-1)).map (φ i)
      have hi := h i
      have hψ : CategoryTheory.ShortComplex.QuasiIso ψ :=
        (quasiIsoAt_iff' (φ i) _ _ _ (by simp) (by simp)).mp inferInstance
      exact ShortComplex.quasiIso_cycle_lift ψ (b i) (hz i)
    let a : rationalChainSumTerm X n := DFinsupp.mk b.support (fun i => (hpre i).choose)
    let t : rationalChainSumTerm Y (n+1) :=
      DFinsupp.mk b.support (fun i => (hpre i).choose_spec.2.choose)
    refine ⟨a,?_,t,?_⟩
    · change DirectSum.lmap (fun i => ((X i).d n (n-1)).hom) a=0
      apply DFinsupp.ext
      intro i
      change (X i).d n (n-1) (a i)=0
      dsimp only [a]
      by_cases hi : i ∈ b.support
      · rw [DFinsupp.mk_apply,dite_eq_left hi]
        exact (hpre i).choose_spec.1
      · rw [DFinsupp.mk_apply,dite_eq_right hi,map_zero]
    · change DirectSum.lmap (fun i => ((Y i).d (n+1) n).hom) t=
        b-DirectSum.lmap (fun i => ((φ i).f n).hom) a
      apply DFinsupp.ext
      intro i
      change (Y i).d (n+1) n (t i)= b i-(φ i).f n (a i)
      dsimp only [a,t]
      by_cases hi : i ∈ b.support
      · simp only [DFinsupp.mk_apply,dite_eq_left hi]
        exact (hpre i).choose_spec.2.choose_spec
      · simp only [DFinsupp.mk_apply,dite_eq_right hi,map_zero,DFinsupp.notMem_support_iff.mp hi,sub_zero]

theorem rationalCoproductMap_quasiIso (h : ∀ i, QuasiIso (φ i)) :
    QuasiIso (Sigma.desc (fun i => φ i ≫ Sigma.ι Y i)) := by
  have hsum := rationalChainSumMap_quasiIso φ h
  have hcomm : Sigma.desc (fun i => φ i ≫ Sigma.ι Y i) ≫ (rationalChainSumIso Y).hom =
      (rationalChainSumIso X).hom ≫ rationalChainSumMap φ := by
    apply Sigma.hom_ext
    intro i
    simp
  have hc : QuasiIso (Sigma.desc (fun i => φ i ≫ Sigma.ι Y i) ≫ (rationalChainSumIso Y).hom) := by
    rw [hcomm]
    exact quasiIso_comp _ _ (hφ':=hsum)
  exact quasiIso_of_comp_right _ (rationalChainSumIso Y).hom (hφφ':=hc)

theorem rationalChainSum_acyclic (h : ∀ i, (X i).Acyclic) :
    (rationalChainSum X).Acyclic := by
  intro n
  apply (HomologicalComplex.exactAt_iff' (rationalChainSum X) (n+1) n (n-1) (by simp) (by simp)).mpr
  apply (CategoryTheory.ShortComplex.moduleCat_exact_iff _).mpr
  intro a ha
  change rationalChainSumTerm X n at a
  have hₚ (i : I) : ∃ b : (X i).X (n+1), (X i).d (n+1) n b = a i := by
    have hi := (HomologicalComplex.exactAt_iff' (X i) (n+1) n (n-1)
      (by simp) (by simp)).mp (h i n)
    exact (CategoryTheory.ShortComplex.moduleCat_exact_iff _).mp hi (a i)
      (congrArg (fun x : rationalChainSumTerm X (n-1) => x i) ha)
  let lift : rationalChainSumTerm X (n+1) := DFinsupp.mk a.support (fun i => (hₚ i).choose)
  refine ⟨lift,?_⟩
  change DirectSum.lmap (fun i => ((X i).d (n+1) n).hom) lift=a
  apply DFinsupp.ext
  intro i
  change (X i).d (n+1) n (lift i) = a i
  dsimp only [lift]
  by_cases hi : i ∈ a.support
  · rw [DFinsupp.mk_apply,dite_eq_left hi]
    exact (hₚ i).choose_spec
  · rw [DFinsupp.mk_apply,dite_eq_right hi,map_zero,DFinsupp.notMem_support_iff.mp hi]

theorem rationalChainCoproduct_acyclic (h : ∀ i, (X i).Acyclic) :
    (∐ X).Acyclic :=
  fun n => (rationalChainSum_acyclic h n).of_iso (rationalChainSumIso X).symm

end Novikov
