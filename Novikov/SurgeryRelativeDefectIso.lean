module

public import Novikov.SurgeryRelativeDefect

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) (p : SymmetricPoincarePair d 1)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {t : ℤ} (ht : 1 < t) (hTop : ∀ j, t < j → IsZero (p.chain.X j))
  (hX : ∀ j : ℤ, j ≠ 0 → IsZero (p.boundaryChain.X j))
  (hs : gradedTranspose d p.chain 1 p.relativeStructure.leading=p.relativeStructure.leading)
  (hb : gradedTranspose d p.boundaryChain 0 p.relativeStructure.boundaryStructure.leading=
    p.relativeStructure.boundaryStructure.leading)
  (hh : ∀ k, p.relativeStructure.boundaryStructure.higher k=0)

omit [HasFiniteBiproducts C] in
theorem isIso_orientationSign_smul {P Q : Karoubi C} (i : ℤ) (f : P ⟶ Q) [IsIso f] :
    IsIso (orientationSign i • f) := by
  have h : orientationSign i • f = (signedIdentityIso P i).hom≫f := by
    change _ = (orientationSign i • 𝟙 _)≫f
    rw [zsmul_comp,Category.id_comp]
  rw [h]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem relativeSurgeryHighMap_atTop (i : ℤ) (hi : i=1-(1-t)) :
    IsIso ((relativeSurgeryHighMap d p ht hTop hX hs hb hh).f i) := by
  subst i
  let a := relativeTopInteriorMap d p ht hTop hX
  let j := 1-t
  let k := 1-j
  let g := chainTopSection p.chain (show k=t by dsimp [k,j]; omega)
  let π := relativeSurgeryQuotient d p ht hTop hX
  let u := relativeSurgerySeed d p ht hTop hX j g
  let m := 1-(k-1)
  have hm : m=j+1 := by dsimp [m,k,j]; omega
  have hn : m-1=j := by omega
  have hmk : m+k=2 := by dsimp [m]; omega
  have hjk : k+(j+1)=2 := by dsimp [k]; omega
  have hne : j+1≠k := by dsimp [j,k]; omega
  have hr : (ComplexShape.down ℤ).Rel m (m-1) := by change m-1+1=m; omega
  have hkm : k=(k-1)+1 := by omega
  rw [relativeSurgeryHighMap_component d p ht hTop hX hs hb hh]
  change IsIso (projectiveAdjoint d (fstX a m (m-1) hr)≫
    pairingHomotopyComponent d _ 1 (relativeSurgeryCorrection d p ht hTop hX) (k-1) k≫π.f k)
  unfold pairingHomotopyComponent
  rw [dite_eq_left hkm]
  change IsIso (projectiveAdjoint d (fstX a m (m-1) hr)≫
    (orientationSign m • symmetrizePairing d (sparsePairing d _ hjk u) ⟨(m,k),hmk⟩)≫π.f k)
  rw [symmetrizeSparsePairing_at_swap_transport d _ hjk hmk hne hm,zsmul_comp,comp_zsmul]
  have ha := adjointConeFst_transport d a hr rfl hm hn
  let E := eqToIso (congrArg (fun n => projectiveDualObj d ((relativeTopDual d p t).X n)) hn)
  let r := projectiveAdjoint d (fstX a (j+1) j rfl)
  let v := orientationSign ((j+1)*k) • pairingTranspose d u
  change IsIso (orientationSign m • (projectiveAdjoint d (fstX a m (m-1) hr)≫
    (eqToHom (congrArg (fun i => projectiveDualObj d ((homotopyCofiber a).X i)) hm)≫v)≫π.f k))
  have hcomp : projectiveAdjoint d (fstX a m (m-1) hr)≫
    (eqToHom (congrArg (fun i => projectiveDualObj d ((homotopyCofiber a).X i)) hm)≫v)≫π.f k =
        E.hom≫r≫v≫π.f k := by
    let q := eqToHom (congrArg (fun i => projectiveDualObj d ((homotopyCofiber a).X i)) hm)
    calc
      _ = (projectiveAdjoint d (fstX a m (m-1) hr)≫q)≫(v≫π.f k) := by
        simp only [Category.assoc]
        rfl
      _ = (E.hom≫r)≫(v≫π.f k) := congrArg (fun f => f≫v≫π.f k) ha
      _ = _ := Category.assoc _ _ _
  rw [hcomp]
  have hg : g≫(chainTopProjection p.chain t hTop).f k=𝟙 _ := chainTopSection_projection p.chain hTop _
  have hd := relativeSurgerySeed_transpose_quotient d p ht hTop hX j g hg
  change r≫pairingTranspose d u≫π.f k =
    orientationSign k • eqToHom (projectiveDualObj_dual d ((relativeSurgeryTopQuotient d p (t:=t)).X k)) at hd
  have hv : IsIso (r≫v≫π.f k) := by
    dsimp only [v]
    rw [zsmul_comp,comp_zsmul,hd]
    let D := eqToIso (projectiveDualObj_dual d ((relativeSurgeryTopQuotient d p (t:=t)).X k))
    change IsIso (orientationSign ((j+1)*k) • (orientationSign k • D.hom))
    have hD : IsIso (orientationSign k • D.hom) := isIso_orientationSign_smul k D.hom
    exact isIso_orientationSign_smul _ _
  exact isIso_orientationSign_smul _ _

theorem relativeSurgeryHighMap_isIso :
    IsIso (relativeSurgeryHighMap d p ht hTop hX hs hb hh) := by
  have (i : ℤ) : IsIso ((relativeSurgeryHighMap d p ht hTop hX hs hb hh).f i) := by
    by_cases hi : i=t
    · exact relativeSurgeryHighMap_atTop d p ht hTop hX hs hb hh i (by omega)
    · have hsource : IsZero ((relativeSurgeryTopDefect d p (t:=t)).X i) :=
        projectiveDualObj_isZero d (relativeTopDual_isZero d p t (i:=1-(i-1)-1) (by omega))
      exact hsource.isIso (chainConcentrated_isZero (p.chain.X t) hi) _
  exact HomologicalComplex.Hom.isIso_of_components _

set_option backward.isDefEq.respectTransparency false in
theorem relativeSurgeryLowMap_atBottom (i : ℤ) (hi : i=(1-t)+1) :
    IsIso ((relativeSurgeryLowMap d p ht hTop hX hs hb hh).f i) := by
  subst i
  let j := 1-t
  let i := j+1
  let k := 1-j
  let g := chainTopSection p.chain (show k=t by dsimp [k,j]; omega)
  let u := relativeSurgerySeed d p ht hTop hX j g
  let a := relativeTopInteriorMap d p ht hTop hX
  let π := relativeSurgeryQuotient d p ht hTop hX
  let z : relativeTopDual d p t ⟶ 0 := 0
  have hik : i+k=2 := by dsimp [i,k]; omega
  have hki : k+i=2 := by dsimp [i,k]; omega
  have hne : i≠k := by dsimp [i,k,j]; omega
  have hij : (ComplexShape.down ℤ).Rel i j := rfl
  let e : (relativeTopDual d p t).X j ≅ (relativeSurgeryLowDefect d p (t:=t)).X i :=
    { hom := inlX z j i hij
      inv := fstX z i j hij
      hom_inv_id := inlX_fstX z j i hij
      inv_hom_id := by
        apply ext_from_X z j i hij
        · rw [inlX_fstX_assoc]
          exact (Category.comp_id _).symm
        · exact ((HomologicalComplex.eval (Karoubi C) (ComplexShape.down ℤ) i).map_isZero
            (isZero_zero (ProjectiveChain (C:=C)))).eq_of_src _ _ }
  have hcomp := relativeSurgeryLowMap_component d p ht hTop hX hs hb hh i j hij
  change e.hom≫(relativeSurgeryLowMap d p ht hTop hX hs hb hh).f i = _ at hcomp
  have huv : relativeSurgeryCorrection d p ht hTop hX ⟨(k,i),hki⟩ = u := by
    change symmetrizePairing d (sparsePairing d _ hki u) ⟨(k,i),hki⟩ = u
    change sparsePairing d _ hki u ⟨(k,i),hki⟩ +
      orientationSign (k*i) • pairingTranspose d (sparsePairing d _ hki u ⟨(i,k),hik⟩)=u
    have hz := sparsePairing_off d hki u ⟨(i,k),hik⟩ hne
    rw [sparsePairing_entry,hz,pairingTranspose_zero,smul_zero,add_zero]
  have hη : pairingHomotopyComponent d _ 1 (relativeSurgeryCorrection d p ht hTop hX) j i =
      orientationSign k • u := by
    unfold pairingHomotopyComponent
    rw [dite_eq_left (show i=j+1 from rfl)]
    change orientationSign k • relativeSurgeryCorrection d p ht hTop hX ⟨(k,i),hki⟩=_
    rw [huv]
  rw [hη] at hcomp
  change e.hom≫(relativeSurgeryLowMap d p ht hTop hX hs hb hh).f i =
    projectiveAdjoint d (π.f k)≫(-(orientationSign k • u))≫(coneShiftProjection a).f i at hcomp
  have hg : g≫(chainTopProjection p.chain t hTop).f k=𝟙 _ := chainTopSection_projection p.chain hTop _
  have hseed := relativeSurgerySeed_quotient d p ht hTop hX j g hg
  have hfinal : e.hom≫(relativeSurgeryLowMap d p ht hTop hX hs hb hh).f i =
      -(eqToHom (congrArg (relativeTopDual d p t).X (show j=i-1 by dsimp [i]; omega))) := by
    rw [hcomp,neg_comp,comp_neg,zsmul_comp,comp_zsmul,hseed,smul_smul,orientationSign_sq,one_smul]
  let E := eqToIso (congrArg (relativeTopDual d p t).X (show j=i-1 by dsimp [i]; omega))
  have he : IsIso (-E.hom) := by
    have hz := isIso_orientationSign_smul (C:=C) 1 E.hom
    have hsign : orientationSign (1 : ℤ) = -1 := rfl
    rw [hsign,neg_one_zsmul] at hz
    exact hz
  have heIso : IsIso e.hom := ⟨⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩⟩
  have hfIso : IsIso (e.hom≫(relativeSurgeryLowMap d p ht hTop hX hs hb hh).f i) := hfinal ▸ he
  exact IsIso.of_isIso_comp_left e.hom _

theorem relativeSurgeryLowMap_isIso :
    IsIso (relativeSurgeryLowMap d p ht hTop hX hs hb hh) := by
  have (i : ℤ) : IsIso ((relativeSurgeryLowMap d p ht hTop hX hs hb hh).f i) := by
    by_cases hi : i=(1-t)+1
    · exact relativeSurgeryLowMap_atBottom d p ht hTop hX hs hb hh i hi
    · have hsource : IsZero ((relativeSurgeryLowDefect d p (t:=t)).X i) := by
        apply HomologicalComplex.homotopyCofiber.isZero_X (0 : relativeTopDual d p t ⟶ 0) i
        · exact (HomologicalComplex.eval (Karoubi C) (ComplexShape.down ℤ) i).map_isZero (isZero_zero _)
        · intro j h
          have hj : j+1=i := h
          exact relativeTopDual_isZero d p t (by omega)
      exact hsource.isIso (relativeTopDual_isZero d p t (i:=i-1) (by omega)) _
  exact HomologicalComplex.Hom.isIso_of_components _

end Novikov.AdditiveAdjoint
