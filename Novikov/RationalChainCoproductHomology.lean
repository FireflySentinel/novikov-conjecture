module

public import Novikov.RationalChainCoproduct

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Classical DirectSum

namespace Novikov

universe u v

variable {I : Type u} (C : I → ChainComplex (ModuleCat.{max u v} ℚ) ℤ)

def rationalChainSumProjection (i : I) : rationalChainSum C ⟶ C i where
  f n := ModuleCat.ofHom (DirectSum.component ℚ I (fun j => ↑((C j).X n)) i)
  comm' _ _ _ := rfl

theorem rationalChainSumProjection_inclusion (i j : I) :
    rationalChainSumInclusion C i ≫ rationalChainSumProjection C j =
      if h : i=j then eqToHom (congrArg C h) else 0 := by
  ext1 n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  by_cases h : i=j
  · subst j
    simp only [dite_eq_left rfl,eqToHom_refl,id_f]
    exact DirectSum.component.lof_self ℚ (M:=fun k => ↑((C k).X n)) i a
  · simp only [dite_eq_right h,zero_f]
    exact DirectSum.of_eq_of_ne (β:=fun k => ↑((C k).X n)) i j a (fun h' => h h'.symm)

def rationalChainSumHomologyMap (n : ℤ) :
    (⨁ i, (C i).homology n) →ₗ[ℚ] (rationalChainSum C).homology n :=
  DirectSum.toModule ℚ _ _ (fun i => (homologyMap (rationalChainSumInclusion C i) n).hom)

theorem rationalChainSumHomologyMap_component (n : ℤ) (j : I) :
    ((homologyMap (rationalChainSumProjection C j) n).hom).comp (rationalChainSumHomologyMap C n) =
      DirectSum.component ℚ _ _ j := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro a
  let V : I → Type (max u v) := fun k => (C k).homology n
  change homologyMap (rationalChainSumProjection C j) n
    (DirectSum.toModule ℚ I _ (fun k => (homologyMap (rationalChainSumInclusion C k) n).hom)
      (DirectSum.lof ℚ I V i a)) = DirectSum.component ℚ I V j (DirectSum.lof ℚ I V i a)
  rw [DirectSum.toModule_lof]
  change (homologyMap (rationalChainSumInclusion C i) n ≫
    homologyMap (rationalChainSumProjection C j) n) a=_
  rw [←homologyMap_comp,rationalChainSumProjection_inclusion]
  by_cases h : i=j
  · subst j
    rw [dite_eq_left rfl,eqToHom_refl,homologyMap_id,DirectSum.component.lof_self]
    rfl
  · rw [dite_eq_right h,homologyMap_zero,DirectSum.component.of,dite_eq_right h]
    rfl

theorem rationalChainSumHomology_component_separates_zero (n : ℤ)
    (a : (rationalChainSum C).homology n)
    (h : ∀ i, homologyMap (rationalChainSumProjection C i) n a=0) : a=0 := by
  let S := (rationalChainSum C).sc n
  obtain ⟨x,hx,rfl⟩ := ShortComplex.cycleClass_surjective S a
  change rationalChainSumTerm C n at x
  have hi (i : I) : (C i).d n ((ComplexShape.down ℤ).next n) (x i)=0 :=
    congrArg (fun w : rationalChainSumTerm C ((ComplexShape.down ℤ).next n) => w i) hx
  have hb (i : I) : ∃ y : (C i).X ((ComplexShape.down ℤ).prev n),
      (C i).d ((ComplexShape.down ℤ).prev n) n y=x i := by
    have he := (ShortComplex.cycleClass_map
      ((shortComplexFunctor _ _ n).map (rationalChainSumProjection C i)) x hx).symm
    change ShortComplex.cycleClass ((C i).sc n) (x i) (hi i)=
      homologyMap (rationalChainSumProjection C i) n (ShortComplex.cycleClass S x hx) at he
    exact (ShortComplex.cycleClass_zero_iff ((C i).sc n) (x i) (hi i)).mp (he.trans (h i))
  let y : rationalChainSumTerm C ((ComplexShape.down ℤ).prev n) :=
    DFinsupp.mk x.support (fun i => Classical.choose (hb i.val))
  apply (ShortComplex.cycleClass_zero_iff S x hx).mpr
  refine ⟨y,?_⟩
  apply DFinsupp.ext
  intro i
  change (C i).d ((ComplexShape.down ℤ).prev n) n (y i)=x i
  dsimp only [y]
  rw [DFinsupp.mk_apply]
  split_ifs with hi
  · exact Classical.choose_spec (hb i)
  · rw [map_zero,(DFinsupp.notMem_support_iff.mp hi)]

theorem rationalChainSumHomologyMap_bijective (n : ℤ) :
    Function.Bijective (rationalChainSumHomologyMap C n) := by
  constructor
  · intro a b h
    ext i
    have hi := DFunLike.congr_fun (rationalChainSumHomologyMap_component C n i)
    exact (hi a).symm.trans ((congrArg (homologyMap (rationalChainSumProjection C i) n) h).trans (hi b))
  · intro a
    let S := (rationalChainSum C).sc n
    obtain ⟨x,hx,rfl⟩ := ShortComplex.cycleClass_surjective S a
    change rationalChainSumTerm C n at x
    have hxi (i : I) : (C i).d n ((ComplexShape.down ℤ).next n) (x i)=0 :=
      congrArg (fun w : rationalChainSumTerm C ((ComplexShape.down ℤ).next n) => w i) hx
    let cl (j : I) : (C j).homology n := ShortComplex.cycleClass ((C j).sc n) (x j) (hxi j)
    let z : ⨁ i, (C i).homology n := DFinsupp.mk x.support (fun j => cl j.val)
    refine ⟨z,sub_eq_zero.mp (rationalChainSumHomology_component_separates_zero C n _ ?_)⟩
    intro i
    refine (map_sub (homologyMap (rationalChainSumProjection C i) n).hom
      (rationalChainSumHomologyMap C n z) (ShortComplex.cycleClass S x hx)).trans ?_
    apply sub_eq_zero.mpr
    have hi := DFunLike.congr_fun (rationalChainSumHomologyMap_component C n i) z
    change homologyMap (rationalChainSumProjection C i) n (rationalChainSumHomologyMap C n z)=z i at hi
    have he := ShortComplex.cycleClass_map
      ((shortComplexFunctor _ _ n).map (rationalChainSumProjection C i)) x hx
    change homologyMap (rationalChainSumProjection C i) n (ShortComplex.cycleClass S x hx)=
      ShortComplex.cycleClass ((C i).sc n) (x i) (hxi i) at he
    have hz : z i=ShortComplex.cycleClass ((C i).sc n) (x i) (hxi i) := by
      by_cases hs : i∈x.support
      · exact DFinsupp.mk_of_mem (β:=fun j : I => ↑((C j).homology n)) (x:=fun j => cl j.val) hs
      · have hzero : cl i=0 := (ShortComplex.cycleClass_zero_iff ((C i).sc n) (x i) (hxi i)).mpr
          ⟨0,(map_zero _).trans (DFinsupp.notMem_support_iff.mp hs).symm⟩
        exact (DFinsupp.mk_of_notMem (β:=fun j : I => ↑((C j).homology n))
          (x:=fun j => cl j.val) hs).trans hzero.symm
    exact hi.trans (hz.trans he.symm)

def rationalChainCoproductHomologyEquiv (n : ℤ) :
    (⨁ i, (C i).homology n) ≃ₗ[ℚ] (∐ C).homology n :=
  (LinearEquiv.ofBijective (rationalChainSumHomologyMap C n)
    (rationalChainSumHomologyMap_bijective C n)).trans
      (homologyMapIso (rationalChainSumIso C).symm n).toLinearEquiv

theorem rationalChainCoproductHomologyEquiv_lof (n : ℤ) (i : I) (a : (C i).homology n) :
    rationalChainCoproductHomologyEquiv C n (DirectSum.lof ℚ _ _ i a)=homologyMap (Sigma.ι C i) n a := by
  change homologyMap (rationalChainSumIso C).inv n
    (rationalChainSumHomologyMap C n (DirectSum.lof ℚ _ _ i a))=_
  rw [rationalChainSumHomologyMap,DirectSum.toModule_lof]
  change (homologyMap (rationalChainSumInclusion C i) n ≫
    homologyMap (rationalChainSumIso C).inv n) a=_
  rw [←homologyMap_comp,←rationalChainSumIso_incl,Category.assoc,Iso.hom_inv_id,Category.comp_id]

end Novikov
