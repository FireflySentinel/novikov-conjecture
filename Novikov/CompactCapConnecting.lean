module

public import Novikov.CompactCoverConnecting
public import Novikov.OpenCapComparison
public import Novikov.RelativeSupportTransport

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X : TopCat.{u}} [T2Space X]

set_option backward.isDefEq.respectTransparency false in
theorem compactCapConnecting_on_relative (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ)
    (p q : ℕ) (z : CompactHomologyClasses X (p+q+1)) (i : coverCompacts U V)
    (φ : relativeCocycle (((coverAmbientLeft U V i ⊔ coverAmbientRight U V i : Compacts X) : Set X)ᶜ) q) :
    let a := compactRelativeCohomologyMap (X := X) ((coverAmbientLeft U V i ⊔ coverAmbientRight U V i : Compacts X) : Set X)
      (coverAmbientLeft U V i ⊔ coverAmbientRight U V i).isCompact q (cochainClass _ q φ)
    mayerVietorisConnecting U V hU hV hcov p (compactSupportCap (X := X) z (p+1) q (by omega) a) =
      -((-1 : ℚ)^p • compactSupportCap (X := TopCat.of (U∩V : Set X)) (z.restrict (U∩V) (hU.inter hV)) p (q+1) (by omega)
        (compactCohomologyMVConnecting U V hU hV hcov q a)) := by
  let K := coverAmbientLeft U V i
  let L := coverAmbientRight U V i
  let A := (K : Set X)ᶜ
  let B := (L : Set X)ᶜ
  let Q := (K : Set X) ∩ (L : Set X)
  let W := U∩V
  let K' := intersectCompactSupports U V i.1 i.2
  let d := p+q+1
  let a := cochainClass (relativeCochainComplex (((K⊔L : Compacts X) : Set X)ᶜ)) q φ
  let a' := compactRelativeCohomologyMap (X := X) ((K⊔L : Compacts X) : Set X) (K⊔L).isCompact q a
  let φ' := relativeCocycleSetCongr (compactJoin_compl K L) q φ
  obtain ⟨ψ,hδ,β,hβ,hcap⟩ := capMayerVietoris_finite_support U V hU hV hcov K L (ambientCompact_subset U i.1) (ambientCompact_subset V i.2) p q z φ
  let ψ' := relativeCocycleSetCongr (compactMeet_compl K L).symm (q+1) ψ
  let b := cochainClass (relativeCochainComplex (((K⊓L : Compacts X) : Set X)ᶜ)) (q+1) ψ'
  have ha : HomologicalComplex.homologyMap (compactMV₃Comparison (coverAmbientLeft U V) (coverAmbientRight U V) i) q a =
      HomologicalComplex.homologyMap (relativeInterCochainComparison A B) q (cochainClass (relativeCochainComplex (A∩B)) q φ') := by
    unfold compactMV₃Comparison
    rw [HomologicalComplex.homologyMap_comp,CategoryTheory.comp_apply]
    exact congrArg (HomologicalComplex.homologyMap (relativeInterCochainComparison A B) q) (relativeCochainSetIso_cochainClass (compactJoin_compl K L) q φ)
  have hb : HomologicalComplex.homologyMap (compactMV₁Comparison (coverAmbientLeft U V) (coverAmbientRight U V) i) (q+1) b =
      HomologicalComplex.homologyMap (relativeOpenUnionCochainMap A B) (q+1) (cochainClass (relativeCochainComplex (A∪B)) (q+1) ψ) := by
    unfold compactMV₁Comparison
    rw [HomologicalComplex.homologyMap_comp,CategoryTheory.comp_apply]
    have hψ'' : relativeCocycleSetCongr (compactMeet_compl K L) (q+1) ψ' = ψ := by
      apply Subtype.ext
      apply relativeCochainInclusionDegree_injective (A∪B) (q+1)
      exact congrArg Subtype.val ((relativeCocycleSetCongr_inclusion (compactMeet_compl K L) (q+1) ψ').trans
        (relativeCocycleSetCongr_inclusion (compactMeet_compl K L).symm (q+1) ψ))
    have he := relativeCochainSetIso_cochainClass (compactMeet_compl K L) (q+1) ψ'
    rw [hψ''] at he
    exact congrArg (HomologicalComplex.homologyMap (relativeOpenUnionCochainMap A B) (q+1)) he
  have hconn := compactCohomologyMVConnecting_of U V hU hV hcov q i a b (by
    change (relativeCohomologyMayerVietorisShortExact A B).δ q (q+1) (by simp) _ = _
    rw [ha,hb]
    exact hδ)
  let eQ := eqToIso (congrArg (fun S : Compacts X => relativeCohomology ((S : Set X)ᶜ) (q+1)) (congrFun (coverAmbientMeet_eq U V) i))
  let α := cochainClass (relativeCochainComplex Qᶜ) (q+1) β
  have hQ : Q = (ambientCompact W K' : Set X) :=
    (Compacts.coe_inf K L).symm.trans (congrArg (fun J : Compacts X => (J : Set X)) (congrFun (coverAmbientMeet_eq U V) i))
  let eQ' := eqToIso (congrArg (fun J : Set X => relativeCohomology Jᶜ (q+1)) hQ)
  have heQ : eQ.hom b = eQ'.hom α := by
    have hQ' : Q = ((K⊓L : Compacts X) : Set X) := (Compacts.coe_inf K L).symm
    have heβ : relativeCocycleSetCongr (congrArg Set.compl hQ') (q+1) β = ψ' := by
      apply Subtype.ext
      apply relativeCochainInclusionDegree_injective (((K⊓L : Compacts X) : Set X)ᶜ) (q+1)
      exact (congrArg Subtype.val (relativeCocycleSetCongr_inclusion (congrArg Set.compl hQ') (q+1) β)).trans
        (hβ.trans (congrArg Subtype.val (relativeCocycleSetCongr_inclusion (compactMeet_compl K L).symm (q+1) ψ)).symm)
    have ht : (eqToIso (congrArg (fun J : Set X => relativeCohomology Jᶜ (q+1)) hQ')).hom α = b := by
      have hm := relativeCohomologySetIso_cochainClass_set (congrArg Set.compl hQ') (q+1) β
      rw [heβ] at hm
      exact hm
    rw [←ht]
    let R (J : Set X) := relativeCohomology (X := X) Jᶜ (q+1)
    have he : eqToHom (congrArg R hQ') ≫ eqToHom (congrArg R (congrArg (fun J : Compacts X => (J : Set X)) (congrFun (coverAmbientMeet_eq U V) i))) =
        eqToHom (congrArg R hQ) := eqToHom_trans _ _
    exact ConcreteCategory.congr_hom he α
  change mayerVietorisConnecting U V hU hV hcov p (compactSupportCap z (p+1) q (by omega) a') = _
  rw [compactSupportCap_on_relative z (p+1) q (by omega) (K⊔L) a,hcap]
  apply congrArg (-·)
  apply congrArg ((-1 : ℚ)^p • ·)
  have he := compactSupportCap_restrict_relative_transport W (hU.inter hV) K' Q hQ (K.isCompact.inter L.isCompact)
    (Set.inter_subset_inter (ambientCompact_subset U i.1) (ambientCompact_subset V i.2)) p (q+1) d (by dsimp [d]; omega) z α
  rw [he]
  change compactCohomologyMVConnecting U V hU hV hcov q a' = _ at hconn
  rw [hconn,heQ]

set_option backward.isDefEq.respectTransparency false in
theorem compactCapConnecting (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ)
    (p q : ℕ) (z : CompactHomologyClasses X (p+q+1)) (a : compactlySupportedCohomology X q) :
    mayerVietorisConnecting U V hU hV hcov p
      (compactSupportCap z (p+1) q (by omega) a) =
    -((-1 : ℚ)^p • compactSupportCap (X := TopCat.of (U∩V : Set X))
      (z.restrict (U∩V) (hU.inter hV)) p (q+1) (by omega)
        (compactCohomologyMVConnecting U V hU hV hcov q a)) := by
  obtain ⟨J,hJ,b,hb⟩ := compactlySupportedCohomology_relative_surjective X q a
  let P : Compacts X := ⟨J,hJ⟩
  have hb' : ∃ b : relativeCohomology ((P : Set X)ᶜ) q, compactRelativeCohomologyMap (X := X) (P : Set X) P.isCompact q b = a := ⟨b,hb⟩
  have hP : ∃ i : coverCompacts U V, coverAmbientLeft U V i ⊔ coverAmbientRight U V i = P := by
    obtain ⟨K,L,hKU,hLV,hKL⟩ := compact_subset_open_union_split (P : Set X) U V P.isCompact hU hV (by rw [hcov]; exact Set.subset_univ _)
    refine ⟨⟨subspaceCompact U K hKU,subspaceCompact V L hLV⟩,?_⟩
    change ambientCompact U (subspaceCompact U K hKU) ⊔ ambientCompact V (subspaceCompact V L hLV) = P
    rw [ambientCompact_subspaceCompact,ambientCompact_subspaceCompact]
    exact Compacts.ext hKL
  obtain ⟨i,hi⟩ := hP
  rw [←hi] at hb'
  obtain ⟨b,hb⟩ := hb'
  obtain ⟨φ,rfl⟩ := cochainClass_surjective _ q b
  rw [←hb]
  exact compactCapConnecting_on_relative U V hU hV hcov p q z i φ

theorem compactCapConnecting_absolute (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ)
    (p q : ℕ) (z : rationalHomology X (p+q+1)) (a : compactlySupportedCohomology X q) :
    mayerVietorisConnecting U V hU hV hcov p
      (compactSupportCap (CompactHomologyClasses.ofAbsolute X (p+q+1) z) (p+1) q (by omega) a) =
    -((-1 : ℚ)^p • compactSupportCap (X := TopCat.of (U∩V : Set X))
      ((CompactHomologyClasses.ofAbsolute X (p+q+1) z).restrict (U∩V) (hU.inter hV)) p (q+1) (by omega)
        (compactCohomologyMVConnecting U V hU hV hcov q a)) :=
  compactCapConnecting U V hU hV hcov p q (CompactHomologyClasses.ofAbsolute X (p+q+1) z) a

theorem compactCapConnecting_at (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ)
    (p q d : ℕ) (h : p+q+1=d) (z : CompactHomologyClasses X d) (a : compactlySupportedCohomology X q) :
    mayerVietorisConnecting U V hU hV hcov p (compactSupportCap z (p+1) q (by omega) a) =
      -((-1 : ℚ)^p • compactSupportCap (X := TopCat.of (U∩V : Set X))
        (z.restrict (U∩V) (hU.inter hV)) p (q+1) (by omega) (compactCohomologyMVConnecting U V hU hV hcov q a)) := by
  subst d
  exact compactCapConnecting U V hU hV hcov p q z a

end Novikov
