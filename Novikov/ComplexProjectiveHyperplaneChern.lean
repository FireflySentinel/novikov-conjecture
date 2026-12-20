module

public import Novikov.ComplexProjectiveTensor

@[expose] public section

noncomputable section

namespace Novikov

open Set CategoryTheory CategoryTheory.Limits
open scoped ComplexConjugate Matrix

def complexProjectiveHyperplaneMap (n : ℕ) : TopCat.of (ComplexProjectiveSpace n) ⟶ TopCat.of (ComplexProjectiveSpace (n+1)) :=
  TopCat.ofHom ⟨complexProjectiveHyperplaneInclusion n,complexProjectiveHyperplaneInclusion_continuous n⟩

lemma complexProjectiveHyperplane_atlasMap (n : ℕ) (i : Fin n) (p : ComplexProjectiveSpace n)
    (hp : p ∈ complexProjectiveChartDomain n i) :
    complexProjectiveHyperplaneMap n p ∈ complexProjectiveChartDomain (n+1) i.castSucc := by
  change 0 < (complexProjectiveHyperplaneMatrix p.val i.castSucc i.castSucc).re
  change 0 < (p.val i i).re at hp
  simpa [complexProjectiveHyperplaneMatrix] using hp

lemma complexProjectiveHyperplaneVector_phase {n : ℕ} (v : UnitComplexVector n) (z : Circle) :
    complexProjectiveHyperplaneVector (unitComplexVectorPhase z v) =
      unitComplexVectorPhase z (complexProjectiveHyperplaneVector v) := by
  apply Subtype.ext
  funext i
  cases i using Fin.lastCases <;> simp [complexProjectiveHyperplaneVector,unitComplexVectorPhase]

lemma complexProjectiveHyperplane_chartLift {n : ℕ} (i : Fin n) (p : complexProjectiveChartDomain n i) :
    complexProjectiveChartLift i.castSucc ⟨complexProjectiveHyperplaneMap n p.val,complexProjectiveHyperplane_atlasMap n i p.val p.property⟩ =
      complexProjectiveHyperplaneVector (complexProjectiveChartLift i p) := by
  apply Subtype.ext
  funext j
  cases j using Fin.lastCases <;>
    simp [complexProjectiveChartLift,complexProjectiveChartLiftValues,complexProjectiveHyperplaneVector,
      complexProjectiveHyperplaneMap,complexProjectiveHyperplaneInclusion,complexProjectiveHyperplaneMatrix]

theorem complexProjectiveHyperplane_transition {n : ℕ} (i j : Fin n)
    (p : ↥(complexProjectiveChartDomain n i ∩ complexProjectiveChartDomain n j)) :
    complexProjectiveTransitionCircle i.castSucc j.castSucc
      ⟨complexProjectiveHyperplaneMap n p.val,complexProjectiveHyperplane_atlasMap n i p.val p.property.1,
        complexProjectiveHyperplane_atlasMap n j p.val p.property.2⟩ =
      complexProjectiveTransitionCircle i j p := by
  let x := complexProjectiveHyperplaneMap n p.val
  let v := complexProjectiveChartLift i.castSucc ⟨x,complexProjectiveHyperplane_atlasMap n i p.val p.property.1⟩
  let w := complexProjectiveChartLift j.castSucc ⟨x,complexProjectiveHyperplane_atlasMap n j p.val p.property.2⟩
  have h : complexProjectiveProjection (n+1) v=complexProjectiveProjection (n+1) w := by
    unfold v w
    rw [complexProjectiveChartLift_section,complexProjectiveChartLift_section]
  have hu := (complexProjectiveProjection_fibers v w).mp h
  apply hu.unique
  · exact complexProjectiveTransitionCircle_section _ _ _
  · have hv : v = complexProjectiveHyperplaneVector (complexProjectiveChartLift i ⟨p.val,p.property.1⟩) :=
      complexProjectiveHyperplane_chartLift i ⟨p.val,p.property.1⟩
    have hw : w = complexProjectiveHyperplaneVector (complexProjectiveChartLift j ⟨p.val,p.property.2⟩) :=
      complexProjectiveHyperplane_chartLift j ⟨p.val,p.property.2⟩
    rw [hv,hw,
      ←complexProjectiveHyperplaneVector_phase,complexProjectiveTransitionCircle_section i j p]

theorem complexProjectiveHyperplane_atlasTransition (n : ℕ) (i j : Fin n) (p : ComplexProjectiveSpace n)
    (hi : p∈(complexProjectiveCircleAtlas n).base i) (hj : p∈(complexProjectiveCircleAtlas n).base j) :
    (complexProjectiveCircleAtlas (n+1)).transition i.castSucc j.castSucc
      ⟨complexProjectiveHyperplaneMap n p,complexProjectiveHyperplane_atlasMap n i p hi,complexProjectiveHyperplane_atlasMap n j p hj⟩ =
      (complexProjectiveCircleAtlas n).transition i j ⟨p,hi,hj⟩ := by
  change realCircleHomeomorph.symm (complexProjectiveTransitionCircle i.castSucc j.castSucc _) =
    realCircleHomeomorph.symm (complexProjectiveTransitionCircle i j _)
  exact congrArg realCircleHomeomorph.symm (complexProjectiveHyperplane_transition i j ⟨p,hi,hj⟩)

theorem complexProjectiveHyperplane_firstChern (n : ℕ) :
    rationalCohomologyMap (complexProjectiveHyperplaneMap n) 2 (complexProjectiveChernSize (n+1)) =
      complexProjectiveChernSize n := by
  rw [complexProjectiveChernSize_cover,complexProjectiveChernSize_cover]
  let A := complexProjectiveCircleAtlas n
  let B := complexProjectiveCircleAtlas (n+1)
  let f := complexProjectiveHyperplaneMap n
  let g := Fin.castSucc (n := n)
  let F := CircleAtlas.chartNerveMap A B f g (complexProjectiveHyperplane_atlasMap n)
  exact CircleAtlas.OpenCover.firstChern_natural (complexProjectiveChernCover n) (complexProjectiveChernCover (n+1)) f F
    (CircleAtlas.chartNerveMap_forget _ _ _ _ _) (CircleAtlas.chartNerveMap_classify _ _ _ _ _ (complexProjectiveHyperplane_atlasTransition n))

set_option backward.isDefEq.respectTransparency false in
lemma complexProjectiveCoverBHomotopyEquiv_invFun_inclusion (n : ℕ) :
    TopCat.ofHom (complexProjectiveCoverBHomotopyEquiv n).invFun ≫ singularSubspaceIncl (complexProjectiveCoverB n) =
      complexProjectiveHyperplaneMap (n+1) := by
  apply ConcreteCategory.hom_ext
  intro x
  rfl

theorem complexProjectiveHyperplaneMayerVietoris_isIso (n k : ℕ) (hk : 1≤k) (hn : k≤n) :
    IsIso (mayerVietorisSecond (complexProjectiveCoverA n) (complexProjectiveCoverB n)
      (complexProjectiveChartDomain_open (n+2) (Fin.last (n+1))) (complexProjectiveHyperplaneNeighborhood_open (n+1))
      (complexProjectiveCover (n+1)) (2*k)) := by
  let A := complexProjectiveCoverA n
  let B := complexProjectiveCoverB n
  let hA := complexProjectiveChartDomain_open (n+2) (Fin.last (n+1))
  let hB := complexProjectiveHyperplaneNeighborhood_open (n+1)
  let hcov := complexProjectiveCover (n+1)
  let f := mayerVietorisSecond A B hA hB hcov (2*k)
  have hz₁ : IsZero (rationalHomology (TopCat.of (↥(A∩B))) (2*k)) := by
    have hz := complexProjectiveCoverInterHomologyOffTop n (2*k-1) (by omega)
    rwa [show 2*k-1+1=2*k by omega] at hz
  have hz₂ : IsZero (rationalHomology (TopCat.of (↥(A∩B))) (2*k-1)) := by
    have hz := complexProjectiveCoverInterHomologyOffTop n (2*k-2) (by omega)
    rwa [show 2*k-2+1=2*k-1 by omega] at hz
  let hmono : Mono f := (mayerVietorisHomologyExactSecond A B hA hB hcov (2*k)).mono_g (hz₁.eq_of_src _ _)
  let hepi : Epi f := by
    have he : Epi (mayerVietorisSecond A B hA hB hcov (2*k-1+1)) :=
      (mayerVietorisHomologyExactThird A B hA hB hcov (2*k-1)).epi_f (hz₂.eq_of_tgt _ _)
    have hd : 2*k-1+1=2*k := by omega
    change Epi (mayerVietorisSecond A B hA hB hcov (2*k))
    exact Eq.mp (congrArg (fun q => Epi (mayerVietorisSecond A B hA hB hcov q)) hd) he
  exact isIso_of_mono_of_epi f

theorem complexProjectiveHyperplaneInclusion_isIso (n k : ℕ) (hk : 1≤k) (hn : k≤n) :
    IsIso (ModuleCat.ofHom (rationalHomologyMap (singularSubspaceIncl (complexProjectiveCoverB n)) (2*k))) := by
  let A := complexProjectiveCoverA n
  let B := complexProjectiveCoverB n
  let hA := complexProjectiveChartDomain_open (n+2) (Fin.last (n+1))
  let hB := complexProjectiveHyperplaneNeighborhood_open (n+1)
  let hcov := complexProjectiveCover (n+1)
  let f := mayerVietorisSecond A B hA hB hcov (2*k)
  let : IsIso f := complexProjectiveHyperplaneMayerVietoris_isIso n k hk hn
  have : ContractibleSpace A := complexProjectiveCoverA_contractible n
  have hzero : IsZero (rationalHomology (TopCat.of A) (2*k)) := by
    have he := contractibleHomologySuccIsZero (TopCat.of A) (2*k-1)
    rwa [show 2*k-1+1=2*k by omega] at he
  let hi : IsIso (biprod.inr : rationalHomology (TopCat.of B) (2*k) ⟶ complexProjectiveCoverHomologySum n (2*k)) := by
    refine ⟨⟨biprod.snd,biprod.inr_snd,?_⟩⟩
    rw [←biprod.total]
    rw [show (biprod.fst : complexProjectiveCoverHomologySum n (2*k) ⟶ rationalHomology (TopCat.of A) (2*k)) = 0 from hzero.eq_of_tgt _ _,zero_comp,zero_add]
  change IsIso (ModuleCat.ofHom (rationalHomologyMap (singularSubspaceIncl B) (2*k)))
  rw [←mayerVietorisSecond_inr A B hA hB hcov]
  change IsIso ((biprod.inr : rationalHomology (TopCat.of B) (2*k) ⟶ complexProjectiveCoverHomologySum n (2*k)) ≫ f)
  infer_instance

theorem complexProjectiveHyperplaneHomology_factor (n q : ℕ) :
    rationalHomologyMap (complexProjectiveHyperplaneMap (n+1)) q =
      (rationalHomologyMap (singularSubspaceIncl (complexProjectiveCoverB n)) q).comp
        (rationalHomologyMap (TopCat.ofHom (complexProjectiveCoverBHomotopyEquiv n).invFun) q) := by
  calc
    _ = rationalHomologyMap (TopCat.ofHom (complexProjectiveCoverBHomotopyEquiv n).invFun ≫
        singularSubspaceIncl (complexProjectiveCoverB n)) q :=
      congrArg (fun f => rationalHomologyMap f q) (complexProjectiveCoverBHomotopyEquiv_invFun_inclusion n).symm
    _ = _ := rationalHomologyMap_comp _ _ _

theorem complexProjectiveHyperplaneExcisiveInclusion_bijective (n k : ℕ) (hk : 1≤k) (hn : k≤n) :
    Function.Bijective (rationalHomologyMap (singularSubspaceIncl (complexProjectiveCoverB n)) (2*k)) := by
  let B := complexProjectiveCoverB n
  let f := rationalHomologyMap (singularSubspaceIncl B) (2*k)
  let : IsIso (ModuleCat.ofHom f) := complexProjectiveHyperplaneInclusion_isIso n k hk hn
  change Function.Bijective f
  exact ⟨(ModuleCat.mono_iff_injective (ModuleCat.ofHom f)).mp inferInstance,
    (ModuleCat.epi_iff_surjective (ModuleCat.ofHom f)).mp inferInstance⟩

theorem complexProjectiveHyperplaneHomology_bijective (n k : ℕ) (hk : 1≤k) (hn : k≤n) :
    Function.Bijective (rationalHomologyMap (complexProjectiveHyperplaneMap (n+1)) (2*k)) := by
  let B := TopCat.of (complexProjectiveCoverB n)
  let X := complexProjectiveTop n
  let e := complexProjectiveCoverBHomotopyEquiv n
  let f : X ⟶ B := TopCat.ofHom e.invFun
  have h : Function.Bijective (rationalHomologyMap f (2*k)) := by
    let E : rationalHomology B (2*k) ≃ₗ[ℚ] rationalHomology X (2*k) :=
      complexProjectiveCoverBHomologyEquiv n (2*k)
    exact E.symm.bijective
  have hi := complexProjectiveHyperplaneExcisiveInclusion_bijective n k hk hn
  have hc := hi.comp h
  change Function.Bijective ((rationalHomologyMap (singularSubspaceIncl (complexProjectiveCoverB n)) (2*k)).comp
    (rationalHomologyMap f (2*k))) at hc
  exact (congrArg (fun g : rationalHomology X (2*k) →ₗ[ℚ] rationalHomology (complexProjectiveTop (n+1)) (2*k) =>
    Function.Bijective g) (complexProjectiveHyperplaneHomology_factor n (2*k))).mpr hc

theorem complexProjectiveHyperplaneCohomology_injective (n k : ℕ) (hk : 1≤k) (hn : k≤n) :
    Function.Injective (rationalCohomologyMap (complexProjectiveHyperplaneMap (n+1)) (2*k)) :=
  LinearMap.dualMap_injective_of_surjective (complexProjectiveHyperplaneHomology_bijective n k hk hn).2

end Novikov
