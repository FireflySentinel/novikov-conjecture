module

public import Novikov.ComplexProjectiveHomology
public import Novikov.ComplexProjectiveLinearAction
public import Novikov.IntegralEuclideanLocalHomology
public import Novikov.IntegralLocalHomologyComparison

@[expose] public section

noncomputable section

open CategoryTheory Set Function
open scoped Classical Topology

namespace Novikov

open OAI.Topology.SingularHomology

def complexProjectiveBasePoint (n : ℕ) : ComplexProjectiveSpace (n+1) :=
  (complexProjectiveAffineInverse (Fin.last n) 0).val

lemma complexProjectiveBasePoint_raw (n : ℕ) :
    complexProjectiveBasePoint n =
      projectiveRawPoint (Pi.single (Fin.last n) (1:ℂ)) (by simp) := by
  let v := complexProjectiveAffineUnitVector (Fin.last n) (0 : Fin n→ℂ)
  have hv : v.val = Pi.single (Fin.last n) (1:ℂ) := by
    funext i
    have hnorm : complexProjectiveAffineRadius (0 : Fin n→ℂ) = 1 := by
      simp [complexProjectiveAffineRadius]
    change complexProjectiveAffineRawVector (Fin.last n) 0 i /
      (complexProjectiveAffineRadius (0 : Fin n→ℂ) : ℂ) = _
    rw [hnorm,Complex.ofReal_one,div_one]
    refine Fin.succAboveCases (Fin.last n) ?_ (fun j => ?_) i
    · rw [complexProjectiveAffineRawVector_same,Pi.single_eq_same]
    · rw [complexProjectiveAffineRawVector_other,Pi.zero_apply,Pi.single_eq_of_ne (Fin.succAbove_ne _ _)]
  change complexProjectiveProjection (n+1) v = _
  rw [←projectiveRawPoint_unit v (unitComplexVector_val_ne_zero v)]
  exact projectiveRawPoint_congr hv _ _

lemma complexProjectiveHyperplaneNeighborhood_complement (n : ℕ) :
    complexProjectiveHyperplaneNeighborhood n = ({complexProjectiveBasePoint n}ᶜ : Set (ComplexProjectiveSpace (n+1))) := by
  ext p
  by_cases hp : p ∈ complexProjectiveChartDomain (n+1) (Fin.last n)
  · let q : complexProjectiveChartDomain (n+1) (Fin.last n) := ⟨p,hp⟩
    let z := complexProjectiveAffineCoordinates (Fin.last n) q
    have he : complexProjectiveAffineInverse (Fin.last n) z = q :=
      complexProjectiveAffineInverse_coordinates (Fin.last n) q
    rw [show p = (complexProjectiveAffineInverse (Fin.last n) z).val from congrArg Subtype.val he.symm,
      complexProjectiveAffineInverse_mem_neighborhood]
    change z ≠ 0 ↔ (complexProjectiveAffineInverse (Fin.last n) z).val ≠
      (complexProjectiveAffineInverse (Fin.last n) 0).val
    constructor
    · intro hz h
      exact hz ((complexProjectiveAffineChart (Fin.last n)).symm.injective (Subtype.ext h))
    · intro hz h
      exact hz (congrArg (fun t => (complexProjectiveAffineInverse (Fin.last n) t).val) h)
  · have hp' : (p.val (Fin.last n) (Fin.last n)).re ≤ 0 := le_of_not_gt hp
    change (p.val (Fin.last n) (Fin.last n)).re < 1 ↔ p ≠ complexProjectiveBasePoint n
    have h₁ := hp'.trans_lt zero_lt_one
    have h₂ : p ≠ complexProjectiveBasePoint n := by
      intro h
      exact hp (h.symm ▸ (complexProjectiveAffineInverse (Fin.last n) 0).property)
    exact ⟨fun _ => h₂,fun _ => h₁⟩

section Coefficients

variable (R : Type) [CommRing R]

def oaiProjectivePunctureEquiv (n q : ℕ) :
    OAIH R (↥({complexProjectiveBasePoint (n+1)}ᶜ : Set (ComplexProjectiveSpace (n+2)))) q ≃ₗ[R]
      OAIH R (ComplexProjectiveSpace (n+1)) q := by
  rw [←complexProjectiveHyperplaneNeighborhood_complement]
  exact oaiHomologyHomotopyEquiv R (complexProjectiveCoverBHomotopyEquiv n) q

def oaiProjectiveBaseLocalEquiv (n q : ℕ) :
    Relative.Homology R ({complexProjectiveBasePoint n}ᶜ : Set (ComplexProjectiveSpace (n+1))) q ≃ₗ[R]
      Relative.Homology R ({0}ᶜ : Set (Fin (n+n)→ℝ)) q := by
  let X := ComplexProjectiveSpace (n+1)
  let U := complexProjectiveChartDomain (n+1) (Fin.last n)
  let e := (complexProjectiveAffineChart (Fin.last n)).trans (complexAffineRealHomeomorph n)
  let p := complexProjectiveBasePoint n
  have hp : p ∈ U := (complexProjectiveAffineInverse (Fin.last n) 0).property
  have he : e (⟨p,hp⟩ : U) = 0 := by
    change complexAffineRealHomeomorph n (complexProjectiveAffineCoordinates (Fin.last n)
      (complexProjectiveAffineInverse (Fin.last n) 0)) = 0
    rw [complexProjectiveAffineCoordinates_inverse,complexAffineRealHomeomorph_zero]
  exact (oaiLocalNeighborEquiv R U (complexProjectiveChartDomain_open _ _) p hp q).symm.trans
    (he ▸ oaiLocalHomeomorphEquiv R e ⟨p,hp⟩ q)

def oaiProjectiveBaseLocalTopEquiv (n : ℕ) :
    Relative.Homology R ({complexProjectiveBasePoint (n+1)}ᶜ : Set (ComplexProjectiveSpace (n+2))) (n+1+(n+1)) ≃ₗ[R] R := by
  let e := oaiProjectiveBaseLocalEquiv R (n+1) (n+1+(n+1))
  have h : n+1+(n+1)=n+n+2 := by omega
  rw [h] at e
  rw [h]
  exact e.trans (oaiLocalEuclideanTopEquiv R (n+n))

lemma oaiProjectiveBaseLocalAbove (n q : ℕ) (hq : n+1+(n+1)<q) :
    Subsingleton (Relative.Homology R ({complexProjectiveBasePoint (n+1)}ᶜ : Set (ComplexProjectiveSpace (n+2))) q) := by
  let e := oaiProjectiveBaseLocalEquiv R (n+1) q
  have h : n+1+(n+1)=n+n+2 := by omega
  rw [h] at e
  let := oaiLocalEuclideanAbove R (n+n) q (by omega)
  exact e.injective.subsingleton

lemma oaiComplexProjectiveAbove (n q : ℕ) (hq : n+n<q) :
    Subsingleton (OAIH R (ComplexProjectiveSpace (n+1)) q) := by
  induction n generalizing q with
  | zero =>
    obtain ⟨q,rfl⟩ : ∃ l : ℕ, q=l+1 := ⟨q-1,by omega⟩
    let : ContractibleSpace (ComplexProjectiveSpace 1) := complexProjectivePoint_contractible
    exact Chains.subsingleton_of_contractible R q
  | succ n ih =>
    let A : Set (ComplexProjectiveSpace (n+2)) := {complexProjectiveBasePoint (n+1)}ᶜ
    let := ih q (by omega)
    let : Subsingleton (OAIH R (↥A) q) := (oaiProjectivePunctureEquiv R n q).injective.subsingleton
    let : Subsingleton ((Chains.supportedComplex R A).complex.Homology q) :=
      (Relative.subspaceEquiv R A q).symm.injective.subsingleton
    let := oaiProjectiveBaseLocalAbove R n q hq
    exact (ExactPair.injective_of_subsingleton ((Chains.supportedComplex R A).shortExact.exact_middle q)).subsingleton

lemma oaiProjectiveBaseProjection_bijective (n : ℕ) :
    Function.Bijective ((Chains.supportedComplex R
      ({complexProjectiveBasePoint (n+1)}ᶜ : Set (ComplexProjectiveSpace (n+2)))).projection.homologyMap (n+1+(n+1))) := by
  let A : Set (ComplexProjectiveSpace (n+2)) := {complexProjectiveBasePoint (n+1)}ᶜ
  let : Subsingleton (OAIH R (ComplexProjectiveSpace (n+1)) (n+1+(n+1))) :=
    oaiComplexProjectiveAbove R n _ (by omega)
  let : Subsingleton (OAIH R (ComplexProjectiveSpace (n+1)) (n+n+1)) :=
    oaiComplexProjectiveAbove R n _ (by omega)
  let : Subsingleton (OAIH R (↥A) (n+1+(n+1))) :=
    (oaiProjectivePunctureEquiv R n _).injective.subsingleton
  let : Subsingleton (OAIH R (↥A) (n+n+1)) :=
    (oaiProjectivePunctureEquiv R n _).injective.subsingleton
  let : Subsingleton ((Chains.supportedComplex R A).complex.Homology (n+1+(n+1))) :=
    (Relative.subspaceEquiv R A _).symm.injective.subsingleton
  let : Subsingleton ((Chains.supportedComplex R A).complex.Homology (n+n+1)) :=
    (Relative.subspaceEquiv R A _).symm.injective.subsingleton
  let s := (Chains.supportedComplex R A).shortExact
  constructor
  · exact ExactPair.injective_of_subsingleton (s.exact_middle _)
  · have h : Surjective ((Chains.supportedComplex R A).projection.homologyMap (n+n+1+1)) :=
      ExactPair.surjective_of_subsingleton (s.exact_right (n+n+1))
    have hd : n+n+1+1=n+1+(n+1) := by omega
    change Surjective ((Chains.supportedComplex R A).projection.homologyMap (n+1+(n+1)))
    exact hd ▸ h

lemma oaiLocalProjection_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (f : C(X,Y)) (h : MapsTo f U V) (q : ℕ)
    (z : OAIH R X q) :
    (Relative.inducedMap R U V f h).homologyMap q ((Chains.supportedComplex R U).projection.homologyMap q z) =
      (Chains.supportedComplex R V).projection.homologyMap q (Homology.map R f q z) := by
  have he : (Relative.inducedMap R U V f h).comp (Chains.supportedComplex R U).projection =
      (Chains.supportedComplex R V).projection.comp (inducedMap R f) :=
    (Subcomplex.projection_quotientMap (Chains.push_supportedIn R f h)).symm
  simpa only [ChainMap.homologyMap_comp,LinearMap.comp_apply] using
    DFunLike.congr_fun (congrArg (fun m => m.homologyMap q) he) z

lemma oaiProjectiveProjection_bijective (n : ℕ) (p : ComplexProjectiveSpace (n+2)) :
    Function.Bijective ((Chains.supportedComplex R ({p}ᶜ : Set (ComplexProjectiveSpace (n+2)))).projection.homologyMap (n+1+(n+1))) := by
  let X := ComplexProjectiveSpace (n+2)
  let b := complexProjectiveBasePoint (n+1)
  obtain ⟨e,he⟩ := projectiveLinearHomeomorph_transitive_to_coordinate p (Fin.last (n+1))
  have h : e p = b := he.trans (complexProjectiveBasePoint_raw (n+1)).symm
  let U : Set X := {p}ᶜ
  let V : Set X := {b}ᶜ
  let f : C(X,X) := e
  have hm : MapsTo f U V := by
    intro x hx heq
    exact hx (e.injective (heq.trans h.symm))
  let j := Relative.inducedMap R U V f hm
  let eV : U ≃ₜ V := e.subtype (fun x => by
    change x ≠ p ↔ e x ≠ b
    exact ⟨fun hx heq => hx (e.injective (heq.trans h.symm)),
      fun hx heq => hx ((congrArg e heq).trans h)⟩)
  have hj : j.QuasiIso := by
    apply Relative.quasiIso_of_pair
    · exact Homology.quasiIso_of_homotopy_inverse R e.toHomotopyEquiv.toFun e.toHomotopyEquiv.invFun
        e.toHomotopyEquiv.left_inv e.toHomotopyEquiv.right_inv
    · exact Homology.quasiIso_of_homotopy_inverse R eV.toHomotopyEquiv.toFun eV.toHomotopyEquiv.invFun
        eV.toHomotopyEquiv.left_inv eV.toHomotopyEquiv.right_inv
  let q := n+1+(n+1)
  let L := (Chains.supportedComplex R U).projection.homologyMap q
  let L' := (Chains.supportedComplex R V).projection.homologyMap q
  let E := oaiHomologyHomotopyEquiv R e.toHomotopyEquiv q
  let E' := j.homologyEquiv hj q
  have hcomp (z : OAIH R X q) : E' (L z) = L' (E z) := oaiLocalProjection_natural R U V f hm q z
  have hL' := oaiProjectiveBaseProjection_bijective R n
  constructor
  · intro x y hxy
    apply E.injective
    apply hL'.1
    exact (hcomp x).symm.trans ((congrArg E' hxy).trans (hcomp y))
  · intro y
    obtain ⟨z,hz⟩ := hL'.2 (E' y)
    refine ⟨E.symm z,E'.injective ?_⟩
    rw [hcomp,E.apply_symm_apply,hz]

def oaiProjectiveGlobalOrientation (n : ℕ) :
    OAIH R (ComplexProjectiveSpace (n+2)) (n+1+(n+1)) ≃ₗ[R] R :=
  (LinearEquiv.ofBijective _ (oaiProjectiveBaseProjection_bijective R n)).trans
    (oaiProjectiveBaseLocalTopEquiv R n)

end Coefficients

def projectiveIntegralFundamentalClass (n : ℕ) :
    integralHomology (complexProjectiveTop (n+1)) (n+1+(n+1)) :=
  (integralAbsoluteHomologyEquiv _ _).symm ((oaiProjectiveGlobalOrientation ℤ n).symm 1)

def projectiveIntegralLocalOrientationEquiv (n : ℕ) (p : ComplexProjectiveSpace (n+2)) :
    localIntegralHomology (complexProjectiveTop (n+1)) p (n+1+(n+1)) ≃ₗ[ℤ] ℤ := by
  let X := complexProjectiveTop (n+1)
  let U : Set X := {p}ᶜ
  let q := n+1+(n+1)
  let f : OAIH ℤ X q →ₗ[ℤ] Relative.Homology ℤ U q := (Chains.supportedComplex ℤ U).projection.homologyMap q
  let e : OAIH ℤ X q ≃ₗ[ℤ] Relative.Homology ℤ U q := LinearEquiv.ofBijective f (oaiProjectiveProjection_bijective ℤ n p)
  exact (integralLocalHomologyEquiv X p q).trans (e.symm.trans (oaiProjectiveGlobalOrientation ℤ n))

lemma projectiveIntegralLocalOrientationEquiv_apply (n : ℕ) (p : ComplexProjectiveSpace (n+2)) :
    projectiveIntegralLocalOrientationEquiv n p
      (localIntegralHomologyMap (complexProjectiveTop (n+1)) p _
        (projectiveIntegralFundamentalClass n)) = 1 := by
  unfold projectiveIntegralLocalOrientationEquiv
  rw [LinearEquiv.trans_apply,integralLocalHomologyEquiv_projection]
  let X := complexProjectiveTop (n+1)
  let U : Set X := {p}ᶜ
  let q := n+1+(n+1)
  let f : OAIH ℤ X q →ₗ[ℤ] Relative.Homology ℤ U q := (Chains.supportedComplex ℤ U).projection.homologyMap q
  let e := LinearEquiv.ofBijective f (oaiProjectiveProjection_bijective ℤ n p)
  change oaiProjectiveGlobalOrientation ℤ n
    (e.symm (e (integralAbsoluteHomologyEquiv X q (projectiveIntegralFundamentalClass n)))) = 1
  rw [LinearEquiv.symm_apply_apply]
  have hu : integralAbsoluteHomologyEquiv X q (projectiveIntegralFundamentalClass n) =
      (oaiProjectiveGlobalOrientation ℤ n).symm 1 :=
    (integralAbsoluteHomologyEquiv X q).apply_symm_apply _
  rw [hu,LinearEquiv.apply_symm_apply]

def orientedComplexProjectiveSpace (n : ℕ) : ClosedOrientedManifold.{0} (n+1+(n+1)) where
  space := complexProjectiveTop (n+1)
  hausdorff := inferInstance
  compact := inferInstance
  secondCountable := by
    change SecondCountableTopology (ComplexProjectiveSpace (n+2))
    let : SecondCountableTopology (Matrix (Fin (n+2)) (Fin (n+2)) ℂ) :=
      inferInstanceAs (SecondCountableTopology (Fin (n+2) → Fin (n+2) → ℂ))
    exact (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding
      (Subtype.val : ComplexProjectiveSpace (n+2) → Matrix (Fin (n+2)) (Fin (n+2)) ℂ)).secondCountableTopology
  charts := by
    letI : ChartedSpace (Fin (n+1+(n+1))→ℝ) (Fin (n+1)→ℂ) :=
      (complexAffineRealHomeomorph (n+1)).symm.chartedSpace
    exact ChartedSpace.comp (Fin (n+1+(n+1))→ℝ) (Fin (n+1)→ℂ) (ComplexProjectiveSpace (n+2))
  fundamentalClass := projectiveIntegralFundamentalClass n
  localOrientation p := ⟨projectiveIntegralLocalOrientationEquiv n p,projectiveIntegralLocalOrientationEquiv_apply n p⟩

end Novikov
