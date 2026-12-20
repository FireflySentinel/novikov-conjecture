module

public import Novikov.CompactCoverMVEndpoints
public import Novikov.CompactMayerVietorisMiddle

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X : TopCat.{u}} [T2Space X]

set_option backward.isDefEq.respectTransparency false in
def compactCoverMV₂Equiv (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    moduleFunctorDirectLimit (compactMV₂ (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n) ≃ₗ[ℚ]
      compactlySupportedCohomology (TopCat.of U) n × compactlySupportedCohomology (TopCat.of V) n := by
  let K : coverCompacts U V → Compacts U := Prod.fst
  let L : coverCompacts U V → Compacts V := Prod.snd
  have hK : Monotone K := fun _ _ h => h.1
  have hL : Monotone L := fun _ _ h => h.2
  let e₀ := moduleFunctorDirectLimitEquiv (compactMV₂Iso (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n)
  let e₁ := moduleFunctorDirectLimitProductEquiv (compactSupportCohomologyFunctor (coverAmbientLeft U V) (coverAmbientLeft_mono U V) n)
    (compactSupportCohomologyFunctor (coverAmbientRight U V) (coverAmbientRight_mono U V) n)
  let eU := moduleFunctorDirectLimitEquiv (openCompactCohomologyFunctorIso U hU K hK n)
  let eV := moduleFunctorDirectLimitEquiv (openCompactCohomologyFunctorIso V hV L hL n)
  let eU' := compactSupportCofinalEquiv (X := TopCat.of U) K hK (fun J => ⟨⟨J,⊥⟩,le_rfl⟩) n
  let eV' := compactSupportCofinalEquiv (X := TopCat.of V) L hL (fun J => ⟨⟨⊥,J⟩,le_rfl⟩) n
  exact e₀.trans (e₁.trans ((eU.trans eU').prodCongr (eV.trans eV')))

set_option backward.isDefEq.respectTransparency false in
theorem compactCoverMV₂Equiv_of (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) (i : coverCompacts U V)
    (a : (relativeCohomologyMayerVietorisShortComplex ((coverAmbientLeft U V i : Set X)ᶜ)
      ((coverAmbientRight U V i : Set X)ᶜ)).X₂.homology n) :
    let K := coverAmbientLeft U V i
    let L := coverAmbientRight U V i
    let x := relativeMayerVietorisMiddleEquiv ((K : Set X)ᶜ) ((L : Set X)ᶜ) n a
    compactCoverMV₂Equiv U V hU hV n (moduleFunctorDirectLimitOf
      (compactMV₂ (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n) i a) =
      (compactRelativeCohomologyMap (X := TopCat.of U) (i.1 : Set U) i.1.isCompact n ((openCompactCohomologyIso U hU i.1 n).hom x.1),
        compactRelativeCohomologyMap (X := TopCat.of V) (i.2 : Set V) i.2.isCompact n ((openCompactCohomologyIso V hV i.2 n).hom x.2)) := by
  let K : coverCompacts U V → Compacts U := Prod.fst
  let L : coverCompacts U V → Compacts V := Prod.snd
  have hK : Monotone K := fun _ _ h => h.1
  have hL : Monotone L := fun _ _ h => h.2
  let F := compactSupportCohomologyFunctor (coverAmbientLeft U V) (coverAmbientLeft_mono U V) n
  let G := compactSupportCohomologyFunctor (coverAmbientRight U V) (coverAmbientRight_mono U V) n
  let e₀ := compactMV₂Iso (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n
  let eU := openCompactCohomologyFunctorIso U hU K hK n
  let eV := openCompactCohomologyFunctorIso V hV L hL n
  let eU' := compactSupportCofinalEquiv (X := TopCat.of U) K hK (fun J => ⟨⟨J,⊥⟩,le_rfl⟩) n
  let eV' := compactSupportCofinalEquiv (X := TopCat.of V) L hL (fun J => ⟨⟨⊥,J⟩,le_rfl⟩) n
  let x := relativeMayerVietorisMiddleEquiv ((coverAmbientLeft U V i : Set X)ᶜ) ((coverAmbientRight U V i : Set X)ᶜ) n a
  change (eU'.prodCongr eV') (((moduleFunctorDirectLimitEquiv eU).prodCongr (moduleFunctorDirectLimitEquiv eV))
    (moduleFunctorDirectLimitProductEquiv F G (moduleFunctorDirectLimitEquiv e₀ (moduleFunctorDirectLimitOf _ i a)))) = _
  have he := moduleFunctorDirectLimitEquiv_of e₀ i a
  change _ = moduleFunctorDirectLimitOf (moduleFunctorProduct F G) i (x.1,x.2) at he
  rw [he,moduleFunctorDirectLimitProductEquiv_of]
  apply Prod.ext
  · change eU' (moduleFunctorDirectLimitEquiv eU (moduleFunctorDirectLimitOf F i x.1)) = _
    have h := moduleFunctorDirectLimitEquiv_of eU i x.1
    change moduleFunctorDirectLimitEquiv eU (moduleFunctorDirectLimitOf F i x.1) = _ at h
    rw [h]
    apply compactSupportCofinalMap_of
  · change eV' (moduleFunctorDirectLimitEquiv eV (moduleFunctorDirectLimitOf G i x.2)) = _
    have h := moduleFunctorDirectLimitEquiv_of eV i x.2
    change moduleFunctorDirectLimitEquiv eV (moduleFunctorDirectLimitOf G i x.2) = _ at h
    rw [h]
    apply compactSupportCofinalMap_of

def exactTransportMap {A B A' B' : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup A'] [Module ℚ A'] [AddCommGroup B'] [Module ℚ B'] (eA : A ≃ₗ[ℚ] A') (eB : B ≃ₗ[ℚ] B') (f : A →ₗ[ℚ] B) : A' →ₗ[ℚ] B' :=
  eB.toLinearMap.comp (f.comp eA.symm.toLinearMap)

lemma exactTransport {A B C A' B' C' : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup C] [Module ℚ C] [AddCommGroup A'] [Module ℚ A'] [AddCommGroup B'] [Module ℚ B'] [AddCommGroup C'] [Module ℚ C']
    (eA : A ≃ₗ[ℚ] A') (eB : B ≃ₗ[ℚ] B') (eC : C ≃ₗ[ℚ] C') (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) (h : Function.Exact f g) :
    Function.Exact (exactTransportMap eA eB f) (exactTransportMap eB eC g) := by
  intro b
  obtain ⟨b,rfl⟩ := eB.surjective b
  constructor
  · intro hb
    have he : eC (g b) = 0 := by simpa only [exactTransportMap,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using hb
    obtain ⟨a,ha⟩ := (h b).mp (eC.injective (he.trans (map_zero eC).symm))
    exact ⟨eA a,by simp only [exactTransportMap,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,ha]⟩
  · rintro ⟨a,ha⟩
    obtain ⟨a,rfl⟩ := eA.surjective a
    have he : eB (f a) = eB b := by simpa only [exactTransportMap,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using ha
    have hb : g b = 0 := (h b).mpr ⟨a,eB.injective he⟩
    simp only [exactTransportMap,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,hb,map_zero]

variable (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ)

set_option backward.isDefEq.respectTransparency false in
def compactCohomologyMVFirst (n : ℕ) :
    compactlySupportedCohomology (TopCat.of (U∩V : Set X)) n →ₗ[ℚ]
      compactlySupportedCohomology (TopCat.of U) n × compactlySupportedCohomology (TopCat.of V) n :=
  exactTransportMap (compactCoverMV₁Equiv U V hU hV n) (compactCoverMV₂Equiv U V hU hV n)
    (moduleFunctorDirectLimitMap (compactMVFirst (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n))

set_option backward.isDefEq.respectTransparency false in
def compactCohomologyMVSecond (n : ℕ) :
    compactlySupportedCohomology (TopCat.of U) n × compactlySupportedCohomology (TopCat.of V) n →ₗ[ℚ] compactlySupportedCohomology X n :=
  exactTransportMap (compactCoverMV₂Equiv U V hU hV n) (compactCoverMV₃Equiv U V hU hV hcov n)
    (moduleFunctorDirectLimitMap (compactMVSecond (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n))

set_option backward.isDefEq.respectTransparency false in
def compactCohomologyMVConnecting (n : ℕ) :
    compactlySupportedCohomology X n →ₗ[ℚ] compactlySupportedCohomology (TopCat.of (U∩V : Set X)) (n+1) :=
  exactTransportMap (compactCoverMV₃Equiv U V hU hV hcov n) (compactCoverMV₁Equiv U V hU hV (n+1))
    (moduleFunctorDirectLimitMap (compactMVConnecting (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n))

theorem compactCohomologyMV_mono₀ : Function.Injective (compactCohomologyMVFirst U V hU hV 0) :=
  (compactCoverMV₂Equiv U V hU hV 0).injective.comp
    ((compactMVLimit_mono₀ (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V)).comp
      (compactCoverMV₁Equiv U V hU hV 0).symm.injective)

set_option backward.isDefEq.respectTransparency false in
theorem compactCohomologyMV_exact₁ (n : ℕ) :
    Function.Exact (compactCohomologyMVConnecting U V hU hV hcov n) (compactCohomologyMVFirst U V hU hV (n+1)) :=
  exactTransport _ _ _ _ _ (compactMVLimit_exact₁ (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n)

set_option backward.isDefEq.respectTransparency false in
theorem compactCohomologyMV_exact₂ (n : ℕ) :
    Function.Exact (compactCohomologyMVFirst U V hU hV n) (compactCohomologyMVSecond U V hU hV hcov n) :=
  exactTransport _ _ _ _ _ (compactMVLimit_exact₂ (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n)

set_option backward.isDefEq.respectTransparency false in
theorem compactCohomologyMV_exact₃ (n : ℕ) :
    Function.Exact (compactCohomologyMVSecond U V hU hV hcov n) (compactCohomologyMVConnecting U V hU hV hcov n) :=
  exactTransport _ _ _ _ _ (compactMVLimit_exact₃ (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n)

end Novikov
