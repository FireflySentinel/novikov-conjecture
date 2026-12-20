module

public import Novikov.ComplexProjectiveLine
public import Novikov.EuclideanPuncturedHomology

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory CategoryTheory.Limits
open scoped Topology

def complexAffineRealHomeomorph (n : ℕ) : (Fin n→ℂ) ≃ₜ (Fin (n+n)→ℝ) where
  toFun v i := Sum.elim (fun k => (v k).re) (fun k => (v k).im) (finSumFinEquiv.symm i)
  invFun u i := Complex.equivRealProdCLM.symm (u (finSumFinEquiv (Sum.inl i)),u (finSumFinEquiv (Sum.inr i)))
  left_inv v := by
    funext i
    simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    exact Complex.equivRealProdCLM.symm_apply_apply (v i)
  right_inv u := by
    funext i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    simp only [Equiv.symm_apply_apply]
    cases j with
    | inl j => exact congrArg Prod.fst (Complex.equivRealProdCLM.apply_symm_apply (u (finSumFinEquiv (Sum.inl j)),u (finSumFinEquiv (Sum.inr j))))
    | inr j => exact congrArg Prod.snd (Complex.equivRealProdCLM.apply_symm_apply (u (finSumFinEquiv (Sum.inl j)),u (finSumFinEquiv (Sum.inr j))))
  continuous_toFun := by
    apply continuous_pi
    intro i
    cases h : finSumFinEquiv.symm i with
    | inl j =>
      simp only [Sum.elim_inl]
      exact Complex.continuous_re.comp (continuous_apply j)
    | inr j =>
      simp only [Sum.elim_inr]
      exact Complex.continuous_im.comp (continuous_apply j)
  continuous_invFun := continuous_pi fun i => Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_apply _).prodMk (continuous_apply _))

theorem complexAffineRealHomeomorph_zero (n : ℕ) : complexAffineRealHomeomorph n 0=0 := by
  funext i
  change Sum.elim (fun _ : Fin n => (0:ℂ).re) (fun _ : Fin n => (0:ℂ).im) (finSumFinEquiv.symm i)=0
  cases finSumFinEquiv.symm i <;> rfl

def complexAffinePuncturedRealHomeomorph (n : ℕ) : puncturedSpace (Fin n→ℂ) ≃ₜ puncturedSpace (Fin (n+n)→ℝ) where
  toFun z := ⟨complexAffineRealHomeomorph n z.val,fun h => z.property ((complexAffineRealHomeomorph n).injective (h.trans (complexAffineRealHomeomorph_zero n).symm))⟩
  invFun u := ⟨(complexAffineRealHomeomorph n).symm u.val,fun h => u.property
    (((complexAffineRealHomeomorph n).apply_symm_apply u.val).symm.trans
      ((congrArg (complexAffineRealHomeomorph n) h).trans (complexAffineRealHomeomorph_zero n)))⟩
  left_inv _ := Subtype.ext ((complexAffineRealHomeomorph n).symm_apply_apply _)
  right_inv _ := Subtype.ext ((complexAffineRealHomeomorph n).apply_symm_apply _)
  continuous_toFun := ((complexAffineRealHomeomorph n).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((complexAffineRealHomeomorph n).symm.continuous.comp continuous_subtype_val).subtype_mk _

abbrev complexProjectiveTop (n : ℕ) := TopCat.of (ComplexProjectiveSpace (n+1))
abbrev complexProjectiveCoverA (n : ℕ) : Set (complexProjectiveTop (n+1)) := complexProjectiveChartDomain (n+2) (Fin.last (n+1))
abbrev complexProjectiveCoverB (n : ℕ) : Set (complexProjectiveTop (n+1)) := complexProjectiveHyperplaneNeighborhood (n+1)
abbrev complexProjectiveCoverInter (n : ℕ) : Set (complexProjectiveTop (n+1)) := complexProjectiveCoverA n ∩ complexProjectiveCoverB n

def complexProjectiveCoverBHomotopyEquiv (n : ℕ) : ContinuousMap.HomotopyEquiv (complexProjectiveCoverB n) (complexProjectiveTop n) :=
  (complexProjectiveHyperplaneNeighborhoodHomotopyEquiv (n+1)).trans (complexProjectiveHyperplaneHomeomorph (n+1)).symm.toHomotopyEquiv

def complexProjectiveCoverInterHomeomorph (n : ℕ) : complexProjectiveCoverInter n ≃ₜ puncturedSpace (Fin ((n+1)+(n+1))→ℝ) :=
  (complexProjectiveIntersectionHomeomorph (n+1)).trans (complexAffinePuncturedRealHomeomorph (n+1))

theorem complexProjectiveCoverA_contractible (n : ℕ) : ContractibleSpace (complexProjectiveCoverA n) :=
  (complexProjectiveAffineChart (Fin.last (n+1))).contractibleSpace

def complexProjectiveHomologyZeroEquiv (n : ℕ) : rationalHomology (complexProjectiveTop n) 0 ≃ₗ[ℚ] ℚ := by
  have : PathConnectedSpace (ComplexProjectiveSpace (n+1)) := complexProjectiveSpace_pathConnected n
  exact (asIso ((TopCat.toSSet.obj (complexProjectiveTop n)).homology₀ε rationalCoefficient)).toLinearEquiv.trans ULift.moduleEquiv

def complexProjectiveCoverBHomologyEquiv (n k : ℕ) : rationalHomology (TopCat.of (complexProjectiveCoverB n)) k ≃ₗ[ℚ]
    rationalHomology (complexProjectiveTop n) k := rationalHomologyEquivOfHomotopy (complexProjectiveCoverBHomotopyEquiv n) k

def complexProjectiveCoverInterHomologyZeroEquiv (n : ℕ) : rationalHomology (TopCat.of (complexProjectiveCoverInter n)) 0 ≃ₗ[ℚ] ℚ := by
  have e := rationalHomologyEquivOfHomotopy (X:=TopCat.of (complexProjectiveCoverInter n))
    (Y:=puncturedEuclideanSpace ((n+1)+(n+1))) (complexProjectiveCoverInterHomeomorph n).toHomotopyEquiv 0
  have h : (n+1)+(n+1)=2*n+2 := by omega
  rw [h] at e
  exact e.trans (puncturedEuclideanHomologyZeroEquiv (2*n))

def complexProjectiveCoverInterHomologyTopEquiv (n : ℕ) : rationalHomology (TopCat.of (complexProjectiveCoverInter n)) (2*n+1) ≃ₗ[ℚ] ℚ := by
  have e := rationalHomologyEquivOfHomotopy (X:=TopCat.of (complexProjectiveCoverInter n))
    (Y:=puncturedEuclideanSpace ((n+1)+(n+1))) (complexProjectiveCoverInterHomeomorph n).toHomotopyEquiv (2*n+1)
  have h : (n+1)+(n+1)=2*n+2 := by omega
  rw [h] at e
  exact e.trans (puncturedEuclideanTopHomologyEquiv (2*n))

theorem complexProjectiveCoverInterHomologyOffTop (n k : ℕ) (hk : k+1≠2*n+1) :
    IsZero (rationalHomology (TopCat.of (complexProjectiveCoverInter n)) (k+1)) := by
  have e := rationalHomologyEquivOfHomotopy (X:=TopCat.of (complexProjectiveCoverInter n))
    (Y:=puncturedEuclideanSpace ((n+1)+(n+1))) (complexProjectiveCoverInterHomeomorph n).toHomotopyEquiv (k+1)
  have h : (n+1)+(n+1)=(2*n+1)+1 := by omega
  rw [h] at e
  exact IsZero.of_iso (puncturedEuclideanHomologyOffTop (2*n+1) k hk) e.toModuleIso

abbrev complexProjectiveCoverHomologySum (n k : ℕ) : ModuleCat ℚ :=
  rationalHomology (TopCat.of (complexProjectiveCoverA n)) k ⊞ rationalHomology (TopCat.of (complexProjectiveCoverB n)) k

def complexProjectiveCoverSumHomologyZeroEquiv (n : ℕ) : complexProjectiveCoverHomologySum n 0 ≃ₗ[ℚ] ℚ×ℚ := by
  have : ContractibleSpace (complexProjectiveCoverA n) := complexProjectiveCoverA_contractible n
  exact (ModuleCat.biprodIsoProd _ _).toLinearEquiv.trans
    ((contractibleHomologyZeroEquiv (TopCat.of (complexProjectiveCoverA n))).prodCongr
      ((complexProjectiveCoverBHomologyEquiv n 0).trans (complexProjectiveHomologyZeroEquiv n)))

def complexProjectiveCoverSumPositiveEquiv (n k : ℕ) : complexProjectiveCoverHomologySum n (k+1) ≃ₗ[ℚ]
    rationalHomology (complexProjectiveTop n) (k+1) := by
  have : ContractibleSpace (complexProjectiveCoverA n) := complexProjectiveCoverA_contractible n
  have : Subsingleton (rationalHomology (TopCat.of (complexProjectiveCoverA n)) (k+1)) :=
    ModuleCat.isZero_iff_subsingleton.mp (contractibleHomologySuccIsZero _ k)
  letI : Unique (rationalHomology (TopCat.of (complexProjectiveCoverA n)) (k+1)) := uniqueOfSubsingleton 0
  exact ((ModuleCat.biprodIsoProd _ _).toLinearEquiv.trans LinearEquiv.uniqueProd).trans
    (complexProjectiveCoverBHomologyEquiv n (k+1))

section MayerVietoris

variable (n : ℕ)

local notation "A" => complexProjectiveCoverA n
local notation "B" => complexProjectiveCoverB n
local notation "hA" => complexProjectiveChartDomain_open (n+2) (Fin.last (n+1))
local notation "hB" => complexProjectiveHyperplaneNeighborhood_open (n+1)
local notation "hcov" => complexProjectiveCover (n+1)

def complexProjectiveLowerHomologyEquiv (k : ℕ) (hk : k+2≠2*n+1) (hk' : k+1≠2*n+1) :
    rationalHomology (complexProjectiveTop (n+1)) (k+2) ≃ₗ[ℚ] rationalHomology (complexProjectiveTop n) (k+2) := by
  let f := mayerVietorisSecond A B hA hB hcov (k+2)
  have : Mono f := (mayerVietorisHomologyExactSecond A B hA hB hcov (k+2)).mono_g
    ((complexProjectiveCoverInterHomologyOffTop n (k+1) hk).eq_of_src _ _)
  have : Epi f := (mayerVietorisHomologyExactThird A B hA hB hcov (k+1)).epi_f
    ((complexProjectiveCoverInterHomologyOffTop n k hk').eq_of_tgt _ _)
  have : IsIso f := isIso_of_mono_of_epi f
  exact (asIso f).symm.toLinearEquiv.trans (complexProjectiveCoverSumPositiveEquiv n (k+1))

def complexProjectiveTopHomologyEquiv (h₁ : IsZero (rationalHomology (complexProjectiveTop n) (2*n+2)))
    (h₂ : IsZero (rationalHomology (complexProjectiveTop n) (2*n+1))) :
    rationalHomology (complexProjectiveTop (n+1)) (2*n+2) ≃ₗ[ℚ] ℚ := by
  let f := mayerVietorisConnecting A B hA hB hcov (2*n+1)
  have hsum₁ : IsZero (complexProjectiveCoverHomologySum n (2*n+2)) := IsZero.of_iso h₁ (complexProjectiveCoverSumPositiveEquiv n (2*n+1)).toModuleIso
  have hsum₂ : IsZero (complexProjectiveCoverHomologySum n (2*n+1)) := IsZero.of_iso h₂ (complexProjectiveCoverSumPositiveEquiv n (2*n)).toModuleIso
  have : Mono f := (mayerVietorisHomologyExactThird A B hA hB hcov (2*n+1)).mono_g (hsum₁.eq_of_src _ _)
  have : Epi f := (mayerVietorisHomologyExactFirst A B hA hB hcov (2*n+1)).epi_f (hsum₂.eq_of_tgt _ _)
  have : IsIso f := isIso_of_mono_of_epi f
  exact (asIso f).toLinearEquiv.trans (complexProjectiveCoverInterHomologyTopEquiv n)

theorem complexProjectiveNearTopHomologyZero (hpos : 0<n)
    (h : IsZero (rationalHomology (complexProjectiveTop n) (2*n+1))) :
    IsZero (rationalHomology (complexProjectiveTop (n+1)) (2*n+1)) := by
  let f := mayerVietorisConnecting A B hA hB hcov (2*n)
  have hsum : IsZero (complexProjectiveCoverHomologySum n (2*n+1)) := IsZero.of_iso h (complexProjectiveCoverSumPositiveEquiv n (2*n)).toModuleIso
  have : Mono f := (mayerVietorisHomologyExactThird A B hA hB hcov (2*n)).mono_g (hsum.eq_of_src _ _)
  have hI : IsZero (rationalHomology (TopCat.of (complexProjectiveCoverInter n)) (2*n)) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*n≠0 by omega)
    rw [hk]
    exact complexProjectiveCoverInterHomologyOffTop n k (by omega)
  exact IsZero.of_mono f hI

theorem complexProjectiveHomologyOneIsZero (hPrev : IsZero (rationalHomology (complexProjectiveTop n) 1)) :
    IsZero (rationalHomology (complexProjectiveTop (n+1)) 1) := by
  let f := mayerVietorisConnecting A B hA hB hcov 0
  let g := mayerVietorisFirst A B 0
  let h := mayerVietorisSecond A B hA hB hcov 0
  have e₁ := complexProjectiveCoverInterHomologyZeroEquiv n
  have e₂ := complexProjectiveCoverSumHomologyZeroEquiv n
  have e₃ := complexProjectiveHomologyZeroEquiv (n+1)
  have : Module.Finite ℚ (rationalHomology (TopCat.of (complexProjectiveCoverInter n)) 0) := Module.Finite.of_injective e₁.toLinearMap e₁.injective
  have : Module.Finite ℚ (complexProjectiveCoverHomologySum n 0) := Module.Finite.of_injective e₂.toLinearMap e₂.injective
  have hsum : IsZero (complexProjectiveCoverHomologySum n 1) := IsZero.of_iso hPrev (complexProjectiveCoverSumPositiveEquiv n 0).toModuleIso
  have hf : Mono f := (mayerVietorisHomologyExactThird A B hA hB hcov 0).mono_g (hsum.eq_of_src _ _)
  have hh : Epi h := mayerVietorisSecond_zero_epi A B hA hB hcov
  have hfg : f≫g=0 := mayerVietorisConnecting_first_zero A B hA hB hcov 0
  have hgh : g≫h=0 := mayerVietorisFirst_second_zero A B hA hB hcov 0
  have h₁ : Module.finrank ℚ (rationalHomology (TopCat.of (complexProjectiveCoverInter n)) 0)=1 := e₁.finrank_eq.trans (Module.finrank_self ℚ)
  have h₂ : Module.finrank ℚ (complexProjectiveCoverHomologySum n 0)=2 := by rw [e₂.finrank_eq,Module.finrank_prod]; simp
  have h₃ : Module.finrank ℚ (rationalHomology (complexProjectiveTop (n+1)) 0)=1 := e₃.finrank_eq.trans (Module.finrank_self ℚ)
  have hrank := exactFour_finrank_relation f g h hf hh hfg hgh (mayerVietorisHomologyExactFirst A B hA hB hcov 0)
    (mayerVietorisHomologyExactSecond A B hA hB hcov 0)
  change Module.finrank ℚ (rationalHomology (complexProjectiveTop (n+1)) 1)+_=_+_ at hrank
  rw [h₁,h₂,h₃] at hrank
  have hfin : Module.finrank ℚ (rationalHomology (complexProjectiveTop (n+1)) 1)=0 := by omega
  have : Module.Finite ℚ (rationalHomology (complexProjectiveTop (n+1)) 1) := Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).mp hf)
  exact ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp hfin)

end MayerVietoris

theorem complexProjectivePoint_subsingleton : Subsingleton (ComplexProjectiveSpace 1) := by
  constructor
  intro p q
  obtain ⟨v,hv⟩ := p.property
  obtain ⟨w,hw⟩ := q.property
  apply Subtype.ext
  rw [←hv,←hw]
  ext i j
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst i
  subst j
  rw [complexLineProjectionMatrix_diag,complexLineProjectionMatrix_diag]
  have hp : Complex.normSq (v.val 0)=1 := by simpa [Fin.sum_univ_one] using v.property
  have hq : Complex.normSq (w.val 0)=1 := by simpa [Fin.sum_univ_one] using w.property
  rw [hp,hq]

theorem complexProjectivePoint_contractible : ContractibleSpace (ComplexProjectiveSpace 1) := by
  have : Subsingleton (ComplexProjectiveSpace 1) := complexProjectivePoint_subsingleton
  have : PathConnectedSpace (ComplexProjectiveSpace 1) := complexProjectiveSpace_pathConnected 0
  infer_instance

def ComplexProjectiveHomologyDescription (n : ℕ) : Prop :=
  (∀ k≤n, Nonempty (rationalHomology (complexProjectiveTop n) (2*k) ≃ₗ[ℚ] ℚ)) ∧
  (∀ q, q%2=1 ∨ 2*n<q → IsZero (rationalHomology (complexProjectiveTop n) q))

theorem complexProjectiveHomologyDescription (n : ℕ) : ComplexProjectiveHomologyDescription n := by
  induction n with
  | zero =>
    constructor
    · intro k hk
      have hk' : k=0 := by omega
      subst k
      exact ⟨complexProjectiveHomologyZeroEquiv 0⟩
    · intro q hq
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
      have : ContractibleSpace (complexProjectiveTop 0) := complexProjectivePoint_contractible
      exact contractibleHomologySuccIsZero _ k
  | succ n ih =>
    constructor
    · intro k hk
      by_cases hz : k=0
      · subst k
        exact ⟨complexProjectiveHomologyZeroEquiv (n+1)⟩
      by_cases ht : k=n+1
      · subst k
        exact ⟨complexProjectiveTopHomologyEquiv n (ih.2 _ (Or.inr (by omega))) (ih.2 _ (Or.inr (by omega)))⟩
      have hkn : k≤n := by omega
      obtain ⟨e⟩ := ih.1 k hkn
      let l := 2*k-2
      have hl : l+2=2*k := by dsimp [l]; omega
      have e' := complexProjectiveLowerHomologyEquiv n l (by omega) (by omega)
      rw [hl] at e'
      exact ⟨e'.trans e⟩
    · intro q hq
      by_cases h₁ : q=1
      · subst q
        exact complexProjectiveHomologyOneIsZero n (ih.2 1 (Or.inl rfl))
      by_cases hnear : q=2*n+1
      · subst q
        exact complexProjectiveNearTopHomologyZero n (by omega) (ih.2 _ (Or.inr (by omega)))
      have htop : q≠2*n+2 := by omega
      let l := q-2
      have hl : l+2=q := by dsimp [l]; omega
      have e := complexProjectiveLowerHomologyEquiv n l (by omega) (by omega)
      rw [hl] at e
      exact IsZero.of_iso (ih.2 q (by omega)) e.toModuleIso

def complexProjectiveHomologyEvenEquiv (n k : ℕ) (hk : k≤n) : rationalHomology (complexProjectiveTop n) (2*k) ≃ₗ[ℚ] ℚ :=
  ((complexProjectiveHomologyDescription n).1 k hk).some

theorem complexProjectiveHomologyOffDegree (n q : ℕ) (hq : q%2=1 ∨ 2*n<q) : IsZero (rationalHomology (complexProjectiveTop n) q) :=
  (complexProjectiveHomologyDescription n).2 q hq

end Novikov
