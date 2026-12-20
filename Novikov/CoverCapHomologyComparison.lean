module

public import Novikov.CoverCompactCapComparison
public import Novikov.CoverOrientation
public import Novikov.FundamentalCycle

@[expose] public section

noncomputable section

open CategoryTheory Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial

namespace Novikov

universe u

variable {G : Type u} [Group G] {n : ℕ} (M : ClosedOrientedManifold.{u} n)
    (f : M.space ⟶ classifyingSpace G)

def coverRelativeFundamentalCycle (K : Compacts (classifyingCoverTop f)) :
    relativeCycle (X:=classifyingCoverTop f) (K:Set _)ᶜ n :=
  shortComplexCycleMap ((HomologicalComplex.shortComplexFunctor' _ _ (n+1) n (n-1)).map
    (coverCompactRelativeChainMap f (K:Set _) K.isCompact)) M.fundamentalFreeCycleData

@[simp] theorem coverRelativeFundamentalCycle_val (K : Compacts (classifyingCoverTop f)) :
    (coverRelativeFundamentalCycle M f K).val.val =
      coverCompactLift f (K:Set _) K.isCompact n M.fundamentalFreeCycle := by
  change (coverCompactRelativeLift f (K:Set _) K.isCompact n M.fundamentalFreeCycleData.val).val=_
  rw [M.fundamentalFreeCycleData_val,coverCompactRelativeLift_val]

theorem coverRelativeFundamentalCycle_class (K : Compacts (classifyingCoverTop f)) :
    relativeHomologyClass (X:=classifyingCoverTop f) (K:Set _)ᶜ n (coverRelativeFundamentalCycle M f K) =
      (liftedCompactOrientation M f).value K := by
  have h := chainClass_natural (coverCompactRelativeChainMap f (K:Set _) K.isCompact) n M.fundamentalFreeCycleData
  rw [M.fundamentalFreeCycle_class] at h
  exact h.symm

section CompactCocycles

variable {X : TopCat.{u}} (p : ℕ) (φ : compactlySupportedCochainDegree X p)
    (hφ : compactlySupportedCochainDifferential X p φ=0)
    (K : Compacts X) (hKφ : IsRelativeCochain (K:Set X)ᶜ p φ.val)

def compactCochainCycleData :
    LinearMap.ker (cochainDegreeShortComplex (compactlySupportedCochainComplex X) p).g.hom :=
  ⟨φ,by
    apply LinearMap.mem_ker.mpr
    change (compactlySupportedCochainComplex X).d p (p+1) φ=0
    rw [compactlySupportedCochainComplex_d]
    exact hφ⟩

def compactSupportedRationalCocycle : rationalCocycle X p :=
  ⟨φ.val, by
    apply LinearMap.mem_ker.mpr
    change (rationalCochainComplex X).d p (p+1) φ.val = 0
    exact congrArg (fun x : compactlySupportedCochainDegree X (p+1) => x.val) hφ⟩

def compactSupportedRelativeCocycle : relativeCocycle (K:Set X)ᶜ p :=
  ⟨relativeCochainRestrictionDegree (K:Set X)ᶜ p φ.val,
    LinearMap.mem_ker.mpr (relativeCochainRestriction_cocycle (K:Set X)ᶜ p
      (compactSupportedRationalCocycle p φ hφ) hKφ)⟩

theorem compactSupportedRelativeCocycle_inclusion :
    (relativeCocycleInclusion (K:Set X)ᶜ p
      (compactSupportedRelativeCocycle p φ hφ K hKφ)).val = φ.val :=
  relativeCochainInclusionRestriction (K:Set X)ᶜ p φ.val hKφ

theorem compactSupportedRelativeCocycle_class :
    compactRelativeCohomologyMap (K:Set X) K.isCompact p
      (cochainClass (relativeCochainComplex (K:Set X)ᶜ) p
        (compactSupportedRelativeCocycle p φ hφ K hKφ)) =
    cochainClass (compactlySupportedCochainComplex X) p (compactCochainCycleData p φ hφ) := by
  have h := cochainClass_natural (compactRelativeCochainMap (K:Set X) K.isCompact) p
    (compactSupportedRelativeCocycle p φ hφ K hKφ)
  refine h.trans ?_
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  exact compactSupportedRelativeCocycle_inclusion p φ hφ K hKφ

end CompactCocycles

variable (p : ℕ) (φ : coverCompactCochain f p)
    (hφ : compactlySupportedCochainDifferential (classifyingCoverTop f) p φ=0)

theorem coverCompactSwappedCap_class (q : ℕ) (h : q+p=n) :
    ∃ z : rationalCycle (classifyingCoverTop f) q,
      z.val=freeToSimpChain (classifyingCoverSingular f) q
        (coverCompactSwappedCap f q p n h (coverCompactCochainTransfer f p φ) M.fundamentalFreeCycle) ∧
      rationalHomologyClass (classifyingCoverTop f) q z =
        compactSupportCap (liftedCompactOrientation M f) q p h
          (cochainClass (compactlySupportedCochainComplex (classifyingCoverTop f)) p
            (compactCochainCycleData p φ hφ)) := by
  obtain ⟨L,hL,hKφ⟩ := φ.property
  let K : Compacts (classifyingCoverTop f) := ⟨L,hL⟩
  let η := compactSupportedRelativeCocycle p φ hφ K hKφ
  let w := coverRelativeFundamentalCycle M f K
  let a := relativeCapToAbsoluteShortMap (K:Set _)ᶜ q p n h (relativeCocycleInclusion _ p η)
    (relativeCochainInclusionDegree_relative _ p η.val)
  refine ⟨shortComplexCycleMap a w,?_,?_⟩
  · change freeToSimpChain (classifyingCoverSingular f) q
      (relativeSingularCapAt (K:Set _)ᶜ q p n h (relativeCocycleInclusion _ p η).val w.val) = _
    rw [compactSupportedRelativeCocycle_inclusion p φ hφ K hKφ]
    change freeToSimpChain _ q (freeSingularCapAt (classifyingCoverTop f) q p n h φ.val w.val.val)=_
    rw [coverRelativeFundamentalCycle_val M f K]
    subst n
    rw [← coverCompactSwappedCap_compare f q p φ (K:Set _) K.isCompact hKφ M.fundamentalFreeCycle]
  · rw [← compactSupportedRelativeCocycle_class p φ hφ K hKφ,compactSupportCap_on_relative,
        ← coverRelativeFundamentalCycle_class M f K,relativeCapProduct_on_classes]
    rfl

theorem coverCompactCap_class (q : ℕ) (h : p+q=n) :
    ∃ z : rationalCycle (classifyingCoverTop f) q,
      z.val=freeToSimpChain (classifyingCoverSingular f) q
        (groupRingCap (classifyingCoverSingularFreeOrbit f) p q n h
          (coverCompactCochainTransfer f p φ) M.fundamentalFreeCycle) ∧
      rationalHomologyClass (classifyingCoverTop f) q z =
        (-1:ℚ)^(p*q) • compactSupportCap (liftedCompactOrientation M f) q p (by omega)
          (cochainClass (compactlySupportedCochainComplex (classifyingCoverTop f)) p
            (compactCochainCycleData p φ hφ)) := by
  obtain ⟨w,hw,hclass⟩ := coverCompactSwappedCap_class M f p φ hφ q (by omega)
  cases n with
  | zero =>
    have hp : p=0 := by omega
    have hq : q=0 := by omega
    subst p q
    refine ⟨w,?_,?_⟩
    · rw [hw,coverCompactCap_exchange_zero f]
    · simpa using hclass
  | succ n =>
    obtain ⟨b,hb⟩ := coverCompactCap_exchange f p q φ hφ n h
      M.fundamentalFreeCycle (M.fundamentalFreeCycle_cycle n rfl)
    let X := classifyingCoverTop f
    let C := rationalSingularChainFunctor.obj X
    let a := freeToSimpChain (classifyingCoverSingular f) (q+1) b
    have hcycle : C.d q (q-1) (C.d (q+1) q a)=0 :=
      ConcreteCategory.congr_hom (C.d_comp_d (q+1) q (q-1)) a
    let v : rationalCycle X q := ⟨C.d (q+1) q a, LinearMap.mem_ker.mpr hcycle⟩
    let z : rationalCycle X q := (-1:ℚ)^(p*q) • w + v
    refine ⟨z,?_,?_⟩
    · have he := congrArg (fun t=>freeToSimpChain (classifyingCoverSingular f) q t) hb
      rw [map_sub,map_smul,freeToSimpChain_boundary,← hw] at he
      change _ - (-1:ℚ)^(p*q) • w.val = C.d (q+1) q a at he
      change (-1:ℚ)^(p*q) • (show C.X q from w.val) + C.d (q+1) q a = _
      rw [← he]
      rw [add_comm,sub_add_cancel]
    · have hv : rationalHomologyClass X q v=0 :=
        (chainClass_zero_iff_boundary (rationalSingularChainFunctor.obj X) q v).mpr ⟨a,rfl⟩
      change rationalHomologyClass X q ((-1:ℚ)^(p*q) • w+v)=_
      rw [map_add,map_smul,hv,add_zero,hclass]

end Novikov
