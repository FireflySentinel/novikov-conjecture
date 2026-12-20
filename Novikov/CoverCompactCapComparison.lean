module

public import Novikov.CoverCompactCochainTransfer
public import Novikov.CoverCompactLift
public import Novikov.OrbitAlexanderWhitneyHomotopy

@[expose] public section

noncomputable section

open CategoryTheory Opposite Representation
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {G : Type u} [Group G] {S : SSet.{u}} (A : SimplicialGroupAction G S)

theorem groupRingChainAction_single_sum (q : ℕ) (r : MonoidAlgebra ℚ G) (s : S _⦋q⦌) :
    groupRingChainAction A q r (Finsupp.single s 1) =
      r.coeff.sum (fun g a=>a • Finsupp.single (@SMul.smul G _ (A.action q).toSMul g s) 1) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r t hr ht =>
    rw [map_add,LinearMap.add_apply,hr,ht,MonoidAlgebra.coeff_add]
    exact (Finsupp.sum_add_index' (h:=fun g (a : ℚ) => a • Finsupp.single (@SMul.smul G _ (A.action q).toSMul g s) (1:ℚ)) (fun _ => zero_smul ℚ _) (fun _ x y => add_smul x y _)).symm
  | single g a =>
    rw [show groupRingChainAction A q (MonoidAlgebra.single g a) = a • equivariantChainRep A q g
      from Representation.asAlgebraHom_single _ _ _,LinearMap.smul_apply,equivariantChainRep_single,
      MonoidAlgebra.coeff_single,Finsupp.sum_single_index (by simp)]

variable {X : TopCat.{u}} (f : X ⟶ classifyingSpace G)

theorem coverCompactCochainTransfer_star_coeff (p : ℕ) (φ : coverCompactCochain f p)
    (s : coverSimplex f p) (g : G) :
    (star (groupRingCochainValue (classifyingCoverSingularAction f) p
      (coverCompactCochainTransfer f p φ) s)).coeff g =
      simplicialCochainValues _ p φ.val
        (@SMul.smul G _ ((classifyingCoverSingularAction f).action p).toSMul g s) := by
  rw [coverCompactCochainTransfer_value]
  change (coverCompactCochainGroupRingValue f p φ s).coeff g⁻¹ = _
  rw [coverCompactCochainGroupRingValue_coeff,inv_inv]

theorem groupRingCapPair_compact (p q : ℕ) (φ : coverCompactCochain f p)
    (s : coverSimplex f p) (t : coverSimplex f q) :
    groupRingCapPair (classifyingCoverSingularAction f) p q (coverCompactCochainTransfer f p φ) (s,t) =
      (star (groupRingCochainValue (classifyingCoverSingularAction f) p
        (coverCompactCochainTransfer f p φ) s)).coeff.sum (fun g r=>
          r • Finsupp.single (@SMul.smul G _ ((classifyingCoverSingularAction f).action q).toSMul g t) 1) :=
  groupRingChainAction_single_sum _ _ _ _

def coverCompactSwappedCap (p q n : ℕ) (h : p+q=n) (φ : groupRingCochain (classifyingCoverSingularAction f) q) :
    freeSimplicialChain (TopCat.toSSet.obj X) n →ₗ[ℚ] freeSimplicialChain (classifyingCoverSingular f) p :=
  (groupRingOrbitCap (classifyingCoverSingularAction f) q p φ).comp
    ((orbitChainSwap (classifyingCoverSingularAction f) p q).comp
      (orbitAlexanderWhitneyComponent (classifyingCoverSingularFreeOrbit f) p q n h))

theorem coverCompactSwappedCap_single (p q n : ℕ) (h : p+q=n)
    (φ : groupRingCochain (classifyingCoverSingularAction f) q) (x : (TopCat.toSSet.obj X) _⦋n⦌) (r : ℚ) :
    coverCompactSwappedCap f p q n h φ (Finsupp.single x r) =
      r • groupRingCapPair (classifyingCoverSingularAction f) q p φ
        ((alexanderWhitneyPair (classifyingCoverSingular f) p q n h (coverSection f n x)).swap) := by
  simp only [coverCompactSwappedCap,LinearMap.comp_apply,orbitAlexanderWhitneyComponent,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,orbitChainSwap,orbitPairSwap]
  change groupRingOrbitCap _ q p φ (Finsupp.single (Quot.mk _ _) r)=_
  exact groupRingOrbitCap_single _ _ _ _ _ _

theorem coverCompactSwappedCap_compare (p q : ℕ) (φ : coverCompactCochain f q)
    (K : Set (ClassifyingCover f)) (hK : IsCompact K) (hφ : IsRelativeCochain Kᶜ q φ.val)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) (p+q)) :
    coverCompactSwappedCap f p q (p+q) rfl (coverCompactCochainTransfer f q φ) c =
      freeSingularCap (classifyingCoverTop f) p q φ.val (coverCompactLift f K hK (p+q) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x r =>
    rw [coverCompactSwappedCap_single,groupRingCapPair_compact]
    let s := coverSection f (p+q) x
    let b := simplexRestriction (classifyingCoverSingular f) p q (p+q) (by omega) s
    let a := simplexRestriction (classifyingCoverSingular f) 0 p (p+q) (by omega) s
    let v := (star (groupRingCochainValue (classifyingCoverSingularAction f) q
      (coverCompactCochainTransfer f q φ) b)).coeff
    have hv : v.support⊆coverLiftTranslate_hit_finset f K hK (p+q) x := by
      intro g hg
      apply (coverLiftTranslate_hit_mem f K hK (p+q) x g).mpr
      by_contra h
      apply Finsupp.mem_support_iff.mp hg
      change (star (groupRingCochainValue (classifyingCoverSingularAction f) q
        (coverCompactCochainTransfer f q φ) b)).coeff g=0
      rw [coverCompactCochainTransfer_star_coeff]
      apply hφ
      have hh : singularSimplexRange _ (p+q) (coverLiftTranslate f (p+q) x g) ⊆ Kᶜ := by
        intro u hu hk
        exact h ⟨u,hu,hk⟩
      have ht := simplexRestriction_equivariant (classifyingCoverSingularAction f) g p q (p+q) (by omega) s
      rw [← ht]
      exact (singularSimplexRestriction_range_subset (classifyingCoverTop f) p q (p+q) (by omega) _).trans hh
    change r • v.sum (fun g b=>b • Finsupp.single (@SMul.smul G _
      ((classifyingCoverSingularAction f).action p).toSMul g a) 1) = _
    rw [Finsupp.sum_of_support_subset v hv (fun g b => b • Finsupp.single (@SMul.smul G _ ((classifyingCoverSingularAction f).action p).toSMul g a) 1) (by intro g _; exact zero_smul ℚ _)]
    simp only [coverCompactLift,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply,coverCompactLiftSingle,map_smul,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [freeSingularCap_single,one_mul]
    change v g • Finsupp.single (@SMul.smul G _ ((classifyingCoverSingularAction f).action p).toSMul g a) 1 =
      simplicialCochainValues _ q φ.val (simplexRestriction (classifyingCoverSingular f) p q (p+q) (by omega)
        (coverLiftTranslate f (p+q) x g)) •
      Finsupp.single (simplexRestriction (classifyingCoverSingular f) 0 p (p+q) (by omega)
        (coverLiftTranslate f (p+q) x g)) 1
    rw [coverLiftTranslate,simplexRestriction_equivariant,simplexRestriction_equivariant]
    unfold v
    rw [coverCompactCochainTransfer_star_coeff]

theorem coverCompactCap_exchange (p q : ℕ) (φ : coverCompactCochain f p)
    (hφ : compactlySupportedCochainDifferential (classifyingCoverTop f) p φ=0)
    (n : ℕ) (h : p+q=n+1) (c : freeSimplicialChain (TopCat.toSSet.obj X) (n+1))
    (hc : freeSimplicialBoundary (TopCat.toSSet.obj X) n c=0) :
    ∃ b : freeSimplicialChain (classifyingCoverSingular f) (q+1),
      groupRingCap (classifyingCoverSingularFreeOrbit f) p q (n+1) h (coverCompactCochainTransfer f p φ) c -
        (-1:ℚ)^(p*q) • coverCompactSwappedCap f q p (n+1) (by omega) (coverCompactCochainTransfer f p φ) c =
      freeSimplicialBoundary (classifyingCoverSingular f) q b := by
  let A := classifyingCoverSingularAction f
  let P := classifyingCoverSingularFreeOrbit f
  let ψ := coverCompactCochainTransfer f p φ
  have hz : groupRingCoboundary A p ψ=0 := by
    rw [← coverCompactCochainTransfer_comm,hφ]
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply Finsupp.lhom_ext
    intro s r
    have hzero : coverCompactCochainGroupRingValue f (p+1) 0 s=0 := by
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro g
      rfl
    simp [coverCompactCochainTransfer,hzero]
  have he := orbitAWExchangeHomotopyComponent_cycle P (classifyingCoverSingularAction_full f) p q n h c hc
  have hh := congrArg (groupRingOrbitCap A p q ψ) he
  rw [map_add,map_sub,map_smul,groupRingOrbitCap_leftBoundary,groupRingOrbitCap_rightBoundary,hz] at hh
  have h0 (a : diagonalOrbitChains A (p+1) q) : groupRingOrbitCap A (p+1) q 0 a=0 := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add,hx,hy]
    | single x r =>
      induction x using Quot.inductionOn with
      | _ z => simp [groupRingCapPair,groupRingCochainValue]
  rw [h0,zero_add,map_smul] at hh
  refine ⟨(-1:ℚ)^p • groupRingOrbitCap A p (q+1) ψ
    (orbitAWExchangeHomotopyComponent P p (q+1) (n+1) (by omega) c),?_⟩
  rw [map_smul]
  exact hh.symm

theorem coverCompactCap_exchange_zero (φ : coverCompactCochain f 0)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) 0) :
    groupRingCap (classifyingCoverSingularFreeOrbit f) 0 0 0 rfl (coverCompactCochainTransfer f 0 φ) c =
      coverCompactSwappedCap f 0 0 0 rfl (coverCompactCochainTransfer f 0 φ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x r =>
    rw [coverCompactSwappedCap_single]
    simp only [groupRingCap,LinearMap.comp_apply,orbitAlexanderWhitneyComponent,Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single,groupRingOrbitCap_single,coverSection]
    rfl

end Novikov
