module

public import NovikovDefinitions.Banach
public import Novikov.BanachConnectingAll
public import Novikov.BanachMoritaAll
public import Novikov.ReducedFormationContinuity
public import Novikov.LFormationSuspensionUnitization
public import Novikov.InducedTransportProjectiveFunctor
public import Novikov.BanachStableBoundary
public import Novikov.BanachStableSpectrum

@[expose] public section

noncomputable section

open scoped Classical unitInterval ZeroAtInfty

namespace Novikov

section Map

variable {A B : Type} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalRing B] [StarRing B] [Module ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]

theorem representsReducedProjectiveLMap (f : A →⋆ₙₐ[ℂ] B) (n : ℤ) :
    RepresentsReducedLMap f n (reducedProjectiveRationalLMap f n).toAddMonoidHom :=
  fun _ => rfl

end Map

namespace Banach

open LTheory Novikov.KK

section OddPath

variable (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
  [ContinuousStar A] [CompleteSpace A]

def reducedOddPathWittEquiv := oddPathWittEquiv (A:=A) (reducedOddSuspensionEquiv A)

variable {A} {B : Type} [NonUnitalNormedRing B] [NormedSpace ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarRing B] [StarModule ℂ B]
  [ContinuousStar B] [CompleteSpace B]

theorem reducedOddPathWittEquiv_natural (f : A →⋆ₙₐ[ℂ] B) (hc : Continuous f) (k : ℤ)
    (x : ReducedRationalWitt (PathSuspension A)) :
    reducedProjectiveRationalLMap f (1+2*k) (reducedOddPathWittEquiv A k x)=
    reducedOddPathWittEquiv B k (reducedRationalWittMap (suspensionMap f hc) x) :=
  oddPathWittEquiv_natural (reducedOddSuspensionEquiv A) (reducedOddSuspensionEquiv B) f hc
    (reducedOddSuspensionEquiv_natural f hc) k x

end OddPath

section Excision

variable {A B : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
  [ContinuousStar A] [CompleteSpace A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarRing B] [StarModule ℂ B]
  [ContinuousStar B] [CompleteSpace B]
  (f : A →⋆ₙₐ[ℂ] B) (hc : Continuous f) (hf : Function.Surjective f)

include hc hf in
theorem reducedL_exact_at_middle (n : ℤ) :
    Function.Exact ((reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) n).toAddMonoidHom)
      ((reducedProjectiveRationalLMap f n).toAddMonoidHom) := by
  let : CompleteSpace (nonUnitalKernel f) := nonUnitalKernel_complete f hc
  by_cases h : n % 2 = 0
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, n=2*k := ⟨n/2,by omega⟩
    exact reducedProjectiveRationalL_even_kernel_exact f hf k
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, n=1+2*k := ⟨n/2,by omega⟩
    exact reducedProjectiveRationalL_odd_kernel_exact_transport f hc hf
      (reducedOddPathWittEquiv (nonUnitalKernel f)) (reducedOddPathWittEquiv A) (reducedOddPathWittEquiv B)
      (reducedOddPathWittEquiv_natural (nonUnitalKernelInclusion f) continuous_subtype_val)
      (reducedOddPathWittEquiv_natural f hc) k

include hc hf in
def reducedLConnecting (n : ℤ) : ReducedProjectiveRationalL B n →+ ReducedProjectiveRationalL (nonUnitalKernel f) (n-1) := by
  letI : CompleteSpace (nonUnitalKernel f) := nonUnitalKernel_complete f hc
  exact parityConnecting (B:=fun j => ↥(ReducedProjectiveRationalL B j))
    (K:=fun j => ↥(ReducedProjectiveRationalL (nonUnitalKernel f) j))
    (reducedLConnectingEvenTransport f hc hf (reducedOddPathWittEquiv (nonUnitalKernel f)))
    (reducedLConnectingOddTransport f hc hf (reducedOddPathWittEquiv B)) n

theorem reducedLConnecting_exact (n : ℤ) :
    Function.Exact ((reducedProjectiveRationalLMap f n).toAddMonoidHom) (reducedLConnecting f hc hf n) ∧
    Function.Exact (reducedLConnecting f hc hf n)
      ((reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) (n-1)).toAddMonoidHom) := by
  let : CompleteSpace (nonUnitalKernel f) := nonUnitalKernel_complete f hc
  let i (j : ℤ) := (reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) j).toAddMonoidHom
  let q (j : ℤ) := (reducedProjectiveRationalLMap f j).toAddMonoidHom
  let eI := reducedOddPathWittEquiv (nonUnitalKernel f)
  let eA := reducedOddPathWittEquiv A
  let eB := reducedOddPathWittEquiv B
  exact parityConnecting_exact (A:=fun j => ↥(ReducedProjectiveRationalL A j))
    (B:=fun j => ↥(ReducedProjectiveRationalL B j))
    (K:=fun j => ↥(ReducedProjectiveRationalL (nonUnitalKernel f) j)) q i
    (reducedLConnectingEvenTransport f hc hf eI)
    (reducedLConnectingOddTransport f hc hf eB)
    (reducedLConnectingEvenTransport_exact_at_quotient f hc hf eI)
    (reducedLConnectingEvenTransport_exact_at_ideal f hc hf eI eA
      (reducedOddPathWittEquiv_natural (nonUnitalKernelInclusion f) continuous_subtype_val))
    (reducedLConnectingOddTransport_exact_at_quotient f hc hf eA eB
      (reducedOddPathWittEquiv_natural f hc))
    (reducedLConnectingOddTransport_exact_at_ideal f hc hf eB) n

include hc hf in
theorem reducedL_excision :
    ∃ (i : ∀ n : ℤ, ReducedProjectiveRationalL (nonUnitalKernel f) n →+ ReducedProjectiveRationalL A n)
      (q : ∀ n : ℤ, ReducedProjectiveRationalL A n →+ ReducedProjectiveRationalL B n)
      (δ : ∀ n : ℤ, ReducedProjectiveRationalL B n →+ ReducedProjectiveRationalL (nonUnitalKernel f) (n-1)),
      (∀ n, RepresentsReducedLMap (nonUnitalKernelInclusion f) n (i n)) ∧
      (∀ n, RepresentsReducedLMap f n (q n)) ∧
      (∀ n, Function.Exact (i n) (q n)) ∧
      (∀ n, Function.Exact (q n) (δ n)) ∧
      (∀ n, Function.Exact (δ n) (i (n-1))) := by
  let δ := reducedLConnecting f hc hf
  exact ⟨fun n => (reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) n).toAddMonoidHom,
    fun n => (reducedProjectiveRationalLMap f n).toAddMonoidHom, δ,
    representsReducedProjectiveLMap (nonUnitalKernelInclusion f), representsReducedProjectiveLMap f,
    reducedL_exact_at_middle f hc hf,
    fun n => (reducedLConnecting_exact f hc hf n).1,
    fun n => (reducedLConnecting_exact f hc hf n).2⟩

end Excision

section Naturality

variable {A B A' B' : Type}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A] [CompleteSpace A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B] [CompleteSpace B]
  [NonUnitalNormedRing A'] [NormedSpace ℂ A'] [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A']
  [StarRing A'] [ContinuousStar A'] [StarModule ℂ A'] [CompleteSpace A']
  [NonUnitalNormedRing B'] [NormedSpace ℂ B'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B']
  [StarRing B'] [ContinuousStar B'] [StarModule ℂ B'] [CompleteSpace B']
  (f : A→⋆ₙₐ[ℂ] B) (g : A'→⋆ₙₐ[ℂ] B')
  (u : A→⋆ₙₐ[ℂ] A') (v : B→⋆ₙₐ[ℂ] B')
  (h : g.comp u=v.comp f) (hu : Continuous u) (hv : Continuous v)
  (hf : Continuous f) (hg : Continuous g) (hsf : Function.Surjective f) (hsg : Function.Surjective g)

include hu hv in
theorem reducedLConnecting_natural (n : ℤ) (x : ReducedProjectiveRationalL B n) :
    reducedProjectiveRationalLMap (extensionKernelMap f g u v h) (n-1) (reducedLConnecting f hf hsf n x)=
      reducedLConnecting g hg hsg n (reducedProjectiveRationalLMap v n x) := by
  let : CompleteSpace (nonUnitalKernel f) := nonUnitalKernel_complete f hf
  let : CompleteSpace (nonUnitalKernel g) := nonUnitalKernel_complete g hg
  let eI := reducedOddPathWittEquiv (nonUnitalKernel f)
  let eI' := reducedOddPathWittEquiv (nonUnitalKernel g)
  let eB := reducedOddPathWittEquiv B
  let eB' := reducedOddPathWittEquiv B'
  let hI := reducedOddPathWittEquiv_natural (extensionKernelMap f g u v h)
    (extensionKernelMap_continuous f g u v h hu)
  let hB := reducedOddPathWittEquiv_natural v hv
  exact parityConnecting_natural
    (B:=fun j => ↥(ReducedProjectiveRationalL B j))
    (K:=fun j => ↥(ReducedProjectiveRationalL (nonUnitalKernel f) j))
    (B':=fun j => ↥(ReducedProjectiveRationalL B' j))
    (K':=fun j => ↥(ReducedProjectiveRationalL (nonUnitalKernel g) j))
    (reducedLConnectingEvenTransport f hf hsf eI) (reducedLConnectingOddTransport f hf hsf eB)
    (reducedLConnectingEvenTransport g hg hsg eI') (reducedLConnectingOddTransport g hg hsg eB')
    (fun d => (reducedProjectiveRationalLMap v d).toAddMonoidHom)
    (fun d => (reducedProjectiveRationalLMap (extensionKernelMap f g u v h) d).toAddMonoidHom)
    (reducedLConnectingEvenTransport_natural f g u v h hu hv hf hg hsf hsg eI eI' hI)
    (reducedLConnectingOddTransport_natural f g u v h hv hf hg hsf hsg eB eB' hB) n x

end Naturality

section Cone

open InducedTransportProjective

variable {A : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
  [ContinuousStar A] [CompleteSpace A]

theorem pathConeProjectiveL_subsingleton (n : ℤ) :
    Subsingleton (ReducedProjectiveRationalL (PathCone A) n) := by
  have h := reducedProjectiveRationalLMap_homotopy (pathConeContraction (A:=A))
    (fun a => pathConeContraction_continuous.comp (continuous_id.prodMk continuous_const)) 0 1 n
  have h₀ := (congrArg (fun g => reducedProjectiveRationalLMap g n)
    (pathConeContraction_zero (A:=A))).trans (reducedProjectiveRationalLMap_id n)
  have h₁ := (congrArg (fun g => reducedProjectiveRationalLMap g n)
    (pathConeContraction_one (A:=A))).trans (map_zero_hom n)
  have hx (x : ReducedProjectiveRationalL (PathCone A) n) : x=0 :=
    DFunLike.congr_fun (h₀.symm.trans (h.trans h₁)) x
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

variable {B : Type} [NonUnitalNormedRing B] [NormedSpace ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarRing B] [StarModule ℂ B]
  [ContinuousStar B] [CompleteSpace B]
  (f : A →⋆ₙₐ[ℂ] B) (hc : Continuous f) (hf : Function.Surjective f)

include hc hf in
theorem reducedL_kernelInclusion_bijective_of_quotient_zero
    (h : ∀ n : ℤ, Subsingleton (ReducedProjectiveRationalL B n)) (n : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) n) := by
  have hInj (m : ℤ) : Function.Injective
      (reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) (m-1)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,hy⟩ := ((reducedLConnecting_exact f hc hf m).2 x).mp hx
    have hy0 : y=0 := (h m).elim _ _
    rw [hy0,map_zero] at hy
    exact hy.symm
  constructor
  · have hn : (n+1)-1=n := by omega
    exact Eq.mp (congrArg (fun d =>
      Function.Injective (reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) d)) hn) (hInj (n+1))
  · intro x
    have hx : reducedProjectiveRationalLMap f n x=0 := (h n).elim _ _
    exact (reducedL_exact_at_middle f hc hf n x).mp hx

include hc hf in
theorem mappingConeIdealProjectiveL_bijective (n : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap (mappingConeIdealInclusion f) n) := by
  let : CompleteSpace (MappingCone f) := mappingCone_complete f hc
  let q := mappingConeSecond f
  let e := mapEquiv (mappingConeIdealKernelEquiv f) n
  have h := reducedL_kernelInclusion_bijective_of_quotient_zero q (mappingConeSecond_continuous f)
    (mappingConeSecond_surjective f hf) (pathConeProjectiveL_subsingleton (A:=B)) n
  have he : (nonUnitalKernelInclusion q).comp (mappingConeIdealKernelEquiv f).toNonUnitalStarAlgHom =
      mappingConeIdealInclusion f := rfl
  have he' : ⇑(reducedProjectiveRationalLMap (mappingConeIdealInclusion f) n) =
      (reducedProjectiveRationalLMap (nonUnitalKernelInclusion q) n) ∘ e := by
    funext x
    exact (map_comp_apply_eq (mappingConeIdealKernelEquiv f).toNonUnitalStarAlgHom
      (nonUnitalKernelInclusion q) (mappingConeIdealInclusion f) he n x).symm
  rw [he']
  exact h.comp e.bijective

def mappingConeIdealProjectiveEquiv (n : ℤ) :
    ReducedProjectiveRationalL (nonUnitalKernel f) n ≃+ ReducedProjectiveRationalL (MappingCone f) n :=
  AddEquiv.ofBijective (reducedProjectiveRationalLMap (mappingConeIdealInclusion f) n).toAddMonoidHom
    (mappingConeIdealProjectiveL_bijective f hc hf n)

end Cone

section Continuity

variable {A : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
  [ContinuousStar A] [CompleteSpace A]
  {J : Type*} (S : J → NonUnitalStarSubalgebra ℂ A)

theorem reducedL_family_continuity (hD : Directed (· ≤ ·) S)
    (hDense : Dense (⋃ j, (S j : Set A))) (hClosed : ∀ j, IsClosed (S j : Set A))
    (n : ℤ) :
    letI : Preorder J := Preorder.lift S
    letI : DecidableEq J := Classical.decEq J
    ∃ (t : ∀ i j : J, i ≤ j → ReducedProjectiveRationalL (S i) n →+ ReducedProjectiveRationalL (S j) n)
      (a : ∀ i : J, ReducedProjectiveRationalL (S i) n →+ ReducedProjectiveRationalL A n)
      (e : AddCommGroup.DirectLimit (fun i => ReducedProjectiveRationalL (S i) n) t ≃+
        ReducedProjectiveRationalL A n),
      (∀ i j hij, RepresentsReducedLMap (nonUnitalStageTransition S hij) n (t i j hij)) ∧
      (∀ i, RepresentsReducedLMap (nonUnitalStageInclusion S i) n (a i)) ∧
      ∀ i x, e (AddCommGroup.DirectLimit.of _ t i x) = a i x := by
  let : Preorder J := Preorder.lift S
  let : DecidableEq J := Classical.decEq J
  let : Nonempty J := by
    obtain ⟨x,hx⟩ := hDense.nonempty
    obtain ⟨j,_⟩ := Set.mem_iUnion.mp hx
    exact ⟨j⟩
  let : IsDirectedOrder J := ⟨hD⟩
  let t (i j : J) (hij : i≤j) := (reducedProjectiveRationalLMap (nonUnitalStageTransition S hij) n).toAddMonoidHom
  let a (i : J) := (reducedProjectiveRationalLMap (nonUnitalStageInclusion S i) n).toAddMonoidHom
  have h (i j : J) (hij : i≤j) (x : ReducedProjectiveRationalL (S i) n) : a j (t i j hij x)=a i x := by
    let t₀ := nonUnitalStageTransition S hij
    let a₀ := nonUnitalStageInclusion S j
    have ha : a₀.comp t₀=nonUnitalStageInclusion S i := rfl
    have ht := (reducedProjectiveRationalLMap_comp t₀ a₀ n).symm.trans
      (congrArg (fun f => reducedProjectiveRationalLMap f n) ha)
    exact DFunLike.congr_fun ht x
  let hLift := ReducedProjectiveRationalL.exists_stage_lift S hD hDense hClosed n
  let hZero := ReducedProjectiveRationalL.exists_stage_zero_of_map_zero S hD hDense hClosed n
  let e := directLimitEquivFromStages t a h hLift hZero
  exact ⟨t,a,e,fun _ _ hij => representsReducedProjectiveLMap (nonUnitalStageTransition S hij) n,
    fun i => representsReducedProjectiveLMap (nonUnitalStageInclusion S i) n,
    directLimitEquivFromStages_of t a h hLift hZero⟩

end Continuity

section StableExcision

open CategoryTheory LTheory HomologicalComplex

variable {A B : Type}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A] [CompleteSpace A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B] [CompleteSpace B]
  (f : A →⋆ₙₐ[ℂ] B) (hc : Continuous f) (hf : Function.Surjective f)

include hc hf in
def reducedLConnectingLinearMap (n : ℤ) :
    reducedProjectiveRationalModule B n ⟶ reducedProjectiveRationalModule (nonUnitalKernel f) (n-1) :=
  ModuleCat.ofHom (reducedLConnecting f hc hf n).toRatLinearMap

variable (eK : ∀ n, (stableReducedRingChains (nonUnitalKernel f)).homology n ≅ reducedProjectiveRationalModule (nonUnitalKernel f) n)
  (eA : ∀ n, (stableReducedRingChains A).homology n ≅ reducedProjectiveRationalModule A n)
  (eB : ∀ n, (stableReducedRingChains B).homology n ≅ reducedProjectiveRationalModule B n)
  (hi : ∀ n, homologyMap (stableReducedRingMap (nonUnitalKernelInclusion f)) n ≫ (eA n).hom =
    (eK n).hom ≫ reducedProjectiveRationalLinearMap (nonUnitalKernelInclusion f) n)
  (hq : ∀ n, homologyMap (stableReducedRingMap f) n ≫ (eB n).hom =
    (eA n).hom ≫ reducedProjectiveRationalLinearMap f n)

include hc hf in
def stableBanachHomologyBoundary (n : ℤ) :
    (stableReducedRingChains B).homology n ⟶ (stableReducedRingChains (nonUnitalKernel f)).homology (n-1) :=
  (eB n).hom ≫ reducedLConnectingLinearMap f hc hf n ≫ (eK (n-1)).inv

include hi hq in
theorem stableBanachCofiberOfHurewicz :
    ∃ m : homotopyCofiber (stableReducedRingMap (nonUnitalKernelInclusion f)) ⟶ stableReducedRingChains B,
      QuasiIso m ∧
      (rationalChainSpectrumFunctor.map (homotopyCofiber.inr (stableReducedRingMap (nonUnitalKernelInclusion f))) ≫
        rationalChainSpectrumFunctor.map m = rationalChainSpectrumFunctor.map (stableReducedRingMap f)) ∧
      (∀ n x, stableBanachHomologyBoundary f hc hf eK eB n (homologyMap m n x) =
        cofiberHomologyBoundary (stableReducedRingMap (nonUnitalKernelInclusion f)) n x) := by
  let i := stableReducedRingMap (nonUnitalKernelInclusion f)
  let q := stableReducedRingMap f
  let δ := stableBanachHomologyBoundary f hc hf eK eB
  let iL := reducedProjectiveRationalLinearMap (nonUnitalKernelInclusion f)
  let qL := reducedProjectiveRationalLinearMap f
  let δL := reducedLConnectingLinearMap f hc hf
  have hd (n : ℤ) : δ n ≫ (eK (n-1)).hom=(eB n).hom ≫ δL n := by
    change ((eB n).hom ≫ δL n ≫ (eK (n-1)).inv) ≫ (eK (n-1)).hom=(eB n).hom ≫ δL n
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply rationalExactCofiber i q δ
  · intro n
    exact exact_under_isos (homologyMap i n) (homologyMap q n) (iL n) (qL n)
      (eK n) (eA n) (eB n) (hi n) (hq n) (reducedL_exact_at_middle f hc hf n)
  · intro n
    exact exact_under_isos (homologyMap q n) (δ n) (qL n) (δL n)
      (eA n) (eB n) (eK (n-1)) (hq n) (hd n) (reducedLConnecting_exact f hc hf n).1
  · intro n
    exact exact_under_isos (δ n) (homologyMap i (n-1)) (δL n) (iL (n-1))
      (eB n) (eK (n-1)) (eA (n-1)) (hd n) (hi (n-1)) (reducedLConnecting_exact f hc hf n).2

end StableExcision

end Banach

theorem banach : Banach.Properties := by
  refine ⟨?_, @Banach.reducedL_excision, ?_, @Banach.reducedL_family_continuity⟩
  · intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f hc n x
    have h := Banach.reducedProjectiveRationalLMap_homotopy f hc 0 1 n
    exact congrArg Subtype.val (DFunLike.congr_fun h x)
  · intro A _ _ _ _ _ _ _ _ d _ _ k n
    let e := Banach.reducedProjectiveRationalMatrixCornerEquiv (D:=A) k n
    refine ⟨e.toAddEquiv,?_⟩
    intro x
    change (e x).val=(reducedProjectiveRationalLMap (nonUnitalCorner k) n x).val
    exact congrArg Subtype.val (Banach.reducedProjectiveRationalMatrixCornerEquiv_apply (D:=A) k n x)

end Novikov
