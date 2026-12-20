module

public import Novikov.RationalWittLComparison
public import Novikov.ComplexRingLPeriodicity
public import Novikov.ReducedWittMonotoneLimit
public import Novikov.ReducedMoritaAlgebra
public import Novikov.LTheory

@[expose] public section

noncomputable section

open scoped Classical

namespace Novikov.Banach

section Periodicity

variable {W V : ℤ → Type*} [∀ n, AddCommGroup (W n)] [∀ n, Module ℤ (W n)]
  [∀ n, AddCommGroup (V n)] [∀ n, Module ℤ (V n)]
  (f : ∀ n, W n →ₗ[ℤ] V n) (E : ∀ n, W n ≃ₗ[ℤ] W (n+2)) (F : ∀ n, V n ≃ₗ[ℤ] V (n+2))
  (h : ∀ n (x : W n), f (n+2) (E n x)=F n (f n x))

theorem linearPeriodicityTransport_natural {i j : ℤ} (e : i=j) (x : W i) :
    f j (linearPeriodicityTransport W e x)=linearPeriodicityTransport V e (f i x) := by subst j; rfl

include h in
theorem linearPeriodicityIterateNat_natural (n : ℤ) (k : ℕ) (x : W n) :
    f (n+2*k) (linearPeriodicityIterateNat W E n k x)=linearPeriodicityIterateNat V F n k (f n x) := by
  induction k with
  | zero => exact linearPeriodicityTransport_natural f _ x
  | succ k ih =>
    simp only [linearPeriodicityIterateNat,LinearEquiv.trans_apply]
    rw [linearPeriodicityTransport_natural f,h,ih]

include h in
theorem linearPeriodicityIterate_natural (n k : ℤ) (x : W n) :
    f (n+2*k) (linearPeriodicityIterate W E n k x)=linearPeriodicityIterate V F n k (f n x) := by
  unfold linearPeriodicityIterate
  split_ifs with hk
  · rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,linearPeriodicityTransport_natural f,
      linearPeriodicityIterateNat_natural f E F h]
  · apply (linearPeriodicityIterateNat V F (n+2*k) (-k).toNat).injective
    apply (linearPeriodicityTransport V (by omega : n+2*k+2*((-k).toNat:ℤ)=n)).injective
    rw [← linearPeriodicityIterateNat_natural f E F h,← linearPeriodicityTransport_natural f,
      ← LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,← LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

end Periodicity

section EvenComparison

variable {A B : Type} [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarModule ℂ A] [NonUnitalRing B] [StarRing B] [Module ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]

theorem reducedWittSymmetricL_natural (f : A →⋆ₙₐ[ℂ] B) (x : ReducedRationalWitt A) :
    reducedProjectiveRationalLMap f 0 (reducedWittSymmetricLEquiv A x)=
      reducedWittSymmetricLEquiv B (reducedRationalWittMap f x) := by
  apply Subtype.ext
  exact DFunLike.congr_fun (rationalWittToSymmetricL_natural (Unitization.starMap f).toRingHom
    (map_star (Unitization.starMap f))) x.val

def reducedWittEvenEquiv (A : Type) [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] [StarModule ℂ A] (k : ℤ) : ReducedRationalWitt A ≃ₗ[ℤ] ReducedProjectiveRationalL A (2*k) :=
  (reducedWittSymmetricLEquiv A).trans (reducedComplexProjectiveLEvenEquiv A k)

theorem reducedWittEvenEquiv_natural (f : A →⋆ₙₐ[ℂ] B) (k : ℤ) (x : ReducedRationalWitt A) :
    reducedProjectiveRationalLMap f (2*k) (reducedWittEvenEquiv A k x)=
      reducedWittEvenEquiv B k (reducedRationalWittMap f x) := by
  let W (n : ℤ) := ↥(ReducedProjectiveRationalL A n)
  let V (n : ℤ) := ↥(ReducedProjectiveRationalL B n)
  let m (n : ℤ) : W n →ₗ[ℤ] V n := reducedProjectiveRationalLMap f n
  have hn (n : ℤ) (z : W n) : m (n+2) (reducedComplexProjectiveLPeriodicity A n z)=
      reducedComplexProjectiveLPeriodicity B n (m n z) :=
    DFunLike.congr_fun (reducedComplexProjectiveLPeriodicity_natural A f n) z
  unfold reducedWittEvenEquiv reducedComplexProjectiveLEvenEquiv
  simp only [LinearEquiv.trans_apply]
  change m (2*k) (linearPeriodicityTransport W _ (linearPeriodicityIterate W (reducedComplexProjectiveLPeriodicity A) 0 k
    (reducedWittSymmetricLEquiv A x)))=_
  rw [linearPeriodicityTransport_natural m,linearPeriodicityIterate_natural m _ _ hn]
  change linearPeriodicityTransport V _ (linearPeriodicityIterate V (reducedComplexProjectiveLPeriodicity B) 0 k
    (reducedProjectiveRationalLMap f 0 (reducedWittSymmetricLEquiv A x)))=_
  rw [reducedWittSymmetricL_natural]

theorem reducedProjectiveRationalLMap_comp_even {C : Type} [NonUnitalRing C] [StarRing C] [Module ℂ C]
    [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] [StarModule ℂ C]
    (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] C) (k : ℤ) :
    reducedProjectiveRationalLMap (g.comp f) (2*k)=(reducedProjectiveRationalLMap g (2*k)).comp
      (reducedProjectiveRationalLMap f (2*k)) := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (reducedWittEvenEquiv A k).surjective z
  rw [LinearMap.comp_apply,reducedWittEvenEquiv_natural,reducedWittEvenEquiv_natural,reducedWittEvenEquiv_natural]
  rw [reducedRationalWittMap_comp,AddMonoidHom.comp_apply]

theorem reducedProjectiveRationalL_even_kernel_exact (f : A →⋆ₙₐ[ℂ] B) (hf : Function.Surjective f) (k : ℤ)
    (x : ReducedProjectiveRationalL A (2*k)) : reducedProjectiveRationalLMap f (2*k) x=0 ↔
      ∃ y : ReducedProjectiveRationalL (LTheory.nonUnitalKernel f) (2*k),
        reducedProjectiveRationalLMap (LTheory.nonUnitalKernelInclusion f) (2*k) y=x := by
  obtain ⟨a,rfl⟩ := (reducedWittEvenEquiv A k).surjective x
  rw [reducedWittEvenEquiv_natural,← (reducedWittEvenEquiv B k).map_zero,
    (reducedWittEvenEquiv B k).injective.eq_iff,LTheory.nonUnital_rational_kernel_exact f hf]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨reducedWittEvenEquiv _ k b,by rw [reducedWittEvenEquiv_natural,hb]⟩
  · rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := (reducedWittEvenEquiv (LTheory.nonUnitalKernel f) k).surjective y
    rw [reducedWittEvenEquiv_natural] at hy
    exact ⟨b,(reducedWittEvenEquiv A k).injective hy⟩

end EvenComparison

section Homotopy

variable {A B : Type} {X : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [StarRing B] [CompleteSpace B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B] [ContinuousStar B]
  [TopologicalSpace X] [PreconnectedSpace X]

theorem reducedProjectiveRationalLMap_even_homotopy (f : X → A →⋆ₙₐ[ℂ] B)
    (hc : ∀ a, Continuous fun t => f t a) (x y : X) (k : ℤ) :
    reducedProjectiveRationalLMap (f x) (2*k)=reducedProjectiveRationalLMap (f y) (2*k) := by
  apply LinearMap.ext
  intro z
  obtain ⟨a,rfl⟩ := (reducedWittEvenEquiv A k).surjective z
  rw [reducedWittEvenEquiv_natural,reducedWittEvenEquiv_natural,reducedRationalWittMap_eq_of_homotopy f hc x y]

end Homotopy

section MatrixCorner

variable {A : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A] [ContinuousStar A]
variable {d : Type} [Fintype d] [DecidableEq d]

def reducedProjectiveRationalL_even_matrixCornerEquiv (i : d) (k : ℤ) :
    ReducedProjectiveRationalL A (2*k) ≃+ ReducedProjectiveRationalL (Matrix d d A) (2*k) :=
  (reducedWittEvenEquiv A k).symm.toAddEquiv.trans
    ((reducedMatrixCornerEquiv (D:=A) i).trans (reducedWittEvenEquiv (Matrix d d A) k).toAddEquiv)

theorem reducedProjectiveRationalL_even_matrixCornerEquiv_apply (i : d) (k : ℤ) (x : ReducedProjectiveRationalL A (2*k)) :
    reducedProjectiveRationalL_even_matrixCornerEquiv i k x=reducedProjectiveRationalLMap (nonUnitalCorner (A:=A) i) (2*k) x := by
  obtain ⟨a,rfl⟩ := (reducedWittEvenEquiv A k).surjective x
  rw [reducedWittEvenEquiv_natural]
  change reducedWittEvenEquiv (Matrix d d A) k (reducedRationalWittMap (nonUnitalCorner (A:=A) i)
    ((reducedWittEvenEquiv A k).symm (reducedWittEvenEquiv A k a)))=_
  rw [LinearEquiv.symm_apply_apply]

end MatrixCorner

section DirectLimit

variable {A : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A]
variable {I : Type*} [Preorder I] [DecidableEq I] [Nonempty I] [IsDirectedOrder I]
variable (S : I → NonUnitalStarSubalgebra ℂ A) (hM : Monotone S) (k : ℤ)

def monotoneReducedLEvenTransition (i j : I) (hij : i ≤ j) :
    ReducedProjectiveRationalL (S i) (2*k) →+ ReducedProjectiveRationalL (S j) (2*k) :=
  (reducedProjectiveRationalLMap (nonUnitalStageTransition S (hM hij)) (2*k)).toAddMonoidHom

abbrev MonotoneReducedLEvenLimit := AddCommGroup.DirectLimit (fun i => ReducedProjectiveRationalL (S i) (2*k))
  (monotoneReducedLEvenTransition S hM k)

omit [ContinuousStar A] [CompleteSpace A] [DecidableEq I] [Nonempty I] [IsDirectedOrder I] in
theorem monotoneReducedLEven_commute (i j : I) (hij : i ≤ j) (x : ReducedProjectiveRationalL (S i) (2*k)) :
    reducedProjectiveRationalLMap (nonUnitalStageInclusion S j) (2*k) (monotoneReducedLEvenTransition S hM k i j hij x) =
      reducedProjectiveRationalLMap (nonUnitalStageInclusion S i) (2*k) x := by
  change reducedProjectiveRationalLMap (nonUnitalStageInclusion S j) (2*k)
    (reducedProjectiveRationalLMap (nonUnitalStageTransition S (hM hij)) (2*k) x)=_
  rw [← LinearMap.comp_apply,← reducedProjectiveRationalLMap_comp_even]
  rfl

def monotoneReducedLEvenLimitMap : MonotoneReducedLEvenLimit S hM k →+ ReducedProjectiveRationalL A (2*k) :=
  AddCommGroup.DirectLimit.lift _ (monotoneReducedLEvenTransition S hM k) _
    (fun i => (reducedProjectiveRationalLMap (nonUnitalStageInclusion S i) (2*k)).toAddMonoidHom)
    (monotoneReducedLEven_commute S hM k)

omit [ContinuousStar A] [CompleteSpace A] [Nonempty I] [IsDirectedOrder I] in
theorem monotoneReducedLEvenLimitMap_of (i : I) (x : ReducedProjectiveRationalL (S i) (2*k)) :
    monotoneReducedLEvenLimitMap S hM k (AddCommGroup.DirectLimit.of _ (monotoneReducedLEvenTransition S hM k) i x) =
      reducedProjectiveRationalLMap (nonUnitalStageInclusion S i) (2*k) x :=
  AddCommGroup.DirectLimit.lift_of
    (G:=fun j => ↥(ReducedProjectiveRationalL (S j) (2*k))) (f:=monotoneReducedLEvenTransition S hM k)
    (ReducedProjectiveRationalL A (2*k))
    (fun j => (reducedProjectiveRationalLMap (nonUnitalStageInclusion S j) (2*k)).toAddMonoidHom)
    (monotoneReducedLEven_commute S hM k) i x

def monotoneReducedLEvenLimitEquiv (hDense : Dense (⋃ i, (S i : Set A)))
    (hClosed : ∀ i, IsClosed (S i : Set A)) : MonotoneReducedLEvenLimit S hM k ≃+ ReducedProjectiveRationalL A (2*k) := by
  have hD : Directed (· ≤ ·) S := by
    intro i j
    obtain ⟨l, hil, hjl⟩ := exists_ge_ge i j
    exact ⟨l,hM hil,hM hjl⟩
  apply AddEquiv.ofBijective (monotoneReducedLEvenLimitMap S hM k)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih i a =>
      rw [monotoneReducedLEvenLimitMap_of] at hx
      obtain ⟨b,rfl⟩ := (reducedWittEvenEquiv (S i) k).surjective a
      rw [reducedWittEvenEquiv_natural,← (reducedWittEvenEquiv A k).map_zero] at hx
      have hb := (reducedWittEvenEquiv A k).injective hx
      obtain ⟨j,hij,hj⟩ := ReducedRationalWitt.exists_stage_zero_of_map_zero S hD hDense hClosed i b hb
      obtain ⟨l,hil,hjl⟩ := exists_ge_ge i j
      have hzero : reducedRationalWittMap (nonUnitalStageTransition S (hM hil)) b=0 := by
        have h : nonUnitalStageTransition S (hM hil)=
            (nonUnitalStageTransition S (hM hjl)).comp (nonUnitalStageTransition S hij) := rfl
        rw [h,reducedRationalWittMap_comp,AddMonoidHom.comp_apply,hj,map_zero]
      have hz : monotoneReducedLEvenTransition S hM k i l hil (reducedWittEvenEquiv (S i) k b)=0 := by
        change reducedProjectiveRationalLMap (nonUnitalStageTransition S (hM hil)) (2*k) (reducedWittEvenEquiv (S i) k b)=0
        rw [reducedWittEvenEquiv_natural,hzero]
        exact map_zero (reducedWittEvenEquiv (S l) k).toLinearMap
      rw [← AddCommGroup.DirectLimit.of_f (G:=fun i => ReducedProjectiveRationalL (S i) (2*k))
        (f:=monotoneReducedLEvenTransition S hM k) hil, hz,map_zero]
  · intro x
    obtain ⟨a,rfl⟩ := (reducedWittEvenEquiv A k).surjective x
    obtain ⟨i,b,hb⟩ := ReducedRationalWitt.exists_stage_lift S hD hDense hClosed a
    refine ⟨AddCommGroup.DirectLimit.of _ (monotoneReducedLEvenTransition S hM k) i (reducedWittEvenEquiv (S i) k b),?_⟩
    rw [monotoneReducedLEvenLimitMap_of,reducedWittEvenEquiv_natural,hb]

theorem monotoneReducedLEvenLimitEquiv_of (hDense : Dense (⋃ i, (S i : Set A)))
    (hClosed : ∀ i, IsClosed (S i : Set A)) (i : I) (x : ReducedProjectiveRationalL (S i) (2*k)) :
    monotoneReducedLEvenLimitEquiv S hM k hDense hClosed
      (AddCommGroup.DirectLimit.of _ (monotoneReducedLEvenTransition S hM k) i x)=
      reducedProjectiveRationalLMap (nonUnitalStageInclusion S i) (2*k) x :=
  monotoneReducedLEvenLimitMap_of S hM k i x

end DirectLimit

end Novikov.Banach
