module

public import Novikov.BanachOddTransport

@[expose] public section

noncomputable section

open scoped Classical unitInterval ZeroAtInfty

namespace Novikov.Banach

open LTheory Novikov.KK

section Square

variable {A B A' B' : Type}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B]
  [NonUnitalNormedRing A'] [NormedSpace ℂ A'] [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A']
  [StarRing A'] [ContinuousStar A'] [StarModule ℂ A']
  [NonUnitalNormedRing B'] [NormedSpace ℂ B'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B']
  [StarRing B'] [ContinuousStar B'] [StarModule ℂ B']
  (f : A→⋆ₙₐ[ℂ] B) (g : A'→⋆ₙₐ[ℂ] B')
  (u : A→⋆ₙₐ[ℂ] A') (v : B→⋆ₙₐ[ℂ] B')
  (h : g.comp u = v.comp f) (hu : Continuous u) (hv : Continuous v)

def extensionKernelMap : nonUnitalKernel f →⋆ₙₐ[ℂ] nonUnitalKernel g where
  toFun a := ⟨u a.val,by
    have he := DFunLike.congr_fun h a.val
    change g (u a.val)=0
    change g (u a.val)=v (f a.val) at he
    rw [he,a.property,map_zero]⟩
  map_zero' := Subtype.ext (map_zero u)
  map_add' a b := Subtype.ext (map_add u a.val b.val)
  map_mul' a b := Subtype.ext (map_mul u a.val b.val)
  map_smul' r a := Subtype.ext (map_smul u r a.val)
  map_star' a := Subtype.ext (map_star u a.val)

omit [ContinuousStar A] [ContinuousStar B] [ContinuousStar A'] [ContinuousStar B']
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
  [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [StarModule ℂ A']
  [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [StarModule ℂ B'] in
include hu in
theorem extensionKernelMap_continuous :
    Continuous (extensionKernelMap f g u v h) :=
  (hu.comp continuous_subtype_val).subtype_mk _

omit [ContinuousStar A] [ContinuousStar B] [ContinuousStar A'] [ContinuousStar B']
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
  [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [StarModule ℂ A']
  [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [StarModule ℂ B'] in
theorem extensionKernelMap_inclusion :
    (nonUnitalKernelInclusion g).comp (extensionKernelMap f g u v h)=
      u.comp (nonUnitalKernelInclusion f) := rfl

def extensionConeMap : MappingCone f →⋆ₙₐ[ℂ] MappingCone g where
  toFun x := ⟨(u x.val.1,pathBoundaryMap {1} v hv x.val.2),by
    have he := DFunLike.congr_fun h x.val.1
    have hx : f x.val.1=x.val.2.val 0 := x.property
    change g (u x.val.1)=v (x.val.2.val 0)
    change g (u x.val.1)=v (f x.val.1) at he
    rw [he,hx]⟩
  map_zero' := Subtype.ext (Prod.ext (map_zero u) (map_zero _))
  map_add' a b := Subtype.ext (Prod.ext (map_add u a.val.1 b.val.1) (map_add (pathBoundaryMap {1} v hv) a.val.2 b.val.2))
  map_mul' a b := Subtype.ext (Prod.ext (map_mul u a.val.1 b.val.1) (map_mul (pathBoundaryMap {1} v hv) a.val.2 b.val.2))
  map_smul' r a := Subtype.ext (Prod.ext (map_smul u r a.val.1) (map_smul (pathBoundaryMap {1} v hv) r a.val.2))
  map_star' a := Subtype.ext (Prod.ext (map_star u a.val.1) (map_star (pathBoundaryMap {1} v hv) a.val.2))

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A]
  [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [ContinuousStar A'] [StarModule ℂ A'] in
theorem extensionConeMap_inclusion :
    (extensionConeMap f g u v h hv).comp (mappingConeIdealInclusion f) =
      (mappingConeIdealInclusion g).comp (extensionKernelMap f g u v h) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact map_zero (pathBoundaryMap {1} v hv)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A]
  [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [ContinuousStar A'] [StarModule ℂ A'] in
theorem extensionConeMap_suspension :
    (extensionConeMap f g u v h hv).comp (suspensionConeInclusion f) =
      (suspensionConeInclusion g).comp (suspensionMap v hv) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply Subtype.ext
  apply Prod.ext
  · exact map_zero u
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    rfl

include h in
theorem suspension_extension_square (hf : Continuous f) (hg : Continuous g) :
    (suspensionMap g hg).comp (suspensionMap u hu) =
      (suspensionMap v hv).comp (suspensionMap f hf) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact DFunLike.congr_fun h (a.val t)

theorem suspensionKernelEquiv_natural (hf : Continuous f) (hg : Continuous g) :
    (extensionKernelMap (suspensionMap f hf) (suspensionMap g hg)
        (suspensionMap u hu) (suspensionMap v hv) (suspension_extension_square f g u v h hu hv hf hg)).comp
      (NonUnitalStarAlgHom.ofClass (suspensionKernelEquiv f hf)) =
      (NonUnitalStarAlgHom.ofClass (suspensionKernelEquiv g hg)).comp
        (suspensionMap (extensionKernelMap f g u v h) (extensionKernelMap_continuous f g u v h hu)) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  rfl

variable [CompleteSpace A] [CompleteSpace B] [CompleteSpace A'] [CompleteSpace B']
  (hf : Continuous f) (hg : Continuous g) (hsf : Function.Surjective f) (hsg : Function.Surjective g)

theorem reducedWittConnecting_natural (x : ReducedRationalWitt (PathSuspension B)) :
    reducedRationalWittMap (extensionKernelMap f g u v h) (reducedWittConnecting f hf hsf x)=
      reducedWittConnecting g hg hsg (reducedRationalWittMap (suspensionMap v hv) x) := by
  apply mappingConeIdealWitt_injective g hg hsg
  let j := extensionKernelMap f g u v h
  let m := extensionConeMap f g u v h hv
  let y := reducedWittConnecting f hf hsf x
  calc
    _ = reducedRationalWittMap m (reducedRationalWittMap (mappingConeIdealInclusion f) y) :=
      reducedWittMap_square_apply j (mappingConeIdealInclusion g) (mappingConeIdealInclusion f) m
        (extensionConeMap_inclusion f g u v h hv).symm y
    _ = reducedRationalWittMap m (reducedRationalWittMap (suspensionConeInclusion f) x) :=
      congrArg (reducedRationalWittMap m) (reducedWittConnecting_cone f hf hsf x)
    _ = reducedRationalWittMap (suspensionConeInclusion g) (reducedRationalWittMap (suspensionMap v hv) x) :=
      reducedWittMap_square_apply (suspensionConeInclusion f) m (suspensionMap v hv) (suspensionConeInclusion g)
        (extensionConeMap_suspension f g u v h hv) x
    _ = _ := (reducedWittConnecting_cone g hg hsg (reducedRationalWittMap (suspensionMap v hv) x)).symm

include hv in
theorem reducedWittConnectingSecond_natural (x : ReducedRationalWitt B) :
    reducedRationalWittMap
      (suspensionMap (extensionKernelMap f g u v h) (extensionKernelMap_continuous f g u v h hu))
      (reducedWittConnectingSecond f hf hsf x) =
      reducedWittConnectingSecond g hg hsg (reducedRationalWittMap v x) := by
  let a := suspensionKernelEquiv f hf
  let b := suspensionKernelEquiv g hg
  let p := suspensionMap (extensionKernelMap f g u v h) (extensionKernelMap_continuous f g u v h hu)
  let q := extensionKernelMap (suspensionMap f hf) (suspensionMap g hg)
    (suspensionMap u hu) (suspensionMap v hv) (suspension_extension_square f g u v h hu hv hf hg)
  let y := reducedWittConnectingSecond f hf hsf x
  apply (reducedRationalWittEquiv b).injective
  calc
    reducedRationalWittEquiv b (reducedRationalWittMap p y) =
        reducedRationalWittMap q (reducedRationalWittEquiv a y) :=
      reducedWittEquiv_natural_of_commute p q a b
        (suspensionKernelEquiv_natural f g u v h hu hv hf hg).symm y
    _ = reducedRationalWittMap q
      (reducedWittConnecting (suspensionMap f hf) (suspensionMap_continuous f hf)
        (suspensionMap_surjective f hf hsf) (pathBottEquiv (A:=B) zero_lt_one x)) := by
      exact congrArg (reducedRationalWittMap q) (reducedWittConnectingSecond_suspension f hf hsf x)
    _ = reducedWittConnecting (suspensionMap g hg) (suspensionMap_continuous g hg)
        (suspensionMap_surjective g hg hsg) (doubleSuspensionWittMap v hv
          (pathBottEquiv (A:=B) zero_lt_one x)) :=
      reducedWittConnecting_natural (suspensionMap f hf) (suspensionMap g hg)
        (suspensionMap u hu) (suspensionMap v hv) (suspension_extension_square f g u v h hu hv hf hg)
        (suspensionMap_continuous v hv) (suspensionMap_continuous f hf) (suspensionMap_continuous g hg)
        (suspensionMap_surjective f hf hsf) (suspensionMap_surjective g hg hsg)
        (pathBottEquiv (A:=B) zero_lt_one x)
    _ = reducedRationalWittEquiv b
      (reducedWittConnectingSecond g hg hsg (reducedRationalWittMap v x)) :=
      (congrArg (reducedWittConnecting (suspensionMap g hg) (suspensionMap_continuous g hg)
        (suspensionMap_surjective g hg hsg)) (pathBottEquiv_natural v hv zero_lt_one x)).trans
        (reducedWittConnectingSecond_suspension g hg hsg (reducedRationalWittMap v x)).symm

variable
  (eI : ∀ k : ℤ, ReducedRationalWitt (PathSuspension (nonUnitalKernel f)) ≃+
    ReducedProjectiveRationalL (nonUnitalKernel f) (1+2*k))
  (eI' : ∀ k : ℤ, ReducedRationalWitt (PathSuspension (nonUnitalKernel g)) ≃+
    ReducedProjectiveRationalL (nonUnitalKernel g) (1+2*k))
  (eB : ∀ k : ℤ, ReducedRationalWitt (PathSuspension B) ≃+ ReducedProjectiveRationalL B (1+2*k))
  (eB' : ∀ k : ℤ, ReducedRationalWitt (PathSuspension B') ≃+ ReducedProjectiveRationalL B' (1+2*k))
  (hI : ∀ k z, reducedProjectiveRationalLMap (extensionKernelMap f g u v h) (1+2*k) (eI k z)=
    eI' k (reducedRationalWittMap (suspensionMap (extensionKernelMap f g u v h)
      (extensionKernelMap_continuous f g u v h hu)) z))
  (hB : ∀ k z, reducedProjectiveRationalLMap v (1+2*k) (eB k z)=
    eB' k (reducedRationalWittMap (suspensionMap v hv) z))

include hI hv in
theorem reducedLConnectingEvenTransport_natural (k : ℤ) (x : ReducedProjectiveRationalL B (2*k)) :
    reducedProjectiveRationalLMap (extensionKernelMap f g u v h) (1+2*(k-1))
      (reducedLConnectingEvenTransport f hf hsf eI k x) =
    reducedLConnectingEvenTransport g hg hsg eI' k (reducedProjectiveRationalLMap v (2*k) x) := by
  obtain ⟨y,rfl⟩ := (reducedWittEvenEquiv B k).surjective x
  let j := extensionKernelMap f g u v h
  let hj := extensionKernelMap_continuous f g u v h hu
  let b := (reducedWittEvenEquiv B k).toAddEquiv
  let b' := (reducedWittEvenEquiv B' k).toAddEquiv
  let a := eI (k-1)
  let a' := eI' (k-1)
  let δ := reducedWittConnectingSecond f hf hsf
  let δ' := reducedWittConnectingSecond g hg hsg
  calc
    reducedProjectiveRationalLMap j (1+2*(k-1))
      (reducedLConnectingEvenTransport f hf hsf eI k (b y)) =
        reducedProjectiveRationalLMap j (1+2*(k-1)) (a (δ y)) :=
      congrArg (reducedProjectiveRationalLMap j (1+2*(k-1))) (transportedAddMap_apply b a δ y)
    _ = a' (reducedRationalWittMap (suspensionMap j hj) (δ y)) :=
      hI (k-1) (δ y)
    _ = a' (δ' (reducedRationalWittMap v y)) :=
      congrArg a' (reducedWittConnectingSecond_natural f g u v h hu hv hf hg hsf hsg y)
    _ = reducedLConnectingEvenTransport g hg hsg eI' k
      (b' (reducedRationalWittMap v y)) :=
      (transportedAddMap_apply b' a' δ' (reducedRationalWittMap v y)).symm
    _ = _ := congrArg (reducedLConnectingEvenTransport g hg hsg eI' k)
      (reducedWittEvenEquiv_natural v k y).symm

include hB in
theorem reducedLConnectingOddTransport_natural (k : ℤ) (x : ReducedProjectiveRationalL B (1+2*k)) :
    reducedProjectiveRationalLMap (extensionKernelMap f g u v h) (2*k)
      (reducedLConnectingOddTransport f hf hsf eB k x) =
    reducedLConnectingOddTransport g hg hsg eB' k (reducedProjectiveRationalLMap v (1+2*k) x) := by
  obtain ⟨y,rfl⟩ := (eB k).surjective x
  let j := extensionKernelMap f g u v h
  let b := eB k
  let b' := eB' k
  let a := (reducedWittEvenEquiv (nonUnitalKernel f) k).toAddEquiv
  let a' := (reducedWittEvenEquiv (nonUnitalKernel g) k).toAddEquiv
  let δ := reducedWittConnecting f hf hsf
  let δ' := reducedWittConnecting g hg hsg
  calc
    reducedProjectiveRationalLMap j (2*k)
      (reducedLConnectingOddTransport f hf hsf eB k (b y)) =
        reducedProjectiveRationalLMap j (2*k) (a (δ y)) :=
      congrArg (reducedProjectiveRationalLMap j (2*k)) (transportedAddMap_apply b a δ y)
    _ = a' (reducedRationalWittMap j (δ y)) :=
      reducedWittEvenEquiv_natural j k (δ y)
    _ = a' (δ' (reducedRationalWittMap (suspensionMap v hv) y)) :=
      congrArg a' (reducedWittConnecting_natural f g u v h hv hf hg hsf hsg y)
    _ = reducedLConnectingOddTransport g hg hsg eB' k
      (b' (reducedRationalWittMap (suspensionMap v hv) y)) :=
      (transportedAddMap_apply b' a' δ' (reducedRationalWittMap (suspensionMap v hv) y)).symm
    _ = _ := congrArg (reducedLConnectingOddTransport g hg hsg eB' k)
      (hB k y).symm

end Square

end Novikov.Banach
