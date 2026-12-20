module

public import Novikov.BottCommonSampling
public import Novikov.BottLoopPair

@[expose] public section

noncomputable section

open scoped Classical unitInterval

universe u

namespace Novikov.BottIndex

structure IndexLoopFamily where
  Carrier : Type u
  [ring : NormedRing Carrier]
  [complex : NormedAlgebra ℂ Carrier]
  [real : NormedAlgebra ℝ Carrier]
  [completeSpace : CompleteSpace Carrier]
  [starRing : StarRing Carrier]
  [complexStar : StarModule ℂ Carrier]
  [realStar : StarModule ℝ Carrier]
  [continuousStar : ContinuousStar Carrier]
  pairing : Carrier
  pairing_star : star pairing=pairing
  pairing_sq : pairing*pairing=1
  loop : I → C(LoopCircle,Carrier)
  continuous_loop : Continuous loop
  unitary_left : ∀ x t,(pairing*star (loop x t)*pairing)*loop x t=1
  unitary_right : ∀ x t,loop x t*(pairing*star (loop x t)*pairing)=1

attribute [local instance] IndexLoopFamily.ring IndexLoopFamily.complex IndexLoopFamily.real
  IndexLoopFamily.completeSpace IndexLoopFamily.starRing IndexLoopFamily.complexStar IndexLoopFamily.realStar
  IndexLoopFamily.continuousStar

def IndexLoopFamily.Good (s : IndexLoopFamily) (r : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (N : ℕ) : Prop :=
  (∀ x,polarSamplingGood F c s.pairing (s.loop x) r) ∧
  (∀ n ≥ N,∀ m ≥ 4*n,∀ x,indexAdmissible m s.pairing
    (Bost.Ell1.trunc (radiusFinset n) (polarSampling F c s.pairing (s.loop x))))

theorem exists_indexLoopFamilyGood (xs : List IndexLoopFamily.{u}) :
    ∃ (r : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (N : ℕ),∀ s∈xs,s.Good r F c N := by
  let A (i : Fin xs.length) := (xs.get i).Carrier
  let : (i : Fin xs.length) → NormedRing (A i) := fun i => (xs.get i).ring
  let : (i : Fin xs.length) → NormedAlgebra ℂ (A i) := fun i => (xs.get i).complex
  let : (i : Fin xs.length) → NormedAlgebra ℝ (A i) := fun i => (xs.get i).real
  let : (i : Fin xs.length) → CompleteSpace (A i) := fun i => (xs.get i).completeSpace
  let : (i : Fin xs.length) → StarRing (A i) := fun i => (xs.get i).starRing
  let : (i : Fin xs.length) → StarModule ℂ (A i) := fun i => (xs.get i).complexStar
  let : (i : Fin xs.length) → StarModule ℝ (A i) := fun i => (xs.get i).realStar
  let : (i : Fin xs.length) → ContinuousStar (A i) := fun i => (xs.get i).continuousStar
  let J (i : Fin xs.length) : A i := (xs.get i).pairing
  let u (i : Fin xs.length) : I → C(LoopCircle,A i) := (xs.get i).loop
  obtain ⟨r,F,c,N,hg,hi⟩ := exists_commonFiniteIndexData J (fun i => (xs.get i).pairing_star)
    (fun i => (xs.get i).pairing_sq) u (fun i => (xs.get i).continuous_loop)
    (fun i => (xs.get i).unitary_left) (fun i => (xs.get i).unitary_right)
  refine ⟨r,F,c,N,?_⟩
  intro s hs
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hs
  exact ⟨hg i,fun n hn m hm => hi n hn m hm i⟩

section Relative

variable {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℂ A] [StarModule ℝ A] in
theorem relativePair_sharp (J : A) (hJJ : J*J=1) (x : RelativePair (ContinuousMap.const LoopCircle J))
    (t : LoopCircle) : J*star (x.u t)*J=x.v t := by
  have h₁ := congrArg (fun a : C(LoopCircle,A) => a t) x.unitary
  have h₂ := congrArg (fun a : C(LoopCircle,A) => a t) x.uv
  change star (x.u t)*J*x.u t=J at h₁
  change x.u t*x.v t=1 at h₂
  calc
    _ = J*(star (x.u t)*J*(x.u t*x.v t)) := by rw [h₂,mul_one,mul_assoc]
    _ = J*(star (x.u t)*J*x.u t)*x.v t := by noncomm_ring
    _ = _ := by rw [h₁,hJJ,one_mul]

def indexFamilyOfRelativePath (J : A) (hJ : star J=J) (hJJ : J*J=1)
    (u : I → RelativePair (ContinuousMap.const LoopCircle J)) (hu : Continuous u) : IndexLoopFamily.{u} where
  Carrier := A
  pairing := J
  pairing_star := hJ
  pairing_sq := hJJ
  loop x := (u x).u
  continuous_loop := RelativePair.continuous_u.comp hu
  unitary_left x t := by
    rw [relativePair_sharp J hJJ]
    exact congrArg (fun a : C(LoopCircle,A) => a t) (u x).vu
  unitary_right x t := by
    rw [relativePair_sharp J hJJ]
    exact congrArg (fun a : C(LoopCircle,A) => a t) (u x).uv

def indexFamilyOfRelativePair (J : A) (hJ : star J=J) (hJJ : J*J=1)
    (u : RelativePair (ContinuousMap.const LoopCircle J)) : IndexLoopFamily.{u} :=
  indexFamilyOfRelativePath J hJ hJJ (fun _ => u) continuous_const

end Relative

end Novikov.BottIndex
