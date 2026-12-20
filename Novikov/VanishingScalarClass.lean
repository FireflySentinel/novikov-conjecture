module

public import Novikov.VanishingScalarCoefficient
public import Novikov.BottExistence

@[expose] public section

noncomputable section

open Bost WithLp Matrix
open scoped Classical Matrix Matrix.Norms.Operator

namespace Novikov.Witt

variable {R ι : Type*} [Ring R] [StarRing R] [Fintype ι] [DecidableEq ι]

theorem map_projectionForm_of_fixed (f : R →⋆ₙ+* R) (p J : Matrix ι ι R)
    (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p)
    (hpMap : p.map f=p) (hJMap : J.map f=J) :
    Witt.map f (Witt.ofData (HermitianFormData.projectionForm p J hp hJ hJJ hpJ)) =
      Witt.ofData (HermitianFormData.projectionForm p J hp hJ hJJ hpJ) := by
  rw [Witt.map_ofData]
  apply congrArg Witt.ofData
  apply HermitianFormData.ext'
  · exact hpMap
  · change (J*p).map f=J*p
    rw [Matrix.map_mul,hJMap,hpMap]
  · change (p*J).map f=p*J
    rw [Matrix.map_mul,hpMap,hJMap]

end Novikov.Witt

namespace Novikov.Cut

variable {G A X : Type*} {d : Type} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar]
  [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]

theorem scalarBlockClass_fixed (p : TransferMatrix α X d) (deg : X→ZMod 2)
    (Jc : Matrix d d ℂ) (hJ : Jcᴴ=Jc) (hJJ : Jc*Jc=1) (hp : p*p=p)
    (ho : star p*transferPairing α deg Jc=transferPairing α deg Jc*p) (h : isScalar p) :
    Witt.map (NonUnitalStarRingHom.ofClass (sectionScalarCoefficient α))
      (blockClass p (transferPairing α deg Jc) hp (transferPairing_star deg hJ)
        (transferPairing_sq deg hJJ) ho) =
      blockClass p (transferPairing α deg Jc) hp (transferPairing_star deg hJ)
        (transferPairing_sq deg hJJ) ho := by
  unfold blockClass
  apply Witt.map_projectionForm_of_fixed
  · apply Matrix.ext
    intro i j
    exact sectionScalarCoefficient_fixed α _ (h i.1 j.1 i.2 j.2)
  · apply Matrix.ext
    intro i j
    exact sectionScalarCoefficient_fixed α _ (flatPairing_scalar deg Jc i j)

theorem transferStage_scalar_difference (s : TransferStage α d) (Jc : Matrix d d ℂ)
    (hJ : Jcᴴ=Jc) (hJJ : Jc*Jc=1) (m : ℕ) (b : HermitianForm (CutAlgebra α))
    (hs : s.hasClass Jc m b)
    (hd : 4*domNorm (s.w-s.w*s.w)<1)
    (ho : star s.w*transferPairing α s.degree Jc=transferPairing α s.degree Jc*s.w) :
    let c := correctedClass s.w (transferPairing α s.degree Jc) hd
      (transferPairing_star s.degree hJ) (transferPairing_sq s.degree hJJ) ho
    c - Witt.map (NonUnitalStarRingHom.ofClass (sectionScalarCoefficient α)) c =
      2 • (Witt.of b - Witt.map (NonUnitalStarRingHom.ofClass (sectionScalarCoefficient α)) (Witt.of b)) := by
  obtain ⟨_,hScalar,_,horth,hp,hE,hEJ,_,_,_,hClass⟩ := hs
  let c := correctedClass s.w (transferPairing α s.degree Jc) hd
    (transferPairing_star s.degree hJ) (transferPairing_sq s.degree hJJ) ho
  let e := blockClass s.E₀ (transferPairing α s.degree Jc) hE
    (transferPairing_star s.degree hJ) (transferPairing_sq s.degree hJJ) hEJ
  let g := Witt.map (NonUnitalStarRingHom.ofClass (sectionScalarCoefficient α))
  have he : g e=e := scalarBlockClass_fixed s.E₀ s.degree Jc hJ hJJ hE hEJ hScalar
  have hc : c-e=2 • Witt.of b := by
    dsimp only [c,e]
    rw [correctedClass_eq_blockClass]
    exact hClass
  have hg := congrArg g hc
  rw [map_sub,map_nsmul,he] at hg
  change c-g c=2 • (Witt.of b-g (Witt.of b))
  calc
    c-g c = (c-e)-(g c-e) := by abel
    _ = 2 • Witt.of b-2 • g (Witt.of b) := by rw [hc,hg]
    _ = 2 • (Witt.of b-g (Witt.of b)) := by rw [nsmul_sub]

end Novikov.Cut
