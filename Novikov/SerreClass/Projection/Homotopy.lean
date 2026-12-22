module

public import Novikov.SerreClass.WittToK

@[expose] public section

noncomputable section

open Matrix Set Function
open scoped ComplexOrder Matrix.Norms.L2Operator unitInterval Topology

namespace Novikov.Serre.VectorK

section CStar

open scoped CStarAlgebra

variable {A : Type*} [CStarAlgebra A]

theorem exists_partialIsometry_of_norm_sub_lt_one {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : ‖p - q‖ < 1) : ∃ v : A, star v * v = p ∧ v * star v = q := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  have pp : p * p = p := hp.isIdempotentElem
  have qq : q * q = q := hq.isIdempotentElem
  have ps : star p = p := hp.isSelfAdjoint
  have qs : star q = q := hq.isSelfAdjoint
  set z := q * p + (1 - q) * (1 - p) with hz
  have flip : (2 * q - 1) ∈ unitary A := by
    have s : star (2 * q - 1) = 2 * q - 1 := by
      rw [star_sub,star_mul,star_one,star_ofNat,qs,two_mul,mul_two]
    have m : (2 * q - 1) * (2 * q - 1) = 1 := by
      have e : (2 * q - 1) * (2 * q - 1) = 4 * (q * q) - 4 * q + 1 := by noncomm_ring
      rw [e,qq,sub_self,zero_add]
    exact Unitary.mem_iff.mpr ⟨by rw [s,m],by rw [s,m]⟩
  have zm : z - 1 = (2 * q - 1) * (p - q) := by
    have e : (2 * q - 1) * (p - q) = 2 * (q * p) - 2 * (q * q) - p + q := by noncomm_ring
    rw [e,qq,hz]
    noncomm_ring
  have zunit : IsUnit z := by
    have n : ‖1 - z‖ < 1 := by
      rwa [norm_sub_rev,zm,CStarRing.norm_mem_unitary_mul _ flip]
    have u := isUnit_one_sub_of_norm_lt_one n
    rwa [sub_sub_cancel] at u
  have zp : z * p = q * z := by
    have l : z * p = q * p := by
      rw [hz,add_mul,mul_assoc,pp,mul_assoc,sub_mul 1 p p,one_mul,pp,sub_self,mul_zero,add_zero]
    have r : q * z = q * p := by
      rw [hz,mul_add,← mul_assoc,qq,← mul_assoc,mul_sub q 1 q,mul_one,qq,sub_self,zero_mul,
        add_zero]
    rw [l,r]
  set a := star z * z with ha
  have a0 : 0 ≤ a := star_mul_self_nonneg z
  have au : IsUnit a := zunit.star.mul zunit
  set s := CFC.sqrt a with hs
  have su : IsUnit s := (CFC.isUnit_sqrt_iff a a0).mpr au
  have ss : s * s = a := CFC.sqrt_mul_sqrt_self a a0
  set w := Ring.inverse s with hw
  have sw : s * w = 1 := Ring.mul_inverse_cancel s su
  have ws : w * s = 1 := Ring.inverse_mul_cancel s su
  have wstar : star w = w := by
    rw [hw,← Ring.inverse_star,(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq]
  have pa : Commute p a := by
    have zp' : p * star z = star z * q := by
      have e := congrArg star zp
      rwa [star_mul,star_mul,ps,qs] at e
    change p * a = a * p
    rw [ha,← mul_assoc,zp',mul_assoc,← zp,← mul_assoc]
  have sp : Commute s p := by
    rw [hs]
    exact pa.symm.cfcₙ_nnreal _
  have wp : w * p = p * w := by
    calc w * p = w * p * (s * w) := by rw [sw,mul_one]
      _ = w * (p * s) * w := by simp only [mul_assoc]
      _ = w * (s * p) * w := by rw [sp.eq]
      _ = p * w := by rw [← mul_assoc w s,ws,one_mul]
  set u := z * w with hu
  have uu : star u * u = 1 := by
    rw [hu,star_mul,wstar,mul_assoc,← mul_assoc (star z),← ha,← ss,mul_assoc s,sw,mul_one,ws]
  have uunit : IsUnit u := zunit.mul (isUnit_ringInverse.mpr su)
  have uu' : u * star u = 1 := by
    obtain ⟨c,hc⟩ := uunit
    have i : u * ↑c⁻¹ = 1 := by rw [← hc,Units.mul_inv]
    calc u * star u = u * star u * (u * ↑c⁻¹) := by rw [i,mul_one]
      _ = u * (star u * u) * ↑c⁻¹ := by simp only [mul_assoc]
      _ = 1 := by rw [uu,mul_one,i]
  have up : u * p = q * u := by
    rw [hu,mul_assoc,wp,← mul_assoc,zp,mul_assoc]
  refine ⟨u * p,?_,?_⟩
  · rw [star_mul,ps,mul_assoc,← mul_assoc (star u),uu,one_mul,pp]
  · rw [star_mul,ps,mul_assoc,← mul_assoc p,pp,← mul_assoc,up,mul_assoc,uu',mul_one]

end CStar

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [CompactSpace X] [DecidableEq ι] [DecidableEq κ] in
theorem ofIndex_equivalent_of_reindex {P : C(X, Matrix ι ι ℂ)} {Q : C(X, Matrix κ κ ℂ)}
    {hi hh hi' hh'} (e : ι ≃ κ) (h : ∀ x, Q x = reindex e e (P x)) :
    Equivalent (ofIndex P hi hh) (ofIndex Q hi' hh') := by
  refine ofIndex_equivalent ⟨fun x => (P x).submatrix e.symm id,
    P.continuous.matrix_submatrix _ _⟩ fun x => ?_
  change ((P x).submatrix e.symm id)ᴴ * (P x).submatrix e.symm id = P x ∧
    (P x).submatrix e.symm id * ((P x).submatrix e.symm id)ᴴ = Q x
  rw [conjTranspose_submatrix,hh,submatrix_mul_equiv,hi]
  refine ⟨rfl,?_⟩
  rw [h x,reindex_apply,← submatrix_mul _ _ _ _ _ Function.bijective_id,hi]

theorem ofIndex_equivalent_of_homotopy (H : C(I × X, Matrix ι ι ℂ)) {P Q : C(X, Matrix ι ι ℂ)}
    {hi hh hi' hh'} (idem : ∀ z, H z * H z = H z) (herm : ∀ z, (H z)ᴴ = H z)
    (h0 : ∀ x, H (0,x) = P x) (h1 : ∀ x, H (1,x) = Q x) :
    Equivalent (ofIndex P hi hh) (ofIndex Q hi' hh') := by
  let γ : C(I, C(X, Matrix ι ι ℂ)) := H.curry
  have proj : ∀ t, IsStarProjection (γ t) := fun t =>
    ⟨ContinuousMap.ext fun x => idem (t,x),ContinuousMap.ext fun x => herm (t,x)⟩
  let B : I → Bundle X := fun t =>
    ofIndex (γ t) (fun x => idem (t,x)) (fun x => herm (t,x))
  have loc : IsLocallyConstant fun t => (Quotient.mk _ (B t) : Classes X) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
    have near : ∀ᶠ s in 𝓝 t, ‖γ s - γ t‖ < 1 := by
      have c : Continuous fun s => ‖γ s - γ t‖ := (γ.continuous.sub continuous_const).norm
      refine c.continuousAt.eventually_lt_const ?_
      change ‖γ t - γ t‖ < 1
      rw [sub_self,norm_zero]
      exact one_pos
    refine near.mono fun s hs => Quotient.sound ?_
    obtain ⟨v,v1,v2⟩ := exists_partialIsometry_of_norm_sub_lt_one (proj s) (proj t) hs
    exact ofIndex_equivalent v fun x =>
      ⟨DFunLike.congr_fun v1 x,DFunLike.congr_fun v2 x⟩
  have e : Equivalent (B 0) (B 1) := Quotient.exact (loc.apply_eq_of_preconnectedSpace 0 1)
  have first : Equivalent (ofIndex P hi hh) (B 0) :=
    ofIndex_equivalent_of_reindex (Equiv.refl ι) fun x => h0 x
  have last : Equivalent (B 1) (ofIndex Q hi' hh') :=
    ofIndex_equivalent_of_reindex (Equiv.refl ι) fun x => (h1 x).symm
  exact first.trans (e.trans last)

end Novikov.Serre.VectorK
