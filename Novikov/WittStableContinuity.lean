module

public import Novikov.WittStable
public import Novikov.WittIsometryContinuity

@[expose] public section

noncomputable section

open Matrix Bost.KK.RealCStar Filter
open scoped Matrix Matrix.Norms.Operator Topology

namespace Novikov

section Ring

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

omit [NormedAlgebra ℝ D] in
theorem close_idempotents_projective_equiv {p q : D} (hp : p*p=p) (hq : q*q=q) (hn : ‖p-q‖ < 1) :
    ∃ u v : D, q*u*p=u ∧ p*v*q=v ∧ v*u=p ∧ u*v=q := by
  let w := q*p + (1-q)*(1-p)
  let z := p*q + (1-p)*(1-q)
  let d := (p-q)*(p-q)
  have hd : ‖d‖ < 1 := by apply (norm_mul_le _ _).trans_lt; nlinarith [norm_nonneg (p-q)]
  have hpl (a : D) : p*(p*a)=p*a := by rw [← mul_assoc,hp]
  have hql (a : D) : q*(q*a)=q*a := by rw [← mul_assoc,hq]
  have hwz : w*z=1-d := by dsimp [w,z,d]; noncomm_ring; simp only [hpl,hp,hq]; abel
  have hzw : z*w=1-d := by dsimp [w,z,d]; noncomm_ring; simp only [hql,hp,hq]; abel
  have hwp : w*p=q*w := by dsimp [w]; noncomm_ring; simp only [hql,hp,hq]; abel
  have hu : IsUnit (1-d) := isUnit_one_sub_of_norm_lt_one hd
  let b := z*Ring.inverse (1-d)
  have hwb : w*b=1 := by dsimp [b]; rw [← mul_assoc,hwz,Ring.mul_inverse_cancel _ hu]
  have hbw : b*w=1 := by
    have h : Commute w (1-d) := by rw [← hwz]; exact (Commute.refl w).mul_right (hwz.trans hzw.symm)
    have hh := commute_inverse_of_unit h hu
    dsimp [b]
    rw [mul_assoc, hh.symm.eq, ← mul_assoc, hzw, Ring.mul_inverse_cancel _ hu]
  have hpb : p*b=b*q := by
    calc
      p*b = b*w*p*b := by rw [hbw,one_mul]
      _ = b*(w*p)*b := by simp only [mul_assoc]
      _ = b*(q*w)*b := by rw [hwp]
      _ = b*q*(w*b) := by simp only [mul_assoc]
      _ = b*q := by rw [hwb,mul_one]
  refine ⟨w*p,p*b,?_ ,?_ ,?_ ,?_⟩
  · rw [← mul_assoc,← hwp,mul_assoc,hp,mul_assoc,hp]
  · rw [← mul_assoc,hp,mul_assoc,← hpb,← mul_assoc,hp]
  · calc
      p*b*(w*p) = p*(b*w)*p := by simp only [mul_assoc]
      _ = p := by rw [hbw,mul_one,hp]
  · calc
      w*p*(p*b) = w*p*b := by rw [mul_assoc,← mul_assoc p p b,hp,← mul_assoc]
      _ = q := by rw [hwp,mul_assoc,hwb,mul_one]

end Ring

namespace HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] {ι κ : Type*} [Fintype ι] [Fintype κ]

def hyperbolicOfProjectiveEquiv (p : Matrix ι ι R) (q : Matrix κ κ R) (hp : p*p=p) (hq : q*q=q)
    (u : Matrix κ ι R) (v : Matrix ι κ R) (hu : q*u*p=u) (hv : p*v*q=v)
    (hvu : v*u=p) (huv : u*v=q) : (hyperbolic p hp).Isometry (hyperbolic q hq) where
  forward := fromBlocks u 0 0 vᴴ
  backward := fromBlocks v 0 0 uᴴ
  forward_corner := by
    simp [hyperbolic,fromBlocks_multiply,hu,← conjTranspose_mul]
    rw [← Matrix.mul_assoc,hv]
  backward_corner := by
    simp [hyperbolic,fromBlocks_multiply,hv,← conjTranspose_mul]
    rw [← Matrix.mul_assoc,hu]
  backward_forward := by simp [hyperbolic,fromBlocks_multiply,hvu,← conjTranspose_mul]
  forward_backward := by simp [hyperbolic,fromBlocks_multiply,huv,← conjTranspose_mul]
  preserves_gram := by
    have hvq : v*q=v := by rw [← huv,← Matrix.mul_assoc,hvu]; calc
      p*v = p*(p*v*q) := by rw [hv]
      _ = p*v*q := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp]
      _ = v := hv
    have hqv : v*q*u=p := by rw [hvq,hvu]
    have hqu : uᴴ*qᴴ*vᴴ=pᴴ := by rw [← Matrix.conjTranspose_mul,← Matrix.conjTranspose_mul,← Matrix.mul_assoc,hqv]
    simp [hyperbolic,fromBlocks_multiply,fromBlocks_conjTranspose,hqv,hqu]

theorem map_projectionForm {T : Type*} [Ring T] [StarRing T] [DecidableEq ι]
    (f : R →⋆ₙ+* T) (h1 : f 1 = 1) (p J : Matrix ι ι R)
    (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p) :
    (projectionForm p J hp hJ hJJ hpJ).map f = projectionForm (p.map f) (J.map f)
      (by simpa only [Matrix.map_mul] using congrArg (fun M => M.map f) hp)
      (by simpa only [map_conjTranspose] using congrArg (fun M => M.map f) hJ)
      (by simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero f) h1] using congrArg (fun M => M.map f) hJJ)
      (by simpa only [Matrix.map_mul,map_conjTranspose] using congrArg (fun M => M.map f) hpJ) := by
  apply HermitianFormData.ext' <;> simp only [HermitianFormData.map,projectionForm,Matrix.map_mul]

theorem projectionForm_sum [DecidableEq ι] [DecidableEq κ]
    (p J : Matrix ι ι R) (q K : Matrix κ κ R)
    (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p)
    (hq : q*q=q) (hK : Kᴴ=K) (hKK : K*K=1) (hqK : qᴴ*K=K*q) :
    projectionForm (fromBlocks p 0 0 q) (fromBlocks J 0 0 K)
      (by simp [fromBlocks_multiply,hp,hq]) (by simp [fromBlocks_conjTranspose,hJ,hK])
      (by simp [fromBlocks_multiply,hJJ,hKK])
      (by simp [fromBlocks_conjTranspose,fromBlocks_multiply,hpJ,hqK]) =
      (projectionForm p J hp hJ hJJ hpJ).orthogonalSum (projectionForm q K hq hK hKK hqK) := by
  apply HermitianFormData.ext' <;> simp [projectionForm,orthogonalSum,fromBlocks_multiply]

theorem projectionForm_zero [DecidableEq ι] (J : Matrix ι ι R) (hJ : Jᴴ=J) (hJJ : J*J=1) :
    projectionForm 0 J (Matrix.zero_mul _) hJ hJJ (by simp) = zeroForm ι := by
  apply HermitianFormData.ext' <;> simp [projectionForm,zeroForm]

theorem isometry_relative_adjoint [DecidableEq ι] {p q J : Matrix ι ι R} (hp : p*p=p) (hq : q*q=q)
    (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p) (hqJ : qᴴ*J=J*q)
    (h : (projectionForm p J hp hJ hJJ hpJ).Isometry (projectionForm q J hq hJ hJJ hqJ)) :
    J * h.forwardᴴ * J = h.backward := by
  have hgram0 : h.forwardᴴ * (J*q) * h.forward = J*p := h.preserves_gram
  have hf : q*h.forward=h.forward := h.projection_forward
  have hb : p*h.backward=h.backward := h.projection_backward
  have hgram : h.forwardᴴ*J*h.forward=J*p := by
    simpa only [Matrix.mul_assoc,hf] using hgram0
  have hg : (J*h.forwardᴴ*J)*h.forward=p := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc h.forwardᴴ J h.forward,hgram,← Matrix.mul_assoc J J p,hJJ,Matrix.one_mul]
  have hq' : (J*h.forwardᴴ*J)*q=J*h.forwardᴴ*J := by
    rw [Matrix.mul_assoc,← hqJ,← Matrix.mul_assoc (J*h.forwardᴴ) qᴴ J,
      Matrix.mul_assoc J h.forwardᴴ qᴴ,← Matrix.conjTranspose_mul,hf]
  calc
    J*h.forwardᴴ*J = (J*h.forwardᴴ*J)*q := hq'.symm
    _ = (J*h.forwardᴴ*J)*(h.forward*h.backward) := by rw [show h.forward*h.backward=q from h.forward_backward]
    _ = p*h.backward := by rw [← Matrix.mul_assoc,hg]
    _ = h.backward := hb

section CommonAmbient

variable [Algebra ℝ R] [StarModule ℝ R] [DecidableEq ι] [DecidableEq κ]

def commonPairing : Matrix ((ι ⊕ ι) ⊕ (κ ⊕ κ)) ((ι ⊕ ι) ⊕ (κ ⊕ κ)) R :=
  fromBlocks freeHyperbolicPairing 0 0 freeHyperbolicPairing

omit [Fintype ι] [Fintype κ] [Algebra ℝ R] [StarModule ℝ R] in
theorem commonPairing_selfAdjoint : (commonPairing (R:=R) (ι:=ι) (κ:=κ))ᴴ = commonPairing := by
  simp [commonPairing,fromBlocks_conjTranspose]

omit [StarRing R] [Algebra ℝ R] [StarModule ℝ R] in
theorem commonPairing_sq : commonPairing (R:=R) (ι:=ι) (κ:=κ) * commonPairing = 1 := by
  simp [commonPairing,fromBlocks_multiply]

theorem exists_common_projection (a : HermitianFormData R ι) (b : HermitianFormData R κ) :
    ∃ (p q : Matrix ((ι ⊕ ι) ⊕ (κ ⊕ κ)) ((ι ⊕ ι) ⊕ (κ ⊕ κ)) R)
      (hp : p*p=p) (hq : q*q=q)
      (hpJ : pᴴ*commonPairing=commonPairing*p) (hqJ : qᴴ*commonPairing=commonPairing*q),
      Nonempty (a.Isometry (projectionForm p commonPairing hp commonPairing_selfAdjoint commonPairing_sq hpJ)) ∧
      Nonempty (b.Isometry (projectionForm q commonPairing hq commonPairing_selfAdjoint commonPairing_sq hqJ)) := by
  obtain ⟨p,hp,hpJ,⟨ha⟩⟩ := a.exists_freeProjection
  obtain ⟨q,hq,hqJ,⟨hb⟩⟩ := b.exists_freeProjection
  let P : Matrix ((ι ⊕ ι) ⊕ (κ ⊕ κ)) ((ι ⊕ ι) ⊕ (κ ⊕ κ)) R := fromBlocks p 0 0 0
  let Q : Matrix ((ι ⊕ ι) ⊕ (κ ⊕ κ)) ((ι ⊕ ι) ⊕ (κ ⊕ κ)) R := fromBlocks 0 0 0 q
  have hP : P*P=P := by simp [P,fromBlocks_multiply,hp]
  have hQ : Q*Q=Q := by simp [Q,fromBlocks_multiply,hq]
  have hPJ : Pᴴ*commonPairing=commonPairing*P := by simp [P,commonPairing,fromBlocks_conjTranspose,fromBlocks_multiply,hpJ]
  have hQJ : Qᴴ*commonPairing=commonPairing*Q := by simp [Q,commonPairing,fromBlocks_conjTranspose,fromBlocks_multiply,hqJ]
  refine ⟨P,Q,hP,hQ,hPJ,hQJ,⟨?_⟩,⟨?_⟩⟩
  · have he : projectionForm P commonPairing hP commonPairing_selfAdjoint commonPairing_sq hPJ =
        (projectionForm p freeHyperbolicPairing hp freeHyperbolicPairing_star freeHyperbolicPairing_sq hpJ).orthogonalSum
          (zeroForm (κ ⊕ κ)) := by
      unfold P commonPairing
      rw [projectionForm_sum,projectionForm_zero] <;> simp
    rw [he]
    exact ha.trans (sumZero _ _).symm
  · have he : projectionForm Q commonPairing hQ commonPairing_selfAdjoint commonPairing_sq hQJ =
        (zeroForm (ι ⊕ ι)).orthogonalSum
          (projectionForm q freeHyperbolicPairing hq freeHyperbolicPairing_star freeHyperbolicPairing_sq hqJ) := by
      unfold Q commonPairing
      rw [projectionForm_sum,projectionForm_zero] <;> simp
    rw [he]
    exact hb.trans ((sumZero _ _).symm.trans (sumComm _ _))

end CommonAmbient

end HermitianFormData

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [ContinuousStar R]
  {I ι : Type*} [Nonempty I] [Fintype ι] [DecidableEq ι]
  (S : I → StarSubalgebra ℝ R) (hD : Directed (· ≤ ·) S)
  (hDense : Dense (⋃ i, (S i : Set R))) (hClosed : ∀ i, IsClosed (S i : Set R))

include hD hDense hClosed in
omit [ContinuousStar R] in
theorem exists_stage_idempotent_approx (p : Matrix ι ι R) (hp : p*p=p) :
    ∃ (i : I) (q : Matrix ι ι R), (∀ j k, q j k ∈ S i) ∧ q*q=q ∧ ‖p-q‖<1 := by
  have hfix : ContinuousAt idemFix p := continuousAt_idemFix (by simp [hp])
  have hnear : ∀ᶠ a in 𝓝 p, ‖p-idemFix a‖<1 := by
    rw [ContinuousAt,idemFix_of_idem hp] at hfix
    filter_upwards [Metric.tendsto_nhds.mp hfix 1 zero_lt_one] with a ha
    simpa only [dist_comm _ p,dist_eq_norm] using ha
  have herr : ∀ᶠ a in 𝓝 p, 4*‖a-a*a‖<1 := by
    have h : Continuous fun a : Matrix ι ι R => 4*‖a-a*a‖ := by fun_prop
    have ht := h.continuousAt (x:=p)
    rw [ContinuousAt,hp,sub_self,norm_zero,mul_zero] at ht
    exact ht (Iio_mem_nhds zero_lt_one)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hnear.and herr)
  obtain ⟨i,a,hai,ha⟩ := exists_stage_matrix_approx S hD hDense p ε hε
  obtain ⟨hn,he⟩ := hball (by simpa only [Metric.mem_ball,dist_comm _ p,dist_eq_norm] using ha)
  have hq := idemFix_mem (stage_matrix_closed S hClosed i) (show a ∈ (S i).toSubring.matrix from hai)
  exact ⟨i,idemFix a,hq,idemFix_mul_self he,hn⟩

include hD hDense hClosed in
omit [ContinuousStar R] in
theorem exists_stage_hyperbolic_approx (H : HyperbolicWitness R) :
    ∃ (i : I) (K : HyperbolicWitness R), (∀ j k, K.projection j k ∈ S i) ∧ Nonempty (H.data.Isometry K.data) := by
  obtain ⟨i,q,hqm,hq,hn⟩ := exists_stage_idempotent_approx S hD hDense hClosed H.projection H.projection_sq
  obtain ⟨u,v,hu,hv,hvu,huv⟩ := close_idempotents_projective_equiv H.projection_sq hq hn
  exact ⟨i,⟨H.size,q,hq⟩,hqm,⟨HermitianFormData.hyperbolicOfProjectiveEquiv H.projection q H.projection_sq hq u v hu hv hvu huv⟩⟩

include hD hDense hClosed in
theorem exists_stage_form_isometry {κ : Type*} [Fintype κ] [DecidableEq κ]
    (i : I) (a : HermitianFormData (S i) ι) (b : HermitianFormData (S i) κ)
    (h : (a.map (stageInclusion S i)).Isometry (b.map (stageInclusion S i))) :
    ∃ (j : I) (hij : S i ≤ S j), Nonempty ((a.map (stageTransition S hij)).Isometry (b.map (stageTransition S hij))) := by
  obtain ⟨P,Q,hP,hQ,hPJ,hQJ,⟨ha⟩,⟨hb⟩⟩ := HermitianFormData.exists_common_projection a b
  let η := ((ι ⊕ ι) ⊕ (κ ⊕ κ))
  let J : Matrix η η (S i) := HermitianFormData.commonPairing
  have hJ : Jᴴ=J := HermitianFormData.commonPairing_selfAdjoint
  have hJJ : J*J=1 := HermitianFormData.commonPairing_sq
  change Pᴴ*J=J*P at hPJ
  change Qᴴ*J=J*Q at hQJ
  let f := stageInclusion S i
  let p := P.map f
  let q := Q.map f
  let j0 := J.map f
  have hp : p*p=p := by simpa only [p,Matrix.map_mul] using congrArg (fun M => M.map f) hP
  have hq : q*q=q := by simpa only [q,Matrix.map_mul] using congrArg (fun M => M.map f) hQ
  have hj0 : j0ᴴ=j0 := by simpa only [j0,HermitianFormData.map_conjTranspose] using congrArg (fun M => M.map f) hJ
  have hjj0 : j0*j0=1 := by simpa only [j0,Matrix.map_mul,Matrix.map_one _ (map_zero f) (show f 1=1 from rfl)] using congrArg (fun M => M.map f) hJJ
  have hpj0 : pᴴ*j0=j0*p := by simpa only [p,j0,Matrix.map_mul,HermitianFormData.map_conjTranspose] using congrArg (fun M => M.map f) hPJ
  have hqj0 : qᴴ*j0=j0*q := by simpa only [q,j0,Matrix.map_mul,HermitianFormData.map_conjTranspose] using congrArg (fun M => M.map f) hQJ
  have haMap := ha.map f
  rw [HermitianFormData.map_projectionForm f rfl P J hP hJ hJJ hPJ] at haMap
  have hbMap := hb.map f
  rw [HermitianFormData.map_projectionForm f rfl Q J hQ hJ hJJ hQJ] at hbMap
  let iso := (haMap.symm.trans h).trans hbMap
  have hr : relativeAdjoint j0 iso.forward = iso.backward := HermitianFormData.isometry_relative_adjoint hp hq hj0 hjj0 hpj0 hqj0 iso
  have hw₁ : relativeAdjoint j0 iso.forward * iso.forward=p := by rw [hr]; exact iso.backward_forward
  have hw₂ : iso.forward * relativeAdjoint j0 iso.forward=q := by rw [hr]; exact iso.forward_backward
  obtain ⟨j,u,v,hij,hum,hvm,hu,hv,hvu,huv,huJ⟩ := exists_stage_projection_isometry S hD hDense hClosed i
    p q j0 iso.forward (fun a b => (P a b).property) (fun a b => (Q a b).property) (fun a b => (J a b).property)
      hp hq hj0 hjj0 hpj0 hqj0 iso.forward_corner hw₁ hw₂
  let g := stageTransition S hij
  let Pj := P.map g
  let Qj := Q.map g
  let Jj := J.map g
  have hPj : Pj*Pj=Pj := by simpa only [Pj,Matrix.map_mul] using congrArg (fun M => M.map g) hP
  have hQj : Qj*Qj=Qj := by simpa only [Qj,Matrix.map_mul] using congrArg (fun M => M.map g) hQ
  have hJj : Jjᴴ=Jj := by simpa only [Jj,HermitianFormData.map_conjTranspose] using congrArg (fun M => M.map g) hJ
  have hJJj : Jj*Jj=1 := by simpa only [Jj,Matrix.map_mul,Matrix.map_one _ (map_zero g) (show g 1=1 from rfl)] using congrArg (fun M => M.map g) hJJ
  have hPJj : Pjᴴ*Jj=Jj*Pj := by simpa only [Pj,Jj,Matrix.map_mul,HermitianFormData.map_conjTranspose] using congrArg (fun M => M.map g) hPJ
  have hQJj : Qjᴴ*Jj=Jj*Qj := by simpa only [Qj,Jj,Matrix.map_mul,HermitianFormData.map_conjTranspose] using congrArg (fun M => M.map g) hQJ
  let U : Matrix η η (S j) := fun a b => ⟨u a b,hum a b⟩
  let V : Matrix η η (S j) := fun a b => ⟨v a b,hvm a b⟩
  let e := stageInclusion S j
  have hmapP : Pj.map e=p := rfl
  have hmapQ : Qj.map e=q := rfl
  have hmapJ : Jj.map e=j0 := rfl
  have hmapU : U.map e=u := rfl
  have hmapV : V.map e=v := rfl
  have hinj : Function.Injective (fun M : Matrix η η (S j) => M.map e) := by
    intro r s hrs
    apply Matrix.ext
    intro a b
    exact Subtype.ext (congrArg (fun (M : Matrix η η R) => M a b) hrs)
  have hU : Qj*U*Pj=U := hinj (by change (Qj*U*Pj).map e=U.map e; simpa only [Matrix.map_mul,hmapQ,hmapU,hmapP] using hu)
  have hV : Pj*V*Qj=V := hinj (by change (Pj*V*Qj).map e=V.map e; simpa only [Matrix.map_mul,hmapP,hmapV,hmapQ] using hv)
  have hVU : V*U=Pj := hinj (by change (V*U).map e=Pj.map e; simpa only [Matrix.map_mul,hmapP,hmapV,hmapU] using hvu)
  have hUV : U*V=Qj := hinj (by change (U*V).map e=Qj.map e; simpa only [Matrix.map_mul,hmapQ,hmapU,hmapV] using huv)
  have hUJ : Uᴴ*Jj=Jj*V := hinj (by change (Uᴴ*Jj).map e=(Jj*V).map e; simpa only [Matrix.map_mul,HermitianFormData.map_conjTranspose,hmapU,hmapJ,hmapV] using huJ)
  have isoJ : (HermitianFormData.projectionForm Pj Jj hPj hJj hJJj hPJj).Isometry
      (HermitianFormData.projectionForm Qj Jj hQj hJj hJJj hQJj) := by
    refine ⟨U,V,hU,hV,hVU,hUV,?_⟩
    change Uᴴ*(Jj*Qj)*U=Jj*Pj
    have hQU : Qj*U=U := by rw [← hUV,mul_assoc,hVU]; calc
      U*Pj=Qj*U*Pj*Pj := by rw [hU]
      _=U := by rw [Matrix.mul_assoc,hPj,hU]
    calc
      Uᴴ*(Jj*Qj)*U=(Uᴴ*Jj)*(Qj*U) := by simp only [Matrix.mul_assoc]
      _=Jj*Pj := by rw [hQU,hUJ,Matrix.mul_assoc,hVU]
  have haJ := ha.map g
  rw [HermitianFormData.map_projectionForm g rfl P J hP hJ hJJ hPJ] at haJ
  have hbJ := hb.map g
  rw [HermitianFormData.map_projectionForm g rfl Q J hQ hJ hJJ hQJ] at hbJ
  exact ⟨j,hij,⟨(haJ.trans isoJ).trans hbJ.symm⟩⟩

namespace HyperbolicWitness

def stageLift (i : I) (H : HyperbolicWitness R) (hm : ∀ j k, H.projection j k ∈ S i) : HyperbolicWitness (S i) := by
  let p : Matrix (Fin H.size) (Fin H.size) (S i) := fun j k => ⟨H.projection j k,hm j k⟩
  let f := stageInclusion S i
  have hf : p.map f=H.projection := rfl
  have hinj : Function.Injective (fun M : Matrix (Fin H.size) (Fin H.size) (S i) => M.map f) := by
    intro a b h
    apply Matrix.ext
    intro j k
    exact Subtype.ext (congrArg (fun (M : Matrix _ _ R) => M j k) h)
  have hp : p*p=p := hinj (by change (p*p).map f=p.map f; rw [Matrix.map_mul,hf,H.projection_sq])
  exact ⟨H.size,p,hp⟩

omit [CompleteSpace R] [ContinuousStar R] [Nonempty I] in
theorem stageLift_data_map (i : I) (H : HyperbolicWitness R) (hm : ∀ j k, H.projection j k ∈ S i) :
    ((stageLift S i H hm).data).map (stageInclusion S i) = H.data := by
  unfold data
  rw [HermitianFormData.map_hyperbolic]
  have hp : (stageLift S i H hm).projection.map (stageInclusion S i)=H.projection := rfl
  apply HermitianFormData.ext' <;> simp only [HermitianFormData.hyperbolic,hp] <;> rfl

end HyperbolicWitness

omit [CompleteSpace R] [ContinuousStar R] [Nonempty I] in
theorem stageTransition_comp {i j k : I} (hij : S i ≤ S j) (hjk : S j ≤ S k) :
    (stageTransition S hjk).comp (stageTransition S hij) = stageTransition S (hij.trans hjk) := by
  ext a ; rfl

omit [DecidableEq ι] in
theorem HermitianFormData.map_comp_data {A B C : Type*} [Ring A] [Ring B] [Ring C]
    [StarRing A] [StarRing B] [StarRing C] (a : HermitianFormData A ι)
    (f : A →⋆ₙ+* B) (g : B →⋆ₙ+* C) : (a.map f).map g = a.map (g.comp f) := by
  apply HermitianFormData.ext' <;> rfl

include hD hDense hClosed in
theorem Witt.exists_stage_zero_of_map_zero (i : I) (x : Witt (S i)) (hx : Witt.map (stageInclusion S i) x = 0) :
    ∃ (j : I) (hij : S i ≤ S j), Witt.map (stageTransition S hij) x = 0 := by
  obtain ⟨a,ha⟩ := Witt.exists_form x
  have ha0 : Witt.of (a.map (stageInclusion S i)) = 0 := by rw [← Witt.map_of,ha,hx]
  obtain ⟨H,K,⟨iso⟩⟩ := Witt.exists_hyperbolic_stabilization (a.map (stageInclusion S i)) ha0
  obtain ⟨l,P,hPm,⟨hHP⟩⟩ := exists_stage_hyperbolic_approx S hD hDense hClosed H
  obtain ⟨m,Q,hQm,⟨hKQ⟩⟩ := exists_stage_hyperbolic_approx S hD hDense hClosed K
  obtain ⟨j0,hij0,hlj0⟩ := hD i l
  obtain ⟨j,hj0j,hmj⟩ := hD j0 m
  have hij := hij0.trans hj0j
  have hlj := hlj0.trans hj0j
  let Pj := HyperbolicWitness.stageLift S j P (fun a b => hlj (hPm a b))
  let Qj := HyperbolicWitness.stageLift S j Q (fun a b => hmj (hQm a b))
  let aj := a.data.map (stageTransition S hij)
  have hmap : aj.map (stageInclusion S j) = a.data.map (stageInclusion S i) := by
    dsimp [aj]
    rw [HermitianFormData.map_comp_data,stageInclusion_comp]
  have hPj : Pj.data.map (stageInclusion S j)=P.data := HyperbolicWitness.stageLift_data_map S j P _
  have hQj : Qj.data.map (stageInclusion S j)=Q.data := HyperbolicWitness.stageLift_data_map S j Q _
  have hi : ((aj.orthogonalSum Pj.data).map (stageInclusion S j)).Isometry
      (Qj.data.map (stageInclusion S j)) := by
    rw [HermitianFormData.map_orthogonalSum,hmap,hPj,hQj]
    exact (((HermitianFormData.Isometry.refl _).orthogonalSum hHP.symm).trans iso).trans hKQ
  obtain ⟨k,hjk,⟨hstage⟩⟩ := exists_stage_form_isometry S hD hDense hClosed j (aj.orthogonalSum Pj.data) Qj.data hi
  have hzero := Witt.ofData_isometry _ _ hstage
  rw [HermitianFormData.map_orthogonalSum,Witt.ofData_sum,HyperbolicWitness.data,HyperbolicWitness.data,
    HermitianFormData.map_hyperbolic,HermitianFormData.map_hyperbolic,Witt.ofData_hyperbolic,Witt.ofData_hyperbolic,add_zero] at hzero
  refine ⟨k,hij.trans hjk,?_⟩
  rw [← stageTransition_comp S hij hjk, Witt.map_comp (stageTransition S hij) (stageTransition S hjk), AddMonoidHom.comp_apply, ← ha, Witt.map_of, Witt.map_of]
  rw [← Witt.ofData_fin]
  exact hzero

open scoped TensorProduct nonZeroDivisors in
include hD hDense hClosed in
theorem RationalWitt.exists_stage_zero_of_map_zero (i : I) (x : RationalWitt (S i))
    (hx : RationalWitt.map (stageInclusion S i) x = 0) :
    ∃ (j : I) (hij : S i ≤ S j), RationalWitt.map (stageTransition S hij) x = 0 := by
  let : IsLocalization ℤ⁰ ℚ := Rat.isFractionRing
  let mi := TensorProduct.mk ℤ ℚ (Witt (S i)) 1
  have : IsLocalizedModule ℤ⁰ mi := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalizedModule.surj ℤ⁰ mi x
  change s • x = (1 : ℚ) ⊗ₜ[ℤ] a at hs
  have h := congrArg (RationalWitt.map (stageInclusion S i)) hs
  change RationalWitt.map (stageInclusion S i) ((s : ℤ) • x) = _ at h
  rw [map_smul,hx,smul_zero,RationalWitt.map_tmul] at h
  let mt := TensorProduct.mk ℤ ℚ (Witt R) 1
  have : IsLocalizedModule ℤ⁰ mt := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_zero_iff ℤ⁰ (f:=mt)).mp h.symm
  have ht' : Witt.map (stageInclusion S i) ((t : ℤ) • a) = 0 := by rw [map_zsmul]; exact ht
  obtain ⟨j,hij,hj⟩ := Witt.exists_stage_zero_of_map_zero S hD hDense hClosed i ((t : ℤ) • a) ht'
  refine ⟨j,hij,?_⟩
  let mj := TensorProduct.mk ℤ ℚ (Witt (S j)) 1
  have : IsLocalizedModule ℤ⁰ mj := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  apply IsLocalizedModule.smul_injective mj s
  apply IsLocalizedModule.smul_injective mj t
  change (t : ℤ) • ((s : ℤ) • RationalWitt.map (stageTransition S hij) x) = (t : ℤ) • ((s : ℤ) • 0)
  rw [← map_smul,show (s : ℤ) • x = (1 : ℚ) ⊗ₜ[ℤ] a from hs,RationalWitt.map_tmul,← TensorProduct.tmul_smul,smul_zero,smul_zero,← map_zsmul,hj,TensorProduct.tmul_zero]

end Novikov
