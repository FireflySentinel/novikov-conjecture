module

public import Novikov.BottLaurent
public import Novikov.WittHomotopy

@[expose] public section

noncomputable section

open scoped Classical Matrix Topology unitInterval
open Matrix Filter Set Bost.KK.RealCStar

namespace Novikov.BottIndex

section Local

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    [StarRing D] [StarModule ℝ D] [ContinuousStar D]

def localProjectionUnit (p q : D) : D :=
  (q*p+(1-q)*(1-p))*inverseSqrtOneSub ((p-q)*(p-q))

def localProjectionInverse (p q : D) : D :=
  (p*q+(1-p)*(1-q))*inverseSqrtOneSub ((p-q)*(p-q))

theorem localProjectionUnit_spec {p q J : D} (hp : p * p = p) (hq : q * q = q)
    (hpJ : star p * J = J * p) (hqJ : star q * J = J * q)
    (hn : ‖p - q‖ < 1) :
    localProjectionUnit p q * localProjectionInverse p q = 1 ∧
      localProjectionInverse p q * localProjectionUnit p q=1 ∧
      localProjectionUnit p q * p=q*localProjectionUnit p q ∧
      star (localProjectionUnit p q) * J * localProjectionUnit p q=J := by
  let w := q * p + (1 - q) * (1 - p)
  let z := p * q + (1 - p) * (1 - q)
  let d := (p - q) * (p - q)
  have hd : ‖d‖ < 1 := by
    apply (norm_mul_le _ _).trans_lt
    nlinarith [norm_nonneg (p - q)]
  have hpl (a : D) : p * (p * a) = p * a := by rw [← mul_assoc, hp]
  have hql (a : D) : q * (q * a) = q * a := by rw [← mul_assoc, hq]
  have hdp : Commute p d := by
    change p * ((p - q) * (p - q)) = (p - q) * (p - q) * p
    noncomm_ring; simp only [hpl, hql, hp, hq]; abel
  have hdq : Commute q d := by
    change q * ((p - q) * (p - q)) = (p - q) * (p - q) * q
    noncomm_ring; simp only [hpl, hql, hp, hq]; abel
  have hwz : w * z = 1 - d := by
    dsimp [w, z, d]
    noncomm_ring; simp only [hpl,  hp, hq]; abel
  have hzw : z * w = 1 - d := by
    dsimp [w, z, d]
    noncomm_ring; simp only [ hql, hp, hq]; abel
  have hwd : Commute w d :=
    ((hdq.mul_left hdp).add_left (((Commute.one_left d).sub_left hdq).mul_left
      ((Commute.one_left d).sub_left hdp)))
  have hzd : Commute z d :=
    ((hdp.mul_left hdq).add_left (((Commute.one_left d).sub_left hdp).mul_left
      ((Commute.one_left d).sub_left hdq)))
  have hwp : w * p = q * w := by
    dsimp [w]
    noncomm_ring; simp only [ hql, hp, hq]; abel
  have hdJ : star d * J = J * d := by
    have he : star (p - q) * J = J * (p - q) := by simp [star_sub, sub_mul, mul_sub, hpJ, hqJ]
    dsimp [d]
    rw [star_mul, mul_assoc, he, ← mul_assoc, he, mul_assoc]
  have hwJ : star w * J = J * z := by
    dsimp [w, z]
    simp only [star_add, star_mul, star_sub, star_one, add_mul, mul_add]
    rw [mul_assoc, hqJ, ← mul_assoc, hpJ, mul_assoc]
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    simp only [mul_assoc, hqJ]
    simp only [← mul_assoc (star p) J, hpJ, mul_assoc]
  let t := inverseSqrtOneSub d
  have htp : Commute p t := commute_inverseSqrtOneSub hd hdp
  have htw : Commute w t := commute_inverseSqrtOneSub hd hwd
  have htz : Commute z t := commute_inverseSqrtOneSub hd hzd
  have htJ : star t * J = J * t := star_inverseSqrt_intertwines hd hdJ
  have htt : t * t * (1 - d) = 1 := inverseSqrtOneSub_mul_self d hd
  change w*t*(z*t)=1 ∧ z*t*(w*t)=1 ∧ w*t*p=q*(w*t) ∧ star (w*t)*J*(w*t)=J
  refine ⟨?_,?_,?_,?_⟩
  · calc
      w * t * (z * t) = t * w * (t * z) := by rw [htw.eq, htz.eq]
      _ = t * (w * t) * z := by noncomm_ring
      _ = t * (t * w) * z := by rw [htw.eq]
      _ = t * t * (w * z) := by noncomm_ring
      _ = 1 := by rw [hwz, htt]
  · calc
      z * t * (w * t) = t * z * (t * w) := by rw [htz.eq, htw.eq]
      _ = t * (z * t) * w := by noncomm_ring
      _ = t * (t * z) * w := by rw [htz.eq]
      _ = t * t * (z * w) := by noncomm_ring
      _ = 1 := by rw [hzw, htt]
  · rw [mul_assoc, htp.symm.eq, ← mul_assoc, hwp, mul_assoc]
  · calc
      star (w * t) * J * (w * t) = star t * (star w * J) * (w * t) := by rw [star_mul, mul_assoc (star t) (star w) J]
      _ = star t * (J * z) * (w * t) := by rw [hwJ]
      _ = (star t * J) * z * (w * t) := by rw [mul_assoc (star t) J z]
      _ = J * t * z * (w * t) := by rw [htJ]
      _ = J * t * z * (t * w) := by rw [htw.eq]
      _ = J * t * (z * t) * w := by noncomm_ring
      _ = J * t * (t * z) * w := by rw [htz.eq]
      _ = J * (t * t * (z * w)) := by noncomm_ring
      _ = J := by rw [hzw, htt, mul_one]

omit [StarRing D] [StarModule ℝ D] [ContinuousStar D] in
theorem localProjectionUnit_map_eq_one {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    (φ : D →ₐ[ℝ] E) (hφ : Continuous φ) {p q : D} (hp : p*p=p)
    (hn : ‖p-q‖<1) (heq : φ p=φ q) :
    φ (localProjectionUnit p q)=1 := by
  let d := (p-q)*(p-q)
  have hd : ‖d‖<1 := (norm_mul_le _ _).trans_lt (by nlinarith [norm_nonneg (p-q)])
  have hφd : φ d=0 := by simp [d,map_mul,map_sub,heq]
  have hseq (n : ℕ) : φ (sqrtSeq d n)=0 := by
    induction n with
    | zero => simp [sqrtSeq]
    | succ n ih => simp [sqrtSeq,map_smul,map_add,map_mul,hφd,ih]
  have hlim : φ (sqrtLim d)=0 := by
    have h₁ := hφ.continuousAt.tendsto.comp (tendsto_sqrtSeq hd.le)
    have h₂ : Tendsto (fun n => φ (sqrtSeq d n)) atTop (𝓝 0) := by
      simp only [hseq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h₁ h₂
  have hinv : φ (Ring.inverse (1-d))=1 := by
    have h := congrArg φ (Ring.inverse_mul_cancel (1-d) (isUnit_one_sub_of_norm_lt_one hd))
    rw [map_mul,map_sub,map_one,hφd,sub_zero,mul_one] at h
    exact h
  have hp' : φ p*φ p=φ p := by rw [← map_mul,hp]
  unfold localProjectionUnit inverseSqrtOneSub
  change φ ((q*p+(1-q)*(1-p))*((1-sqrtLim d)*Ring.inverse (1-d)))=1
  rw [map_mul,map_mul,map_sub,map_one,hlim,sub_zero,hinv,mul_one,mul_one,map_add,map_mul,map_mul,
    map_sub,map_sub,map_one,← heq]
  simp [sub_mul,mul_sub,hp']

def projectedUnitary (u p : D) : D := u*p+1-p

omit [NormedAlgebra ℝ D] [CompleteSpace D] [StarRing D] [StarModule ℝ D] [ContinuousStar D] in
theorem projectedUnitary_inverse (u v p : D) (hp : p*p=p) (huv : u*v=1) (hvu : v*u=1)
    (hup : Commute u p) :
    projectedUnitary u p*projectedUnitary v p=1 ∧
      projectedUnitary v p*projectedUnitary u p=1 := by
  have hvp : Commute v p := by
    change v*p=p*v
    calc
      _ = v*p*(u*v) := by rw [huv,mul_one]
      _ = v*(p*u)*v := by noncomm_ring
      _ = v*(u*p)*v := by rw [hup.eq]
      _ = (v*u)*p*v := by noncomm_ring
      _ = _ := by rw [hvu,one_mul]
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have hq : (1-p)*(1-p)=1-p := by simp [sub_mul,mul_sub,hp]
  have hvq : Commute v (1-p) := (Commute.one_right v).sub_right hvp
  have huq : Commute u (1-p) := (Commute.one_right u).sub_right hup
  have h₁ : (u*p)*(v*p)=p := by
    rw [mul_assoc,← mul_assoc p v p,← hvp.eq,mul_assoc v,hp,← mul_assoc,huv,one_mul]
  have h₂ : (v*p)*(u*p)=p := by
    rw [mul_assoc,← mul_assoc p u p,← hup.eq,mul_assoc u,hp,← mul_assoc,hvu,one_mul]
  have h₃ : (u*p)*(1-p)=0 := by rw [mul_assoc,hpq,mul_zero]
  have h₄ : (v*p)*(1-p)=0 := by rw [mul_assoc,hpq,mul_zero]
  have h₅ : (1-p)*(u*p)=0 := by rw [← mul_assoc,← huq.eq,mul_assoc,hqp,mul_zero]
  have h₆ : (1-p)*(v*p)=0 := by rw [← mul_assoc,← hvq.eq,mul_assoc,hqp,mul_zero]
  unfold projectedUnitary
  rw [add_sub_assoc,add_sub_assoc]
  constructor <;> simp only [mul_add,add_mul,h₁,h₂,h₃,h₄,h₅,h₆,hq,add_zero,zero_add,add_sub_cancel]

omit [NormedAlgebra ℝ D] [CompleteSpace D] [StarModule ℝ D] [ContinuousStar D] in
theorem projectedUnitary_orthogonal (u v p J : D) (_hp : p*p=p)
    (_hJ : star J=J) (_hJJ : J*J=1) (hpJ : star p*J=J*p)
    (huv : u*v=1) (hvu : v*u=1) (hup : Commute u p) (huJ : star u*J*u=J) :
    star (projectedUnitary u p)*J=J*projectedUnitary v p := by
  have h₁ : star u*J=J*v := by
    calc
      _ = star u*J*(u*v) := by rw [huv,mul_one]
      _ = (star u*J*u)*v := by noncomm_ring
      _ = _ := by rw [huJ]
  have hvp : v*p=p*v := by
    calc
      _ = v*p*(u*v) := by rw [huv,mul_one]
      _ = v*(p*u)*v := by noncomm_ring
      _ = v*(u*p)*v := by rw [hup.eq]
      _ = (v*u)*p*v := by noncomm_ring
      _ = _ := by rw [hvu,one_mul]
  unfold projectedUnitary
  rw [star_sub,star_add,star_one,star_mul,sub_mul,add_mul,mul_assoc,h₁,← mul_assoc,hpJ,mul_assoc,
    ← hvp,mul_sub,mul_add,mul_one]
  simp only [one_mul]

omit [StarRing D] [StarModule ℝ D] [ContinuousStar D] in
theorem localProjectionUnit_commute {p q E : D} (hp : Commute E p) (hq : Commute E q)
    (hn : ‖p-q‖<1) : Commute E (localProjectionUnit p q) := by
  have hd : Commute E ((p-q)*(p-q)) := (hp.sub_right hq).mul_right (hp.sub_right hq)
  have hn' : ‖(p-q)*(p-q)‖<1 := (norm_mul_le _ _).trans_lt (by nlinarith [norm_nonneg (p-q)])
  unfold localProjectionUnit
  exact ((hq.mul_right hp).add_right
    (((Commute.one_right E).sub_right hq).mul_right ((Commute.one_right E).sub_right hp))).mul_right
      (commute_inverseSqrtOneSub hn' hd)

end Local

section Transport

variable {Z D : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [StarRing D] [StarModule ℝ D] [ContinuousStar D]

private theorem uniform_subdivision (U : Set (I × I × Z)) (hU : IsOpen U)
    (hdiag : ∀ t : I, ∀ z : Z, (t,t,z) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s t : I, ∀ z : Z, |(s : ℝ) - t| < ε → (s,t,z) ∈ U := by
  let d (p : I × I × Z) := |(p.1 : ℝ) - (p.2.1 : ℝ)|
  have hd : Continuous d := (continuous_fst.subtype_val.sub continuous_snd.fst.subtype_val).abs
  by_cases hne : Uᶜ.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hU.isClosed_compl.isCompact.exists_isMinOn hne hd.continuousOn
    refine ⟨d p,abs_pos.mpr ?_,fun s t z hst => ?_⟩
    · intro hzero
      have he : p.1 = p.2.1 := Subtype.ext (sub_eq_zero.mp hzero)
      rcases p with ⟨s,t,z⟩
      change s = t at he
      subst s
      exact hp (hdiag t z)
    · by_contra h
      exact (not_lt_of_ge (hmin (show (s,t,z) ∈ Uᶜ from h))) hst
  · exact ⟨1,one_pos,fun s t z _ => by by_contra h; exact hne ⟨(s,t,z),h⟩⟩

def stepTime (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) (t : I) : I :=
  ⟨min (t : ℝ) ((k : ℝ) * δ), le_min t.property.1 (mul_nonneg (Nat.cast_nonneg _) hδ),
    (min_le_left _ _).trans t.property.2⟩

theorem continuous_stepTime (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) : Continuous (stepTime δ hδ k) :=
  (continuous_subtype_val.min continuous_const).subtype_mk _

@[simp] theorem stepTime_index_zero (δ : ℝ) (hδ : 0 ≤ δ) (t : I) : stepTime δ hδ 0 t = 0 := by
  apply Subtype.ext
  simp [stepTime, min_eq_right t.property.1]

@[simp] theorem stepTime_zero (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) : stepTime δ hδ k 0 = 0 := by
  exact Subtype.ext (min_eq_left (mul_nonneg (Nat.cast_nonneg _) hδ))

theorem stepTime_dist (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) (t : I) :
    |(stepTime δ hδ k t : ℝ) - (stepTime δ hδ (k + 1) t : ℝ)| ≤ δ := by
  change |min (t : ℝ) ((k : ℝ) * δ) - min (t : ℝ) (((k + 1 : ℕ) : ℝ) * δ)| ≤ δ
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have h : (k : ℝ) * δ ≤ (k : ℝ) * δ + δ := le_add_of_nonneg_right hδ
  rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min_left _ h))]
  rcases le_total (t : ℝ) ((k : ℝ) * δ) with he | he
  · rw [min_eq_left he, min_eq_left (he.trans h)]
    linarith
  · rw [min_eq_right he]
    linarith [min_le_right (t : ℝ) ((k : ℝ) * δ + δ)]

theorem stepTime_eq_of_one_le (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) (h : 1 ≤ (n : ℝ) * δ) (t : I) :
    stepTime δ hδ n t = t := Subtype.ext (min_eq_left (t.property.2.trans h))


theorem exists_hermitian_projection_transport_commuting (f : C(I × Z,D))
    (hf : ∀ w, f w*f w=f w) (J : D) (hfJ : ∀ w, star (f w)*J=J*f w)
    (E : D) (hE : ∀ w, Commute E (f w)) :
    ∃ U V : C(I × Z,D),
      (∀ w, U w*V w=1 ∧ V w*U w=1) ∧
      (∀ w, U w*f (0,w.2)=f w*U w) ∧
      (∀ w, star (U w)*J*U w=J) ∧
      (∀ z, U (0,z)=1) ∧
      (∀ z, (∀ t : I, f (t,z)=f (0,z)) → ∀ t : I, U (t,z)=1) ∧
      (∀ w, Commute E (U w)) := by
  let C (w : I × I × Z) := ‖f (w.1,w.2.2)-f (w.2.1,w.2.2)‖
  have hC : Continuous C :=
    ((f.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).sub
      (f.continuous.comp (continuous_snd.fst.prodMk continuous_snd.snd))).norm
  let S : Set (I × I × Z) := {w | C w < 1/2}
  have hS : IsOpen S := isOpen_lt hC continuous_const
  have hDiag (t : I) (z : Z) : (t,t,z) ∈ S := by simp [S,C]
  obtain ⟨ε,hε,hstep⟩ := uniform_subdivision S hS hDiag
  let δ := ε/2
  have hδ : 0 < δ := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have hn' : 1 ≤ (n:ℝ)*δ := le_of_lt ((div_lt_iff₀ hδ).mp hn)
  let τ := stepTime δ hδ.le
  let p (k : ℕ) : C(I × Z,D) := f.comp
    ⟨fun w => (τ k w.1,w.2),((continuous_stepTime δ hδ.le k).comp continuous_fst).prodMk continuous_snd⟩
  let jc : C(I × Z,D) := ContinuousMap.const _ J
  let ec : C(I × Z,D) := ContinuousMap.const _ E
  have hpE (k : ℕ) : Commute ec (p k) := by
    apply ContinuousMap.ext
    intro w
    exact hE _
  have hp (k : ℕ) : p k*p k=p k := by ext w; exact hf _
  have hpJ (k : ℕ) : star (p k)*jc=jc*p k := by ext w; exact hfJ _
  have hclose (k : ℕ) : ‖p k-p (k+1)‖<1 := by
    have h : ‖p k-p (k+1)‖ ≤ 1/2 := (ContinuousMap.norm_le _ (by norm_num)).2 fun w => by
      exact (hstep (τ k w.1) (τ (k+1) w.1) w.2
        ((stepTime_dist δ hδ.le k w.1).trans_lt (half_lt_self hε))).le
    linarith
  let : ContinuousStar C(I × Z,D) := ⟨by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_star.comp continuous_eval⟩
  let U (k : ℕ) : C(I × Z,D) := localProjectionUnit (p k) (p (k+1))
  let V (k : ℕ) : C(I × Z,D) := localProjectionInverse (p k) (p (k+1))
  have hUV (k : ℕ) : U k*V k=1 ∧ V k*U k=1 ∧ U k*p k=p (k+1)*U k ∧
      star (U k)*jc*U k=jc :=
    localProjectionUnit_spec (hp k) (hp (k+1)) (hpJ k) (hpJ (k+1)) (hclose k)
  let F : ℕ → C(I × Z,D) := Nat.rec 1 (fun k F => U k*F)
  let G : ℕ → C(I × Z,D) := Nat.rec 1 (fun k G => G*V k)
  have hFG (k : ℕ) : F k*G k=1 ∧ G k*F k=1 := by
    induction k with
    | zero => exact ⟨one_mul _,one_mul _⟩
    | succ k hk =>
      have hs := hUV k
      constructor
      · change U k*F k*(G k*V k)=1
        calc
          _ = U k*(F k*G k)*V k := by noncomm_ring
          _ = 1 := by rw [hk.1,mul_one,hs.1]
      · change G k*V k*(U k*F k)=1
        calc
          _ = G k*(V k*U k)*F k := by noncomm_ring
          _ = 1 := by rw [hs.2.1,mul_one,hk.2]
  have hF (k : ℕ) : F k*p 0=p k*F k := by
    induction k with
    | zero => change 1*p 0=p 0*1; simp
    | succ k hk =>
      change U k*F k*p 0=p (k+1)*(U k*F k)
      rw [mul_assoc,hk,← mul_assoc,(hUV k).2.2.1,mul_assoc]
  have hFJ (k : ℕ) : star (F k)*jc*F k=jc := by
    induction k with
    | zero => change star (1:C(I × Z,D))*jc*1=jc; simp
    | succ k hk =>
      change star (U k*F k)*jc*(U k*F k)=jc
      rw [star_mul]
      calc
        _ = star (F k)*(star (U k)*jc*U k)*F k := by noncomm_ring
        _ = jc := by rw [(hUV k).2.2.2,hk]
  have hconst (z : Z) (t : I) (hh : ∀ k : ℕ, f (τ k t,z)=f (0,z)) (k : ℕ) :
      F k (t,z)=1 := by
    induction k with
    | zero => rfl
    | succ k hk =>
      change U k (t,z)*F k (t,z)=1
      rw [hk,mul_one]
      let ev : C(I × Z,D) →ₐ[ℝ] D :=
        { toFun := fun g => g (t,z)
          map_zero' := rfl
          map_one' := rfl
          map_add' _ _ := rfl
          map_mul' _ _ := rfl
          commutes' _ := rfl }
      exact localProjectionUnit_map_eq_one ev (continuous_eval_const _)
        (hp k) (hclose k) (by change f (τ k t,z)=f (τ (k+1) t,z); rw [hh,hh])
  have hFE (k : ℕ) : Commute ec (F k) := by
    induction k with
    | zero => exact Commute.one_right _
    | succ k hk =>
      exact (localProjectionUnit_commute (hpE k) (hpE (k+1)) (hclose k)).mul_right hk
  refine ⟨F n,G n,?_,?_,?_,?_,?_,?_⟩
  · intro w
    exact ⟨congrArg (fun a : C(I × Z,D) => a w) (hFG n).1,
      congrArg (fun a : C(I × Z,D) => a w) (hFG n).2⟩
  · intro w
    have h := congrArg (fun a : C(I × Z,D) => a w) (hF n)
    change F n w*f (τ 0 w.1,w.2)=f (τ n w.1,w.2)*F n w at h
    dsimp only [τ] at h
    rw [stepTime_index_zero,stepTime_eq_of_one_le δ hδ.le n hn'] at h
    exact h
  · intro w
    exact congrArg (fun a : C(I × Z,D) => a w) (hFJ n)
  · intro z
    exact hconst z 0 (fun k => by dsimp [τ]; rw [stepTime_zero]) n
  · intro z hz t
    exact hconst z t (fun k => hz _) n
  · intro w
    exact congrArg (fun a : C(I × Z,D) => a w) (hFE n).eq

theorem exists_hermitian_projection_transport (f : C(I × Z,D))
    (hf : ∀ w, f w*f w=f w) (J : D) (hfJ : ∀ w, star (f w)*J=J*f w) :
    ∃ U V : C(I × Z,D),
      (∀ w, U w*V w=1 ∧ V w*U w=1) ∧
      (∀ w, U w*f (0,w.2)=f w*U w) ∧
      (∀ w, star (U w)*J*U w=J) ∧
      (∀ z, U (0,z)=1) ∧
      (∀ z, (∀ t : I, f (t,z)=f (0,z)) → ∀ t : I, U (t,z)=1) := by
  obtain ⟨U,V,hUV,hU,hUJ,hU0,hUc,_⟩ :=
    exists_hermitian_projection_transport_commuting f hf J hfJ 1 (fun _ => Commute.one_left _)
  exact ⟨U,V,hUV,hU,hUJ,hU0,hUc⟩

theorem projectedUnitary_path_of_trivial_projection_homotopy (P : D) (hP : P*P=P)
    (J : D) (hJ : star J=J) (hJJ : J*J=1) (hPJ : star P*J=J*P)
    (f : C(I × (I × Z),D)) (hf : ∀ w, f w*f w=f w)
    (hfJ : ∀ w, star (f w)*J=J*f w)
    (hbottom : ∀ s z, f (s,0,z)=P) (htop : ∀ s z, f (s,1,z)=P)
    (hend : ∀ t z, f (1,t,z)=P)
    (U V : C(I × Z,D)) (hUV : ∀ w,U w*V w=1 ∧ V w*U w=1)
    (hU : ∀ w,U w*P=f (0,w)*U w) (hUJ : ∀ w,star (U w)*J*U w=J)
    (hU₀ : ∀ z,U (0,z)=1) :
    ∃ T S : C(I × Z,D),
      (∀ w,T w*S w=1 ∧ S w*T w=1) ∧
      (∀ w,star (T w)*J=J*S w) ∧
      (∀ z,T (0,z)=1) ∧
      (∀ z,T (1,z)=projectedUnitary (U (1,z)) P) := by
  obtain ⟨W,W',hWW',hW,hWJ,hW₀,hWconst⟩ :=
    exists_hermitian_projection_transport f hf J hfJ
  let u : C(I × Z,D) :=
    ⟨fun w => W (1,w)*U w,(W.continuous.comp (continuous_const.prodMk continuous_id)).mul U.continuous⟩
  let v : C(I × Z,D) :=
    ⟨fun w => V w*W' (1,w),V.continuous.mul (W'.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have huv (w : I × Z) : u w*v w=1 ∧ v w*u w=1 := by
    have h₁ := hUV w
    have h₂ := hWW' (1,w)
    constructor
    · change W (1,w)*U w*(V w*W' (1,w))=1
      calc
        _ = W (1,w)*(U w*V w)*W' (1,w) := by noncomm_ring
        _ = 1 := by rw [h₁.1,mul_one,h₂.1]
    · change V w*W' (1,w)*(W (1,w)*U w)=1
      calc
        _ = V w*(W' (1,w)*W (1,w))*U w := by noncomm_ring
        _ = 1 := by rw [h₂.2,mul_one,h₁.2]
  have huJ (w : I × Z) : star (u w)*J*u w=J := by
    change star (W (1,w)*U w)*J*(W (1,w)*U w)=J
    rw [star_mul]
    calc
      _ = star (U w)*(star (W (1,w))*J*W (1,w))*U w := by noncomm_ring
      _ = J := by rw [hWJ,hUJ]
  have huP (w : I × Z) : Commute (u w) P := by
    change W (1,w)*U w*P=P*(W (1,w)*U w)
    rw [mul_assoc,hU,← mul_assoc,hW,hend,mul_assoc]
  let T : C(I × Z,D) := ⟨fun w => projectedUnitary (u w) P,
    ((u.continuous.mul continuous_const).add continuous_const).sub continuous_const⟩
  let S : C(I × Z,D) := ⟨fun w => projectedUnitary (v w) P,
    ((v.continuous.mul continuous_const).add continuous_const).sub continuous_const⟩
  refine ⟨T,S,fun w => projectedUnitary_inverse _ _ _ hP (huv w).1 (huv w).2 (huP w),
    fun w => projectedUnitary_orthogonal _ _ _ _ hP hJ hJJ hPJ (huv w).1 (huv w).2 (huP w) (huJ w),
    ?_,?_⟩
  · intro z
    have hw : W (1,0,z)=1 := hWconst (0,z) (fun t => (hbottom t z).trans (hbottom 0 z).symm) 1
    change projectedUnitary (W (1,0,z)*U (0,z)) P=1
    rw [hw,hU₀,one_mul]
    simp [projectedUnitary]
  · intro z
    have hw : W (1,1,z)=1 := hWconst (1,z) (fun t => (htop t z).trans (htop 0 z).symm) 1
    change projectedUnitary (W (1,1,z)*U (1,z)) P=_
    rw [hw,one_mul]

end Transport

end Novikov.BottIndex
