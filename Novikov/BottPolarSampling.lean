module

public import Novikov.BottIndexConjugation
public import Novikov.BottIndexPair

@[expose] public section

noncomputable section

open scoped Classical unitInterval
open Set Filter Bost

namespace Novikov.BottIndex

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def loopPair (a : C(LoopCircle,A)) (b : C(LoopCircle,B)) : C(LoopCircle,A×B) :=
  ⟨fun t => (a t,b t),a.continuous.prodMk b.continuous⟩

omit [NormedAlgebra ℂ A] [CompleteSpace A] [NormedAlgebra ℂ B] [CompleteSpace B] in
theorem continuous_loopPair {X : Type*} [TopologicalSpace X] {a : X → C(LoopCircle,A)} {b : X → C(LoopCircle,B)}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => loopPair (a x) (b x)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_eval.comp ((ha.comp continuous_fst).prodMk continuous_snd)).prodMk
    (continuous_eval.comp ((hb.comp continuous_fst).prodMk continuous_snd))

theorem fixedSamplingLaurent_pair (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (a : C(LoopCircle,A)) (b : C(LoopCircle,B)) : fixedSamplingLaurent F c (loopPair a b)=
      pairLaurent (fixedSamplingLaurent F c a) (fixedSamplingLaurent F c b) := by
  let u := fixedSamplingLaurent F c (loopPair a b)
  have h₁ : fixedSamplingLaurent F c a=ringLaurentMap (RingHom.fst A B) fstBound u :=
    fixedSamplingLaurent_ringMap (RingHom.fst A B) fstBound (fun _ _ => rfl) F c (loopPair a b)
  have h₂ : fixedSamplingLaurent F c b=ringLaurentMap (RingHom.snd A B) sndBound u :=
    fixedSamplingLaurent_ringMap (RingHom.snd A B) sndBound (fun _ _ => rfl) F c (loopPair a b)
  rw [h₁,h₂,pairLaurent_eta]

section Polar

variable [StarRing A] [StarModule ℂ A] [ContinuousStar A] [StarRing B] [StarModule ℂ B] [ContinuousStar B]

def polarSampling (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (J : A) (f : C(LoopCircle,A)) : Laurent A :=
  polarLaurent J (fixedSamplingLaurent F c f)

def polarSamplingGood (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (J : A) (f : C(LoopCircle,A)) (r : ℕ) : Prop :=
  radius (fixedSamplingLaurent F c f) r ∧
  ‖evalLaurent (1-fixedSamplingLaurent F c f*sharpLaurent J (fixedSamplingLaurent F c f))‖ ≤ 1/2 ∧
  ‖evalLaurent (1-sharpLaurent J (fixedSamplingLaurent F c f)*fixedSamplingLaurent F c f)‖ ≤ 1/2

theorem exists_polarSamplingGood {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (J : A) (f : X → C(LoopCircle,A)) (hf : Continuous f)
    (hL : ∀ z t,(J*star (f z t)*J)*f z t=1)
    (hR : ∀ z t,f z t*(J*star (f z t)*J)=1) :
    ∃ (r : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ),∀ z,polarSamplingGood F c J (f z) r := by
  obtain ⟨N₀,hN₀⟩ := (isCompact_range hf).isBounded.exists_norm_le
  let N := max 0 N₀
  have hN : 0 ≤ N := le_max_left _ _
  have hfN (z : X) : ‖f z‖ ≤ N := (hN₀ _ ⟨z,rfl⟩).trans (le_max_right _ _)
  let C := ‖sharpCLM J‖
  have hC : 0 ≤ C := norm_nonneg _
  let η := 1/(2*(C*(2*N+1)+1))
  have hη : 0 < η := by positivity
  have hη₁ : η ≤ 1 := by
    dsimp [η]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hC hN]
  have hηδ : C*(2*N+1)*η ≤ 1/2 := by
    dsimp [η]
    have hd : 0 < 2*(C*(2*N+1)+1) := by positivity
    field_simp [hd.ne']
    linarith
  obtain ⟨r,F,c,hr,ha⟩ := exists_fixedSamplingLaurentApprox hf hη
  let a z := fixedSamplingLaurent F c (f z)
  have hdef (z : X) (t : LoopCircle) :
      ‖1-evalLaurent (a z) t*sharpCLM J (evalLaurent (a z) t)‖ ≤ 1/2 ∧
      ‖1-sharpCLM J (evalLaurent (a z) t)*evalLaurent (a z) t‖ ≤ 1/2 := by
    have hx : ‖evalLaurent (a z) t-f z t‖ ≤ η :=
      (ContinuousMap.norm_coe_le_norm (evalLaurent (a z)-f z) t).trans (ha z).le
    have hy : ‖f z t‖ ≤ N := (ContinuousMap.norm_coe_le_norm _ _).trans (hfN z)
    obtain ⟨h₁',h₂'⟩ := sharp_defects_of_close J (evalLaurent (a z) t) (f z t)
      hN hη.le hη₁ hC (fun x => (sharpCLM J).le_opNorm x) hy hx (hL z t) (hR z t)
    exact ⟨h₁'.trans hηδ,h₂'.trans hηδ⟩
  refine ⟨r,F,c,fun z => ⟨hr z,?_,?_⟩⟩
  · apply (ContinuousMap.norm_le _ (by norm_num)).2
    intro t
    rw [evalLaurent_sub,evalLaurent_one,evalLaurent_mul,ContinuousMap.sub_apply,
      ContinuousMap.mul_apply,ContinuousMap.one_apply,evalLaurent_sharp,← sharpCLM_apply]
    exact (hdef z t).1
  · apply (ContinuousMap.norm_le _ (by norm_num)).2
    intro t
    rw [evalLaurent_sub,evalLaurent_one,evalLaurent_mul,ContinuousMap.sub_apply,
      ContinuousMap.mul_apply,ContinuousMap.one_apply,evalLaurent_sharp,← sharpCLM_apply]
    exact (hdef z t).2

theorem polarSamplingGood_summable (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (J : A)
    (f : C(LoopCircle,A)) (r : ℕ) (h : polarSamplingGood F c J f r) :
    Summable (fun n => tc n • quarterDefect (fixedSamplingLaurent F c f) (sharpLaurent J (fixedSamplingLaurent F c f))^n) :=
  (quarterDefect_summable (by norm_num) (by norm_num) h.1 (radius_sharpLaurent J h.1) h.2.2).1.of_norm

theorem polarSampling_unitary (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (J : A) (hJ : star J=J) (hJJ : J*J=1)
    (f : C(LoopCircle,A)) (r : ℕ) (h : polarSamplingGood F c J f r) :
    sharpLaurent J (polarSampling F c J f)*polarSampling F c J f=1 ∧
      polarSampling F c J f*sharpLaurent J (polarSampling F c J f)=1 := by
  let a := fixedSamplingLaurent F c f
  obtain ⟨hs,hg⟩ := quarterDefect_summable (by norm_num) (by norm_num) h.1 (radius_sharpLaurent J h.1) h.2.2
  obtain ⟨hs',hg'⟩ := quarterDefect_summable (by norm_num) (by norm_num) (radius_sharpLaurent J h.1) h.1 h.2.1
  exact ⟨polarLaurent_unitary J hJ hJJ a hs hg,polarLaurent_unitary' J hJ hJJ a hs hs' hg'⟩

theorem continuous_polarSampling {X : Type*} [TopologicalSpace X] (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (J : A) {f : X → C(LoopCircle,A)} (hf : Continuous f) (r : ℕ)
    (h : ∀ z,polarSamplingGood F c J (f z) r) : Continuous (fun z => polarSampling F c J (f z)) :=
  continuous_polarLaurent ((fixedSamplingLaurent_continuous F c).comp hf) J (fun z => (h z).1)
    (by norm_num) (by norm_num) (fun z => (h z).2.2)

theorem polarSampling_map (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (J : A)
    (f : A →+* B) (hf : ∃ C : ℝ,∀ x, ‖f x‖≤C*‖x‖) (hlin : ∀ (r:ℂ) x,f (r • x)=r • f x)
    (hs : ∀ x,f (star x)=star (f x)) (u : C(LoopCircle,A)) (r : ℕ) (hu : polarSamplingGood F c J u r) :
    polarSampling F c (f J) (loopMap (ringCLM f hf hlin) u)=ringLaurentMap f hf (polarSampling F c J u) := by
  unfold polarSampling
  rw [fixedSamplingLaurent_ringMap,ringLaurentMap_polar f hf hlin hs J _ (polarSamplingGood_summable F c J u r hu)]

theorem polarSampling_monomial (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (J p : A)
    (hJ : star J=J) (hJJ : J*J=1) (hp : p*p=p) (hpJ : star p*J=J*p) (k : ℤ) (hk : k.natAbs≤1) :
    polarSampling F c J (evalLaurent (monomial p k))=monomial p k := by
  rw [polarSampling,fixedSamplingLaurent_exact F c _ (radius_monomial_one p k hk)]
  apply polarLaurent_of_unitary
  rw [sharpLaurent_monomial J p hJ hJJ hpJ]
  simpa using monomial_mul_inverse p hp (-k)

end Polar

end Novikov.BottIndex
