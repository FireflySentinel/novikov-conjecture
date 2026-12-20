module

public import Novikov.BottCommonSampling
public import Novikov.BottIndexBlock
public import Novikov.BottIndexAntiunitary

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct unitInterval
open Matrix Bost

namespace Novikov.BottIndex

set_option backward.isDefEq.respectTransparency false

section General

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]
    [NormedRing B] [NormedAlgebra ℂ B] [NormedAlgebra ℝ B] [CompleteSpace B]
    [StarRing B] [StarModule ℂ B] [StarModule ℝ B] [ContinuousStar B]

def sampledLaurent (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (R : ℕ) (J : A) (u : C(LoopCircle,A)) : Laurent A :=
  Ell1.trunc (radiusFinset R) (polarSampling F c J u)

omit [NormedAlgebra ℝ A] [StarModule ℝ A] [NormedAlgebra ℝ B] [StarModule ℝ B] in
theorem sampledLaurent_map (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (R : ℕ) (J : A)
    (f : A →+* B) (hf : ∃ C : ℝ,∀ x,‖f x‖≤C*‖x‖) (hlin : ∀ (r:ℂ) x,f (r • x)=r • f x)
    (hs : ∀ x,f (star x)=star (f x)) (u : C(LoopCircle,A)) (r : ℕ) (hu : polarSamplingGood F c J u r) :
    sampledLaurent F c R (f J) (loopMap (ringCLM f hf hlin) u)=ringLaurentMap f hf (sampledLaurent F c R J u) := by
  rw [sampledLaurent,sampledLaurent,polarSampling_map F c J f hf hlin hs u r hu,ringLaurentMap_trunc]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] [NormedAlgebra ℝ B] [StarModule ℝ B] in
theorem sampledLaurent_pair (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (R : ℕ) (J : A) (K : B)
    (u : C(LoopCircle,A)) (v : C(LoopCircle,B)) (r : ℕ) (h : polarSamplingGood F c (J,K) (loopPair u v) r) :
    sampledLaurent F c R (J,K) (loopPair u v)=
      pairLaurent (sampledLaurent F c R J u) (sampledLaurent F c R K v) := by
  let a := sampledLaurent F c R (J,K) (loopPair u v)
  have h₁ : sampledLaurent F c R J u=ringLaurentMap (RingHom.fst A B) fstBound a :=
    sampledLaurent_map F c R (J,K) (RingHom.fst A B) fstBound (fun _ _ => rfl) (fun _ => rfl) (loopPair u v) r h
  have h₂ : sampledLaurent F c R K v=ringLaurentMap (RingHom.snd A B) sndBound a :=
    sampledLaurent_map F c R (J,K) (RingHom.snd A B) sndBound (fun _ _ => rfl) (fun _ => rfl) (loopPair u v) r h
  rw [h₁,h₂,pairLaurent_eta]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem sampledLaurent_conjugate (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (R : ℕ) (J S : A)
    (hS : S*S=1) (hJJ : J*J=1) (hSJ : star S*J*S=J)
    (u : C(LoopCircle,A)) (r : ℕ) (hu : polarSamplingGood F c J u r) :
    sampledLaurent F c R J (loopMap (ringCLM (conjugationRingHom S hS) (conjugation_bound S hS) (conjugation_smul_complex S hS)) u)=
      conjugateLaurent S hS (sampledLaurent F c R J u) := by
  let f := conjugationRingHom S hS
  let hf := conjugation_bound S hS
  let hlin := conjugation_smul_complex S hS
  unfold sampledLaurent polarSampling
  rw [fixedSamplingLaurent_ringMap]
  change Ell1.trunc (radiusFinset R) (polarLaurent J (conjugateLaurent S hS (fixedSamplingLaurent F c u)))=
    ringLaurentMap f hf (Ell1.trunc (radiusFinset R) (polarLaurent J (fixedSamplingLaurent F c u)))
  rw [← conjugateLaurent_polar S J hS hJJ hSJ _ (polarSamplingGood_summable F c J u r hu),ringLaurentMap_trunc]
  rfl

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem sharpLaurent_negPairing (J : A) (a : Laurent A) : sharpLaurent (-J) a=sharpLaurent J a := by
  apply Ell1.ext
  intro g
  simp [sharpLaurent_apply]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem sampledLaurent_antiunitary_commute (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (R : ℕ)
    (J S : A) (hS : S*S=1) (hSstar : star S=S) (hSJ : star S*J*S=-J)
    (u : C(LoopCircle,A)) (r : ℕ) (hu : polarSamplingGood F c J u r)
    (hcomm : ∀ t,Commute S (u t)) :
    (∀ k,Commute S (coeff (sampledLaurent F c R J u) k)) ∧
      (∀ k,Commute S (coeff (sharpLaurent J (sampledLaurent F c R J u)) k)) := by
  let f := conjugationRingHom S hS
  let hf := conjugation_bound S hS
  let hlin := conjugation_smul_complex S hS
  have hs (a : A) : f (star a)=star (f a) := by
    change S*star a*S=star (S*a*S)
    rw [star_mul,star_mul,hSstar,mul_assoc]
  have hJ : f J=-J := by change S*J*S=-J; rwa [hSstar] at hSJ
  have hloop : loopMap (ringCLM f hf hlin) u=u := by
    ext t
    change S*u t*S=u t
    rw [(hcomm t).eq,mul_assoc,hS,mul_one]
  have hp := sampledLaurent_map F c R J f hf hlin hs u r hu
  rw [hJ,hloop] at hp
  have hneg : sampledLaurent F c R (-J) u=sampledLaurent F c R J u := by
    unfold sampledLaurent polarSampling polarLaurent
    rw [sharpLaurent_negPairing]
  rw [hneg] at hp
  have hq : ringLaurentMap f hf (sharpLaurent J (sampledLaurent F c R J u))=
      sharpLaurent J (sampledLaurent F c R J u) := by
    rw [ringLaurentMap_sharp f hf hs,hJ,sharpLaurent_negPairing,← hp]
  constructor <;> intro k
  · have hk := congrArg (fun a : Laurent A => coeff a k) hp.symm
    change S*coeff (sampledLaurent F c R J u) k*S=coeff (sampledLaurent F c R J u) k at hk
    show S*coeff (sampledLaurent F c R J u) k=coeff (sampledLaurent F c R J u) k*S
    calc
      _ = (S*coeff (sampledLaurent F c R J u) k*S)*S := by rw [mul_assoc,hS,mul_one]
      _ = _ := by rw [hk]
  · have hk := congrArg (fun a : Laurent A => coeff a k) hq
    change S*coeff (sharpLaurent J (sampledLaurent F c R J u)) k*S=coeff (sharpLaurent J (sampledLaurent F c R J u)) k at hk
    show S*coeff (sharpLaurent J (sampledLaurent F c R J u)) k=coeff (sharpLaurent J (sampledLaurent F c R J u)) k*S
    calc
      _ = (S*coeff (sharpLaurent J (sampledLaurent F c R J u)) k*S)*S := by rw [mul_assoc,hS,mul_one]
      _ = _ := by rw [hk]

end General



section Block

variable {R ι κ : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "A" => Matrix ι ι R
local notation "B" => Matrix κ κ R
local notation "D" => Matrix (ι⊕κ) (ι⊕κ) R

local instance sampledMatrixNormTopology (d : Type*) [Fintype d] [DecidableEq d] : TopologicalSpace (Matrix d d R) :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
      (Matrix.linftyOpNormedRing : NormedRing (Matrix d d R))))))

local instance sampledMatrixNormStar (d : Type*) [Fintype d] [DecidableEq d] : ContinuousStar (Matrix d d R) :=
  inferInstanceAs (@ContinuousStar (Matrix d d R) instTopologicalSpaceMatrix inferInstance)

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] in
theorem blockRingHom_smul_complex (r : ℂ) (x : A×B) : blockRingHom (r • x)=r • blockRingHom x := by
  ext (i|i) (j|j)
  · rfl
  · change (0:R)=r • (0:R); rw [Algebra.smul_def,mul_zero]
  · change (0:R)=r • (0:R); rw [Algebra.smul_def,mul_zero]
  · rfl

def blockLoop (u : C(LoopCircle,A)) (v : C(LoopCircle,B)) : C(LoopCircle,D) :=
  loopMap (ringCLM blockRingHom blockRingHom_bound blockRingHom_smul_complex) (loopPair u v)

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] in
@[simp] theorem blockLoop_apply (u : C(LoopCircle,A)) (v : C(LoopCircle,B)) (t : LoopCircle) :
    blockLoop u v t=blockPair (u t) (v t) := rfl

omit [NormedAlgebra ℝ R] [StarModule ℝ R] in
theorem sampledLaurent_block (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (N : ℕ) (J : A) (K : B)
    (u : C(LoopCircle,A)) (v : C(LoopCircle,B)) (r : ℕ) (h : polarSamplingGood F c (J,K) (loopPair u v) r) :
    sampledLaurent F c N (blockPair J K) (blockLoop u v)=
      blockLaurent (sampledLaurent F c N J u) (sampledLaurent F c N K v) := by
  have he := sampledLaurent_map F c N (J,K) blockRingHom blockRingHom_bound blockRingHom_smul_complex
    blockRingHom_star (loopPair u v) r h
  change sampledLaurent F c N (blockPair J K) (blockLoop u v)=
    ringLaurentMap blockRingHom blockRingHom_bound (sampledLaurent F c N (J,K) (loopPair u v)) at he
  rw [he,sampledLaurent_pair F c N J K u v r h]
  rfl

theorem sampledIndex_block (m N : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (J : A) (K : B)
    (hJ : Jᴴ=J) (hJJ : J*J=1) (hK : Kᴴ=K) (hKK : K*K=1)
    (u : C(LoopCircle,A)) (v : C(LoopCircle,B)) (r : ℕ) (hg : polarSamplingGood F c (J,K) (loopPair u v) r)
    (hu : indexAdmissible m J (sampledLaurent F c N J u)) (hv : indexAdmissible m K (sampledLaurent F c N K v))
    (hpair : indexAdmissible m (J,K) (sampledLaurent F c N (J,K) (loopPair u v)))
    (hblock : indexAdmissible m (blockPair J K) (sampledLaurent F c N (blockPair J K) (blockLoop u v))) :
    Witt.flatten R (ι⊕κ) (finiteIndexClass m (blockPair J K)
      (by change (blockPair J K)ᴴ=_; simp [blockPair,Matrix.fromBlocks_conjTranspose,hJ,hK])
      (by simp [blockPair,Matrix.fromBlocks_multiply,hJJ,hKK]) (sampledLaurent F c N (blockPair J K) (blockLoop u v)) hblock)=
      Witt.flatten R ι (finiteIndexClass m J hJ hJJ (sampledLaurent F c N J u) hu)+
      Witt.flatten R κ (finiteIndexClass m K hK hKK (sampledLaurent F c N K v) hv) := by
  have hp : indexAdmissible m (J,K) (pairLaurent (sampledLaurent F c N J u) (sampledLaurent F c N K v)) := by
    rw [← sampledLaurent_pair F c N J K u v r hg]
    exact hpair
  have hb : indexAdmissible m (blockPair J K) (blockLaurent (sampledLaurent F c N J u) (sampledLaurent F c N K v)) := by
    rw [← sampledLaurent_block F c N J K u v r hg]
    exact hblock
  have he := finiteIndexClass_block m J K hJ hJJ hK hKK (sampledLaurent F c N J u) (sampledLaurent F c N K v) hu hv hp hb
  simpa only [← sampledLaurent_block F c N J K u v r hg] using he

end Block

end Novikov.BottIndex
