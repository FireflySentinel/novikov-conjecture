module

public import Novikov.BottSampledIndex
public import Novikov.BottSupportedIndex
public import Novikov.BottGeneralStableClutch

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct unitInterval
open Matrix Bost

namespace Novikov.BottIndex

set_option backward.isDefEq.respectTransparency false

section One

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [ContinuousStar A]

theorem sampledLaurent_one (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (N : ℕ) (J : A) (hJJ : J*J=1) :
    sampledLaurent F c N J 1=1 := by
  unfold sampledLaurent polarSampling
  rw [← evalLaurent_one,fixedSamplingLaurent_exact F c 1 (radius_mono_approx (radius_one (A:=A)) (by norm_num))]
  rw [polarLaurent_of_unitary J 1 (by rw [sharpLaurent_one J hJJ,mul_one]),
    trunc_eq_of_radius (radius_mono_approx (radius_one (A:=A)) (Nat.zero_le _))]

end One

section MatrixIndex

variable {R d e : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]
    [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]

local notation "A" => Matrix d d R
local notation "B" => Matrix e e R
local notation "D" => Matrix (d⊕e) (d⊕e) R

local instance rationalMatrixTopology (k : Type*) [Fintype k] [DecidableEq k] : TopologicalSpace (Matrix k k R) :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
      (Matrix.linftyOpNormedRing : NormedRing (Matrix k k R))))))

local instance rationalMatrixStar (k : Type*) [Fintype k] [DecidableEq k] : ContinuousStar (Matrix k k R) :=
  inferInstanceAs (@ContinuousStar (Matrix k k R) instTopologicalSpaceMatrix inferInstance)

def sampledMatrixIndex (m N : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (J : A) (hJ : Jᴴ=J) (hJJ : J*J=1) (u : C(LoopCircle,A))
    (hu : indexAdmissible m J (sampledLaurent F c N J u)) : RationalWitt R :=
  (1:ℚ) ⊗ₜ[ℤ] Witt.flatten R d (finiteIndexClass m J hJ hJJ (sampledLaurent F c N J u) hu)

theorem sampledMatrixIndex_one (m N : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (J : A) (hJ : Jᴴ=J) (hJJ : J*J=1) (h : indexAdmissible m J (sampledLaurent F c N J 1)) :
    sampledMatrixIndex m N F c J hJ hJJ 1 h=0 := by
  have h₀ : indexAdmissible m J 1 := indexAdmissible_one m J hJ hJJ
  have he : finiteIndexClass m J hJ hJJ (sampledLaurent F c N J 1) h=finiteIndexClass m J hJ hJJ 1 h₀ := by
    have heq := sampledLaurent_one F c N J hJJ
    generalize hgen : sampledLaurent F c N J (1:C(LoopCircle,A))=a at h ⊢
    rw [hgen] at heq
    subst a
    rfl
  rw [sampledMatrixIndex,he,finiteIndexClass_one,map_zero,TensorProduct.tmul_zero]

theorem sampledMatrixIndex_antiunitary (m N : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (J S : A) (hJ : Jᴴ=J) (hJJ : J*J=1) (hS : S*S=1) (hSstar : Sᴴ=S) (hSJ : star S*J*S=-J)
    (u : C(LoopCircle,A)) (r : ℕ) (hg : polarSamplingGood F c J u r)
    (hc : ∀ t,Commute S (u t)) (hu : indexAdmissible m J (sampledLaurent F c N J u)) :
    sampledMatrixIndex m N F c J hJ hJJ u hu=0 := by
  obtain ⟨ha,hb⟩ := sampledLaurent_antiunitary_commute F c N J S hS hSstar hSJ u r hg hc
  have he := finiteIndexClass_antiunitary_zero m S J hS hSJ hJ hJJ (sampledLaurent F c N J u) hu ha hb
  have hh := congrArg (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) (Witt.flatten R d).toIntLinearMap) he
  rw [TensorProduct.map_tmul,LinearMap.id_apply,map_zero] at hh
  change (1:ℚ) ⊗ₜ[ℤ] Witt.flatten R d (finiteIndexClass m J hJ hJJ (sampledLaurent F c N J u) hu)=0 at hh
  exact hh

theorem sampledMatrixIndex_conjugate (m N : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (J S : A) (hJ : Jᴴ=J) (hJJ : J*J=1) (hS : S*S=1) (hSJ : star S*J*S=J)
    (u : C(LoopCircle,A)) (r : ℕ) (hg : polarSamplingGood F c J u r)
    (h : indexAdmissible m J (sampledLaurent F c N J u))
    (h' : indexAdmissible m J (sampledLaurent F c N J
      (loopMap (ringCLM (conjugationRingHom S hS) (conjugation_bound S hS) (conjugation_smul_complex S hS)) u))) :
    sampledMatrixIndex m N F c J hJ hJJ (loopMap (ringCLM (conjugationRingHom S hS) (conjugation_bound S hS)
      (conjugation_smul_complex S hS)) u) h'=sampledMatrixIndex m N F c J hJ hJJ u h := by
  have hEq := sampledLaurent_conjugate F c N J S hS hJJ hSJ u r hg
  have h₀ : indexAdmissible m J (conjugateLaurent S hS (sampledLaurent F c N J u)) := by rwa [← hEq]
  have he := finiteIndexClass_conjugate m S J hS hJ hJJ hSJ (sampledLaurent F c N J u) h h₀
  have hh : finiteIndexClass m J hJ hJJ (sampledLaurent F c N J (loopMap (ringCLM (conjugationRingHom S hS)
      (conjugation_bound S hS) (conjugation_smul_complex S hS)) u)) h'=
      finiteIndexClass m J hJ hJJ (sampledLaurent F c N J u) h := by
    simpa only [← hEq] using he
  unfold sampledMatrixIndex
  rw [hh]

theorem sampledMatrixIndex_path {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (m N : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (J : A) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (u : X → C(LoopCircle,A)) (hu : Continuous u) (r : ℕ) (hg : ∀ x,polarSamplingGood F c J (u x) r)
    (hdef : ∀ x,indexAdmissible m J (sampledLaurent F c N J (u x))) (x y : X) :
    sampledMatrixIndex m N F c J hJ hJJ (u x) (hdef x)=sampledMatrixIndex m N F c J hJ hJJ (u y) (hdef y) := by
  have hc : Continuous (fun x => sampledLaurent F c N J (u x)) :=
    (Ell1.continuous_trunc _).comp (continuous_polarSampling F c J hu r hg)
  have he := finiteIndexClass_constant m J hJ hJJ (fun x => sampledLaurent F c N J (u x)) hc hdef x y
  unfold sampledMatrixIndex
  rw [he]

theorem sampledMatrixIndex_block (m N : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (J : A) (K : B)
    (hJ : Jᴴ=J) (hJJ : J*J=1) (hK : Kᴴ=K) (hKK : K*K=1)
    (u : C(LoopCircle,A)) (v : C(LoopCircle,B)) (r : ℕ) (hg : polarSamplingGood F c (J,K) (loopPair u v) r)
    (hu : indexAdmissible m J (sampledLaurent F c N J u)) (hv : indexAdmissible m K (sampledLaurent F c N K v))
    (hpair : indexAdmissible m (J,K) (sampledLaurent F c N (J,K) (loopPair u v)))
    (hblock : indexAdmissible m (blockPair J K) (sampledLaurent F c N (blockPair J K) (blockLoop u v))) :
    sampledMatrixIndex m N F c (blockPair J K)
      (by change (blockPair J K)ᴴ=_; simp [blockPair,Matrix.fromBlocks_conjTranspose,hJ,hK])
      (by simp [blockPair,Matrix.fromBlocks_multiply,hJJ,hKK]) (blockLoop u v) hblock=
      sampledMatrixIndex m N F c J hJ hJJ u hu+sampledMatrixIndex m N F c K hK hKK v hv := by
  have he := sampledIndex_block m N F c J K hJ hJJ hK hKK u v r hg hu hv hpair hblock
  unfold sampledMatrixIndex
  rw [he,TensorProduct.tmul_add]

end MatrixIndex

end Novikov.BottIndex
