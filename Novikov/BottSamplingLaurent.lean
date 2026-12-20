module

public import Novikov.BottLaurent

@[expose] public section

noncomputable section

open scoped Classical unitInterval
open Set Filter MeasureTheory Bost

namespace Novikov.BottIndex

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def loopMap (L : A →L[ℂ] B) (f : C(LoopCircle,A)) : C(LoopCircle,B) :=
  ⟨fun t => L (f t),L.continuous.comp f.continuous⟩

def laurentMap (L : A →L[ℂ] B) : Laurent A →+ Laurent B :=
  Ell1.mapAdd (Multiplicative ℤ) L.toAddMonoidHom ⟨‖L‖,L.le_opNorm⟩

@[simp] theorem laurentMap_apply (L : A →L[ℂ] B) (a : Laurent A) (g : Multiplicative ℤ) :
    laurentMap L a g=L (a g) := rfl

theorem laurentMap_single (L : A →L[ℂ] B) (g : Multiplicative ℤ) (a : A) :
    laurentMap L (Ell1.single g a)=Ell1.single g (L a) := Ell1.mapAdd_single _ _ _ _

theorem evalLaurent_laurentMap (L : A →L[ℂ] B) (a : Laurent A) :
    evalLaurent (laurentMap L a)=loopMap L (evalLaurent a) := by
  ext t
  rw [evalLaurent_apply_tsum]
  change ∑' g : Multiplicative ℤ, fourier (Multiplicative.toAdd g) t • L (a g)=L (evalLaurent a t)
  rw [evalLaurent_apply_tsum,L.map_tsum (summable_evalLaurent a t)]
  apply tsum_congr
  intro g
  exact (map_smul L _ _).symm

theorem fourierCoeff_loopMap (L : A →L[ℂ] B) (f : C(LoopCircle,A)) (k : ℤ) :
    fourierCoeff (loopMap L f) k=L (fourierCoeff f k) := by
  unfold fourierCoeff
  have hf : Integrable (fun t : LoopCircle => fourier (-k) t • f t) AddCircle.haarAddCircle :=
    ((fourier (-k)).continuous.smul f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← L.integral_comp_comm hf]
  apply integral_congr_ae
  exact ae_of_all _ fun t => (map_smul L _ _).symm

def lowLaurent (f : C(LoopCircle,A)) : Laurent A :=
  ∑ g ∈ radiusFinset 1, Ell1.single g (fourierCoeff f (Multiplicative.toAdd g))

theorem continuous_lowLaurent : Continuous (lowLaurent (A:=A)) :=
  continuous_finsetSum _ fun g _ => (Ell1.continuous_single g).comp (coefficientL (Multiplicative.toAdd g)).continuous

theorem lowLaurent_radius (f : C(LoopCircle,A)) : radius (lowLaurent f) 1 := by
  intro k hk
  rw [lowLaurent,coeff,Ell1.coe_sum]
  apply Finset.sum_eq_zero
  intro j hj
  apply Ell1.single_apply_of_ne
  intro h
  subst j
  have hb := (mem_radiusFinset 1 _).mp hj
  change (-1 : ℤ) ≤ k ∧ k ≤ 1 at hb
  omega

theorem lowLaurent_evalLaurent (a : Laurent A) : lowLaurent (evalLaurent a)=Ell1.trunc (radiusFinset 1) a := by
  rw [lowLaurent,Ell1.trunc_eq_sum]
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  exact coeff_evalLaurent a (Multiplicative.toAdd g)

theorem lowLaurent_map (L : A →L[ℂ] B) (f : C(LoopCircle,A)) :
    lowLaurent (loopMap L f)=laurentMap L (lowLaurent f) := by
  unfold lowLaurent
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [laurentMap_single,fourierCoeff_loopMap]

def samplingLaurent (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (f : C(LoopCircle,A)) : Laurent A :=
  ∑ i : ↥F, synthesis (c i) (f i.val)

theorem samplingLaurent_continuous (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) :
    Continuous (samplingLaurent (A:=A) F c) :=
  continuous_finsetSum _ fun i _ => (continuous_synthesis (c i)).comp (continuous_eval_const i.val)

theorem samplingLaurent_map (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (L : A →L[ℂ] B) (f : C(LoopCircle,A)) :
    samplingLaurent F c (loopMap L f)=laurentMap L (samplingLaurent F c f) := by
  unfold samplingLaurent synthesis
  simp only [map_sum,laurentMap_single,map_smul,loopMap,ContinuousMap.coe_mk]

theorem samplingLaurent_zero (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) :
    samplingLaurent F c (0 : C(LoopCircle,A))=0 := by
  simp [samplingLaurent,synthesis]

def fixedSamplingLaurent (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (f : C(LoopCircle,A)) : Laurent A :=
  lowLaurent f + samplingLaurent F c (f-evalLaurent (lowLaurent f))

theorem fixedSamplingLaurent_continuous (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) :
    Continuous (fixedSamplingLaurent (A:=A) F c) :=
  continuous_lowLaurent.add ((samplingLaurent_continuous F c).comp
    (continuous_id.sub (continuous_evalLaurent.comp continuous_lowLaurent)))

theorem fixedSamplingLaurent_map (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (L : A →L[ℂ] B) (f : C(LoopCircle,A)) :
    fixedSamplingLaurent F c (loopMap L f)=laurentMap L (fixedSamplingLaurent F c f) := by
  unfold fixedSamplingLaurent
  rw [map_add,lowLaurent_map,evalLaurent_laurentMap]
  congr 1
  rw [← samplingLaurent_map]
  congr 1
  ext t
  exact (map_sub L _ _).symm

theorem fixedSamplingLaurent_exact (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (a : Laurent A) (ha : radius a 1) : fixedSamplingLaurent F c (evalLaurent a)=a := by
  rw [fixedSamplingLaurent,lowLaurent_evalLaurent,trunc_eq_of_radius ha,sub_self,samplingLaurent_zero,add_zero]

theorem exists_fixedSamplingLaurentApprox {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → C(LoopCircle,A)} (hf : Continuous f) {ε : ℝ} (hε : 0<ε) :
    ∃ (r : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ),
      (∀ x,radius (fixedSamplingLaurent F c (f x)) r) ∧
      (∀ x,‖evalLaurent (fixedSamplingLaurent F c (f x))-f x‖<ε) := by
  let g x := f x-evalLaurent (lowLaurent (f x))
  have hg : Continuous g := hf.sub (continuous_evalLaurent.comp (continuous_lowLaurent.comp hf))
  obtain ⟨r,F,c,hr,ha⟩ := exists_samplingLaurentApprox hg hε
  refine ⟨max 1 r,F,c,?_,?_⟩
  · intro x
    exact radius_add_approx (radius_mono_approx (lowLaurent_radius (f x)) (le_max_left _ _))
      (radius_mono_approx (hr x) (le_max_right _ _))
  · intro x
    have he : evalLaurent (fixedSamplingLaurent F c (f x))-f x = evalLaurent (samplingLaurent F c (g x))-g x := by
      unfold fixedSamplingLaurent g
      change evalLaurentL (lowLaurent (f x)+samplingLaurent F c (f x-evalLaurent (lowLaurent (f x))))-f x=_
      rw [map_add]
      change evalLaurent (lowLaurent (f x))+evalLaurent (samplingLaurent F c (f x-evalLaurent (lowLaurent (f x))))-f x=_
      abel
    rw [he]
    exact ha x

end Novikov.BottIndex
