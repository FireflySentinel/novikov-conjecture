module

public import Novikov.BottPolarSampling

@[expose] public section

noncomputable section

open scoped Classical unitInterval
open Set Filter Bost

namespace Novikov.BottIndex

section Map

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [StarRing A] [StarModule ℂ A] [ContinuousStar A] [StarRing B] [StarModule ℂ B] [ContinuousStar B]

omit [StarRing A] [StarModule ℂ A] [ContinuousStar A] [StarRing B] [StarModule ℂ B] [ContinuousStar B] in
theorem evalLaurent_ringLaurentMap (f : A →+* B) (hf : ∃ C : ℝ,∀ a, ‖f a‖≤C*‖a‖)
    (hlin : ∀ (r : ℂ) a,f (r • a)=r • f a) (a : Laurent A) :
    evalLaurent (ringLaurentMap f hf a)=loopMap (ringCLM f hf hlin) (evalLaurent a) := by
  have h := DFunLike.congr_fun (ringLaurentMap_eq f hf hlin) a
  change ringLaurentMap f hf a=laurentMap (ringCLM f hf hlin) a at h
  rw [h,evalLaurent_laurentMap]

omit [CompleteSpace A] [CompleteSpace B] [StarRing A] [StarModule ℂ A] [ContinuousStar A] [StarRing B] [StarModule ℂ B] [ContinuousStar B] in
theorem loopMap_norm_le (f : A →+* B) (hf : ∃ C : ℝ,∀ a, ‖f a‖≤C*‖a‖)
    (hlin : ∀ (r : ℂ) a,f (r • a)=r • f a) (hn : ∀ a, ‖f a‖≤‖a‖) (u : C(LoopCircle,A)) :
    ‖loopMap (ringCLM f hf hlin) u‖≤‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  exact (hn _).trans (ContinuousMap.norm_coe_le_norm _ _)

theorem polarSamplingGood_map (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (J : A)
    (f : A →+* B) (hf : ∃ C : ℝ,∀ a, ‖f a‖≤C*‖a‖)
    (hlin : ∀ (r : ℂ) a,f (r • a)=r • f a) (hs : ∀ a,f (star a)=star (f a))
    (hn : ∀ a, ‖f a‖≤‖a‖) (u : C(LoopCircle,A)) (r : ℕ) (hu : polarSamplingGood F c J u r) :
    polarSamplingGood F c (f J) (loopMap (ringCLM f hf hlin) u) r := by
  let a := fixedSamplingLaurent F c u
  unfold polarSamplingGood
  rw [fixedSamplingLaurent_ringMap,← ringLaurentMap_sharp f hf hs]
  refine ⟨?_,?_,?_⟩
  · intro k hk
    change f (coeff a k)=0
    rw [hu.1 k hk,map_zero]
  · rw [← map_mul,← map_one (ringLaurentMap f hf),← map_sub,evalLaurent_ringLaurentMap f hf hlin]
    exact (loopMap_norm_le f hf hlin hn _).trans hu.2.1
  · rw [← map_mul,← map_one (ringLaurentMap f hf),← map_sub,evalLaurent_ringLaurentMap f hf hlin]
    exact (loopMap_norm_le f hf hlin hn _).trans hu.2.2

end Map

section Pi

variable {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i,NormedRing (A i)] [∀ i,NormedAlgebra ℂ (A i)] [∀ i,CompleteSpace (A i)]
    [∀ i,StarRing (A i)] [∀ i,StarModule ℂ (A i)] [∀ i,ContinuousStar (A i)]

def loopPi (u : ∀ i,C(LoopCircle,A i)) : C(LoopCircle,∀ i,A i) :=
  ⟨fun t i => u i t,continuous_pi fun i => (u i).continuous⟩

omit [Fintype ι] [∀ (i : ι), CompleteSpace (A i)] [∀ (i : ι), StarModule ℂ (A i)] [∀ (i : ι), ContinuousStar (A i)] in
omit [(i : ι) → NormedAlgebra ℂ (A i)] [(i : ι) → StarRing (A i)] in
theorem continuous_loopPi {X : Type*} [TopologicalSpace X] {u : ∀ i,X → C(LoopCircle,A i)}
    (hu : ∀ i,Continuous (u i)) : Continuous (fun x => loopPi (fun i => u i x)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  exact continuous_eval.comp (((hu i).comp continuous_fst).prodMk continuous_snd)

theorem exists_polarSamplingGood_pi {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (J : ∀ i,A i) (u : ∀ i,X → C(LoopCircle,A i)) (hu : ∀ i,Continuous (u i))
    (hL : ∀ i x t,(J i*star (u i x t)*J i)*u i x t=1)
    (hR : ∀ i x t,u i x t*(J i*star (u i x t)*J i)=1) :
    ∃ (r : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ),∀ i x,polarSamplingGood F c (J i) (u i x) r := by
  let U x := loopPi (fun i => u i x)
  have hU : Continuous U := continuous_loopPi hu
  have hUL (x : X) (t : LoopCircle) : (J*star (U x t)*J)*U x t=1 := by funext i; exact hL i x t
  have hUR (x : X) (t : LoopCircle) : U x t*(J*star (U x t)*J)=1 := by funext i; exact hR i x t
  obtain ⟨r,F,c,h⟩ := exists_polarSamplingGood J U hU hUL hUR
  refine ⟨r,F,c,fun i x => ?_⟩
  let f := Pi.evalRingHom A i
  have hn (a : ∀ i,A i) : ‖f a‖≤‖a‖ := by
    change ‖a i‖≤‖a‖
    exact norm_le_pi_norm a i
  have hf : ∃ C : ℝ,∀ a,‖f a‖≤C*‖a‖ := ⟨1,fun a => by simpa using hn a⟩
  have he := polarSamplingGood_map F c J f hf (fun _ _ => rfl) (fun _ => rfl) hn (U x) r (h x)
  exact he

section Index

variable [∀ i,NormedAlgebra ℝ (A i)] [∀ i,StarModule ℝ (A i)]

omit [∀ (i : ι), StarModule ℝ (A i)] in
theorem exists_indexAdmissible_pi {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (J : ∀ i,A i) (u : ∀ i,X → Laurent (A i)) (hu : ∀ i,Continuous (u i))
    (hL : ∀ i x,sharpLaurent (J i) (u i x)*u i x=1)
    (hR : ∀ i x,u i x*sharpLaurent (J i) (u i x)=1) :
    ∃ R₀ : ℕ,∀ R ≥ R₀,∀ m ≥ 4*R,∀ i x,indexAdmissible m (J i) (Ell1.trunc (radiusFinset R) (u i x)) := by
  choose N hN using fun i => indexAdmissible_trunc (J i) (u i) (hu i) (hL i) (hR i)
  refine ⟨Finset.univ.sup N,fun R hR₀ m hm i x => ?_⟩
  exact hN i R ((Finset.le_sup (f:=N) (Finset.mem_univ i)).trans hR₀) m hm x

omit [∀ (i : ι), StarModule ℝ (A i)] in
theorem exists_commonFiniteIndexData {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (J : ∀ i,A i) (hJ : ∀ i,star (J i)=J i) (hJJ : ∀ i,J i*J i=1)
    (u : ∀ i,X → C(LoopCircle,A i)) (hu : ∀ i,Continuous (u i))
    (hL : ∀ i x t,(J i*star (u i x t)*J i)*u i x t=1)
    (hR : ∀ i x t,u i x t*(J i*star (u i x t)*J i)=1) :
    ∃ (r : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (R₀ : ℕ),
      (∀ i x,polarSamplingGood F c (J i) (u i x) r) ∧
      (∀ R ≥ R₀,∀ m ≥ 4*R,∀ i x,indexAdmissible m (J i)
        (Ell1.trunc (radiusFinset R) (polarSampling F c (J i) (u i x)))) := by
  obtain ⟨r,F,c,h⟩ := exists_polarSamplingGood_pi J u hu hL hR
  let v : ∀ i,X → Laurent (A i) := fun i x => polarSampling F c (J i) (u i x)
  have hv (i) : Continuous (v i) := continuous_polarSampling F c (J i) (hu i) r (h i)
  have hvL (i) (x : X) : sharpLaurent (J i) (v i x)*v i x=1 :=
    (polarSampling_unitary F c (J i) (hJ i) (hJJ i) (u i x) r (h i x)).1
  have hvR (i) (x : X) : v i x*sharpLaurent (J i) (v i x)=1 :=
    (polarSampling_unitary F c (J i) (hJ i) (hJJ i) (u i x) r (h i x)).2
  obtain ⟨R₀,hR₀⟩ := exists_indexAdmissible_pi J v hv hvL hvR
  exact ⟨r,F,c,R₀,h,hR₀⟩

end Index

end Pi

end Novikov.BottIndex
