module

public import Novikov.BottExteriorClutch
public import Novikov.BottStableIndexComparison

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct unitInterval
open Matrix Bost

namespace Novikov.BottIndex

set_option backward.isDefEq.respectTransparency false

variable {Y A d : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]
    [SMulCommClass ℝ ℂ A] [Fintype d] [DecidableEq d]

local notation "CA" => C(Y,A)
local notation "CK" => C(Y,ℂ)
local notation "D" => Matrix d d CA

local instance exteriorSamplingContinuousStarCA : ContinuousStar CA := ⟨by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_star.comp continuous_eval⟩

local instance exteriorSamplingMatrixTopology : TopologicalSpace D :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing D)))))

local instance exteriorSamplingContinuousStarD : ContinuousStar D :=
  inferInstanceAs (@ContinuousStar D instTopologicalSpaceMatrix inferInstance)

omit [CompactSpace Y] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
theorem sphereConstantRing_smul (r : ℂ) (a : A) :
    sphereConstantRing (Y:=Y) (r•a)=r•sphereConstantRing a := rfl

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
theorem sphereConstantRing_bound :
    ∃ C : ℝ,∀ a : A, ‖sphereConstantRing (Y:=Y) a‖≤C*‖a‖ := by
  let f : A →ₗ[ℂ] CA := ⟨⟨sphereConstantRing,map_add sphereConstantRing⟩,sphereConstantRing_smul⟩
  obtain ⟨L,_,hL⟩ := SemilinearMapClass.bound_of_continuous f sphereConstantRing_continuous
  exact ⟨L,hL⟩

def constantLoop (u : C(LoopCircle,A)) : C(LoopCircle,CA) :=
  loopMap (ringCLM sphereConstantRing sphereConstantRing_bound sphereConstantRing_smul) u

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
theorem constantLoop_apply (u : C(LoopCircle,A)) (t : LoopCircle) :
    constantLoop (Y:=Y) u t=sphereConstantRing (u t) := rfl

def supportedLoop (e : Matrix d d CK) (he : e*e=e) (u v : C(LoopCircle,CA)) : C(LoopCircle,D) :=
  loopMap (ringCLM (scalarSupportHom e he) (scalarSupportHom_bound e he) (scalarSupportHom_smul_complex e he)) (loopPair u v)

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
theorem supportedLoop_apply (e : Matrix d d CK) (he : e*e=e) (u v : C(LoopCircle,CA)) (z : LoopCircle) :
    supportedLoop e he u v z=scalarSupportHom e he (u z,v z) := rfl

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
theorem supportedLoop_constant (e : Matrix d d CK) (he : e*e=e) (u : C(LoopCircle,A)) (z : LoopCircle) :
    supportedLoop e he (constantLoop u) 1 z=supportedConstantRing e he (u z,1) := by
  rw [supportedLoop_apply,constantLoop_apply,supportedConstantRing_apply,map_one]
  rfl

omit [NormedAlgebra ℝ A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
theorem ringLaurentMap_scalarSupport_sharp (e L : Matrix d d CK) (he : e*e=e) (hLL : L*L=1) (heL : eᴴ*L=L*e)
    (J : CA) (a : Laurent (CA×CA)) :
    ringLaurentMap (scalarSupportHom e he) (scalarSupportHom_bound e he) (sharpLaurent (J,J) a)=
      sharpLaurent (scalarCoefficient L J) (ringLaurentMap (scalarSupportHom e he) (scalarSupportHom_bound e he) a) := by
  apply Ell1.ext
  intro g
  simp only [ringLaurentMap_apply,sharpLaurent_apply]
  exact scalarSupportHom_sharp e L he hLL heL J (a g⁻¹)

omit [NormedAlgebra ℝ A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
theorem sampledLaurent_supported (e L : Matrix d d CK) (he : e*e=e) (hLL : L*L=1) (heL : eᴴ*L=L*e)
    (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (N : ℕ) (J : CA) (u v : C(LoopCircle,CA))
    (r : ℕ) (h : polarSamplingGood F c (J,J) (loopPair u v) r) :
    sampledLaurent F c N (scalarCoefficient L J) (supportedLoop e he u v)=
      scalarSupportLaurent e he (sampledLaurent F c N J u) (sampledLaurent F c N J v) := by
  let f := scalarSupportHom (A:=CA) e he
  let hf := scalarSupportHom_bound (R:=A) e he
  let hlin := scalarSupportHom_smul_complex (R:=A) e he
  have hs (a : Laurent (CA×CA)) : ringLaurentMap f hf (sharpLaurent (J,J) a)=
      sharpLaurent (scalarCoefficient L J) (ringLaurentMap f hf a) :=
    ringLaurentMap_scalarSupport_sharp e L he hLL heL J a
  have hp : ∀ a : Laurent (CA×CA), (Summable fun k=>tc k • quarterDefect a (sharpLaurent (J,J) a)^k) →
      ringLaurentMap f hf (polarLaurent (J,J) a)=polarLaurent (scalarCoefficient L J) (ringLaurentMap f hf a) := by
    intro a ha
    unfold polarLaurent polarFactor
    rw [map_mul,map_add,map_one,map_nsmul,ringLaurentMap_hT f hf _ ha,
      ringLaurentMap_quarterDefect f hf hlin,hs]
  have hsource := sampledLaurent_pair F c N J J u v r h
  change _ = ringLaurentMap f hf _
  rw [← hsource]
  unfold sampledLaurent polarSampling supportedLoop
  rw [fixedSamplingLaurent_ringMap,← hp _ (polarSamplingGood_summable F c (J,J) (loopPair u v) r h),
    ringLaurentMap_trunc]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
theorem sampledLaurent_constant (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (N : ℕ) (J : A)
    (u : C(LoopCircle,A)) (r : ℕ) (h : polarSamplingGood F c J u r) :
    sampledLaurent F c N (sphereConstantRing (Y:=Y) J) (constantLoop u)=
      ringLaurentMap (sphereConstantRing (Y:=Y)) sphereConstantRing_bound (sampledLaurent F c N J u) :=
  sampledLaurent_map F c N J (sphereConstantRing (Y:=Y)) sphereConstantRing_bound sphereConstantRing_smul
    sphereConstantRing_star u r h

omit [SMulCommClass ℝ ℂ A] in
theorem sampledIndexClass_constant (m N : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (J : A) (hJ : star J=J) (hJJ : J*J=1) (u : C(LoopCircle,A)) (r : ℕ)
    (h : polarSamplingGood F c J u r) (hu : indexAdmissible m J (sampledLaurent F c N J u))
    (hc : indexAdmissible m (sphereConstantRing (Y:=Y) J) (sampledLaurent F c N (sphereConstantRing (Y:=Y) J) (constantLoop u))) :
    finiteIndexClass m (sphereConstantRing (Y:=Y) J)
      (by rw [← sphereConstantRing_star,hJ]) (by rw [← map_mul,hJJ,map_one])
      (sampledLaurent F c N (sphereConstantRing (Y:=Y) J) (constantLoop u)) hc =
    Witt.map (BottPeriodicity.constantStar Y A) (finiteIndexClass m J hJ hJJ (sampledLaurent F c N J u) hu) := by
  let f : A →+* CA := sphereConstantRing
  have hJ' : star (f J)=f J := by change star (sphereConstantRing (Y:=Y) J)=_; rw [← sphereConstantRing_star,hJ]
  have hJJ' : f J*f J=1 := by rw [← map_mul,hJJ,map_one]
  have heq := sampledLaurent_constant (Y:=Y) F c N J u r h
  have hc' : indexAdmissible m (f J) (ringLaurentMap f sphereConstantRing_bound (sampledLaurent F c N J u)) := by
    change indexAdmissible m (sphereConstantRing (Y:=Y) J) (ringLaurentMap (sphereConstantRing (Y:=Y)) sphereConstantRing_bound (sampledLaurent F c N J u))
    rw [← heq]
    exact hc
  have hm := finiteIndexClass_map f sphereConstantRing_star sphereConstantRing_bound (fun _ _=>rfl)
    m J hJ hJJ hJ' hJJ' _ hu hc'
  have hstar : ringStarHom f sphereConstantRing_star=BottPeriodicity.constantStar Y A := rfl
  rw [hstar] at hm
  change _ = Witt.map (BottPeriodicity.constantStar Y A) _
  generalize hgen : sampledLaurent F c N (sphereConstantRing (Y:=Y) J) (constantLoop u)=z at hc ⊢
  rw [hgen] at heq
  subst z
  exact hm.symm

open HermitianFormData

theorem sampledIndexClass_supported (e L : Matrix d d CK) (he : e*e=e) (hL : Lᴴ=L)
    (hLL : L*L=1) (heL : eᴴ*L=L*e)
    (m N : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (J : CA) (hJ : star J=J) (hJJ : J*J=1)
    (u v : C(LoopCircle,CA)) (r : ℕ) (h : polarSamplingGood F c (J,J) (loopPair u v) r)
    (hu : indexAdmissible m J (sampledLaurent F c N J u)) (hv : indexAdmissible m J (sampledLaurent F c N J v))
    (hp : indexAdmissible m (J,J) (pairLaurent (sampledLaurent F c N J u) (sampledLaurent F c N J v)))
    (hs : indexAdmissible m (scalarCoefficient L J) (sampledLaurent F c N (scalarCoefficient L J) (supportedLoop e he u v))) :
    Witt.flatten CA d (finiteIndexClass m (scalarCoefficient L J)
      (by change (scalarCoefficient L J)ᴴ=_; rw [scalarCoefficient_star,hL,hJ])
      (by rw [← scalarCoefficient_mul,hLL,hJJ,scalarCoefficient_one])
      (sampledLaurent F c N (scalarCoefficient L J) (supportedLoop e he u v)) hs) =
    Witt.exterior (projectionForm e L he hL hLL heL) (finiteIndexClass m J hJ hJJ (sampledLaurent F c N J u) hu)+
      Witt.exterior (projectionForm (1-e) L (by simp [mul_sub,sub_mul,he]) hL hLL
        (by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,sub_mul,Matrix.one_mul,heL,mul_sub,Matrix.mul_one]))
        (finiteIndexClass m J hJ hJJ (sampledLaurent F c N J v) hv) := by
  have heq := sampledLaurent_supported e L he hLL heL F c N J u v r h
  have hs' : indexAdmissible m (scalarCoefficient L J) (scalarSupportLaurent e he (sampledLaurent F c N J u) (sampledLaurent F c N J v)) := by
    rw [← heq]
    exact hs
  have hh := supportedIndexClass m e L he hL hLL heL J hJ hJJ _ _ hu hv hp hs'
  generalize hgen : sampledLaurent F c N (scalarCoefficient L J) (supportedLoop e he u v)=z at hs ⊢
  rw [hgen] at heq
  subst z
  exact hh

theorem sampledIndexClass_supportedConstant (e L : Matrix d d CK) (he : e*e=e) (hL : Lᴴ=L)
    (hLL : L*L=1) (heL : eᴴ*L=L*e)
    (m N : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ) (J : A) (hJ : star J=J) (hJJ : J*J=1)
    (u : C(LoopCircle,A)) (r : ℕ) (h : polarSamplingGood F c J u r)
    (hc : polarSamplingGood F c (sphereConstantRing (Y:=Y) J,sphereConstantRing (Y:=Y) J) (loopPair (constantLoop (Y:=Y) u) (1:C(LoopCircle,CA))) r)
    (hu : indexAdmissible m J (sampledLaurent F c N J u))
    (huc : indexAdmissible m (sphereConstantRing (Y:=Y) J) (sampledLaurent F c N (sphereConstantRing (Y:=Y) J) (constantLoop u)))
    (hp : indexAdmissible m (sphereConstantRing (Y:=Y) J,sphereConstantRing (Y:=Y) J)
      (pairLaurent (sampledLaurent F c N (sphereConstantRing (Y:=Y) J) (constantLoop u))
        (sampledLaurent F c N (sphereConstantRing (Y:=Y) J) (1:C(LoopCircle,CA)))))
    (hs : indexAdmissible m (scalarCoefficient L (sphereConstantRing (Y:=Y) J))
      (sampledLaurent F c N (scalarCoefficient L (sphereConstantRing (Y:=Y) J)) (supportedLoop e he (constantLoop u) 1))) :
    Witt.flatten CA d (finiteIndexClass m (scalarCoefficient L (sphereConstantRing (Y:=Y) J))
      (supportedPairing_star L hL J hJ) (supportedPairing_sq L hLL J hJJ)
      (sampledLaurent F c N (scalarCoefficient L (sphereConstantRing (Y:=Y) J)) (supportedLoop e he (constantLoop u) 1)) hs)=
    Witt.exterior (projectionForm e L he hL hLL heL)
      (Witt.map (BottPeriodicity.constantStar Y A) (finiteIndexClass m J hJ hJJ (sampledLaurent F c N J u) hu)) := by
  let K : CA := sphereConstantRing J
  have hK : star K=K := by change star (sphereConstantRing (Y:=Y) J)=_; rw [← sphereConstantRing_star,hJ]
  have hKK : K*K=1 := by unfold K; rw [← map_mul,hJJ,map_one]
  have hv : indexAdmissible m K (sampledLaurent F c N K 1) := by
    rw [sampledLaurent_one F c N K hKK]
    exact indexAdmissible_one m K hK hKK
  have hz : finiteIndexClass m K hK hKK (sampledLaurent F c N K 1) hv=0 := by
    have heq := sampledLaurent_one F c N K hKK
    generalize hgen : sampledLaurent F c N K (1:C(LoopCircle,CA))=z at hv ⊢
    rw [hgen] at heq
    subst z
    exact finiteIndexClass_one m K hK hKK hv
  have hh := sampledIndexClass_supported e L he hL hLL heL m N F c K hK hKK (constantLoop u) 1 r hc huc hv hp hs
  rw [hz,map_zero,add_zero] at hh
  have hx := sampledIndexClass_constant (Y:=Y) m N F c J hJ hJJ u r h hu huc
  rw [hx] at hh
  exact hh

def constantRelativePair {J : A} (x : RelativePair (ContinuousMap.const LoopCircle J)) :
    RelativePair (ContinuousMap.const LoopCircle (sphereConstantRing (Y:=Y) J)) := by
  refine ⟨(constantLoop x.u,constantLoop x.v),?_,?_,?_⟩
  · apply ContinuousMap.ext
    intro t
    change sphereConstantRing (Y:=Y) (x.u t)*sphereConstantRing (x.v t)=1
    rw [← map_mul,show x.u t*x.v t=1 from congrArg (fun a : C(LoopCircle,A)=>a t) x.uv,map_one]
  · apply ContinuousMap.ext
    intro t
    change sphereConstantRing (Y:=Y) (x.v t)*sphereConstantRing (x.u t)=1
    rw [← map_mul,show x.v t*x.u t=1 from congrArg (fun a : C(LoopCircle,A)=>a t) x.vu,map_one]
  · apply ContinuousMap.ext
    intro t
    change star (sphereConstantRing (Y:=Y) (x.u t))*sphereConstantRing J*sphereConstantRing (x.u t)=sphereConstantRing J
    rw [← sphereConstantRing_star,← map_mul,← map_mul]
    congr 1
    exact congrArg (fun a : C(LoopCircle,A)=>a t) x.unitary

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℂ A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
theorem constantRelativePair_u {J : A} (x : RelativePair (ContinuousMap.const LoopCircle J)) :
    (constantRelativePair (Y:=Y) x).u=constantLoop x.u := rfl

def supportedRelativePair (e L : Matrix d d CK) (he : e*e=e) (hLL : L*L=1) (heL : eᴴ*L=L*e)
    {J : CA} (hJJ : J*J=1) (x y : RelativePair (ContinuousMap.const LoopCircle J)) :
    RelativePair (ContinuousMap.const LoopCircle (scalarCoefficient L J)) := by
  refine ⟨(supportedLoop e he x.u y.u,supportedLoop e he x.v y.v),?_,?_,?_⟩
  · apply ContinuousMap.ext
    intro t
    let f := scalarSupportHom (A:=CA) e he
    change f (x.u t,y.u t)*f (x.v t,y.v t)=1
    rw [← map_mul]
    have h : (x.u t,y.u t)*(x.v t,y.v t)=1 := Prod.ext
      (congrArg (fun a : C(LoopCircle,CA)=>a t) x.uv)
      (congrArg (fun a : C(LoopCircle,CA)=>a t) y.uv)
    rw [h,map_one]
  · apply ContinuousMap.ext
    intro t
    let f := scalarSupportHom (A:=CA) e he
    change f (x.v t,y.v t)*f (x.u t,y.u t)=1
    rw [← map_mul]
    have h : (x.v t,y.v t)*(x.u t,y.u t)=1 := Prod.ext
      (congrArg (fun a : C(LoopCircle,CA)=>a t) x.vu)
      (congrArg (fun a : C(LoopCircle,CA)=>a t) y.vu)
    rw [h,map_one]
  · apply ContinuousMap.ext
    intro t
    let f := scalarSupportHom (A:=CA) e he
    let M := scalarCoefficient L J
    let U := f (x.u t,y.u t)
    let V := f (x.v t,y.v t)
    change star U*M*U=M
    have hM : M*M=1 := by unfold M; rw [← scalarCoefficient_mul,hLL,hJJ,scalarCoefficient_one]
    have hsharp : V=M*star U*M := by
      unfold M
      dsimp only [U,V,f]
      simpa only [Prod.fst,Prod.snd,relativePair_sharp J hJJ,Matrix.star_eq_conjTranspose] using
        (scalarSupportHom_sharp e L he hLL heL J (x.u t,y.u t))
    have hVU : V*U=1 := by
      unfold V U
      rw [← map_mul]
      have h : (x.v t,y.v t)*(x.u t,y.u t)=1 := Prod.ext
        (congrArg (fun a : C(LoopCircle,CA)=>a t) x.vu)
        (congrArg (fun a : C(LoopCircle,CA)=>a t) y.vu)
      rw [h,map_one]
    rw [hsharp] at hVU
    calc star U*M*U = M*(M*star U*M*U) := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,hM,Matrix.one_mul]
         _ = M := by rw [hVU,mul_one]

def supportedConstantRelativePair (e L : Matrix d d CK) (he : e*e=e) (hLL : L*L=1) (heL : eᴴ*L=L*e)
    {J : A} (hJJ : J*J=1) (x : RelativePair (ContinuousMap.const LoopCircle J)) :
    RelativePair (ContinuousMap.const LoopCircle (scalarCoefficient L (sphereConstantRing (Y:=Y) J))) :=
  supportedRelativePair e L he hLL heL (by rw [← map_mul,hJJ,map_one])
    (constantRelativePair x) (RelativePair.one (ContinuousMap.const LoopCircle (sphereConstantRing J)))

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
theorem supportedConstantRelativePair_u (e L : Matrix d d CK) (he : e*e=e) (hLL : L*L=1) (heL : eᴴ*L=L*e)
    {J : A} (hJJ : J*J=1) (x : RelativePair (ContinuousMap.const LoopCircle J)) :
    (supportedConstantRelativePair e L he hLL heL hJJ x).u=supportedLoop e he (constantLoop x.u) 1 := rfl

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
theorem supportedClutch_is_supportedRelativePair (e L : Matrix d d CK) (he : e*e=e) (hL : Lᴴ=L)
    (hLL : L*L=1) (heL : eᴴ*L=L*e) {P J : A} {F : C(I×LoopCircle,A)}
    (hP : P*P=P) (hPJ : star P*J=J*P) (hJ : star J=J) (hJJ : J*J=1)
    (a : CylinderTransport P J F) (ht : ∀ z,F (1,z)=P) :
    (supportedCylinderTransport e L he hLL heL hJJ a).clutch
      (supportedProjection_sq e he P hP) (supportedProjection_orthogonal e L heL P J hPJ)
      (supportedPairing_star L hL J hJ) (supportedPairing_sq L hLL J hJJ)
      (supportedCylinderTransport_top e he ht) =
    supportedConstantRelativePair e L he hLL heL hJJ (a.clutch hP hPJ hJ hJJ ht) := by
  apply Subtype.ext
  apply Prod.ext
  · apply ContinuousMap.ext
    intro z
    change _ = supportedLoop e he (constantLoop (a.clutch hP hPJ hJ hJJ ht).u) 1 z
    rw [supportedCylinderTransport_clutch_u e L he hL hLL heL hP hPJ hJ hJJ a ht z,supportedLoop_constant]
  · apply ContinuousMap.ext
    intro z
    change _ = supportedLoop e he (constantLoop (a.clutch hP hPJ hJ hJJ ht).v) 1 z
    rw [supportedCylinderTransport_clutch_v e L he hL hLL heL hP hPJ hJ hJJ a ht z,supportedLoop_constant]

end Novikov.BottIndex

namespace Novikov.BottIndex

universe u

variable {Y d : Type} {A : Type u} [TopologicalSpace Y] [CompactSpace Y]
    [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]
    [SMulCommClass ℝ ℂ A] [Fintype d] [DecidableEq d]

local notation "CA" => C(Y,A)
local notation "CK" => C(Y,ℂ)
local notation "D" => Matrix d d CA

attribute [local instance] exteriorSamplingContinuousStarCA exteriorSamplingMatrixTopology exteriorSamplingContinuousStarD

def supportedSamplingFamilies (e L : Matrix d d CK) (he : e*e=e) (hL : Lᴴ=L)
    (hLL : L*L=1) (heL : eᴴ*L=L*e) {J : A} (hJ : star J=J) (hJJ : J*J=1)
    (x : RelativePair (ContinuousMap.const LoopCircle J)) : List IndexLoopFamily.{u} := by
  let K : CA := sphereConstantRing J
  have hK : star K=K := by change star (sphereConstantRing (Y:=Y) J)=_; rw [← sphereConstantRing_star,hJ]
  have hKK : K*K=1 := by unfold K; rw [← map_mul,hJJ,map_one]
  let z : RelativePair (ContinuousMap.const LoopCircle K) := constantRelativePair x
  let z₀ : RelativePair (ContinuousMap.const LoopCircle K) := RelativePair.one _
  let M := scalarCoefficient L K
  let y : RelativePair (ContinuousMap.const LoopCircle M) := supportedConstantRelativePair e L he hLL heL hJJ x
  exact [indexFamilyOfRelativePair J hJ hJJ x,
    indexFamilyOfRelativePair K hK hKK z,
    indexFamilyOfRelativePair (K,K) (Prod.ext hK hK) (Prod.ext hKK hKK) (relativePairProduct z z₀),
    indexFamilyOfRelativePair M (supportedPairing_star L hL J hJ) (supportedPairing_sq L hLL J hJJ) y]

theorem sampledIndexClass_of_supportedSamplingFamilies (e L : Matrix d d CK) (he : e*e=e) (hL : Lᴴ=L)
    (hLL : L*L=1) (heL : eᴴ*L=L*e) {J : A} (hJ : star J=J) (hJJ : J*J=1)
    (x : RelativePair (ContinuousMap.const LoopCircle J))
    (m N N₀ r : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (hN : N₀ ≤ N) (hm : 4 * N ≤ m)
    (hgood : ∀ s ∈ supportedSamplingFamilies e L he hL hLL heL hJ hJJ x, IndexLoopFamily.Good s r F c N₀) :
    let M := scalarCoefficient L (sphereConstantRing (Y:=Y) J)
    let y := supportedConstantRelativePair e L he hLL heL hJJ x
    ∃ (hx : indexAdmissible m J (sampledLaurent F c N J x.u))
      (hy : indexAdmissible m M (sampledLaurent F c N M y.u)),
      Witt.flatten CA d (finiteIndexClass m M (supportedPairing_star L hL J hJ)
        (supportedPairing_sq L hLL J hJJ) (sampledLaurent F c N M y.u) hy) =
      Witt.exterior (HermitianFormData.projectionForm e L he hL hLL heL)
        (Witt.map (BottPeriodicity.constantStar Y A) (finiteIndexClass m J hJ hJJ (sampledLaurent F c N J x.u) hx)) := by
  dsimp only
  let K : CA := sphereConstantRing J
  have hK : star K=K := by change star (sphereConstantRing (Y:=Y) J)=_; rw [← sphereConstantRing_star,hJ]
  have hKK : K*K=1 := by unfold K; rw [← map_mul,hJJ,map_one]
  let z : RelativePair (ContinuousMap.const LoopCircle K) := constantRelativePair x
  let z₀ : RelativePair (ContinuousMap.const LoopCircle K) := RelativePair.one _
  let M := scalarCoefficient L K
  let y : RelativePair (ContinuousMap.const LoopCircle M) := supportedConstantRelativePair e L he hLL heL hJJ x
  let a := indexFamilyOfRelativePair J hJ hJJ x
  let b := indexFamilyOfRelativePair K hK hKK z
  let p := indexFamilyOfRelativePair (K,K) (Prod.ext hK hK) (Prod.ext hKK hKK) (relativePairProduct z z₀)
  let t := indexFamilyOfRelativePair M (supportedPairing_star L hL J hJ) (supportedPairing_sq L hLL J hJJ) y
  have hg : ∀ s∈[a,b,p,t],s.Good r F c N₀ := hgood
  have ha := hg a (by simp)
  have hb := hg b (by simp)
  have hp := hg p (by simp)
  have ht := hg t (by simp)
  have h₀ : polarSamplingGood F c J x.u r := ha.1 0
  have h₁ : indexAdmissible m J (sampledLaurent F c N J x.u) := ha.2 N hN m hm 0
  have h₂ : indexAdmissible m K (sampledLaurent F c N K (constantLoop x.u)) := hb.2 N hN m hm 0
  have h₃ : polarSamplingGood F c (K,K) (loopPair (constantLoop x.u) (1:C(LoopCircle,CA))) r := hp.1 0
  have h₄ : indexAdmissible m (K,K) (sampledLaurent F c N (K,K) (loopPair (constantLoop x.u) (1:C(LoopCircle,CA)))) := hp.2 N hN m hm 0
  have h₅ : indexAdmissible m M (sampledLaurent F c N M y.u) := ht.2 N hN m hm 0
  rw [sampledLaurent_pair F c N K K _ _ r h₃] at h₄
  exact ⟨h₁,h₅,sampledIndexClass_supportedConstant e L he hL hLL heL m N F c J hJ hJJ x.u r h₀ h₃ h₁ h₂ h₄ h₅⟩

end Novikov.BottIndex
