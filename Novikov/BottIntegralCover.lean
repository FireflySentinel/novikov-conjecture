module

public import Novikov.BottSphereSquareForms
public import Novikov.BottCompareSphericalSums
public import Novikov.BottExteriorSampling

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct unitInterval
open Matrix Bost

namespace Novikov.BottIndex

open BottPeriodicity HermitianFormData

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] [SMulCommClass ℝ ℂ R]

local notation "A" => C(Sphere,R)
local notation "B" => C(Sphere,A)
local notation "K" => C(Sphere,ℂ)
local instance integralCoverStar : ContinuousStar A :=
  ⟨by apply ContinuousMap.continuous_of_continuous_uncurry; exact continuous_star.comp continuous_eval⟩

local instance integralCoverMatrixTopology (k : Type*) [Fintype k] [DecidableEq k] : TopologicalSpace (Matrix k k A) :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
      (Matrix.linftyOpNormedRing : NormedRing (Matrix k k A))))))

local instance integralCoverMatrixStar (k : Type*) [Fintype k] [DecidableEq k] :
    ContinuousStar (Matrix k k A) :=
  inferInstanceAs (@ContinuousStar (Matrix k k A) instTopologicalSpaceMatrix inferInstance)

def constantPairedOneDim (p : C(Sphere,R)) (J : R) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*constantStar Sphere R J=constantStar Sphere R J*p)
    : HermitianFormData A (Fin 1) :=
  oneDimForm p (constantStar Sphere R J) hp
    ((map_star (constantStar Sphere R) J).symm.trans (congrArg (constantStar Sphere R) hJ))
    ((map_mul (constantStar Sphere R) J J).symm.trans (congrArg (constantStar Sphere R) hJJ)) hpJ

section InnerClass

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem innerSupported_class (p : C(Sphere,R)) (J : R) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*constantStar Sphere R J=constantStar Sphere R J*p)
    {d : Type} [Fintype d] [DecidableEq d]
    (e L : Matrix d d C(Sphere,ℂ)) (he : e*e=e) (hL : Lᴴ=L) (hLL : L*L=1) (heL : eᴴ*L=L*e)
    (a : CylinderTransport (p OnePoint.infty) J (sphereCylinder p))
    :
    Witt.ofData (innerSupported J hJ hJJ p hp hpJ e L he hL hLL heL a).data=
      Witt.map (sphereSwapEquiv (R:=R)).toNonUnitalStarRingHom
        (Witt.exterior (projectionForm e L he hL hLL heL)
          (Witt.map (constantStar Sphere A) (Witt.ofData (constantPairedOneDim p J hp hJ hJJ hpJ)))) := by
  rw [innerSupported_data,← Witt.map_ofData,coefficientForm_class]
  have hh := Witt.map_ofData (constantStar Sphere A) (constantPairedOneDim p J hp hJ hJJ hpJ)
  rw [hh,Witt.exterior_ofData]
  congr 3
  unfold constantPairedOneDim
  rw [oneDim_map]

theorem innerSupported_index (p : C(Sphere,R)) (J : R) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*constantStar Sphere R J=constantStar Sphere R J*p)
    {d : Type} [Fintype d] [DecidableEq d]
    (e L : Matrix d d C(Sphere,ℂ)) (he : e*e=e) (hL : Lᴴ=L) (hLL : L*L=1) (heL : eᴴ*L=L*e)
    (a : CylinderTransport (p OnePoint.infty) J (sphereCylinder p))
    (m N N₀ r : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (hN : N₀≤N) (hm : 4*N ≤ m)
    (hgood : ∀ s∈supportedSamplingFamilies e L he hL hLL heL hJ hJJ
      (innerSourcePair J hJ hJJ p hp hpJ a),s.Good r F c N₀)
    (h : indexAdmissible m (innerSupported J hJ hJJ p hp hpJ e L he hL hLL heL a).pairing
      (sampledLaurent F c N (innerSupported J hJ hJJ p hp hpJ e L he hL hLL heL a).pairing
        (innerSupported J hJ hJJ p hp hpJ e L he hL hLL heL a).clutch.u)) :
    ∃ hz : indexAdmissible m J (sampledLaurent F c N J (innerSourcePair J hJ hJJ p hp hpJ a).u),
      (innerSupported J hJ hJJ p hp hpJ e L he hL hLL heL a).index m N F c h=
        (1:ℚ)⊗ₜ[ℤ] Witt.exterior (projectionForm e L he hL hLL heL)
          (Witt.map (constantStar Sphere R)
            (finiteIndexClass m J hJ hJJ (sampledLaurent F c N J (innerSourcePair J hJ hJJ p hp hpJ a).u) hz)) := by
  let z := innerSourcePair J hJ hJJ p hp hpJ a
  let S := innerSupported J hJ hJJ p hp hpJ e L he hL hLL heL a
  let M := scalarCoefficient L (sphereConstantRing (Y:=Sphere) J)
  let y := supportedConstantRelativePair e L he hLL heL hJJ z
  have hu : S.clutch.u=y.u := by
    apply ContinuousMap.ext
    intro w
    change (innerSupported J hJ hJJ p hp hpJ e L he hL hLL heL a).clutch.u w=
      (supportedConstantRelativePair e L he hLL heL hJJ z).u w
    rw [innerSupported_clutch J hJ hJJ p hp hpJ e L he hL hLL heL a w,
      supportedConstantRelativePair_u,supportedLoop_constant]
  obtain ⟨hz,hy,hi⟩ := sampledIndexClass_of_supportedSamplingFamilies e L he hL hLL heL hJ hJJ z m N N₀ r F c hN hm hgood
  refine ⟨hz,?_⟩
  unfold SphericalForm.index sampledMatrixIndex
  change (1:ℚ)⊗ₜ[ℤ] Witt.flatten A d (finiteIndexClass m M S.selfAdjoint S.involution
    (sampledLaurent F c N M S.clutch.u) h)=_
  rw [← hi]
  generalize hgen : S.clutch.u=u at h ⊢
  rw [hgen] at hu
  subst u
  rfl

end InnerClass

omit [SMulCommClass ℝ ℂ R] in
theorem sampledMatrixIndex_zero_of_loop_eq_one {d : Type} [Fintype d] [DecidableEq d]
    (J : Matrix d d A) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (m N : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ)
    (u : C(LoopCircle,Matrix d d A)) (h0 : u=1)
    (h : indexAdmissible m J (sampledLaurent F c N J u)) :
    sampledMatrixIndex m N F c J hJ hJJ u h=0 := by
  subst u
  exact sampledMatrixIndex_one m N F c J hJ hJJ h

theorem beta_preimage_of_integralSwap (p : C(Sphere,R)) (J : R) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*constantStar Sphere R J=constantStar Sphere R J*p)
   {δ : ℝ} (hδ : 0<δ)
    (hswap : Witt.map (sphereSwapEquiv (R:=R)).toNonUnitalStarRingHom
      (betaExterior A hδ (Witt.ofData (constantPairedOneDim p J hp hJ hJJ hpJ)))=
      betaExterior A hδ (Witt.ofData (constantPairedOneDim p J hp hJ hJJ hpJ))) :
    ∃ w : RationalWitt R, betaRational R hδ w=(1:ℚ)⊗ₜ[ℤ] Witt.ofData (constantPairedOneDim p J hp hJ hJJ hpJ) := by
  let K₀ := constantStar Sphere R J
  let hK : star K₀=K₀ := (map_star (constantStar Sphere R) J).symm.trans (congrArg (constantStar Sphere R) hJ)
  let hKK : K₀*K₀=1 := (map_mul (constantStar Sphere R) J J).symm.trans (congrArg (constantStar Sphere R) hJJ)
  let a₁ := outerLine p K₀ hp hK hKK hpJ hδ
  let a₀ := outerRef p K₀ hp hK hKK hpJ
  obtain ⟨U⟩ := exists_coefficientTransport J p hp hpJ
  let z := innerSourcePair J hJ hJJ p hp hpJ U
  let L := Cut.scalarPairingFamily
  let e₁ := Cut.scalarLineFamily hδ
  let e₀ := Column.third K
  have hL : Lᴴ=L := Cut.scalarPairingFamily_star
  have hLL : L*L=1 := Cut.scalarPairingFamily_sq
  have he₁ : e₁*e₁=e₁ := Cut.scalarLineFamily_idem hδ
  have he₀ : e₀*e₀=e₀ := Cut.scalarThird_idem
  have he₁L : e₁ᴴ*L=L*e₁ := Cut.scalarLineFamily_orthogonal hδ
  have he₀L : e₀ᴴ*L=L*e₀ := Cut.third_orthogonal 1
  let b₁ := innerSupported J hJ hJJ p hp hpJ e₁ L he₁ hL hLL he₁L U
  let b₀ := innerSupported J hJ hJJ p hp hpJ e₀ L he₀ hL hLL he₀L U
  have ha : betaExterior A hδ (Witt.ofData (constantPairedOneDim p J hp hJ hJJ hpJ))=
      Witt.ofData a₁.data-Witt.ofData a₀.data :=
    betaExterior_oneDim_class p K₀ hp hK hKK hpJ hδ
  have hb₁ := innerSupported_class p J hp hJ hJJ hpJ e₁ L he₁ hL hLL he₁L U
  have hb₀ := innerSupported_class p J hp hJ hJJ hpJ e₀ L he₀ hL hLL he₀L U
  have hb : Witt.map (sphereSwapEquiv (R:=R)).toNonUnitalStarRingHom
      (betaExterior A hδ (Witt.ofData (constantPairedOneDim p J hp hJ hJJ hpJ)))=
      Witt.ofData b₁.data-Witt.ofData b₀.data := by
    simp only [betaExterior,AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,map_sub]
    rw [hb₁,hb₀]
    rfl
  have hsum : Witt.ofData a₁.data+Witt.ofData b₀.data=Witt.ofData a₀.data+Witt.ofData b₁.data := by
    rw [hb,ha] at hswap
    exact (sub_eq_sub_iff_add_eq_add.mp hswap.symm).trans (add_comm _ _)
  let P := lineLiftBase p
  let J' := lineLiftPairing K₀
  have hP : P*P=P := lineLiftBase_idem p hp
  have hJ' : J'ᴴ=J' := lineLiftPairing_star K₀ hK
  have hJJ' : J'*J'=1 := lineLiftPairing_sq K₀ hKK
  have hPJ' : Pᴴ*J'=J'*P := lineLiftBase_orthogonal p K₀ hpJ
  let sp := negativePhaseIndexFamily P J' hP hJ' hJJ' hPJ'
  let s₁ := supportedSamplingFamilies e₁ L he₁ hL hLL he₁L hJ hJJ z
  let s₀ := supportedSamplingFamilies e₀ L he₀ hL hLL he₀L hJ hJJ z
  obtain ⟨r,N,m,F,c,hN,hm,hgood,ha₁,hb₀',ha₀,hb₁',hi⟩ :=
    compareSphericalSums a₁ b₀ a₀ b₁ hsum (sp::(s₁++s₀))
  have hI₁ : a₁.index m N F c ha₁=(1:ℚ)⊗ₜ[ℤ] Witt.ofData (constantPairedOneDim p J hp hJ hJJ hpJ) := by
    have ht := sampledMatrixIndex_negativePhase m N F c hm hN P J' hP hJ' hJJ' hPJ' a₁.clutch
      (outerLine_clutch_u p K₀ hp hK hKK hpJ hδ) r (hgood sp (by simp)) ha₁
    rw [lineLiftBase_class p K₀ hp hK hKK hpJ] at ht
    exact ht
  have hI₀ : a₀.index m N F c ha₀=0 :=
    sampledMatrixIndex_zero_of_loop_eq_one a₀.pairing a₀.selfAdjoint a₀.involution m N F c
      a₀.clutch.u (outerRef_clutch_u p K₀ hp hK hKK hpJ) ha₀
  have hg₁ (s) (hs : s∈s₁) := hgood s (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hs)))
  have hg₀ (s) (hs : s∈s₀) := hgood s (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hs)))
  obtain ⟨hz₁,hbI₁⟩ := innerSupported_index p J hp hJ hJJ hpJ e₁ L he₁ hL hLL he₁L U m N N r F c le_rfl hm hg₁ hb₁'
  obtain ⟨hz₀,hbI₀⟩ := innerSupported_index p J hp hJ hJJ hpJ e₀ L he₀ hL hLL he₀L U m N N r F c le_rfl hm hg₀ hb₀'
  let w := finiteIndexClass m J hJ hJJ (sampledLaurent F c N J z.u) hz₁
  refine ⟨(1:ℚ)⊗ₜ[ℤ] w,?_⟩
  rw [hI₁,hI₀,hbI₀,hbI₁,zero_add] at hi
  rw [betaRational_tmul,betaExterior]
  change (1:ℚ)⊗ₜ[ℤ] (Witt.exterior (Cut.lineForm hδ) (Witt.map (constantStar Sphere R) w)-
    Witt.exterior Cut.scalarReferenceForm (Witt.map (constantStar Sphere R) w))=_
  rw [TensorProduct.tmul_sub]
  exact sub_eq_of_eq_add hi.symm

end Novikov.BottIndex
