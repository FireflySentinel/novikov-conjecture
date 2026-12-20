module

public import Novikov.AssemblyConeFacet
public import Novikov.AssemblyConeEdge
public import Novikov.BanachStableSpectrum
public import Novikov.BanachPathCone

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex Opposite
open scoped unitInterval

namespace Novikov.Banach

open AdditiveAdjoint ConePair LTheory RationalStableSemiSimplicialData

theorem ringCompatible {R S : Type} [Ring R] [StarRing R] [Ring S] [StarRing S] (f : R →+* S)
    (h : ∀ x, f (star x)=star (f x)) : ∀ {X Y : SingleObj R} (g : X ⟶ Y),
      (ringFunctor f).map ((singleObjAdjointData R).adj X Y g)=
        (singleObjAdjointData S).adj ((ringFunctor f).obj X) ((ringFunctor f).obj Y) ((ringFunctor f).map g) :=
  fun g => h g

theorem ringMap_generator {R S : Type} [Ring R] [StarRing R] [Ring S] [StarRing S] (f : R →+* S)
    (h : ∀ x, f (star x)=star (f x)) (k : ℤ) (n : ℕ) (j : ℤ) (hj : (n:ℤ)-k=j)
    (A : stageAd (singleObjAdjointData R) k n) (B : stageAd (singleObjAdjointData S) k n)
    (hB : B.val=mapProjectiveAdData (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
      (ringCompatible f h) A.val) :
    (stableRingChainMap f h).f j
        ((canonicalProjectiveStableData (singleObjAdjointData R)).stableGenerator k n j hj A)=
      (canonicalProjectiveStableData (singleObjAdjointData S)).stableGenerator k n j hj B := by
  subst j
  obtain ⟨B',hB',e⟩ := projectiveStableMapOfValidity_spec (ringFunctor f) (singleObjAdjointData R)
    (singleObjAdjointData S) (ringCompatible f h)
    (strictProjectiveAdTransport (ringFunctor f) _ _ (ringCompatible f h)) k n A
  obtain rfl : B'=B := Subtype.ext (hB'.trans hB.symm)
  exact e

theorem ringMap_generatorHom {R S : Type} [Ring R] [StarRing R] [Ring S] [StarRing S] (f : R →+* S)
    (h : ∀ x, f (star x)=star (f x)) (k : ℤ) (n : ℕ) (j : ℤ) (hj : (n:ℤ)-k=j)
    (A : stageAd (singleObjAdjointData R) k n) (B : stageAd (singleObjAdjointData S) k n)
    (hB : B.val=mapProjectiveAdData (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
      (ringCompatible f h) A.val) :
    (canonicalProjectiveStableData (singleObjAdjointData R)).stableGeneratorHom k n j hj A ≫
        (stableRingChainMap f h).f j=
      (canonicalProjectiveStableData (singleObjAdjointData S)).stableGeneratorHom k n j hj B := by
  apply rationalSource_hom_ext
  change (stableRingChainMap f h).f j
    ((canonicalProjectiveStableData (singleObjAdjointData R)).stableGeneratorHom k n j hj A (ULift.up 1))=
      (canonicalProjectiveStableData (singleObjAdjointData S)).stableGeneratorHom k n j hj B (ULift.up 1)
  exact (congrArg ((stableRingChainMap f h).f j) (stableGeneratorHom_one _ _ _ _ _ _)).trans
    ((ringMap_generator f h k n j hj A B hB).trans (stableGeneratorHom_one _ _ _ _ _ _).symm)

universe u in
theorem homology_boundary (C : ChainComplex (ModuleCat.{u} ℚ) ℤ) (n : ℤ) {A : ModuleCat.{u} ℚ}
    (w : A ⟶ C.X n) (hw : w ≫ C.d n (n-1)=0)
    (h : C.liftCycles w (n-1) ((ComplexShape.down ℤ).next_eq' (previousChainDegree n)) hw ≫
      C.homologyπ n=0) (a : A) : ∃ u : C.X (n+1), C.d (n+1) n u=w a := by
  let S := ShortComplex.mk (C.toCycles (n+1) n) (C.homologyπ n) (C.toCycles_comp_homologyπ _ _)
  have exact : S.Exact := S.exact_of_g_is_cokernel (C.homologyIsCokernel (n+1) n (by simp))
  have hc := ConcreteCategory.congr_hom h a
  obtain ⟨u,hu⟩ := (ShortComplex.moduleCat_exact_iff S).mp exact _ hc
  refine ⟨u,?_⟩
  have l := ConcreteCategory.congr_hom (C.toCycles_i (n+1) n) u
  have r := ConcreteCategory.congr_hom
    (C.liftCycles_i w (n-1) ((ComplexShape.down ℤ).next_eq' (previousChainDegree n)) hw) a
  exact l.symm.trans ((congrArg (C.iCycles n) hu).trans r)

universe u in
theorem pushed_boundary {K L : ChainComplex (ModuleCat.{u} ℚ) ℤ} (n : ℤ) (χ : K ⟶ L) {A : ModuleCat.{u} ℚ}
    (w : A ⟶ K.X n) (hw : w ≫ K.d n (n-1)=0)
    (h : K.liftCycles w (n-1) ((ComplexShape.down ℤ).next_eq' (previousChainDegree n)) hw ≫
      K.homologyπ n=0) (a : A) : ∃ v : L.X (n+1), L.d (n+1) n v=(w ≫ χ.f n) a := by
  have pushed := congrArg (fun t => t ≫ homologyMap χ n) h
  simp only [zero_comp,Category.assoc,homologyπ_naturality,liftCycles_comp_cyclesMap_assoc] at pushed
  have cycle : (w ≫ χ.f n) ≫ L.d n (n-1)=0 := by
    rw [Category.assoc,χ.comm,← Category.assoc,hw,zero_comp]
  exact homology_boundary L n _ cycle pushed a

abbrev ComplexCone := pathBoundaryAlgebra (A:=ℂ) ({1} : Set I)

abbrev complexConeEnd : ComplexCone →⋆ₙₐ[ℂ] ℂ := pathBoundaryEvaluation (A:=ℂ) {1} 0

abbrev ConeRing := Unitization ℂ ComplexCone

abbrev SuspensionRing := Unitization ℂ (nonUnitalKernel complexConeEnd)

def coneValue (t : I) : ConeRing →⋆ₐ[ℂ] ℂ := Unitization.starLift (pathBoundaryEvaluation (A:=ℂ) {1} t)

theorem coneValue_apply (t : I) (x : ConeRing) : coneValue t x=x.fst+x.snd.val t := rfl

theorem coneValue_one (x : ConeRing) : coneValue 1 x=x.fst := by
  have h : x.snd.val 1=0 := x.snd.property 1 rfl
  rw [coneValue_apply,h,add_zero]

theorem coneRing_ext {x y : ConeRing} (h : ∀ t, coneValue t x=coneValue t y) : x=y := by
  have f : x.fst=y.fst := by
    have h1 := h 1
    rwa [coneValue_one,coneValue_one] at h1
  refine Unitization.ext f (Subtype.ext (ContinuousMap.ext (fun t => ?_)))
  have ht := h t
  rw [coneValue_apply,coneValue_apply,f] at ht
  exact add_left_cancel ht

local instance coneRingCommRing : CommRing ConeRing :=
  { (inferInstance : Ring ConeRing) with
    mul_comm := fun x y => coneRing_ext (fun t => by rw [map_mul,map_mul,mul_comm]) }

def suspensionInclusion : SuspensionRing →⋆ₐ[ℂ] ConeRing :=
  Unitization.starMap (nonUnitalKernelInclusion complexConeEnd)

theorem suspensionInclusion_apply (x : SuspensionRing) :
    suspensionInclusion x=Unitization.inl x.fst+Unitization.inr x.snd.val := by
  conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq x]
  unfold suspensionInclusion
  rw [map_add,Unitization.starMap_inl,Unitization.starMap_inr,Unitization.algebraMap_eq_inl]
  rfl

theorem suspensionInclusion_injective : Function.Injective suspensionInclusion := by
  intro x y h
  rw [suspensionInclusion_apply,suspensionInclusion_apply] at h
  have f := congrArg (fun w : ConeRing => w.fst) h
  have s := congrArg (fun w : ConeRing => w.snd) h
  simp only [Unitization.fst_add,Unitization.fst_inl,Unitization.fst_inr,add_zero,
    Unitization.snd_add,Unitization.snd_inl,Unitization.snd_inr,zero_add] at f s
  exact Unitization.ext f (Subtype.ext s)

local instance suspensionRingCommRing : CommRing SuspensionRing :=
  { (inferInstance : Ring SuspensionRing) with
    mul_comm := fun x y => suspensionInclusion_injective (by rw [map_mul,map_mul,mul_comm]) }

def circlePath : C(I,ℂ) := ⟨fun t => Complex.exp (2*Real.pi*(t:ℝ)*Complex.I)-1,by fun_prop⟩

def cosinePath : C(I,ℂ) := ⟨fun t => ((Real.cos (Real.pi*(t:ℝ)) : ℂ)+1)/2,by fun_prop⟩

def twistValue (t : I) : ℂ :=
  -(Complex.exp ((Real.pi*(t:ℝ) : ℝ)*Complex.I)*
    ((Real.sin (Real.pi*(t:ℝ)) : ℂ)+(Real.cos (Real.pi*(t:ℝ)) : ℂ)^2))

theorem twistValue_continuous : Continuous twistValue := by
  unfold twistValue
  fun_prop

theorem twistValue_ne_zero (t : I) : twistValue t ≠ 0 := by
  refine neg_ne_zero.mpr (mul_ne_zero (Complex.exp_ne_zero _) ?_)
  have hs : 0 ≤ Real.sin (Real.pi*(t:ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.property.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.property.2)
  have h : 0<Real.sin (Real.pi*(t:ℝ))+Real.cos (Real.pi*(t:ℝ))^2 := by
    rcases hs.lt_or_eq with h|h
    · exact add_pos_of_pos_of_nonneg h (sq_nonneg _)
    · have p := Real.sin_sq_add_cos_sq (Real.pi*(t:ℝ))
      rw [← h] at p ⊢
      nlinarith
  exact_mod_cast h.ne'

theorem twistValue_one : twistValue 1=1 := by
  unfold twistValue
  simp [Complex.exp_pi_mul_I]

theorem twistValue_zero : twistValue 0 = -1 := by
  unfold twistValue
  simp

def coneCircle : ComplexCone := ⟨circlePath,fun t ht => by
  rw [Set.mem_singleton_iff.mp ht]
  change Complex.exp (2*Real.pi*((1:I):ℝ)*Complex.I)-1=0
  simp [Complex.exp_two_pi_mul_I]⟩

def coneCosine : ComplexCone := ⟨cosinePath,fun t ht => by
  rw [Set.mem_singleton_iff.mp ht]
  change ((Real.cos (Real.pi*((1:I):ℝ)) : ℂ)+1)/2=0
  simp⟩

def coneTwist : ComplexCone := ⟨⟨fun t => twistValue t-1,twistValue_continuous.sub continuous_const⟩,
  fun t ht => by
    rw [Set.mem_singleton_iff.mp ht]
    change twistValue 1-1=0
    rw [twistValue_one,sub_self]⟩

def coneTwistInverse : ComplexCone :=
  ⟨⟨fun t => (twistValue t)⁻¹-1,(twistValue_continuous.inv₀ twistValue_ne_zero).sub continuous_const⟩,
  fun t ht => by
    rw [Set.mem_singleton_iff.mp ht]
    change (twistValue 1)⁻¹-1=0
    rw [twistValue_one,inv_one,sub_self]⟩

def suspensionCircle : nonUnitalKernel complexConeEnd := ⟨coneCircle,by
  change Complex.exp (2*Real.pi*((0:I):ℝ)*Complex.I)-1=0
  simp⟩

def zCone : ConeRing := Unitization.inl 1+Unitization.inr coneCircle

def zSuspension : SuspensionRing := Unitization.inl 1+Unitization.inr suspensionCircle

def iCone : ConeRing := Unitization.inl Complex.I

def iSuspension : SuspensionRing := Unitization.inl Complex.I

def aCone : ConeRing := Unitization.inl ((Complex.I-1)/2)+Unitization.inr coneCosine

def wCone : ConeRing := Unitization.inl 1+Unitization.inr coneTwist

def wInverse : ConeRing := Unitization.inl 1+Unitization.inr coneTwistInverse

theorem coneValue_split (t : I) (r : ℂ) (v : ComplexCone) :
    coneValue t (Unitization.inl r+Unitization.inr v)=r+v.val t := by
  rw [coneValue_apply]
  simp

theorem coneValue_scalar (t : I) (r : ℂ) : coneValue t (Unitization.inl r)=r := by
  rw [coneValue_apply]
  simp

theorem value_z (t : I) : coneValue t zCone=Complex.exp (2*Real.pi*(t:ℝ)*Complex.I) := by
  rw [zCone,coneValue_split]
  change 1+(Complex.exp (2*Real.pi*(t:ℝ)*Complex.I)-1)=_
  ring

theorem value_i (t : I) : coneValue t iCone=Complex.I := coneValue_scalar t _

theorem value_a (t : I) : coneValue t aCone=(Complex.I+(Real.cos (Real.pi*(t:ℝ)) : ℂ))/2 := by
  rw [aCone,coneValue_split]
  change (Complex.I-1)/2+((Real.cos (Real.pi*(t:ℝ)) : ℂ)+1)/2=_
  ring

theorem value_w (t : I) : coneValue t wCone=twistValue t := by
  rw [wCone,coneValue_split]
  change 1+(twistValue t-1)=_
  ring

theorem value_w' (t : I) : coneValue t wInverse=(twistValue t)⁻¹ := by
  rw [wInverse,coneValue_split]
  change 1+((twistValue t)⁻¹-1)=_
  ring

theorem zCone_unitary : zCone*star zCone=1 := by
  refine coneRing_ext (fun t => ?_)
  rw [map_mul,map_star,map_one,value_z,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  have h : (2*Real.pi*(t:ℝ)*Complex.I : ℂ)+(starRingEnd ℂ) (2*Real.pi*(t:ℝ)*Complex.I)=0 := by
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,map_ofNat]
    ring
  rw [h,Complex.exp_zero]

theorem iCone_skew : star iCone = -iCone := by
  refine coneRing_ext (fun t => ?_)
  rw [map_star,map_neg,value_i,Complex.star_def,Complex.conj_I]

theorem iCone_square : iCone*iCone = -1 := by
  refine coneRing_ext (fun t => ?_)
  rw [map_mul,map_neg,map_one,value_i,Complex.I_mul_I]

theorem aCone_imaginary : aCone-star aCone=iCone := by
  refine coneRing_ext (fun t => ?_)
  rw [map_sub,map_star,value_a,value_i,Complex.star_def,map_div₀,map_add,Complex.conj_I,
    Complex.conj_ofReal,map_ofNat]
  ring

theorem wCone_formula : wCone=iCone*zCone-(1+zCone)*aCone := by
  refine coneRing_ext (fun t => ?_)
  rw [map_sub,map_mul,map_mul,map_add,map_one,value_w,value_i,value_z,value_a]
  unfold twistValue
  have square : Complex.exp (2*Real.pi*(t:ℝ)*Complex.I)=
      Complex.exp ((Real.pi*(t:ℝ) : ℝ)*Complex.I)^2 := by
    rw [sq,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have euler : Complex.exp ((Real.pi*(t:ℝ) : ℝ)*Complex.I)=
      (Real.cos (Real.pi*(t:ℝ)) : ℂ)+(Real.sin (Real.pi*(t:ℝ)) : ℂ)*Complex.I := by
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  have pythagoras : (Real.sin (Real.pi*(t:ℝ)) : ℂ)^2+(Real.cos (Real.pi*(t:ℝ)) : ℂ)^2=1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi*(t:ℝ))
  rw [square,euler]
  generalize (Real.sin (Real.pi*(t:ℝ)) : ℂ)=s at pythagoras ⊢
  generalize (Real.cos (Real.pi*(t:ℝ)) : ℂ)=c at pythagoras ⊢
  have i2 : Complex.I^2 = -1 := Complex.I_sq
  linear_combination (-(c+s*Complex.I)*s+s^2*(Complex.I+c)/2)*i2-((Complex.I+c)/2)*pythagoras

theorem wCone_unit : wCone*wInverse=1 := by
  refine coneRing_ext (fun t => ?_)
  rw [map_mul,map_one,value_w,value_w',mul_inv_cancel₀ (twistValue_ne_zero t)]

theorem inclusion_z : suspensionInclusion zSuspension=zCone := by
  rw [suspensionInclusion_apply,zSuspension,zCone]
  simp only [Unitization.fst_add,Unitization.fst_inl,Unitization.fst_inr,add_zero,
    Unitization.snd_add,Unitization.snd_inl,Unitization.snd_inr,zero_add]
  rfl

theorem inclusion_i : suspensionInclusion iSuspension=iCone := by
  rw [suspensionInclusion_apply,iSuspension,iCone]
  simp only [Unitization.fst_inl,Unitization.snd_inl,ZeroMemClass.coe_zero,Unitization.inr_zero,add_zero]

theorem zSuspension_unitary : zSuspension*star zSuspension=1 :=
  suspensionInclusion_injective (by rw [map_mul,map_star,map_one,inclusion_z,zCone_unitary])

theorem iSuspension_skew : star iSuspension = -iSuspension :=
  suspensionInclusion_injective (by rw [map_star,map_neg,inclusion_i,iCone_skew])

theorem iSuspension_square : iSuspension*iSuspension = -1 :=
  suspensionInclusion_injective (by rw [map_mul,map_neg,map_one,inclusion_i,iCone_square])

def coneScalar : ConeRing →+* ConeRing :=
  (Unitization.inlRingHom ℂ ComplexCone).comp (Unitization.fstHom ℂ ComplexCone).toRingHom

theorem coneScalar_star (x : ConeRing) : coneScalar (star x)=star (coneScalar x) := by
  change Unitization.inl (star x).fst=star (Unitization.inl x.fst)
  rw [Unitization.fst_star,Unitization.inl_star]

def lineValue : Unitization ℂ ℂ →⋆ₐ[ℂ] ℂ := Unitization.starLift (NonUnitalStarAlgHom.id ℂ ℂ)

def coneQuotient : ConeRing →⋆ₐ[ℂ] Unitization ℂ ℂ := Unitization.starMap complexConeEnd

theorem coneQuotient_apply (x : ConeRing) :
    coneQuotient x=Unitization.inl x.fst+Unitization.inr (complexConeEnd x.snd) := by
  conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq x]
  unfold coneQuotient
  rw [map_add,Unitization.starMap_inl,Unitization.starMap_inr,Unitization.algebraMap_eq_inl]

theorem lineValue_quotient (x : ConeRing) : lineValue (coneQuotient x)=coneValue 0 x := by
  rw [coneQuotient_apply,coneValue_apply,map_add]
  change (x.fst+0)+(0+x.snd.val 0)=_
  ring

theorem stableRingChainMap_triple {R S T U : Type} [Ring R] [StarRing R] [Ring S] [StarRing S]
    [Ring T] [StarRing T] [Ring U] [StarRing U] (f : R →+* S) (g : S →+* T) (h : T →+* U)
    (hf : ∀ x, f (star x)=star (f x)) (hg : ∀ x, g (star x)=star (g x)) (hh : ∀ x, h (star x)=star (h x))
    (k : R →+* U) (hk : ∀ x, k (star x)=star (k x)) (e : ∀ x, h (g (f x))=k x) :
    stableRingChainMap f hf ≫ stableRingChainMap g hg ≫ stableRingChainMap h hh=stableRingChainMap k hk := by
  have gh : ∀ x, (h.comp g) (star x)=star ((h.comp g) x) := fun x => by
    change h (g (star x))=star (h (g x))
    rw [hg,hh]
  have fgh : ∀ x, ((h.comp g).comp f) (star x)=star (((h.comp g).comp f) x) := fun x => by
    change h (g (f (star x)))=star (h (g (f x)))
    rw [hf,hg,hh]
  exact (congrArg (fun t => stableRingChainMap f hf ≫ t) (stableRingChainMap_comp g h hg hh)).trans
    ((stableRingChainMap_comp f (h.comp g) hf gh).trans
      (stableRingChainMap_congr _ k fgh hk (RingHom.ext e)))

theorem stableRingChainMap_pair {R S T : Type} [Ring R] [StarRing R] [Ring S] [StarRing S]
    [Ring T] [StarRing T] (f : R →+* S) (g : S →+* T)
    (hf : ∀ x, f (star x)=star (f x)) (hg : ∀ x, g (star x)=star (g x))
    (k : R →+* T) (hk : ∀ x, k (star x)=star (k x)) (e : ∀ x, g (f x)=k x) :
    stableRingChainMap f hf ≫ stableRingChainMap g hg=stableRingChainMap k hk := by
  refine (stableRingChainMap_comp f g hf hg).trans (stableRingChainMap_congr _ k _ hk (RingHom.ext e))

def coneScalarMap : stableRingChains ConeRing ⟶ stableRingChains ConeRing :=
  stableRingChainMap coneScalar coneScalar_star

def coneValueMap (t : I) : stableRingChains ConeRing ⟶ stableRingChains ℂ :=
  stableRingChainMap (coneValue t).toRingHom (map_star (coneValue t))

def lineValueMap : stableRingChains (Unitization ℂ ℂ) ⟶ stableRingChains ℂ :=
  stableRingChainMap lineValue.toRingHom (map_star lineValue)

theorem cone_quotient_value : stableUnitizationMap complexConeEnd ≫ lineValueMap=coneValueMap 0 :=
  stableRingChainMap_pair _ _ _ _ _ _ (fun w => lineValue_quotient w)

theorem cone_section_value :
    stableUnitizationMap complexConeEnd ≫ stableAugmentation ℂ ≫
      stableScalarSection (nonUnitalKernel complexConeEnd) ≫
      stableUnitizationMap (nonUnitalKernelInclusion complexConeEnd) ≫
      stableUnitizationMap complexConeEnd ≫ lineValueMap=coneValueMap 1 := by
  have qc : stableUnitizationMap complexConeEnd ≫ stableAugmentation ℂ=stableAugmentation ComplexCone :=
    stableUnitizationMap_augmentation _
  rw [← Category.assoc (stableUnitizationMap complexConeEnd) (stableAugmentation ℂ),qc,cone_quotient_value]
  have h : stableScalarSection (nonUnitalKernel complexConeEnd) ≫
        stableUnitizationMap (nonUnitalKernelInclusion complexConeEnd) ≫ coneValueMap 0=
      stableRingChainMap ((Unitization.inlRingHom ℂ ComplexCone)) Unitization.inl_star ≫ coneValueMap 0 := by
    refine (stableRingChainMap_triple _ _ _ _ _ _ ((coneValue 0).toRingHom.comp
      (Unitization.inlRingHom ℂ ComplexCone)) (fun x => ?_) (fun x => ?_)).trans
      (stableRingChainMap_pair _ _ _ _ _ _ (fun _ => rfl)).symm
    · change coneValue 0 (Unitization.inl (star x))=star (coneValue 0 (Unitization.inl x))
      rw [coneValue_scalar,coneValue_scalar]
    · change coneValue 0 (suspensionInclusion (Unitization.inl x))=coneValue 0 (Unitization.inl x)
      rw [suspensionInclusion_apply]
      simp
  rw [h]
  refine stableRingChainMap_triple _ _ _ _ _ _ _ _ (fun w => ?_)
  change coneValue 0 (Unitization.inl w.fst)=coneValue 1 w
  rw [coneValue_scalar,coneValue_one]

theorem cone_scalar_value (t : I) : coneScalarMap ≫ coneValueMap t=coneValueMap 1 := by
  refine stableRingChainMap_pair _ _ _ _ _ _ (fun w => ?_)
  change coneValue t (Unitization.inl w.fst)=coneValue 1 w
  rw [coneValue_scalar,coneValue_one]

theorem cone_augmentation_section :
    stableAugmentation (nonUnitalKernel complexConeEnd) ≫ stableScalarSection (nonUnitalKernel complexConeEnd) ≫
      stableUnitizationMap (nonUnitalKernelInclusion complexConeEnd)=
    stableUnitizationMap (nonUnitalKernelInclusion complexConeEnd) ≫ coneScalarMap := by
  have k (x : SuspensionRing) : (coneScalar.comp suspensionInclusion.toRingHom) (star x)=
      star ((coneScalar.comp suspensionInclusion.toRingHom) x) := by
    change coneScalar (suspensionInclusion (star x))=star (coneScalar (suspensionInclusion x))
    rw [map_star,coneScalar_star]
  refine (stableRingChainMap_triple _ _ _ _ _ _ (coneScalar.comp suspensionInclusion.toRingHom) k
    (fun w => ?_)).trans (stableRingChainMap_pair _ _ _ _ _ _ (fun _ => rfl)).symm
  change suspensionInclusion (Unitization.inl w.fst)=Unitization.inl (suspensionInclusion w).fst
  rw [suspensionInclusion_apply,suspensionInclusion_apply]
  simp

abbrev coneData := canonicalProjectiveStableData (singleObjAdjointData ConeRing)

abbrev suspensionData := canonicalProjectiveStableData (singleObjAdjointData SuspensionRing)

abbrev lineData := canonicalProjectiveStableData (singleObjAdjointData ℂ)

def coneLoop : stageAd (singleObjAdjointData ConeRing) 1 1 :=
  coneEdgeAd zCone iCone aCone wCone wInverse zCone_unitary iCone_skew iCone_square
    aCone_imaginary wCone_formula wCone_unit

def coneVertex : stageAd (singleObjAdjointData ConeRing) (0+1) 0 :=
  aVertex zCone iCone zCone_unitary iCone_skew iCone_square

def suspensionVertex : stageAd (singleObjAdjointData SuspensionRing) (0+1) 0 :=
  aVertex zSuspension iSuspension zSuspension_unitary iSuspension_skew iSuspension_square

theorem suspensionVertex_inclusion :
    suspensionData.stableGeneratorHom (0+1) 0 (0-1) (by omega) suspensionVertex ≫
        (stableUnitizationMap (nonUnitalKernelInclusion complexConeEnd)).f (0-1)=
      coneData.stableGeneratorHom (0+1) 0 (0-1) (by omega) coneVertex := by
  refine ringMap_generatorHom _ _ (0+1) 0 (0-1) (by omega) suspensionVertex coneVertex ?_
  have p : suspensionInclusion zSuspension*star (suspensionInclusion zSuspension)=1 := by
    rw [inclusion_z,zCone_unitary]
  have q : star (suspensionInclusion iSuspension) = -suspensionInclusion iSuspension := by
    rw [inclusion_i,iCone_skew]
  have r : suspensionInclusion iSuspension*suspensionInclusion iSuspension = -1 := by
    rw [inclusion_i,iCone_square]
  have h := map_aVertex suspensionInclusion.toRingHom (map_star suspensionInclusion)
    zSuspension iSuspension zSuspension_unitary iSuspension_skew iSuspension_square p q r
  exact (congrArg Subtype.val (aVertex_congr inclusion_z.symm inclusion_i.symm zCone_unitary iCone_skew
    iCone_square p q r)).trans h.symm

theorem coneLoop_boundary :
    coneData.stableGeneratorHom 1 1 0 (by omega) coneLoop ≫ coneData.stableChains.d 0 (0-1)=
      coneData.stableGeneratorHom (0+1) 0 (0-1) (by omega) coneVertex := by
  have h := coneData.stableGeneratorHom_edge_boundary 1 0 (by omega) coneLoop
  have f0 : (coneData.level 1).map (semiSimplexFace (0 : Fin 2)).op coneLoop=coneVertex :=
    coneEdge_face_vertex zCone iCone aCone wCone wInverse _ _ _ _ _ _
  have f1 : (coneData.level 1).map (semiSimplexFace (1 : Fin 2)).op coneLoop=
      stageZero (singleObjAdjointData ConeRing) (0+1) 0 :=
    coneEdge_face_zero zCone iCone aCone wCone wInverse _ _ _ _ _ _
  rw [f0,f1] at h
  have z : coneData.stableGeneratorHom (0+1) 0 (0-1) (by omega)
      (stageZero (singleObjAdjointData ConeRing) (0+1) 0)=0 := by
    apply rationalSource_hom_ext
    exact (stableGeneratorHom_one _ _ _ _ _ _).trans (coneData.stableGenerator_zero _ _ _ _ _ rfl)
  exact h.trans ((congrArg (fun t => coneData.stableGeneratorHom (0+1) 0 (0-1) (by omega) coneVertex-t) z).trans
    (sub_zero _))

def coneLift : ModuleCat.of ℚ (ULift.{1} ℚ) ⟶ coneData.stableChains.X 0 :=
  coneData.stableGeneratorHom 1 1 0 (by omega) coneLoop-
    coneData.stableGeneratorHom 1 1 0 (by omega) coneLoop ≫ coneScalarMap.f 0

theorem coneLift_boundary :
    coneLift ≫ coneData.stableChains.d 0 (0-1)=
      suspensionData.stableGeneratorHom (0+1) 0 (0-1) (by omega) suspensionVertex ≫
          (stableUnitizationMap (nonUnitalKernelInclusion complexConeEnd)).f (0-1)-
        suspensionData.stableGeneratorHom (0+1) 0 (0-1) (by omega) suspensionVertex ≫
          (stableAugmentation (nonUnitalKernel complexConeEnd)).f (0-1) ≫
          (stableScalarSection (nonUnitalKernel complexConeEnd)).f (0-1) ≫
          (stableUnitizationMap (nonUnitalKernelInclusion complexConeEnd)).f (0-1) := by
  have h : (stableAugmentation (nonUnitalKernel complexConeEnd)).f (0-1) ≫
        (stableScalarSection (nonUnitalKernel complexConeEnd)).f (0-1) ≫
        (stableUnitizationMap (nonUnitalKernelInclusion complexConeEnd)).f (0-1)=
      (stableUnitizationMap (nonUnitalKernelInclusion complexConeEnd)).f (0-1) ≫ coneScalarMap.f (0-1) :=
    congrArg (fun t => t.f (0-1)) cone_augmentation_section
  refine Eq.trans ?_ (congrArg (fun t => suspensionData.stableGeneratorHom (0+1) 0 (0-1) (by omega)
    suspensionVertex ≫ (stableUnitizationMap (nonUnitalKernelInclusion complexConeEnd)).f (0-1)-
    suspensionData.stableGeneratorHom (0+1) 0 (0-1) (by omega) suspensionVertex ≫ t) h).symm
  refine Eq.trans ?_ (congrArg (fun t => t-t ≫ coneScalarMap.f (0-1)) suspensionVertex_inclusion).symm
  refine (Preadditive.sub_comp _ _ _).trans ?_
  have hd : coneScalarMap.f 0 ≫ coneData.stableChains.d 0 (0-1)=
      coneData.stableChains.d 0 (0-1) ≫ coneScalarMap.f (0-1) := coneScalarMap.comm 0 (0-1)
  rw [Category.assoc,hd,← Category.assoc,coneLoop_boundary]

theorem coneLift_value (t : I) :
    coneData.stableGeneratorHom 1 1 0 (by omega) coneLoop ≫ (coneValueMap t).f 0=
      lineData.stableGeneratorHom 1 1 0 (by omega)
        (mapConeEdge (coneValue t).toRingHom (map_star (coneValue t)) zCone iCone aCone wCone wInverse
          zCone_unitary iCone_skew iCone_square aCone_imaginary wCone_formula wCone_unit) :=
  ringMap_generatorHom (coneValue t).toRingHom (map_star (coneValue t)) 1 1 0 (by omega) coneLoop _ rfl

theorem coneSection_augmentation :
    (stableScalarSection (nonUnitalKernel complexConeEnd) ≫
      stableUnitizationMap (nonUnitalKernelInclusion complexConeEnd) ≫ stableUnitizationMap complexConeEnd) ≫
        stableAugmentation ℂ=𝟙 (stableRingChains ℂ) := by
  rw [Category.assoc,Category.assoc,stableUnitizationMap_augmentation,
    stableUnitizationMap_augmentation,stableScalarSection_augmentation]

def coneRetraction : stableRingChains (Unitization ℂ ℂ) ⟶ kernel (stableAugmentation ℂ) :=
  stableAugmentationRetraction (stableAugmentation ℂ)
    (stableScalarSection (nonUnitalKernel complexConeEnd) ≫
      stableUnitizationMap (nonUnitalKernelInclusion complexConeEnd) ≫ stableUnitizationMap complexConeEnd)
    coneSection_augmentation

theorem coneLift_image :
    (coneLift ≫ (stableUnitizationMap complexConeEnd).f 0 ≫ coneRetraction.f 0) ≫
        (kernel.ι (stableAugmentation ℂ) ≫ lineValueMap).f 0=
      coneData.stableGeneratorHom 1 1 0 (by omega) coneLoop ≫ (coneValueMap 0).f 0-
        coneData.stableGeneratorHom 1 1 0 (by omega) coneLoop ≫ (coneValueMap 1).f 0 := by
  have retraction : coneRetraction ≫ kernel.ι (stableAugmentation ℂ)=
      𝟙 _-stableAugmentation ℂ ≫ stableScalarSection (nonUnitalKernel complexConeEnd) ≫
        stableUnitizationMap (nonUnitalKernelInclusion complexConeEnd) ≫ stableUnitizationMap complexConeEnd :=
    kernel.lift_ι _ _ _
  have total : stableUnitizationMap complexConeEnd ≫ coneRetraction ≫ kernel.ι (stableAugmentation ℂ) ≫ lineValueMap=
      coneValueMap 0-coneValueMap 1 := by
    rw [← Category.assoc coneRetraction,retraction,Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,
      cone_quotient_value]
    simp only [Category.assoc]
    rw [cone_section_value]
  have totaln : (stableUnitizationMap complexConeEnd).f 0 ≫ coneRetraction.f 0 ≫
      (kernel.ι (stableAugmentation ℂ) ≫ lineValueMap).f 0=(coneValueMap 0).f 0-(coneValueMap 1).f 0 :=
    congrArg (fun t => t.f 0) total
  have k0 : coneScalarMap.f 0 ≫ (coneValueMap 0).f 0=(coneValueMap 1).f 0 :=
    congrArg (fun t => t.f 0) (cone_scalar_value 0)
  have k1 : coneScalarMap.f 0 ≫ (coneValueMap 1).f 0=(coneValueMap 1).f 0 :=
    congrArg (fun t => t.f 0) (cone_scalar_value 1)
  rw [Category.assoc,Category.assoc,totaln]
  unfold coneLift
  rw [Preadditive.sub_comp,Preadditive.comp_sub,Preadditive.comp_sub,Category.assoc,Category.assoc,
    k0,k1,sub_self,sub_zero]

theorem value_zero_z : coneValue 0 zCone=1 := by
  rw [value_z]
  simp

theorem value_one_z : coneValue 1 zCone=1 := by
  rw [value_z]
  simp [Complex.exp_two_pi_mul_I]

theorem cone_values_not_homologous (u : lineData.stableChains.X (0+1))
    (h : lineData.stableChains.d (0+1) 0 u=
      (coneData.stableGeneratorHom 1 1 0 (by omega) coneLoop ≫ (coneValueMap 0).f 0-
        coneData.stableGeneratorHom 1 1 0 (by omega) coneLoop ≫ (coneValueMap 1).f 0) (ULift.up 1)) :
    False := by
  have value (t : I) : (coneData.stableGeneratorHom 1 1 0 (by omega) coneLoop ≫ (coneValueMap t).f 0)
        (ULift.up 1)=
      lineData.stableGenerator 1 1 0 (by omega)
        (mapConeEdge (coneValue t).toRingHom (map_star (coneValue t)) zCone iCone aCone wCone wInverse
          zCone_unitary iCone_skew iCone_square aCone_imaginary wCone_formula wCone_unit) :=
    (ConcreteCategory.congr_hom (coneLift_value t) (ULift.up 1)).trans (stableGeneratorHom_one _ _ _ _ _ _)
  have last := h.trans (congrArg₂ (fun a b => a-b) (value 0) (value 1))
  exact coneEdge_not_homologous (coneValue 0).toRingHom (coneValue 1).toRingHom (map_star (coneValue 0))
    (map_star (coneValue 1)) zCone iCone aCone wCone wInverse zCone_unitary iCone_skew
    iCone_square aCone_imaginary wCone_formula wCone_unit value_zero_z value_one_z
    ((value_i 0).trans (value_i 1).symm) ((value_w 0).trans twistValue_zero)
    ((value_w 1).trans twistValue_one) u last

theorem stableBanachExtensionCofiberMap_complex_zero_ne_zero :
    homologyMap (stableBanachExtensionCofiberMap complexConeEnd) 0 ≠ 0 := by
  intro zero
  obtain ⟨γ,hz,g₁,_⟩ := reducedExtensionCofiber_edge_lift
    (stableAugmentation (nonUnitalKernel complexConeEnd)) (stableAugmentation ComplexCone) (stableAugmentation ℂ)
    (stableUnitizationMap (nonUnitalKernelInclusion complexConeEnd)) (stableUnitizationMap complexConeEnd)
    (stableScalarSection (nonUnitalKernel complexConeEnd))
    (stableUnitizationMap_augmentation _) (stableUnitizationMap_augmentation _)
    stableScalarSection_augmentation (stableReducedKernel_comp_zero complexConeEnd) 0
    (suspensionData.stableGeneratorHom (0+1) 0 (0-1) (by omega) suspensionVertex)
    (suspensionData.stableGeneratorHom_vertex_cycle (0+1) (0-1) (by omega) suspensionVertex)
    coneLift coneLift_boundary
  unfold stableBanachExtensionCofiberMap at zero
  have boundary := g₁.symm.trans ((congrArg (fun t => γ ≫ t) zero).trans comp_zero)
  obtain ⟨u,hu⟩ := pushed_boundary 0 (kernel.ι (stableAugmentation ℂ) ≫ lineValueMap) _ hz boundary (ULift.up 1)
  have image := ConcreteCategory.congr_hom coneLift_image (ULift.up.{1} (1:ℚ))
  have both := hu.trans image
  exact cone_values_not_homologous u both

end Novikov.Banach
