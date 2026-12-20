module

public import Novikov.BottSurjectivity
public import Novikov.SplitKernelWitt
public import Novikov.VanishingC0
public import Novikov.BanachUnitizationMaps

@[expose] public section

noncomputable section

open Filter Topology WithLp
open scoped ZeroAtInfty

namespace Novikov.BottPeriodicity

open Cut LTheory

section BasedSphere

variable {R D : Type*} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R] [ContinuousStar R]
  [NormedRing D] [NormedAlgebra ℂ D] [StarRing D] [StarModule ℂ D] [ContinuousStar D]

abbrev sphereBasepoint : Sphere := OnePoint.infty

def evaluateBasepoint : C(Sphere,R) →⋆ₐ[ℂ] R where
  toFun f := f sphereBasepoint
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

def basepointSection : R →⋆ₐ[ℂ] C(Sphere,R) where
  toFun := ContinuousMap.const Sphere
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

omit [StarModule ℂ R] in
theorem evaluateBasepoint_section :
    (evaluateBasepoint (R := R)).comp basepointSection = StarAlgHom.id ℂ R := by
  ext r
  rfl

abbrev BasedSphere (R : Type*) [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R]
    [ContinuousStar R] := kernelAlgebra (B := C(Sphere,R)) (C := R) evaluateBasepoint

def basedSphereWittEquiv : ReducedRationalWitt (BasedSphere R) ≃+ ReducedSphereWitt R :=
  splitKernelWittEquiv (evaluateBasepoint (R := R)) basepointSection evaluateBasepoint_section

def basedSphereMap (f : R →⋆ₐ[ℂ] D) (hf : Continuous f) : BasedSphere R →⋆ₙₐ[ℂ] BasedSphere D where
  toFun a := ⟨(ContinuousMap.compStarAlgHom Sphere f hf) a.val, by
    change f (a.val sphereBasepoint) = 0
    rw [show a.val sphereBasepoint = 0 from a.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (ContinuousMap.compStarAlgHom Sphere f hf))
  map_add' a b := Subtype.ext (map_add (ContinuousMap.compStarAlgHom Sphere f hf) a.val b.val)
  map_mul' a b := Subtype.ext (map_mul (ContinuousMap.compStarAlgHom Sphere f hf) a.val b.val)
  map_smul' r a := Subtype.ext (map_smul (ContinuousMap.compStarAlgHom Sphere f hf) r a.val)
  map_star' a := Subtype.ext (map_star (ContinuousMap.compStarAlgHom Sphere f hf) a.val)

@[simp] theorem basedSphereMap_apply (f : R →⋆ₐ[ℂ] D) (hf : Continuous f)
    (a : BasedSphere R) (x : Sphere) : (basedSphereMap f hf a).val x = f (a.val x) := rfl

theorem basedSphereWittEquiv_natural (f : R →⋆ₐ[ℂ] D) (hf : Continuous f)
    (x : ReducedRationalWitt (BasedSphere R)) :
    (basedSphereWittEquiv (R := D) (reducedRationalWittMap (basedSphereMap f hf) x)).val =
      RationalWitt.map (functionStarMap Sphere (NonUnitalStarRingHom.ofClass f) hf)
        (basedSphereWittEquiv (R := R) x).val := by
  exact kernelWittMap_natural (evaluateBasepoint (R := R)) (evaluateBasepoint (R := D))
    (ContinuousMap.compStarAlgHom Sphere f hf) (basedSphereMap f hf) (fun _ => rfl) x

variable [CompleteSpace R] [CompleteSpace D]

def basedWittBott {δ : ℝ} (hδ : 0 < δ) : RationalWitt R ≃+ ReducedRationalWitt (BasedSphere R) :=
  (bottEquiv hδ).toAddEquiv.trans basedSphereWittEquiv.symm

@[simp] theorem basedWittBott_eval {δ : ℝ} (hδ : 0 < δ) (x : RationalWitt R) :
    (basedSphereWittEquiv (basedWittBott hδ x)).val = betaRational R hδ x := by
  change (basedSphereWittEquiv (basedSphereWittEquiv.symm (bottEquiv hδ x))).val = _
  rw [AddEquiv.apply_symm_apply]
  rfl

theorem basedWittBott_natural (f : R →⋆ₐ[ℂ] D) (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ)
    (x : RationalWitt R) :
    reducedRationalWittMap (basedSphereMap f hf) (basedWittBott hδ x) =
      basedWittBott hδ (RationalWitt.map (NonUnitalStarRingHom.ofClass f) x) := by
  apply basedSphereWittEquiv.injective
  apply Subtype.ext
  have h := basedSphereWittEquiv_natural f hf (basedWittBott hδ x)
  have hu := congrArg (RationalWitt.map (functionStarMap Sphere (NonUnitalStarRingHom.ofClass f) hf))
    (basedWittBott_eval (R := R) hδ x)
  have hv := basedWittBott_eval (R := D) hδ (RationalWitt.map (NonUnitalStarRingHom.ofClass f) x)
  have hn := DFunLike.congr_fun (betaRational_natural (NonUnitalStarRingHom.ofClass f) hf
    (fun c a => map_smul f c a) hδ) x
  exact h.trans (hu.trans (hn.trans hv.symm))

end BasedSphere

def addEquivKernels {V W V' W' : Type*} [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup V'] [AddCommGroup W'] {f : V →+ W} {f' : V' →+ W'}
    (e : V ≃+ V') (e' : W ≃+ W') (h : ∀ x, f' (e x) = e' (f x)) : f.ker ≃+ f'.ker where
  toFun x := ⟨e x.val, by change f' (e x.val) = 0; rw [h, show f x.val = 0 from x.property, map_zero]⟩
  invFun y := ⟨e.symm y.val, by
    change f (e.symm y.val) = 0
    apply e'.injective
    rw [← h, e.apply_symm_apply, show f' y.val = 0 from y.property, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

private theorem addEquivKernels_apply_val {V W V' W' : Type*} [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup V'] [AddCommGroup W'] {f : V →+ W} {f' : V' →+ W'}
    (e : V ≃+ V') (e' : W ≃+ W') (h : ∀ x, f' (e x) = e' (f x)) (x : f.ker) :
    (addEquivKernels e e' h x).val = e x.val := rfl

section WittKernel

variable {X Y Z : Type*}
  [NonUnitalRing X] [StarRing X] [Module ℂ X] [IsScalarTower ℂ X X]
  [SMulCommClass ℂ X X] [StarModule ℂ X]
  [NonUnitalRing Y] [StarRing Y] [Module ℂ Y] [IsScalarTower ℂ Y Y]
  [SMulCommClass ℂ Y Y] [StarModule ℂ Y]
  [NonUnitalRing Z] [StarRing Z] [Module ℂ Z] [IsScalarTower ℂ Z Z]
  [SMulCommClass ℂ Z Z] [StarModule ℂ Z]

private theorem reducedWittKernelInverse (f : Y →⋆ₙₐ[ℂ] Z) (s : Z →⋆ₙₐ[ℂ] Y)
    (hs : f.comp s = NonUnitalStarAlgHom.id ℂ Z) (k : X →⋆ₙₐ[ℂ] nonUnitalKernel f)
    (E : ReducedRationalWitt X ≃+ ReducedRationalWitt (nonUnitalKernel f))
    (hE : ∀ x, E x = reducedRationalWittMap k x) (w : (reducedRationalWittMap f).ker) :
    reducedRationalWittMap ((nonUnitalKernelInclusion f).comp k)
      (E.symm ((reducedSplitKernelEquiv f s hs).symm w)) = w.val := by
  rw [reducedRationalWittMap_comp, AddMonoidHom.comp_apply, ← hE, AddEquiv.apply_symm_apply,
    ← reducedSplitKernelEquiv_apply_val f s hs, AddEquiv.apply_symm_apply]

end WittKernel

section Unitization

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]

local notation "U" => BanachUnitization A

variable [ContinuousStar A] [CompleteSpace A]

local notation "q" => basedSphereMap (banachScalarProjection (A := A)) continuous_banachScalarProjection
local notation "s" => basedSphereMap (banachScalarSection (A := A)) continuous_banachScalarSection

omit [CompleteSpace A] in
theorem basedSphereProjection_section : (q).comp s = NonUnitalStarAlgHom.id ℂ (BasedSphere ℂ) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  exact banachScalarProjection_section (A := A) (a.val x)

def sphereCoefficientInclusion : onePointVanishing (ℝ × ℝ) A →⋆ₙₐ[ℂ] nonUnitalKernel q where
  toFun a :=
    ⟨⟨⟨fun t => banachUnitizationInclusion (a.val t), continuous_banachUnitizationInclusion.comp a.val.continuous⟩,
      by change banachUnitizationInclusion (a.val sphereBasepoint)=0
         rw [a.property _ rfl, map_zero]⟩,
      by
        apply Subtype.ext
        apply ContinuousMap.ext
        intro t
        change (ofLp (banachUnitizationInclusion (a.val t))).fst = 0
        rw [banachUnitizationInclusion_apply, Unitization.fst_inr]⟩
  map_zero' := Subtype.ext (Subtype.ext (ContinuousMap.ext fun _ => map_zero banachUnitizationInclusion))
  map_add' a b := Subtype.ext (Subtype.ext (ContinuousMap.ext fun t => map_add banachUnitizationInclusion (a.val t) (b.val t)))
  map_mul' a b := Subtype.ext (Subtype.ext (ContinuousMap.ext fun t => map_mul banachUnitizationInclusion (a.val t) (b.val t)))
  map_smul' r a := Subtype.ext (Subtype.ext (ContinuousMap.ext fun t => map_smul banachUnitizationInclusion r (a.val t)))
  map_star' a := Subtype.ext (Subtype.ext (ContinuousMap.ext fun t => map_star banachUnitizationInclusion (a.val t)))

def sphereCoefficientKernelEquiv : onePointVanishing (ℝ × ℝ) A ≃⋆ₐ[ℂ] nonUnitalKernel q :=
  StarAlgEquiv.ofBijective sphereCoefficientInclusion (by
    constructor
    · intro a b h
      apply Subtype.ext
      apply ContinuousMap.ext
      intro x
      have he := congrArg (fun z : nonUnitalKernel q => (ofLp (z.val.val x)).snd) h
      change (ofLp (banachUnitizationInclusion (a.val x))).snd =
        (ofLp (banachUnitizationInclusion (b.val x))).snd at he
      simpa only [banachUnitizationInclusion_apply, Unitization.snd_inr] using he
    · intro a
      let b : onePointVanishing (ℝ × ℝ) A := ⟨⟨fun t => (ofLp (a.val.val t)).snd,
        continuous_banachUnitizationSnd.comp a.val.val.continuous⟩, by
        rintro _ rfl
        change (ofLp (a.val.val sphereBasepoint)).snd = 0
        rw [show a.val.val sphereBasepoint = 0 from a.val.property]
        rfl⟩
      refine ⟨b, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      apply ofLp_injective 1
      apply Unitization.ext
      · change (ofLp (banachUnitizationInclusion (b.val t))).fst = (ofLp (a.val.val t)).fst
        rw [banachUnitizationInclusion_apply, Unitization.fst_inr]
        exact (congrArg (fun z : BasedSphere ℂ => z.val t) a.property).symm
      · change (ofLp (banachUnitizationInclusion (b.val t))).snd = (ofLp (a.val.val t)).snd
        rw [banachUnitizationInclusion_apply, Unitization.snd_inr]
        rfl)

def scalarKernelEquiv : ReducedRationalWitt A ≃+
    (RationalWitt.map (NonUnitalStarRingHom.ofClass (banachScalarProjection (A := A)))).ker := by
  let e := rationalWittEquiv (banachUnitizationEquiv (A := A)).symm
  have h : ∀ x, RationalWitt.map (NonUnitalStarRingHom.ofClass (banachScalarProjection (A := A))) (e x) =
      RationalWitt.map (augmentation A) x := by
    intro x
    change RationalWitt.map (NonUnitalStarRingHom.ofClass (banachScalarProjection (A := A)))
      (RationalWitt.map (banachUnitizationEquiv (A := A)).symm.toNonUnitalStarRingHom x) = _
    rw [← LinearMap.comp_apply, ← RationalWitt.map_comp]
    rfl
  exact addEquivKernels e (AddEquiv.refl _) h

def scalarBasedBottKernelEquiv {δ : ℝ} (hδ : 0 < δ) :
    (RationalWitt.map (NonUnitalStarRingHom.ofClass (banachScalarProjection (A := A)))).ker ≃+
      (reducedRationalWittMap q).ker :=
  addEquivKernels (basedWittBott (R := U) hδ) (basedWittBott (R := ℂ) hδ)
    (basedWittBott_natural (banachScalarProjection (A := A)) continuous_banachScalarProjection hδ)

private theorem scalarBasedBottKernelEquiv_apply_val {δ : ℝ} (hδ : 0 < δ)
    (y : (RationalWitt.map (NonUnitalStarRingHom.ofClass (banachScalarProjection (A := A)))).ker) :
    (scalarBasedBottKernelEquiv (A := A) hδ y).val = basedWittBott (R := U) hδ y.val :=
  addEquivKernels_apply_val (basedWittBott (R := U) hδ) (basedWittBott (R := ℂ) hδ)
    (basedWittBott_natural (banachScalarProjection (A := A))
      (continuous_banachScalarProjection (A := A)) hδ) y

def reducedBottSphereEquiv {δ : ℝ} (hδ : 0 < δ) :
    ReducedRationalWitt A ≃+ ReducedRationalWitt (onePointVanishing (ℝ × ℝ) A) := by
  let e := scalarKernelEquiv (A := A)
  let b := scalarBasedBottKernelEquiv (A := A) hδ
  let j := reducedSplitKernelEquiv q s basedSphereProjection_section
  let k := reducedRationalWittEquiv (sphereCoefficientKernelEquiv (A := A))
  exact e.trans (b.trans (j.symm.trans k.symm))

def reducedBottSuspensionEquiv {δ : ℝ} (hδ : 0 < δ) :
    ReducedRationalWitt A ≃+ ReducedRationalWitt C₀(ℝ × ℝ,A) :=
  (reducedBottSphereEquiv hδ).trans (reducedRationalWittEquiv onePointVanishingEquivC0)

def sphereCoefficientEmbedding : onePointVanishing (ℝ × ℝ) A →⋆ₙₐ[ℂ] BasedSphere U :=
  (nonUnitalKernelInclusion q).comp sphereCoefficientInclusion

omit [CompleteSpace A] in
theorem reducedSphereCoefficientEmbedding_injective :
    Function.Injective (reducedRationalWittMap (sphereCoefficientEmbedding (A := A))) := by
  let i := nonUnitalKernelInclusion q
  let k := sphereCoefficientInclusion (A := A)
  have hi := SplitWitt.reduced_split_kernel_injective q s basedSphereProjection_section
  have hk : Function.Injective (reducedRationalWittMap k) :=
    (reducedRationalWittEquiv (sphereCoefficientKernelEquiv (A := A))).injective
  intro a b hab
  have hm (z : ReducedRationalWitt (onePointVanishing (ℝ × ℝ) A)) :=
    DFunLike.congr_fun (reducedRationalWittMap_comp k i) z
  exact hk (hi ((hm a).symm.trans (hab.trans (hm b))))

omit [CompleteSpace A] in
private theorem sphereCoefficientKernelWittEquiv_apply
    (y : ReducedRationalWitt (onePointVanishing (ℝ × ℝ) A)) :
    reducedRationalWittEquiv (sphereCoefficientKernelEquiv (A := A)) y =
      reducedRationalWittMap (sphereCoefficientInclusion (A := A)) y := rfl

omit [CompleteSpace A] in
private theorem reducedSphereCoefficientEmbedding_inverse
    (w : (reducedRationalWittMap q).ker) :
    reducedRationalWittMap (sphereCoefficientEmbedding (A := A))
      ((reducedRationalWittEquiv (sphereCoefficientKernelEquiv (A := A))).symm
        ((reducedSplitKernelEquiv q s basedSphereProjection_section).symm w)) = w.val :=
  reducedWittKernelInverse (X := onePointVanishing (ℝ × ℝ) A) (Y := BasedSphere U)
    (Z := BasedSphere ℂ) q s basedSphereProjection_section sphereCoefficientInclusion
    (reducedRationalWittEquiv (sphereCoefficientKernelEquiv (A := A)))
    sphereCoefficientKernelWittEquiv_apply w

theorem reducedBottSphereEquiv_compute {δ : ℝ} (hδ : 0 < δ) (x : ReducedRationalWitt A) :
    reducedRationalWittMap sphereCoefficientEmbedding (reducedBottSphereEquiv hδ x) =
      basedWittBott hδ (scalarKernelEquiv x).val := by
  unfold reducedBottSphereEquiv
  simp only [AddEquiv.trans_apply, reducedSphereCoefficientEmbedding_inverse]
  exact scalarBasedBottKernelEquiv_apply_val hδ (scalarKernelEquiv x)

end Unitization

end Novikov.BottPeriodicity
