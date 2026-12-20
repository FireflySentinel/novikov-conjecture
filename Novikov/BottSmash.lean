module

public import Novikov.BottSquare
public import Novikov.LTheory

@[expose] public section

noncomputable section

open Set Topology Matrix
open scoped Classical TensorProduct unitInterval

namespace Novikov.BottIndex

abbrev Plane := ℝ × ℝ
abbrev SpherePair := Cut.Sphere × Cut.Sphere
abbrev SmashSphere := OnePoint (Plane × Plane)

def sphereWedge : Set SpherePair := {z | z.1=OnePoint.infty ∨ z.2=OnePoint.infty}

abbrev SphereWedge := {z : SpherePair // z∈sphereWedge}

def sphereInterior (z : Plane × Plane) : SpherePair := ((z.1 : Cut.Sphere),(z.2 : Cut.Sphere))

theorem sphereInterior_open : IsOpenEmbedding sphereInterior :=
  OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe

def smashCollapse : C(SpherePair,SmashSphere) :=
  ⟨onePointCollapse sphereInterior,onePointCollapse_continuous sphereInterior_open⟩

theorem smashCollapse_coe (z : Plane × Plane) : smashCollapse (sphereInterior z)=(z:SmashSphere) :=
  onePointCollapse_coe sphereInterior_open.injective z

theorem smashCollapse_wedge (z : SpherePair) (hz : z∈sphereWedge) : smashCollapse z=OnePoint.infty := by
  apply onePointCollapse_notMem
  rintro ⟨a,rfl⟩
  rcases hz with h|h <;> exact OnePoint.coe_ne_infty _ h

theorem smashCollapse_surjective : Function.Surjective smashCollapse := by
  intro z
  cases z using OnePoint.rec with
  | infty => exact ⟨(OnePoint.infty,OnePoint.infty),smashCollapse_wedge _ (Or.inl rfl)⟩
  | coe z => exact ⟨sphereInterior z,smashCollapse_coe z⟩

theorem smashCollapse_quotient : IsQuotientMap (smashCollapse : SpherePair → SmashSphere) :=
  IsQuotientMap.of_surjective_continuous smashCollapse_surjective smashCollapse.continuous

section Wedge

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]

def restrictWedge : C(SpherePair,R) →⋆ₐ[ℂ] C(SphereWedge,R) where
  toFun a := ⟨fun z => a z.val,a.continuous.comp continuous_subtype_val⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

def wedgeFirst (z : Cut.Sphere) : SphereWedge := ⟨(z,OnePoint.infty),Or.inr rfl⟩
def wedgeSecond (z : Cut.Sphere) : SphereWedge := ⟨(OnePoint.infty,z),Or.inl rfl⟩

theorem wedgeFirst_continuous : Continuous wedgeFirst := (continuous_id.prodMk continuous_const).subtype_mk _
theorem wedgeSecond_continuous : Continuous wedgeSecond := (continuous_const.prodMk continuous_id).subtype_mk _

omit [NormedAlgebra ℝ R] [StarModule ℂ R] [StarModule ℝ R] in
theorem restrictWedge_surjective : Function.Surjective (restrictWedge (R:=R)) := by
  intro a
  let f : C(SpherePair,R) := ⟨fun z => a (wedgeFirst z.1)+a (wedgeSecond z.2)-a (wedgeFirst OnePoint.infty),
    ((a.continuous.comp (wedgeFirst_continuous.comp continuous_fst)).add
      (a.continuous.comp (wedgeSecond_continuous.comp continuous_snd))).sub continuous_const⟩
  refine ⟨f,?_⟩
  apply ContinuousMap.ext
  rintro ⟨⟨x,y⟩,h⟩
  change a (wedgeFirst x)+a (wedgeSecond y)-a (wedgeFirst OnePoint.infty)=a _
  rcases h with hx|hy
  · change x=OnePoint.infty at hx
    subst x
    rw [add_sub_cancel_left]
    rfl
  · change y=OnePoint.infty at hy
    subst y
    rw [show wedgeSecond OnePoint.infty=wedgeFirst OnePoint.infty from rfl,add_sub_cancel_right]
    rfl

abbrev WedgeIdeal := LTheory.kernelAlgebra (restrictWedge (R:=R))

def descendWedgeFun (a : WedgeIdeal (R:=R)) : SmashSphere → R :=
  OnePoint.rec 0 (fun z => a.val (sphereInterior z))

omit [NormedAlgebra ℝ R] [StarModule ℂ R] [StarModule ℝ R] in
theorem wedgeValue_zero (a : WedgeIdeal (R:=R)) (z : SpherePair) (hz : z∈sphereWedge) : a.val z=0 := by
  have h := congrArg (fun f : C(SphereWedge,R) => f ⟨z,hz⟩) a.property
  exact h

omit [NormedAlgebra ℝ R] [StarModule ℂ R] [StarModule ℝ R] in
theorem descendWedgeFun_comp (a : WedgeIdeal (R:=R)) (z : SpherePair) :
    descendWedgeFun a (smashCollapse z)=a.val z := by
  rcases z with ⟨x,y⟩
  cases x using OnePoint.rec with
  | infty =>
    rw [smashCollapse_wedge _ (Or.inl rfl)]
    exact (wedgeValue_zero a _ (Or.inl rfl)).symm
  | coe x =>
    cases y using OnePoint.rec with
    | infty =>
      rw [smashCollapse_wedge _ (Or.inr rfl)]
      exact (wedgeValue_zero a _ (Or.inr rfl)).symm
    | coe y =>
      change descendWedgeFun a (smashCollapse (sphereInterior (x,y)))=_
      rw [smashCollapse_coe]
      rfl

def descendWedge : WedgeIdeal (R:=R) →⋆ₙₐ[ℂ] C(SmashSphere,R) where
  toFun a := ⟨descendWedgeFun a,smashCollapse_quotient.continuous_iff.mpr (by
    convert a.val.continuous using 1
    ext z
    exact descendWedgeFun_comp a z)⟩
  map_zero' := by ext z; cases z using OnePoint.rec <;> rfl
  map_add' _ _ := by ext z; cases z using OnePoint.rec <;> simp [descendWedgeFun, OnePoint.rec]
  map_mul' _ _ := by ext z; cases z using OnePoint.rec <;> simp [descendWedgeFun, OnePoint.rec]
  map_smul' _ _ := by ext z; cases z using OnePoint.rec <;> simp [descendWedgeFun, OnePoint.rec]
  map_star' _ := by ext z; cases z using OnePoint.rec <;> simp [descendWedgeFun, OnePoint.rec]

def smashPullback : C(SmashSphere,R) →⋆ₙ+* C(SpherePair,R) := LTheory.pullbackStar smashCollapse

omit [NormedAlgebra ℝ R] [StarModule ℝ R] in
theorem smashPullback_kernel_factor :
    (smashPullback (R:=R)).comp (NonUnitalStarRingHom.ofClass (Unitization.starLift (descendWedge (R:=R))))=
      LTheory.kernelUnitizationMap (restrictWedge (R:=R)) := by
  ext a z
  change (algebraMap ℂ C(SmashSphere,R) a.fst+descendWedge a.snd) (smashCollapse z)=
    (algebraMap ℂ C(SpherePair,R) a.fst+(a.snd.val)) z
  change algebraMap ℂ R a.fst+descendWedgeFun a.snd (smashCollapse z)=algebraMap ℂ R a.fst+a.snd.val z
  rw [descendWedgeFun_comp]

theorem smashPullback_image_of_wedge_zero [Nontrivial R] (x : RationalWitt C(SpherePair,R))
    (hx : RationalWitt.map (NonUnitalStarRingHom.ofClass (restrictWedge (R:=R))) x=0) :
    ∃ y : RationalWitt C(SmashSphere,R), RationalWitt.map smashPullback y=x := by
  let : Nonempty SphereWedge := ⟨wedgeFirst OnePoint.infty⟩
  obtain ⟨y,hy⟩ := LTheory.rational_kernel_lift (restrictWedge (R:=R)) restrictWedge_surjective x hx
  refine ⟨RationalWitt.map (NonUnitalStarRingHom.ofClass (Unitization.starLift (descendWedge (R:=R)))) y.val,?_⟩
  rw [← LinearMap.comp_apply,← RationalWitt.map_comp,smashPullback_kernel_factor]
  exact hy

end Wedge

end Novikov.BottIndex
