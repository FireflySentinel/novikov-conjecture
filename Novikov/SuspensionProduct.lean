module

public import Novikov.VanishingC0
public import Novikov.SuspendedMatching
public import Novikov.BottSquare
public import Novikov.BanachC0

@[expose] public section

noncomputable section

open Function Set Topology
open scoped ZeroAtInfty

namespace Novikov.Cut

section Product

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]

def productPointInclusion (z : X×Y) : OnePoint X×OnePoint Y :=
  ((z.1 : OnePoint X),(z.2 : OnePoint Y))

omit [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y] in
theorem productPointInclusion_open : IsOpenEmbedding (productPointInclusion (X:=X) (Y:=Y)) :=
  OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe

def productPointCollapse : C(OnePoint X×OnePoint Y,OnePoint (X×Y)) :=
  ⟨BottIndex.onePointCollapse productPointInclusion,
    BottIndex.onePointCollapse_continuous productPointInclusion_open⟩

theorem productPointCollapse_coe (z : X×Y) :
    productPointCollapse (productPointInclusion z) = (z : OnePoint (X×Y)) :=
  BottIndex.onePointCollapse_coe productPointInclusion_open.injective z

theorem productPointCollapse_infty (z : OnePoint X×OnePoint Y)
    (hz : z.1=OnePoint.infty ∨ z.2=OnePoint.infty) :
    productPointCollapse z = OnePoint.infty := by
  apply BottIndex.onePointCollapse_notMem
  rintro ⟨p,rfl⟩
  rcases hz with h|h <;> exact OnePoint.coe_ne_infty _ h

theorem productPointCollapse_quotient :
    IsQuotientMap (productPointCollapse (X:=X) (Y:=Y) : OnePoint X×OnePoint Y → OnePoint (X×Y)) := by
  apply IsQuotientMap.of_surjective_continuous _ productPointCollapse.continuous
  intro z
  cases z using OnePoint.rec with
  | coe z => exact ⟨productPointInclusion z,productPointCollapse_coe z⟩
  | infty =>
    exact ⟨(OnePoint.infty,OnePoint.infty),productPointCollapse_infty _ (Or.inl rfl)⟩

variable {E : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E]
  [StarRing E] [ContinuousStar E] [StarModule ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]

def curryPointVanishing (a : onePointVanishing (X×Y) E) : onePointVanishing X (onePointVanishing Y E) := by
  let F : C(OnePoint X,C(OnePoint Y,E)) := (a.val.comp productPointCollapse).curry
  have hF (x : OnePoint X) : F x OnePoint.infty=0 := by
    change a.val (productPointCollapse (x,OnePoint.infty))=0
    rw [productPointCollapse_infty _ (Or.inr rfl),a.property _ rfl]
  refine ⟨⟨fun x=>⟨F x,fun y hy=>by
    have he : y=OnePoint.infty := hy
    rw [he,hF]⟩,
    F.continuous.subtype_mk _⟩,?_⟩
  intro x hx
  have he : x=OnePoint.infty := hx
  subst x
  apply Subtype.ext
  apply ContinuousMap.ext
  intro y
  change a.val (productPointCollapse (OnePoint.infty,y))=0
  rw [productPointCollapse_infty _ (Or.inl rfl),a.property _ rfl]

theorem curryPointVanishing_apply (a : onePointVanishing (X×Y) E) (x : OnePoint X) (y : OnePoint Y) :
    ((curryPointVanishing a).val x).val y=a.val (productPointCollapse (x,y)) := rfl

def uncurryPointFun (a : onePointVanishing X (onePointVanishing Y E)) : OnePoint (X×Y) → E :=
  OnePoint.rec 0 (fun z => (a.val (z.1 : OnePoint X)).val (z.2 : OnePoint Y))

theorem uncurryPointFun_collapse (a : onePointVanishing X (onePointVanishing Y E))
    (z : OnePoint X×OnePoint Y) :
    uncurryPointFun a (productPointCollapse z)=(a.val z.1).val z.2 := by
  rcases z with ⟨x,y⟩
  cases x using OnePoint.rec with
  | infty =>
    rw [productPointCollapse_infty _ (Or.inl rfl),a.property OnePoint.infty rfl]
    rfl
  | coe x =>
    cases y using OnePoint.rec with
    | infty =>
      rw [productPointCollapse_infty _ (Or.inr rfl),(a.val (x : OnePoint X)).property OnePoint.infty rfl]
      rfl
    | coe y =>
      change uncurryPointFun a (productPointCollapse (productPointInclusion (x,y)))=_
      rw [productPointCollapse_coe]
      rfl

def uncurryPointVanishing (a : onePointVanishing X (onePointVanishing Y E)) :
    onePointVanishing (X×Y) E := by
  refine ⟨⟨uncurryPointFun a,productPointCollapse_quotient.continuous_iff.mpr ?_⟩,?_⟩
  · have h : Continuous (fun z : OnePoint X×OnePoint Y => (a.val z.1).val z.2) :=
      continuous_eval.comp ((continuous_subtype_val.comp (a.val.continuous.comp continuous_fst)).prodMk continuous_snd)
    exact h.congr (fun z => (uncurryPointFun_collapse a z).symm)
  · rintro _ rfl
    rfl

def onePointVanishingProductEquiv :
    onePointVanishing (X×Y) E ≃⋆ₐ[ℂ] onePointVanishing X (onePointVanishing Y E) where
  toFun := curryPointVanishing
  invFun := uncurryPointVanishing
  left_inv a := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    obtain ⟨w,rfl⟩ := productPointCollapse_quotient.surjective z
    exact (uncurryPointFun_collapse (curryPointVanishing a) w).trans
      (curryPointVanishing_apply a w.1 w.2)
  right_inv a := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply ContinuousMap.ext
    intro y
    exact (curryPointVanishing_apply (uncurryPointVanishing a) x y).trans
      (uncurryPointFun_collapse a (x,y))
  map_add' a b := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply ContinuousMap.ext
    intro y
    rfl
  map_mul' a b := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply ContinuousMap.ext
    intro y
    rfl
  map_smul' c a := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply ContinuousMap.ext
    intro y
    rfl
  map_star' a := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply ContinuousMap.ext
    intro y
    rfl

end Product

end Novikov.Cut

namespace Novikov.Cut

section C0Norm

variable {X E : Type*} [TopologicalSpace X] [T2Space X]
  [NonUnitalNormedRing E] [NormedSpace ℂ E] [StarRing E] [ContinuousStar E] [StarModule ℂ E]
  [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]

theorem onePointVanishingEquivC0_norm (a : onePointVanishing X E) :
    ‖onePointVanishingEquivC0 a‖=‖a‖ := by
  let f := (onePointVanishingEquivC0 a : C₀(X,E))
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (f:=f.toBCF) (norm_nonneg a)).mpr
    intro x
    exact ContinuousMap.norm_coe_le_norm a.val (x : OnePoint X)
  · change ‖a.val‖ ≤ ‖f‖
    apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
    intro x
    cases x using OnePoint.rec with
    | infty => rw [a.property OnePoint.infty rfl,norm_zero]; exact norm_nonneg _
    | coe x => exact f.toBCF.norm_coe_le_norm x

theorem onePointVanishingEquivC0_isometry :
    Isometry (onePointVanishingEquivC0 (Y:=X) (E:=E)) :=
  AddMonoidHomClass.isometry_of_norm _ onePointVanishingEquivC0_norm

theorem onePointVanishingEquivC0_symm_isometry :
    Isometry (onePointVanishingEquivC0 (Y:=X) (E:=E)).symm := by
  apply AddMonoidHomClass.isometry_of_norm
  intro a
  simpa only [StarAlgEquiv.apply_symm_apply] using
    (onePointVanishingEquivC0_norm ((onePointVanishingEquivC0 (Y:=X) (E:=E)).symm a)).symm

end C0Norm

section C0Product

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [NonUnitalNormedRing E] [NormedSpace ℂ E] [StarRing E] [ContinuousStar E] [StarModule ℂ E]
  [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]

local instance c0ContinuousStar : ContinuousStar C₀(Y,E) := Novikov.Banach.suspensionContinuousStar

def c0ProductEquiv : C₀(X×Y,E) ≃⋆ₐ[ℂ] C₀(X,C₀(Y,E)) :=
  (onePointVanishingEquivC0 (Y:=X×Y) (E:=E)).symm.trans
    ((onePointVanishingProductEquiv (X:=X) (Y:=Y) (E:=E)).trans
      ((suspensionMapEquiv (Y:=X) (onePointVanishingEquivC0 (Y:=Y) (E:=E))
        onePointVanishingEquivC0_isometry.continuous
        onePointVanishingEquivC0_symm_isometry.continuous).trans onePointVanishingEquivC0))

theorem c0ProductEquiv_apply (a : C₀(X×Y,E)) (x : X) (y : Y) :
    c0ProductEquiv a x y=a (x,y) := by
  change ((curryPointVanishing (c0ToOnePointVanishing a)).val (x:OnePoint X)).val (y:OnePoint Y)=_
  rw [curryPointVanishing_apply]
  change (c0ToOnePointVanishing a).val (productPointCollapse (productPointInclusion (x,y))) = _
  rw [productPointCollapse_coe]
  rfl

theorem c0ProductEquiv_norm (a : C₀(X×Y,E)) : ‖c0ProductEquiv a‖=‖a‖ := by
  let c := c0ProductEquiv a
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (f:=c.toBCF) (norm_nonneg a)).mpr
    intro x
    change ‖c x‖≤‖a‖
    apply (BoundedContinuousFunction.norm_le (f:=(c x).toBCF) (norm_nonneg a)).mpr
    intro y
    change ‖c0ProductEquiv a x y‖≤‖a‖
    rw [c0ProductEquiv_apply]
    exact a.toBCF.norm_coe_le_norm (x,y)
  · apply (BoundedContinuousFunction.norm_le (f:=a.toBCF) (norm_nonneg c)).mpr
    rintro ⟨x,y⟩
    change ‖a (x,y)‖≤‖c‖
    rw [← c0ProductEquiv_apply a x y]
    exact ((c x).toBCF.norm_coe_le_norm y).trans (c.toBCF.norm_coe_le_norm x)

end C0Product

end Novikov.Cut
