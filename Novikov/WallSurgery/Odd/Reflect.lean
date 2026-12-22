module

public import Novikov.WallSurgery.Odd.Reversal
public import Novikov.WallSurgery.Odd.Algebra
public import Novikov.WallSurgery.Even.Ends

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover Orientation DegreeOneData IsNormalFrame
  BundleOrientation framingAt IsFramingOrientation IsOrientationChain twistRelations
  surgeryKernel FramingExtendsIn sphereSign)
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)

universe u v

section Class

variable {π : Type*} [Group π] {w : π →* ℤˣ} {k r : ℕ}

theorem oddClass_primeSU (A : SU w k r) : OddLGroup.mk (primeSU A) = -OddLGroup.mk A := by
  have hmem : ∀ {t : ℕ} (B : SU w k t), StableSU.of w k t B ∈ RU w k → OddLGroup.mk B = 0 := by
    intro t B hB
    unfold OddLGroup.mk
    rw [(QuotientGroup.eq_one_iff _).2 hB, ofMul_one]
    rfl
  have hleft : ∀ B : SU w k r, OddLGroup.mk (embSU w k (leftPlanes r r) B) = OddLGroup.mk B := by
    intro B
    have h : StableSU.of w k (r + r) (embSU w k (leftPlanes r r) B) = StableSU.of w k r B :=
      StableSU.of_embSU_castLE (Nat.le_add_right r r) B
    unfold OddLGroup.mk
    rw [h]
  have hright : ∀ B : SU w k r, OddLGroup.mk (embSU w k (rightPlanes r r) B) =
      OddLGroup.mk B := by
    intro B
    have h := hmem _ (of_sumSU_inv_mem_RU B⁻¹)
    rw [inv_inv, sumSU, oddClass_mul, hleft] at h
    have h' : OddLGroup.mk B⁻¹ + OddLGroup.mk B = 0 := by
      rw [← oddClass_mul, inv_mul_cancel, oddClass_one]
    exact add_left_cancel (h.trans h'.symm)
  have h := hmem _ (of_sumSU_primeSU_mem_RU A)
  rw [sumSU, oddClass_mul, hleft, hright, add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

end Class

section Framing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {Y : Type*} [TopologicalSpace Y] {ξ : ProjectionBundle Y} {s t : ℕ}
  {φ ψ : C(M, Y)}

theorem stableFraming_ext {η : ProjectionBundle M} {F G : StableFraming I η s}
    (h : F.toFun = G.toFun) : F = G := by
  obtain ⟨⟩ := F
  obtain ⟨⟩ := G
  cases h
  rfl

def flipFraming (F : StableFraming I (ξ.pullback φ) s) (ρ : Y ≃ₜ Y)
    (hψ : ∀ x, ρ.symm (ψ x) = φ x) (L : E ≃L[ℝ] E) :
    StableFraming I ((ξ.pullback ⟨ρ.symm, ρ.symm.continuous⟩).pullback ψ) s where
  toFun x := (L.prodCongr (ContinuousLinearEquiv.refl ℝ
    ((Fin ξ.rank → ℝ) × (Fin s → ℝ)))).toContinuousLinearMap.comp (F.toFun x)
  continuous := (L.prodCongr (ContinuousLinearEquiv.refl ℝ
    ((Fin ξ.rank → ℝ) × (Fin s → ℝ)))).continuous.comp F.continuous
  apply_proj x v w u := by
    refine congrArg (L.prodCongr (ContinuousLinearEquiv.refl ℝ
      ((Fin ξ.rank → ℝ) × (Fin s → ℝ)))) ?_
    have e : ((ξ.pullback ⟨ρ.symm, ρ.symm.continuous⟩).pullback ψ).proj x =
        (ξ.pullback φ).proj x := congrArg ξ.proj (hψ x)
    rw [e]
    exact F.apply_proj x v w u
  bijOn x := by
    have e : ((ξ.pullback ⟨ρ.symm, ρ.symm.continuous⟩).pullback ψ).proj x =
        (ξ.pullback φ).proj x := congrArg ξ.proj (hψ x)
    rw [e]
    exact (Bijective.bijOn_univ (L.prodCongr (ContinuousLinearEquiv.refl ℝ
      ((Fin ξ.rank → ℝ) × (Fin s → ℝ)))).bijective).comp (F.bijOn x)

theorem flipFraming_cast (F : StableFraming I (ξ.pullback φ) s) (h : s = t) (ρ : Y ≃ₜ Y)
    (hψ : ∀ x, ρ.symm (ψ x) = φ x) (L : E ≃L[ℝ] E) :
    flipFraming (h ▸ F) ρ hψ L = h ▸ flipFraming F ρ hψ L := by
  subst h
  rfl

theorem stabilize_flipFraming [FiniteDimensional ℝ E] (F : StableFraming I (ξ.pullback φ) s) (ρ : Y ≃ₜ Y)
    (hψ : ∀ x, ρ.symm (ψ x) = φ x) (L : E ≃L[ℝ] E) (j : ℕ) :
    (flipFraming F ρ hψ L).stabilize j = flipFraming (F.stabilize j) ρ hψ L :=
  stableFraming_ext (funext fun _ => ContinuousLinearMap.ext fun _ => rfl)

theorem stablyHomotopic_flipFraming [FiniteDimensional ℝ E] {F : StableFraming I (ξ.pullback φ) s}
    {F' : StableFraming I (ξ.pullback φ) t} (h : F.StablyHomotopic F') (ρ : Y ≃ₜ Y)
    (hψ : ∀ x, ρ.symm (ψ x) = φ x) (L : E ≃L[ℝ] E) :
    (flipFraming F ρ hψ L).StablyHomotopic (flipFraming F' ρ hψ L) := by
  obtain ⟨j, k, hjk, Φ, h0, h1, hc⟩ := h
  refine ⟨j, k, hjk, fun τ => flipFraming (Φ τ) ρ hψ L, ?_, ?_, ?_⟩
  · change flipFraming (Φ 0) ρ hψ L = _
    rw [h0, flipFraming_cast, stabilize_flipFraming]
  · change flipFraming (Φ 1) ρ hψ L = _
    rw [h1, stabilize_flipFraming]
  · exact (L.prodCongr (ContinuousLinearEquiv.refl ℝ
      ((Fin ξ.rank → ℝ) × (Fin (t + k) → ℝ)))).continuous.comp hc

theorem det_framingAt_flipFraming [FiniteDimensional ℝ E] (F : StableFraming I (ξ.pullback φ) s) (ρ : Y ≃ₜ Y)
    (hψ : ∀ x, ρ.symm (ψ x) = φ x) (L : E ≃L[ℝ] E) (m : M)
    (β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) :
    LinearMap.det (framingAt (ξ := ξ.pullback ⟨ρ.symm, ρ.symm.continuous⟩) (φ := ψ)
      (flipFraming F ρ hψ L) m β) =
      LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) * LinearMap.det (framingAt F m β) := by
  have e : framingAt (ξ := ξ.pullback ⟨ρ.symm, ρ.symm.continuous⟩) (φ := ψ)
      (flipFraming F ρ hψ L) m β =
      (L.toLinearEquiv : E →ₗ[ℝ] E).prodMap LinearMap.id ∘ₗ framingAt F m β :=
    LinearMap.ext fun _ => rfl
  rw [e]
  change LinearMap.det ((L.toLinearEquiv : E →ₗ[ℝ] E).prodMap
    (LinearMap.id : ((Fin ξ.rank → ℝ) × (Fin s → ℝ)) →ₗ[ℝ] (Fin ξ.rank → ℝ) × (Fin s → ℝ)) ∘ₗ
      framingAt F m β) = _
  rw [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

end Framing

section Bordism

variable {Y : Type v} [TopologicalSpace Y] {ξ : ProjectionBundle Y} {m : ℕ} (ρ : Y ≃ₜ Y)
  (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))

def reflectNormalMap (P : NormalMap.{u} ξ m) :
    NormalMap.{u} (ξ.pullback ⟨ρ.symm, ρ.symm.continuous⟩) m where
  manifold := P.manifold
  map := (⟨ρ, ρ.continuous⟩ : C(Y, Y)).comp P.map
  stab := P.stab
  framing := flipFraming P.framing ρ (fun x => ρ.symm_apply_apply (P.map x)) L

theorem normalBordant_reflectNormalMap {k : ℕ} {P P' : NormalMap.{u} ξ (k + 1)}
    (h : NormalBordant P P') (L : (Fin (k + 1) → ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ)) :
    NormalBordant (reflectNormalMap ρ L P) (reflectNormalMap ρ L P') := by
  obtain ⟨B, c, ⟨G⟩⟩ := h
  refine ⟨B, c, ⟨?_⟩⟩
  have hG : ∀ x, ρ.symm (((⟨ρ, ρ.continuous⟩ : C(Y, Y)).comp G.map) x) = G.map x := fun x =>
    ρ.symm_apply_apply (G.map x)
  refine
    { map := (⟨ρ, ρ.continuous⟩ : C(Y, Y)).comp G.map
      map_lower := fun x => congrArg ρ (G.map_lower x)
      map_upper := fun x => congrArg ρ (G.map_upper x)
      map_side := fun b t => congrArg ρ (G.map_side b t)
      stab := G.stab
      framing := flipFraming G.framing ρ hG (L.prodCongr (ContinuousLinearEquiv.refl ℝ
        (EuclideanSpace ℝ (Fin 1))))
      inward := G.inward
      isInwardNormal_inward := G.isInwardNormal_inward
      restrict_lower := ?_
      inward' := G.inward'
      isInwardNormal_inward' := G.isInwardNormal_inward'
      restrict_upper := ?_ }
  · obtain ⟨F, hF, hs⟩ := G.restrict_lower
    refine ⟨flipFraming F ρ (fun x => ρ.symm_apply_apply (P.map x)) L, fun x v w c' => ?_,
      stablyHomotopic_flipFraming hs ρ (fun x => ρ.symm_apply_apply (P.map x)) L⟩
    exact congrArg (fun p : (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (G.stab + 1) → ℝ) =>
      (L p.1, p.2)) (hF x v w c')
  · obtain ⟨F, hF, hs⟩ := G.restrict_upper
    refine ⟨flipFraming F ρ (fun x => ρ.symm_apply_apply (P'.map x)) L, fun x v w c' => ?_,
      stablyHomotopic_flipFraming hs ρ (fun x => ρ.symm_apply_apply (P'.map x)) L⟩
    exact congrArg (fun p : (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (G.stab + 1) → ℝ) =>
      (L p.1, p.2)) (hF x v w c')

end Bordism

structure TargetReflection (π : Type) [Group π] (Y : Type v) [TopologicalSpace Y]
    (U : UniversalCover π Y) (A : Set Y) (n : ℕ) (z : Chains ℤ U.space (n + 1)) where
  target : Y ≃ₜ Y
  lift : U.space ≃ₜ U.space
  proj_lift : ∀ x, U.proj (lift x) = target (U.proj x)
  lift_smul : ∀ (g : π) x, lift (g • x) = g • lift x
  mapsTo : MapsTo target A A
  mapsTo_symm : MapsTo target.symm A A
  push_add : push ℤ (lift : C(U.space, U.space)) (n + 1) z + z ∈
    LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ (U.proj ⁻¹' A) (n + 1) ⊔
      twistRelations (E := U.space) (1 : π →* ℤˣ) (n + 1)

namespace TargetReflection

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {U : UniversalCover π Y}
  {A : Set Y} {n : ℕ} {z : Chains ℤ U.space (n + 1)} (R : TargetReflection π Y U A n z)
  {M : Type u} [TopologicalSpace M] (φ : C(M, Y))

theorem proj_lift_symm (x : U.space) : U.proj (R.lift.symm x) = R.target.symm (U.proj x) := by
  refine R.target.injective ?_
  rw [← R.proj_lift, R.lift.apply_symm_apply, R.target.apply_symm_apply]

theorem lift_symm_smul (g : π) (x : U.space) : R.lift.symm (g • x) = g • R.lift.symm x := by
  refine R.lift.injective ?_
  rw [R.lift_smul, R.lift.apply_symm_apply, R.lift.apply_symm_apply]

def reflected : C(M, Y) := (⟨R.target, R.target.continuous⟩ : C(Y, Y)).comp φ

theorem reflected_eq_proj_lift (x : Cover U φ) :
    R.reflected φ x.1.1 = U.proj (R.lift x.1.2) := by
  rw [R.proj_lift, ← x.2]
  rfl

theorem eq_proj_lift_symm (y : Cover U (R.reflected φ)) :
    φ y.1.1 = U.proj (R.lift.symm y.1.2) := by
  rw [R.proj_lift_symm, ← y.2]
  exact (R.target.symm_apply_apply _).symm

def coverHomeomorph : Cover U φ ≃ₜ Cover U (R.reflected φ) where
  toFun x := ⟨(x.1.1, R.lift x.1.2), R.reflected_eq_proj_lift φ x⟩
  invFun y := ⟨(y.1.1, R.lift.symm y.1.2), R.eq_proj_lift_symm φ y⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (R.lift.symm_apply_apply _))
  right_inv _ := Subtype.ext (Prod.ext rfl (R.lift.apply_symm_apply _))
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (R.lift.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (R.lift.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

def coverMapping : C(Cover U φ, Cover U (R.reflected φ)) :=
  ⟨R.coverHomeomorph φ, (R.coverHomeomorph φ).continuous⟩

theorem coverMapping_smul (g : π) (x : Cover U φ) :
    R.coverMapping φ (g • x) = g • R.coverMapping φ x :=
  Subtype.ext (Prod.ext rfl (R.lift_smul g _))

theorem coverHomeomorph_symm_smul (g : π) (x : Cover U (R.reflected φ)) :
    (R.coverHomeomorph φ).symm (g • x) = g • (R.coverHomeomorph φ).symm x :=
  Subtype.ext (Prod.ext rfl (R.lift_symm_smul g _))

def orientation {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [ChartedSpace H M] (o : Orientation J 1 U φ) :
    Orientation J 1 U (R.reflected φ) where
  sign y := -o.sign ((R.coverHomeomorph φ).symm y)
  compatible x := by
    have h := ((R.coverHomeomorph φ).symm.continuous.tendsto x).eventually
      (o.compatible ((R.coverHomeomorph φ).symm x))
    filter_upwards [h] with y hy
    rw [Units.val_neg, Units.val_neg, hy, neg_mul]
    rfl
  equivariant g x := by
    rw [coverHomeomorph_symm_smul, o.equivariant, MonoidHom.one_apply, one_mul, one_mul]

theorem translate_comp_coverMapping (g : π) :
    (translate π g : C(Cover U (R.reflected φ), _)).comp (R.coverMapping φ) =
      (R.coverMapping φ).comp (translate π g) :=
  ContinuousMap.ext fun x => (R.coverMapping_smul φ g x).symm

theorem push_coverMapping_twist (m : ℕ) {t : Chains ℤ (Cover U φ) m}
    (ht : t ∈ twistRelations (E := Cover U φ) (1 : π →* ℤˣ) m) :
    push ℤ (R.coverMapping φ) m t ∈
      twistRelations (E := Cover U (R.reflected φ)) (1 : π →* ℤˣ) m := by
  refine Submodule.span_induction (p := fun y _ => push ℤ (R.coverMapping φ) m y ∈
    twistRelations (E := Cover U (R.reflected φ)) (1 : π →* ℤˣ) m) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨⟨g, d⟩, rfl⟩
    refine Submodule.subset_span ⟨(g, push ℤ (R.coverMapping φ) m d), ?_⟩
    change push ℤ (translate π g) m (push ℤ (R.coverMapping φ) m d) -
      (((1 : π →* ℤˣ) g : ℤˣ) : ℤ) • push ℤ (R.coverMapping φ) m d =
      push ℤ (R.coverMapping φ) m (push ℤ (translate π g) m d -
        (((1 : π →* ℤˣ) g : ℤˣ) : ℤ) • d)
    rw [map_sub, map_zsmul, push_comp, push_comp, translate_comp_coverMapping]
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ _ ha

theorem push_lift_twist (m : ℕ) {t : Chains ℤ U.space m}
    (ht : t ∈ twistRelations (E := U.space) (1 : π →* ℤˣ) m) :
    push ℤ (R.lift : C(U.space, U.space)) m t ∈
      twistRelations (E := U.space) (1 : π →* ℤˣ) m := by
  have hc : ∀ g : π, (translate π g : C(U.space, U.space)).comp (R.lift : C(U.space, U.space)) =
      (R.lift : C(U.space, U.space)).comp (translate π g) := fun g =>
    ContinuousMap.ext fun x => (R.lift_smul g x).symm
  refine Submodule.span_induction (p := fun y _ => push ℤ (R.lift : C(U.space, U.space)) m y ∈
    twistRelations (E := U.space) (1 : π →* ℤˣ) m) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨⟨g, d⟩, rfl⟩
    refine Submodule.subset_span ⟨(g, push ℤ (R.lift : C(U.space, U.space)) m d), ?_⟩
    change push ℤ (translate π g) m (push ℤ (R.lift : C(U.space, U.space)) m d) -
      (((1 : π →* ℤˣ) g : ℤˣ) : ℤ) • push ℤ (R.lift : C(U.space, U.space)) m d =
      push ℤ (R.lift : C(U.space, U.space)) m (push ℤ (translate π g) m d -
        (((1 : π →* ℤˣ) g : ℤˣ) : ℤ) • d)
    rw [map_sub, map_zsmul, push_comp, push_comp, hc]
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ _ ha

theorem push_coverMapping_supportedIn (m : ℕ) {S : Set (Cover U φ)}
    {T : Set (Cover U (R.reflected φ))} (h : MapsTo (R.coverMapping φ) S T)
    {c : Chains ℤ (Cover U φ) m} (hc : c ∈ supportedIn ℤ S m) :
    push ℤ (R.coverMapping φ) m c ∈ supportedIn ℤ T m :=
  push_supportedIn ℤ (R.coverMapping φ) h m hc

theorem isOrientationChain {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {o : Orientation J 1 U φ} {m : ℕ} {e : (Fin (m + 1) → ℝ) ≃L[ℝ] E}
    {c : Chains ℤ (Cover U φ) (m + 1)} (h : IsOrientationChain J o e c) :
    IsOrientationChain J (R.orientation φ o) e (-push ℤ (R.coverMapping φ) (m + 1) c) := by
  intro x hx
  set x₀ := (R.coverHomeomorph φ).symm x with hx₀
  have hxx : R.coverMapping φ x₀ = x := (R.coverHomeomorph φ).apply_symm_apply x
  obtain ⟨s, hs, hcen, hsum⟩ := h x₀ hx
  refine ⟨(R.coverMapping φ).comp s, hs, fun a ha => ?_, ?_⟩
  · change R.coverMapping φ (s a) = x
    rw [hcen a ha, hxx]
  filter_upwards [hsum] with S hS
  obtain ⟨_, ⟨w, rfl⟩, r, hr, hwr⟩ := Submodule.mem_sup.1 hS
  have h1 := congrArg (push ℤ (R.coverMapping φ) (m + 1)) hwr
  have h2 : ∀ g : π, push ℤ (translate π g) (m + 1)
      (-push ℤ (R.coverMapping φ) (m + 1) c) =
      -push ℤ (R.coverMapping φ) (m + 1) (push ℤ (translate π g) (m + 1) c) := by
    intro g
    rw [map_neg, push_comp, push_comp, translate_comp_coverMapping]
  have h3 : ∑ g ∈ S, (((1 : π →* ℤˣ) g : ℤˣ) : ℤ) • push ℤ (translate π g) (m + 1)
        (-push ℤ (R.coverMapping φ) (m + 1) c) -
      ((R.orientation φ o).sign x : ℤ) • generator ((R.coverMapping φ).comp s) =
      -push ℤ (R.coverMapping φ) (m + 1) (boundary ℤ (m + 1) w + r) := by
    change _ - ((-o.sign x₀ : ℤˣ) : ℤ) • generator ((R.coverMapping φ).comp s) = _
    rw [h1]
    simp only [MonoidHom.one_apply, Units.val_one, one_smul, h2, Finset.sum_neg_distrib,
      map_sub, map_sum, map_zsmul, push_generator, Units.val_neg, neg_smul]
    abel
  rw [h3, map_add, push_boundary, neg_add, ← map_neg (boundary ℤ (m + 1))]
  refine Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (neg_mem ?_)
  refine R.push_coverMapping_supportedIn φ (m + 1) (S := {x₀}ᶜ) (T := {x}ᶜ)
    (fun y hy e' => hy ?_) hr
  change R.coverMapping φ y = x at e'
  exact (R.coverHomeomorph φ).injective (e'.trans hxx.symm)

def degreeOneData {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [ChartedSpace H M] {e : (Fin (n + 1) → ℝ) ≃L[ℝ] E}
    (d : DegreeOneData J 1 U A φ n e z) : DegreeOneData J 1 U A (R.reflected φ) n e z where
  orientation := R.orientation φ d.orientation
  chain := -push ℤ (R.coverMapping φ) (n + 1) d.chain
  isOrientationChain := R.isOrientationChain φ d.isOrientationChain
  boundary_chain := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 d.boundary_chain
    rw [map_neg, ← push_boundary, ← hab, map_add, neg_add]
    refine Submodule.add_mem_sup (neg_mem ?_)
      (neg_mem (R.push_coverMapping_twist φ n hb))
    exact R.push_coverMapping_supportedIn φ n (fun y hy => hy) ha
  push_chain := by
    have hc : (Cover.map U (R.reflected φ)).comp (R.coverMapping φ) =
        (R.lift : C(U.space, U.space)).comp (Cover.map U φ) := ContinuousMap.ext fun _ => rfl
    have hA : MapsTo (R.lift : C(U.space, U.space)) (U.proj ⁻¹' A) (U.proj ⁻¹' A) := by
      intro x hx
      change U.proj (R.lift x) ∈ A
      rw [R.proj_lift]
      exact R.mapsTo hx
    obtain ⟨y, hy, t, ht, hyt⟩ := Submodule.mem_sup.1 d.push_chain
    obtain ⟨_, ⟨w, rfl⟩, r, hr, hwr⟩ := Submodule.mem_sup.1 hy
    obtain ⟨y', hy', t', ht', hyt'⟩ := Submodule.mem_sup.1 R.push_add
    obtain ⟨_, ⟨w', rfl⟩, r', hr', hwr'⟩ := Submodule.mem_sup.1 hy'
    have h := congrArg (push ℤ (R.lift : C(U.space, U.space)) (n + 1)) hyt
    rw [← hwr, map_add, map_add, push_boundary, map_sub, push_comp, ← hc, ← push_comp] at h
    have e : push ℤ (Cover.map U (R.reflected φ)) (n + 1)
        (-push ℤ (R.coverMapping φ) (n + 1) d.chain) - z =
        boundary ℤ (n + 1) (-push ℤ (R.lift : C(U.space, U.space)) (n + 2) w - w') +
          (-push ℤ (R.lift : C(U.space, U.space)) (n + 1) r - r') +
          (-push ℤ (R.lift : C(U.space, U.space)) (n + 1) t - t') := by
      have h' : push ℤ (Cover.map U (R.reflected φ)) (n + 1)
          (push ℤ (R.coverMapping φ) (n + 1) d.chain) =
          boundary ℤ (n + 1) (push ℤ (R.lift : C(U.space, U.space)) (n + 2) w) +
            push ℤ (R.lift : C(U.space, U.space)) (n + 1) r +
            push ℤ (R.lift : C(U.space, U.space)) (n + 1) t +
            push ℤ (R.lift : C(U.space, U.space)) (n + 1) z := by
        rw [h]
        abel
      have h'' : z = boundary ℤ (n + 1) w' + r' + t' -
          push ℤ (R.lift : C(U.space, U.space)) (n + 1) z := by
        rw [hwr', hyt']
        abel
      rw [map_neg, map_sub, map_neg]
      linear_combination (norm := abel) -h' - h''
    rw [e]
    refine Submodule.add_mem_sup (Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
      (sub_mem (neg_mem (push_supportedIn ℤ _ hA _ hr)) hr'))
      (sub_mem (neg_mem (R.push_lift_twist _ ht)) ht')
  maps_boundary x hx := R.mapsTo (d.maps_boundary hx)
  boundary_equiv := by
    obtain ⟨h, hh⟩ := d.boundary_equiv
    let ρA : A ≃ₜ A :=
      { toFun := fun a => ⟨R.target a.1, R.mapsTo a.2⟩
        invFun := fun a => ⟨R.target.symm a.1, R.mapsTo_symm a.2⟩
        left_inv := fun a => Subtype.ext (R.target.symm_apply_apply _)
        right_inv := fun a => Subtype.ext (R.target.apply_symm_apply _)
        continuous_toFun := (R.target.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          (R.target.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    refine ⟨h.trans ρA.toHomotopyEquiv, fun x => ?_⟩
    change R.target (h x : Y) = R.target (φ x.1)
    rw [hh]

end TargetReflection

end Novikov.WallSurgery.Odd
