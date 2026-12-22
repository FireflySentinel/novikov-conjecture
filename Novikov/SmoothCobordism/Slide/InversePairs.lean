module

public import Novikov.SmoothCobordism.Slide.InverseModel
public import Novikov.SmoothCobordism.Slide.InverseNormal
public import Novikov.SmoothCobordism.Slide.PathConnected
public import Novikov.SmoothCobordism.Rearrange.Values

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering

universe u

section Pairs

variable {X E π : Type u} [TopologicalSpace X] [TopologicalSpace E] [Group π] [MulAction π E]
  [ContinuousConstSMul π E] (p : C(E, X)) (hπ : ∀ (g : π) x, p (g • x) = p x)

theorem subsingleton_trans {A M Y : Set X} (hAM : A ⊆ M) (hMY : M ⊆ Y) (n : ℕ)
    (h₁ : Subsingleton (Relative.Homology ℤ (sublevelPair p A M) n))
    (h₂ : Subsingleton (Relative.Homology ℤ (sublevelPair p M Y) n)) :
    Subsingleton (Relative.Homology ℤ (sublevelPair p A Y) n) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨w, rfl⟩ := ((shortExact_triple p hAM hMY).exact_middle n z).mp (Subsingleton.elim _ _)
  rw [Subsingleton.elim w 0, map_zero]

theorem injective_tripleOut {A M Y : Set X} (hAM : A ⊆ M) (hMY : M ⊆ Y) (n : ℕ)
    (h : Subsingleton (Relative.Homology ℤ (sublevelPair p A M) n)) :
    Injective ((tripleOut p (Y := Y) hAM).homologyMap n) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨w, rfl⟩ := ((shortExact_triple p hAM hMY).exact_middle n z).mp hz
  rw [Subsingleton.elim w 0, map_zero]

theorem surjective_tripleIn {A M Y : Set X} (hAM : A ⊆ M) (hMY : M ⊆ Y) (n : ℕ)
    (h : Subsingleton (Relative.Homology ℤ (sublevelPair p M Y) n)) :
    Surjective ((tripleIn p (A := A) hMY).homologyMap n) := fun z =>
  ((shortExact_triple p hAM hMY).exact_middle n z).mp (Subsingleton.elim _ _)

def translateHom (A Y : Set X) (n : ℕ) :
    π →* Module.End ℤ (Relative.Homology ℤ (sublevelPair p A Y) n) where
  toFun g := translateHomology p hπ A Y g n
  map_one' := by
    refine LinearMap.ext fun z => ?_
    have h : coverTranslate p hπ Y (1 : π) = ContinuousMap.id _ :=
      ContinuousMap.ext fun y => Subtype.ext (one_smul π y.1)
    exact (WallSurgery.Odd.relativeMap_congr _ _ _ _ h _ (mapsTo_id _) n z).trans
      (WallSurgery.Odd.relativeMap_id _ (mapsTo_id _) n z)
  map_mul' g g' := by
    refine LinearMap.ext fun z => ?_
    have h : coverTranslate p hπ Y (g * g') =
        (coverTranslate p hπ Y g).comp (coverTranslate p hπ Y g') :=
      ContinuousMap.ext fun y => Subtype.ext (mul_smul g g' y.1)
    have hm := (mapsTo_coverTranslate p hπ A Y g).comp (mapsTo_coverTranslate p hπ A Y g')
    refine (WallSurgery.Odd.relativeMap_congr _ _ _ _ h _ hm n z).trans ?_
    exact (WallSurgery.Odd.relativeMap_comp _ _ _ _ _ (mapsTo_coverTranslate p hπ A Y g')
      (mapsTo_coverTranslate p hπ A Y g) n z).symm

theorem translate_natural {A Y A' Y' : Set X} (F : C(p ⁻¹' Y, p ⁻¹' Y'))
    (hF : MapsTo F (sublevelPair p A Y) (sublevelPair p A' Y'))
    (hFs : ∀ (g : π) y, F (coverTranslate p hπ Y g y) = coverTranslate p hπ Y' g (F y))
    (g : π) (n : ℕ) (z : Relative.Homology ℤ (sublevelPair p A Y) n) :
    (Relative.inducedMap ℤ _ _ F hF).homologyMap n (translateHom p hπ A Y n g z) =
      translateHom p hπ A' Y' n g ((Relative.inducedMap ℤ _ _ F hF).homologyMap n z) := by
  have e : F.comp (coverTranslate p hπ Y g) = (coverTranslate p hπ Y' g).comp F :=
    ContinuousMap.ext (hFs g)
  refine (WallSurgery.Odd.relativeMap_comp _ _ _ _ F (mapsTo_coverTranslate p hπ A Y g) hF n
    z).trans ?_
  refine (WallSurgery.Odd.relativeMap_congr _ _ _ _ e _
    ((mapsTo_coverTranslate p hπ A' Y' g).comp hF) n z).trans ?_
  exact (WallSurgery.Odd.relativeMap_comp _ _ _ _ _ hF (mapsTo_coverTranslate p hπ A' Y' g) n
    z).symm

end Pairs

section Rescale

variable {π H α : Type*} [Group π] [AddCommGroup H] (T : π →* Module.End ℤ H)

theorem exists_rescale (s t : α → H) (k : α → π) (m : α → ℤˣ)
    (h : ∀ i, t i = (m i : ℤ) • T (k i) (s i)) :
    ∃ e : (π × α →₀ ℤ) ≃ₗ[ℤ] (π × α →₀ ℤ), ∀ v,
      Finsupp.linearCombination ℤ (fun x : π × α => T x.1 (t x.2)) v =
        Finsupp.linearCombination ℤ (fun x : π × α => T x.1 (s x.2)) (e v) := by
  let F : (π × α →₀ ℤ) →ₗ[ℤ] (π × α →₀ ℤ) := Finsupp.lsum ℤ fun x =>
    (m x.2 : ℤ) • Finsupp.lsingle (x.1 * k x.2, x.2)
  let G : (π × α →₀ ℤ) →ₗ[ℤ] (π × α →₀ ℤ) := Finsupp.lsum ℤ fun x =>
    (m x.2 : ℤ) • Finsupp.lsingle (x.1 * (k x.2)⁻¹, x.2)
  have hF : ∀ (x : π × α) (a : ℤ), F (Finsupp.single x a) =
      Finsupp.single (x.1 * k x.2, x.2) ((m x.2 : ℤ) * a) := by
    intro x a
    simp [F, Finsupp.smul_single]
  have hG : ∀ (x : π × α) (a : ℤ), G (Finsupp.single x a) =
      Finsupp.single (x.1 * (k x.2)⁻¹, x.2) ((m x.2 : ℤ) * a) := by
    intro x a
    simp [G, Finsupp.smul_single]
  have hm : ∀ (i : α) (a : ℤ), (m i : ℤ) * ((m i : ℤ) * a) = a := by
    intro i a
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  have h₁ : F.comp G = LinearMap.id := by
    refine Finsupp.lhom_ext fun x a => ?_
    rw [LinearMap.comp_apply, hG, hF, LinearMap.id_apply]
    change Finsupp.single (x.1 * (k x.2)⁻¹ * k x.2, x.2) ((m x.2 : ℤ) * ((m x.2 : ℤ) * a)) = _
    rw [inv_mul_cancel_right, hm]
  have h₂ : G.comp F = LinearMap.id := by
    refine Finsupp.lhom_ext fun x a => ?_
    rw [LinearMap.comp_apply, hF, hG, LinearMap.id_apply]
    change Finsupp.single (x.1 * k x.2 * (k x.2)⁻¹, x.2) ((m x.2 : ℤ) * ((m x.2 : ℤ) * a)) = _
    rw [mul_inv_cancel_right, hm]
  refine ⟨LinearEquiv.ofLinearMap F G h₁ h₂, fun v => ?_⟩
  change _ = (Finsupp.linearCombination ℤ fun x : π × α => T x.1 (s x.2)).comp F v
  refine LinearMap.congr_fun (Finsupp.lhom_ext fun x a => ?_) v
  rw [LinearMap.comp_apply, hF, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, h, map_zsmul, map_mul, Module.End.mul_apply, smul_smul,
    mul_comm]

end Rescale

instance stronglyLocallyContractibleSpace_total {k : ℕ}
    {V V' : CompactManifold.{u} (manifoldModel (k + 1))} {B : CompactManifold.{u} (closedModel k)}
    (c : RelativeCobordism V V' B) : StronglyLocallyContractibleSpace c.total := by
  have h₁ : StronglyLocallyContractibleSpace (ManifoldHalfSpace (k + 1)) := inferInstance
  have h₂ : StronglyLocallyContractibleSpace (EuclideanHalfSpace 1) :=
    Slide.stronglyLocallyContractibleSpace_of_convex (s := {v : EuclideanSpace ℝ (Fin 1) |
      0 ≤ v 0}) EuclideanHalfSpace.convex
  let H := ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)
  have h₃ : StronglyLocallyContractibleSpace H :=
    inferInstanceAs (StronglyLocallyContractibleSpace
      (ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1))
  have h₄ : StronglyLocallyContractibleSpace (ULift.{u} H) :=
    (Homeomorph.ulift (X := H)).isOpenEmbedding.stronglyLocallyContractibleSpace
  exact Novikov.Fibering.stronglyLocallyContractibleSpace_of_charts (H := ULift.{u} H) fun y =>
    ⟨(chartAt H y).transHomeomorph (Homeomorph.ulift (X := H)).symm, by simp⟩

def coverProj {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V V' B) (x : c.total) :
    C(PathCover x, c.total) :=
  have := stronglyLocallyContractibleSpace_total c
  ⟨fun a => a.1, continuous_fst_pathCover⟩

theorem sum_cycleClass_push {X : Type u} [TopologicalSpace X] {π ι : Type*} [Fintype ι]
    (U : Set X) (G : π → C(X, X)) (hG : ∀ g, MapsTo (G g) U U) (n : ℕ) (y : ι → Chains ℤ X n)
    (hy : ∀ i, (supportedComplex ℤ U).projection.f n (y i) ∈ (Relative.complex ℤ U).cycles n)
    (u : ι → π →₀ ℤ) :
    ∃ h : (supportedComplex ℤ U).projection.f n
        (∑ i, (u i).sum fun g a => a • push ℤ (G g) n (y i)) ∈ (Relative.complex ℤ U).cycles n,
      (∑ i, (u i).sum fun g a => a • (Relative.inducedMap ℤ U U (G g) (hG g)).homologyMap n
        ((Relative.complex ℤ U).cycleClass _ (hy i))) =
      (Relative.complex ℤ U).cycleClass _ h := by
  have hg : ∀ i g, (supportedComplex ℤ U).projection.f n (push ℤ (G g) n (y i)) ∈
      (Relative.complex ℤ U).cycles n := fun i g =>
    (Relative.inducedMap ℤ U U (G g) (hG g)).maps_cycles (hy i)
  obtain ⟨Z, hZ⟩ : ∃ Z : (Relative.complex ℤ U).cycles n,
      Z = ∑ i, (u i).sum fun g a => a • ⟨_, hg i g⟩ := ⟨_, rfl⟩
  have h₁ : (Z : (Relative.complex ℤ U).M n) = (supportedComplex ℤ U).projection.f n
      (∑ i, (u i).sum fun g a => a • push ℤ (G g) n (y i)) := by
    rw [hZ, AddSubmonoidClass.coe_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
    refine (Finset.sum_congr rfl fun g _ => ?_).trans (map_sum _ _ _).symm
    exact (map_zsmul _ _ _).symm
  refine ⟨h₁ ▸ Z.2, ?_⟩
  have h₂ : (Relative.complex ℤ U).cycleClass _ (h₁ ▸ Z.2) =
      (Relative.complex ℤ U).quotientMap n Z :=
    congrArg ((Relative.complex ℤ U).quotientMap n) (Subtype.ext h₁.symm)
  rw [h₂, hZ, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [map_zsmul]
  rfl

theorem projection_boundaries_of_filling {X : Type u} [TopologicalSpace X] (W : Set X) (Z : Set W)
    (n : ℕ) (zc Y : Chains ℤ X (n + 2)) (R : Chains ℤ W (n + 1))
    (hzc : boundary ℤ (n + 1) zc ∈ supportedIn ℤ (Subtype.val '' Z) (n + 1))
    (hY : boundary ℤ (n + 1) Y =
      push ℤ (ContinuousMap.mk (Subtype.val : W → X) continuous_subtype_val) (n + 1) R)
    (hd : (supportedComplex ℤ W).projection.f (n + 2) (zc - Y) ∈
      (Relative.complex ℤ W).boundaries (n + 2)) :
    (supportedComplex ℤ Z).projection.f (n + 1) R ∈ (Relative.complex ℤ Z).boundaries (n + 1) := by
  let val : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hrange : ∀ m (t : Chains ℤ X m), t ∈ supportedIn ℤ W m →
      ∃ t' : Chains ℤ W m, push ℤ val m t' = t := by
    intro m t ht
    rw [← range_push_inclusion] at ht
    exact ht
  obtain ⟨w, hw⟩ := (supportedComplex ℤ W).projection_mem_boundaries.mp hd
  have hw' : zc - Y - boundary ℤ (n + 2) w ∈ supportedIn ℤ W (n + 2) := hw
  obtain ⟨y, hy⟩ := hrange _ _ hw'
  have hZW : Subtype.val '' Z ⊆ W := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  obtain ⟨z₁, hz₁⟩ := hrange _ _ (supportedComplex_mono hZW _ hzc)
  have hz₁Z : z₁ ∈ supportedIn ℤ Z (n + 1) := by
    have h₁ : z₁ ∈ supportedIn ℤ (val ⁻¹' (Subtype.val '' Z)) (n + 1) := by
      refine supportedIn_preimage ℤ val IsEmbedding.subtypeVal z₁ ?_
      rw [hz₁]
      exact hzc
    have e : val ⁻¹' (Subtype.val '' Z) = Z := Subtype.val_injective.preimage_image Z
    rwa [e] at h₁
  have hRb : R = z₁ - boundary ℤ (n + 1) y := by
    refine injective_push ℤ val Subtype.val_injective (n + 1) ?_
    rw [map_sub, hz₁, push_boundary, hy, map_sub, ← hY]
    have h : boundary ℤ (n + 1) (boundary ℤ (n + 2) w) = 0 :=
      (singularComplex ℤ X).d_sq (n + 1) w
    rw [map_sub, h, sub_zero]
    exact (sub_sub_cancel _ _).symm
  refine (supportedComplex ℤ Z).projection_mem_boundaries.mpr ⟨-y, ?_⟩
  change R - boundary ℤ (n + 1) (-y) ∈ supportedIn ℤ Z (n + 1)
  rw [hRb, map_neg, sub_neg_eq_add, sub_add_cancel]
  exact hz₁Z

theorem projection_boundaries_of_homologous {X : Type u} [TopologicalSpace X] {π ι : Type*}
    [Fintype ι] (Z W : Set X) (hZW : MapsTo (ContinuousMap.id X) Z W) (G : π → C(X, X))
    (hG : ∀ g, MapsTo (G g) W W) (n : ℕ) (y : ι → Chains ℤ X n)
    (hy : ∀ i, (supportedComplex ℤ W).projection.f n (y i) ∈ (Relative.complex ℤ W).cycles n)
    (u : ι → π →₀ ℤ) (zc : Chains ℤ X n)
    (hzc : (supportedComplex ℤ Z).projection.f n zc ∈ (Relative.complex ℤ Z).cycles n)
    (h : (Relative.inducedMap ℤ Z W (ContinuousMap.id X) hZW).homologyMap n
        ((Relative.complex ℤ Z).cycleClass _ hzc) =
      ∑ i, (u i).sum fun g a => a • (Relative.inducedMap ℤ W W (G g) (hG g)).homologyMap n
        ((Relative.complex ℤ W).cycleClass _ (hy i))) :
    (supportedComplex ℤ W).projection.f n
      (zc - ∑ i, (u i).sum fun g a => a • push ℤ (G g) n (y i)) ∈
        (Relative.complex ℤ W).boundaries n := by
  obtain ⟨hY, hcomb⟩ := sum_cycleClass_push W G hG n y hy u
  have h₁ := ChainMap.homologyMap_cycleClass (Relative.inducedMap ℤ Z W (ContinuousMap.id X) hZW)
    hzc
  rw [hcomb, h₁, Complex.cycleClass_eq_iff] at h
  have e : (Relative.inducedMap ℤ Z W (ContinuousMap.id X) hZW).f n
      ((supportedComplex ℤ Z).projection.f n zc) = (supportedComplex ℤ W).projection.f n zc :=
    congrArg ((supportedComplex ℤ W).projection.f n) (push_id ℤ n zc)
  rw [e] at h
  exact Eq.mpr (congrArg (· ∈ (Relative.complex ℤ W).boundaries n)
    (map_sub ((supportedComplex ℤ W).projection.f n) zc _)) h

theorem connecting_translate {X E π : Type u} [TopologicalSpace X] [TopologicalSpace E] [Group π]
    [MulAction π E] [ContinuousConstSMul π E] (p : C(E, X)) (hπ : ∀ (g : π) x, p (g • x) = p x)
    {A U Y : Set X} (hAU : A ⊆ U) (hUY : U ⊆ Y) (n : ℕ) (b : π)
    (w : Relative.Homology ℤ (sublevelPair p U Y) (n + 1)) :
    (shortExact_triple p hAU hUY).connecting n (translateHom p hπ U Y (n + 1) b w) =
      translateHom p hπ A U n b ((shortExact_triple p hAU hUY).connecting n w) := by
  have k₁ : (tripleIn p (A := A) hUY).comp (Relative.inducedMap ℤ _ _ (coverTranslate p hπ U b)
      (mapsTo_coverTranslate p hπ A U b)) =
      (Relative.inducedMap ℤ _ _ (coverTranslate p hπ Y b)
        (mapsTo_coverTranslate p hπ A Y b)).comp (tripleIn p (A := A) hUY) := by
    refine ChainMap.ext (funext fun m => LinearMap.ext fun w => ?_)
    obtain ⟨d, rfl⟩ := (supportedComplex ℤ (sublevelPair p A U)).shortExact.surjective m w
    change Chains ℤ (p ⁻¹' U) m at d
    change (supportedComplex ℤ (sublevelPair p A Y)).projection.f m
        (push ℤ (stepMap p hUY) m (push ℤ (coverTranslate p hπ U b) m d)) =
      (supportedComplex ℤ (sublevelPair p A Y)).projection.f m
        (push ℤ (coverTranslate p hπ Y b) m (push ℤ (stepMap p hUY) m d))
    rw [push_comp, push_comp]
    rfl
  have k₂ : (tripleOut p (Y := Y) hAU).comp (Relative.inducedMap ℤ _ _ (coverTranslate p hπ Y b)
      (mapsTo_coverTranslate p hπ A Y b)) =
      (Relative.inducedMap ℤ _ _ (coverTranslate p hπ Y b)
        (mapsTo_coverTranslate p hπ U Y b)).comp (tripleOut p (Y := Y) hAU) := by
    refine ChainMap.ext (funext fun m => LinearMap.ext fun w => ?_)
    obtain ⟨d, rfl⟩ := (supportedComplex ℤ (sublevelPair p A Y)).shortExact.surjective m w
    change Chains ℤ (p ⁻¹' Y) m at d
    change (supportedComplex ℤ (sublevelPair p U Y)).projection.f m
        (push ℤ (ContinuousMap.id _) m (push ℤ (coverTranslate p hπ Y b) m d)) =
      (supportedComplex ℤ (sublevelPair p U Y)).projection.f m
        (push ℤ (coverTranslate p hπ Y b) m (push ℤ (ContinuousMap.id _) m d))
    rw [push_comp, push_comp]
    rfl
  exact LinearMap.congr_fun ((shortExact_triple p hAU hUY).connecting_natural
    (shortExact_triple p hAU hUY) k₁ k₂ n) w

theorem inducedMap_empty_of_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) (V : Set Y) (hf : MapsTo f (∅ : Set X) V)
    (hg : MapsTo g (∅ : Set X) V) (n : ℕ) (z : Relative.Homology ℤ (∅ : Set X) n) :
    (Relative.inducedMap ℤ (∅ : Set X) V f hf).homologyMap n z =
      (Relative.inducedMap ℤ (∅ : Set X) V g hg).homologyMap n z := by
  obtain ⟨cz, hcz, rfl⟩ := (Relative.complex ℤ (∅ : Set X)).exists_representative n z
  obtain ⟨d, rfl⟩ := (supportedComplex ℤ (∅ : Set X)).shortExact.surjective n cz
  change Chains ℤ X n at d
  have hd : d ∈ (singularComplex ℤ X).cycles n := by
    cases n with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ n =>
      have h₁ : boundary ℤ n d ∈ supportedIn ℤ (∅ : Set X) n :=
        (supportedComplex ℤ (∅ : Set X)).projection_mem_cycles.mp hcz
      have h₀ : supportedIn ℤ (∅ : Set X) n = ⊥ := by
        have : IsEmpty (SingularSimplex (∅ : Set X) n) :=
          ⟨fun σ => (σ (Classical.arbitrary _)).2⟩
        have : Subsingleton (Chains ℤ (∅ : Set X) n) := Finsupp.uniqueOfLeft.instSubsingleton
        refine (range_push_inclusion ℤ (∅ : Set X)).symm.trans ?_
        exact LinearMap.range_eq_bot.mpr (LinearMap.ext fun w => by
          rw [Subsingleton.elim w 0, map_zero, map_zero])
      rw [h₀] at h₁
      exact (Submodule.mem_bot ℤ).mp h₁
  have key : ∀ (F : C(X, Y)) (hF : MapsTo F (∅ : Set X) V),
      (Relative.inducedMap ℤ (∅ : Set X) V F hF).homologyMap n
        ((Relative.complex ℤ (∅ : Set X)).cycleClass _ hcz) =
      (supportedComplex ℤ V).projection.homologyMap n
        (Homology.map ℤ F n ((singularComplex ℤ X).cycleClass d hd)) := by
    intro F hF
    rfl
  rw [key f hf, key g hg, Homology.map_eq_of_homotopic ℤ h]

theorem smul_crossing {X : Type*} [TopologicalSpace X] [StronglyLocallyContractibleSpace X]
    {x y₀ z z' n₀ : X} (arc : Path x y₀) (δ : Path y₀ z) (γ : Path z' n₀) (h : z = z')
    (arc' : Path n₀ x) :
    (⟨z, .mk (arc.trans δ)⟩ : PathCover x) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (arc.trans (δ.trans ((γ.cast h rfl).trans arc')))))⁻¹ •
        (⟨z', .mk (arc'.symm.trans γ.symm)⟩ : PathCover x) := by
  subst h
  refine Sigma.ext rfl (heq_of_eq ?_)
  have e : ∀ g : FundamentalGroup X x,
      FundamentalGroup.toPath g⁻¹ = (FundamentalGroup.toPath g).symm := fun _ => rfl
  change Path.Homotopic.Quotient.mk (arc.trans δ) =
    (FundamentalGroup.toPath (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (arc.trans (δ.trans (γ.trans arc')))))⁻¹).symm.trans
      (Path.Homotopic.Quotient.mk (arc'.symm.trans γ.symm))
  rw [e, quotient_symm_symm]
  change Path.Homotopic.Quotient.mk (arc.trans δ) =
    (Path.Homotopic.Quotient.mk (arc.trans (δ.trans (γ.trans arc')))).trans
      (Path.Homotopic.Quotient.mk (arc'.symm.trans γ.symm))
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk arc'),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

end Novikov.SmoothCobordism.Slide.Inverse
