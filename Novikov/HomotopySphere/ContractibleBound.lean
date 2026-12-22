module

public import Novikov.HomotopySphere.Removal
public import Novikov.HomotopySphere.RelativeFundamentalChain
public import Novikov.HomotopySphere.OddSurgery.Comparison
public import Novikov.Fibering.Whitehead.Theorem
public import Novikov.Fibering.Finiteness.Domination
public import Novikov.TopologicalBordism.NormalBundle
public import Novikov.NullBordism
public import Novikov.SmoothCobordism.LevelGroup.Complement

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere)

variable {n : ℕ}

theorem exists_reversing_diffeomorph (hn : 5 ≤ n) (S : OrientedHomotopySphere.{u} n)
    (Φ : S.space ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1)) :
    ∃ g : S.space ≃ₘ⟮closedModel n, closedModel n⟯ S.space,
      integralHomologyMap (TopCat.ofHom ⟨g, g.continuous⟩) n S.fundamentalClass =
        -S.fundamentalClass := by
  obtain ⟨h₁⟩ := nonempty_connectedSum_of_diffeomorph_sphere hn S Φ S.neg
  obtain ⟨h₂⟩ := nonempty_connectedSum_of_diffeomorph_sphere hn S.neg Φ S
  obtain ⟨g⟩ := nonempty_orientedDiffeomorph_of_connectedSum hn h₂.symm h₁
  exact ⟨g.toDiffeomorph, g.map_fundamentalClass⟩

theorem bijective_map_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ) :
    Bijective (Homology.map ℤ e.toFun k) := by
  have h₁ : (Homology.map ℤ e.invFun k).comp (Homology.map ℤ e.toFun k) = LinearMap.id := by
    rw [← Homology.map_comp, Homology.map_eq_of_homotopic ℤ (h := e.left_inv), Homology.map_id]
  have h₂ : (Homology.map ℤ e.toFun k).comp (Homology.map ℤ e.invFun k) = LinearMap.id := by
    rw [← Homology.map_comp, Homology.map_eq_of_homotopic ℤ (h := e.right_inv), Homology.map_id]
  exact ⟨LeftInverse.injective (g := Homology.map ℤ e.invFun k) (LinearMap.congr_fun h₁),
    RightInverse.surjective (g := Homology.map ℤ e.invFun k) (LinearMap.congr_fun h₂)⟩

theorem bijective_of_surjective_of_linearEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ A] [Module ℤ B] (f : A →ₗ[ℤ] B) (e : A ≃ₗ[ℤ] B) (h : Surjective f)
    (hB : Nonempty (B ≃ₗ[ℤ] ℤ) ∨ Subsingleton B) : Bijective f := by
  rcases hB with ⟨⟨c⟩⟩ | hB
  · have : Module.Finite ℤ A := Module.Finite.equiv (e.trans c).symm
    have h₁ : Injective (e.symm.toLinearMap.comp f) :=
      OrzechProperty.injective_of_surjective_endomorphism _ (e.symm.surjective.comp h)
    exact ⟨fun a b hab => h₁ (congrArg e.symm hab), h⟩
  · have : Subsingleton A := e.toEquiv.subsingleton
    exact ⟨fun a b _ => Subsingleton.elim a b, h⟩

theorem surjective_homology_of_excision {B V : Type*} [TopologicalSpace B] [TopologicalSpace V]
    (f : C(B, V)) (hf : IsOpenEmbedding f) {Y : Set V} (hY : IsOpen Y) (hc : range f ∪ Y = univ)
    (g : C(f ⁻¹' Y, Y)) (hg : ∀ b, (g b).1 = f b.1) (m : ℕ)
    [Subsingleton (Homology ℤ V (m + 1))] : Surjective (Homology.map ℤ g (m + 1)) := by
  intro a
  obtain ⟨y, hy, rfl⟩ : ∃ (y : Chains ℤ Y (m + 1))
      (hy : y ∈ (singularComplex ℤ Y).cycles (m + 1)),
      (singularComplex ℤ Y).cycleClass y hy = a :=
    (singularComplex ℤ Y).exists_representative (m + 1) a
  have hdy : boundary ℤ m y = 0 := hy
  have hy' : push ℤ (Chains.inclusion Y) (m + 1) y ∈ (singularComplex ℤ V).cycles (m + 1) := by
    change boundary ℤ m (push ℤ (Chains.inclusion Y) (m + 1) y) = 0
    exact (push_boundary ℤ (Chains.inclusion Y) m y).symm.trans (by rw [hdy, map_zero])
  obtain ⟨b, hb⟩ : ∃ b : Chains ℤ V (m + 2),
      boundary ℤ (m + 1) b = push ℤ (Chains.inclusion Y) (m + 1) y :=
    ((singularComplex ℤ V).cycleClass_eq_zero_iff hy').1 (Subsingleton.elim
      (α := Homology ℤ V (m + 1)) _ _)
  have hbc : (supportedComplex ℤ Y).projection.f (m + 2) b ∈
      (supportedComplex ℤ Y).quotientComplex.cycles (m + 2) := by
    refine (Subcomplex.projection_mem_cycles _).2 ?_
    change boundary ℤ (m + 1) b ∈ supportedIn ℤ Y (m + 1)
    rw [hb]
    exact push_inclusion_mem ℤ Y y
  obtain ⟨X', hX'⟩ := (Relative.excision ℤ f hY hf hc (m + 2)).2
    ((supportedComplex ℤ Y).quotientComplex.cycleClass _ hbc)
  obtain ⟨x', hx', rfl⟩ := (Relative.complex ℤ (f ⁻¹' Y)).exists_representative (m + 2) X'
  obtain ⟨x, rfl⟩ : ∃ x : Chains ℤ B (m + 2),
      (supportedComplex ℤ (f ⁻¹' Y)).projection.f (m + 2) x = x' :=
    (supportedComplex ℤ (f ⁻¹' Y)).shortExact.surjective (m + 2) x'
  rw [ChainMap.homologyMap_cycleClass, Complex.cycleClass_eq_iff] at hX'
  have h₁ : (supportedComplex ℤ Y).projection.f (m + 2) (push ℤ f (m + 2) x - b) ∈
      (supportedComplex ℤ Y).quotientComplex.boundaries (m + 2) := by
    exact (congrArg (· ∈ (supportedComplex ℤ Y).quotientComplex.boundaries (m + 2))
      (map_sub ((supportedComplex ℤ Y).projection.f (m + 2)) (push ℤ f (m + 2) x) b)).mpr hX'
  obtain ⟨d, hd⟩ := (supportedComplex ℤ Y).projection_mem_boundaries.1 h₁
  change push ℤ f (m + 2) x - b - boundary ℤ (m + 2) d ∈ supportedIn ℤ Y (m + 2) at hd
  have hdx : boundary ℤ (m + 1) x ∈ supportedIn ℤ (f ⁻¹' Y) (m + 1) :=
    (Subcomplex.projection_mem_cycles _).1 hx'
  obtain ⟨w, hw⟩ : boundary ℤ (m + 1) x ∈
      LinearMap.range (push ℤ (Chains.inclusion (f ⁻¹' Y)) (m + 1)) := by
    rw [range_push_inclusion]
    exact hdx
  obtain ⟨e', he'⟩ : push ℤ f (m + 2) x - b - boundary ℤ (m + 2) d ∈
      LinearMap.range (push ℤ (Chains.inclusion Y) (m + 2)) := by
    rw [range_push_inclusion]
    exact hd
  have hwc : w ∈ (singularComplex ℤ (f ⁻¹' Y)).cycles (m + 1) := by
    change boundary ℤ m w = 0
    refine injective_push ℤ (Chains.inclusion (f ⁻¹' Y)) Subtype.val_injective m ?_
    rw [push_boundary, hw, map_zero]
    exact (singularComplex ℤ B).d_sq m x
  have hkey : push ℤ g (m + 1) w = y + boundary ℤ (m + 1) e' := by
    refine injective_push ℤ (Chains.inclusion Y) Subtype.val_injective (m + 1) ?_
    have h₂ : push ℤ (Chains.inclusion Y) (m + 1) (push ℤ g (m + 1) w) =
        push ℤ f (m + 1) (push ℤ (Chains.inclusion (f ⁻¹' Y)) (m + 1) w) := by
      have e : (Chains.inclusion Y).comp g = f.comp (Chains.inclusion (f ⁻¹' Y)) :=
        ContinuousMap.ext hg
      rw [push_comp, push_comp, e]
    have h₃ : boundary ℤ (m + 1) (boundary ℤ (m + 2) d) = 0 :=
      (singularComplex ℤ V).d_sq (m + 1) d
    have hx : push ℤ f (m + 2) x =
        b + boundary ℤ (m + 2) d + push ℤ (Chains.inclusion Y) (m + 2) e' := by
      rw [he']
      abel
    have h₄ : boundary ℤ (m + 1) (push ℤ f (m + 2) x) =
        push ℤ (Chains.inclusion Y) (m + 1) y +
          push ℤ (Chains.inclusion Y) (m + 1) (boundary ℤ (m + 1) e') := by
      rw [hx, map_add, map_add, hb, h₃, add_zero, ← push_boundary]
    refine h₂.trans ?_
    rw [hw]
    exact ((push_boundary ℤ f (m + 1) x).trans h₄).trans
      (map_add (push ℤ (Chains.inclusion Y) (m + 1)) _ _).symm
  refine ⟨(singularComplex ℤ (f ⁻¹' Y)).cycleClass w hwc, ?_⟩
  change (OAI.Topology.SingularHomology.inducedMap ℤ g).homologyMap (m + 1)
    ((singularComplex ℤ (f ⁻¹' Y)).cycleClass w hwc) = (singularComplex ℤ Y).cycleClass y hy
  refine ((OAI.Topology.SingularHomology.inducedMap ℤ g).homologyMap_cycleClass hwc).trans ?_
  refine ((singularComplex ℤ Y).cycleClass_eq_iff _ _).2 ⟨e', ?_⟩
  change boundary ℤ (m + 1) e' = push ℤ g (m + 1) w - y
  rw [hkey]
  abel

theorem surjective_homology_of_fundamentalChain {M V : Type*} [TopologicalSpace M]
    [TopologicalSpace V] (β : C(M, V)) (hβ : IsEmbedding β) {c : V} (m : ℕ)
    [Subsingleton (Homology ℤ V (m + 1))] (z : Chains ℤ V (m + 2))
    (hz : boundary ℤ (m + 1) z ∈ supportedIn ℤ (range β) (m + 1))
    (hl : LefschetzDuality.IsLocalGenerator (m + 2) c z) (β' : C(M, ({c}ᶜ : Set V)))
    (hβ' : ∀ x, (β' x).1 = β x) : Surjective (Homology.map ℤ β' (m + 1)) := by
  intro a
  obtain ⟨y, hy, rfl⟩ : ∃ (y : Chains ℤ ({c}ᶜ : Set V) (m + 1))
      (hy : y ∈ (singularComplex ℤ ({c}ᶜ : Set V)).cycles (m + 1)),
      (singularComplex ℤ ({c}ᶜ : Set V)).cycleClass y hy = a :=
    (singularComplex ℤ ({c}ᶜ : Set V)).exists_representative (m + 1) a
  have hdy : boundary ℤ m y = 0 := hy
  have hy' : push ℤ (Chains.inclusion ({c}ᶜ : Set V)) (m + 1) y ∈ (singularComplex ℤ V).cycles (m + 1) := by
    change boundary ℤ m (push ℤ (Chains.inclusion ({c}ᶜ : Set V)) (m + 1) y) = 0
    exact (push_boundary ℤ (Chains.inclusion ({c}ᶜ : Set V)) m y).symm.trans (by rw [hdy, map_zero])
  obtain ⟨b, hb⟩ : ∃ b : Chains ℤ V (m + 2),
      boundary ℤ (m + 1) b = push ℤ (Chains.inclusion ({c}ᶜ : Set V)) (m + 1) y :=
    ((singularComplex ℤ V).cycleClass_eq_zero_iff hy').1 (Subsingleton.elim
      (α := Homology ℤ V (m + 1)) _ _)
  have hbc : (supportedComplex ℤ ({c}ᶜ : Set V)).projection.f (m + 2) b ∈
      (supportedComplex ℤ ({c}ᶜ : Set V)).quotientComplex.cycles (m + 2) := by
    refine (Subcomplex.projection_mem_cycles _).2 ?_
    change boundary ℤ (m + 1) b ∈ supportedIn ℤ ({c}ᶜ : Set V) (m + 1)
    rw [hb]
    exact push_inclusion_mem ℤ ({c}ᶜ : Set V) y
  obtain ⟨hzc, e, he⟩ := hl
  set k := e ((Relative.complex ℤ ({c}ᶜ : Set V)).cycleClass _ hbc) with hk
  have h₀ : (Relative.complex ℤ ({c}ᶜ : Set V)).cycleClass _ hbc =
      k • (Relative.complex ℤ ({c}ᶜ : Set V)).cycleClass _ hzc := by
    refine e.injective ?_
    rw [map_smul, he, ← hk, smul_eq_mul, mul_one]
  have hkz : k • (supportedComplex ℤ ({c}ᶜ : Set V)).projection.f (m + 2) z ∈
      (Relative.complex ℤ ({c}ᶜ : Set V)).cycles (m + 2) := Submodule.smul_mem _ _ hzc
  replace h₀ := ((Relative.complex ℤ ({c}ᶜ : Set V)).cycleClass_eq_iff hbc hkz).1
    (h₀.trans ((Relative.complex ℤ ({c}ᶜ : Set V)).cycleClass_smul k hzc).symm)
  have h₁ : (supportedComplex ℤ ({c}ᶜ : Set V)).projection.f (m + 2) (b - k • z) ∈
      (supportedComplex ℤ ({c}ᶜ : Set V)).quotientComplex.boundaries (m + 2) := by
    have e₁ : (supportedComplex ℤ ({c}ᶜ : Set V)).projection.f (m + 2) (b - k • z) =
        (supportedComplex ℤ ({c}ᶜ : Set V)).projection.f (m + 2) b -
          k • (supportedComplex ℤ ({c}ᶜ : Set V)).projection.f (m + 2) z :=
      (map_sub ((supportedComplex ℤ ({c}ᶜ : Set V)).projection.f (m + 2)) b (k • z)).trans
        (congrArg _ (map_smul ((supportedComplex ℤ ({c}ᶜ : Set V)).projection.f (m + 2)) k z))
    exact e₁ ▸ h₀
  obtain ⟨d, hd⟩ := (supportedComplex ℤ ({c}ᶜ : Set V)).projection_mem_boundaries.1 h₁
  change b - k • z - boundary ℤ (m + 2) d ∈ supportedIn ℤ ({c}ᶜ : Set V) (m + 2) at hd
  obtain ⟨e', he'⟩ : b - k • z - boundary ℤ (m + 2) d ∈
      LinearMap.range (push ℤ (Chains.inclusion ({c}ᶜ : Set V)) (m + 2)) := by
    rw [range_push_inclusion]
    exact hd
  obtain ⟨w, -, hw⟩ : boundary ℤ (m + 1) z ∈
      (supportedIn ℤ (univ : Set M) (m + 1)).map (push ℤ β (m + 1)) := by
    rw [map_supportedIn ℤ β hβ.isInducing, image_univ]
    exact hz
  have hwc : w ∈ (singularComplex ℤ M).cycles (m + 1) := by
    change boundary ℤ m w = 0
    refine injective_push ℤ β hβ.injective m ?_
    rw [push_boundary, hw, map_zero]
    exact (singularComplex ℤ V).d_sq m z
  have hkey : push ℤ β' (m + 1) (k • w) = y - boundary ℤ (m + 1) e' := by
    refine injective_push ℤ (Chains.inclusion ({c}ᶜ : Set V)) Subtype.val_injective (m + 1) ?_
    have h₂ : push ℤ (Chains.inclusion ({c}ᶜ : Set V)) (m + 1) (push ℤ β' (m + 1) (k • w)) =
        push ℤ β (m + 1) (k • w) := by
      have e₀ : (Chains.inclusion ({c}ᶜ : Set V)).comp β' = β := ContinuousMap.ext hβ'
      rw [push_comp, e₀]
    have h₃ : boundary ℤ (m + 1) (boundary ℤ (m + 2) d) = 0 :=
      (singularComplex ℤ V).d_sq (m + 1) d
    have h₄ : boundary ℤ (m + 1) (push ℤ (Chains.inclusion ({c}ᶜ : Set V)) (m + 2) e') =
        boundary ℤ (m + 1) b - k • boundary ℤ (m + 1) z := by
      rw [he', map_sub, map_sub, map_zsmul, h₃, sub_zero]
    have h₅ : push ℤ (Chains.inclusion ({c}ᶜ : Set V)) (m + 1) (boundary ℤ (m + 1) e') =
        push ℤ (Chains.inclusion ({c}ᶜ : Set V)) (m + 1) y - k • boundary ℤ (m + 1) z := by
      rw [push_boundary, h₄, hb]
    refine h₂.trans ?_
    rw [map_zsmul, hw, map_sub, h₅, sub_sub_cancel]
  refine ⟨(singularComplex ℤ M).cycleClass (k • w) (Submodule.smul_mem _ _ hwc), ?_⟩
  change (OAI.Topology.SingularHomology.inducedMap ℤ β').homologyMap (m + 1)
    ((singularComplex ℤ M).cycleClass (k • w) (Submodule.smul_mem _ _ hwc)) =
      (singularComplex ℤ ({c}ᶜ : Set V)).cycleClass y hy
  refine ((OAI.Topology.SingularHomology.inducedMap ℤ β').homologyMap_cycleClass _).trans ?_
  refine ((singularComplex ℤ ({c}ᶜ : Set V)).cycleClass_eq_iff _ _).2 ⟨-e', ?_⟩
  change boundary ℤ (m + 1) (-e') = push ℤ β' (m + 1) (k • w) - y
  rw [hkey, map_neg]
  abel

theorem exists_punctureEquiv {V : Type*} [TopologicalSpace V] [T2Space V]
    (κ : OpenPartialHomeomorph (Fin (n + 1) → ℝ) V)
    (hsrc : κ.source = {y | coordinateNorm y < 3}) :
    ∃ e : ContinuousMap.HomotopyEquiv
        ((κ '' {y : Fin (n + 1) → ℝ | coordinateNorm y < 1})ᶜ : Set V) ({κ 0}ᶜ : Set V),
      ∀ w, (e.toFun w).1 = w.1 := by
  have hsph : ∀ y, coordinateNorm y < 3 → y ∈ κ.source := fun y hy => by rw [hsrc]; exact hy
  have h0 : (0 : Fin (n + 1) → ℝ) ∈ κ.source := hsph 0 (by rw [coordinateNorm_zero]; norm_num)
  set D : Set V := κ '' {y : Fin (n + 1) → ℝ | coordinateNorm y ≤ 1} with hD
  set O : Set V := κ '' {y : Fin (n + 1) → ℝ | coordinateNorm y < 1} with hO
  have hDc : IsClosed D := by
    refine (IsCompact.image_of_continuousOn ?_ (κ.continuousOn.mono fun y hy =>
      hsph y (lt_of_le_of_lt hy (by norm_num)))).isClosed
    refine (isCompact_closedBall (0 : Fin (n + 1) → ℝ) 1).of_isClosed_subset
      (isClosed_le continuous_coordinateNorm continuous_const) fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    exact (norm_le_coordinateNorm y).trans hy
  have hOo : IsOpen O := κ.isOpen_image_of_subset_source
    (isOpen_lt continuous_coordinateNorm continuous_const)
    fun y (hy : coordinateNorm y < 1) => hsph y (by linarith)
  have hDx : ∀ y ∈ D, y ∈ κ.target ∧ coordinateNorm (κ.symm y) ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : coordinateNorm x ≤ 1 := hx
    have hxs := hsph x (by linarith)
    exact ⟨κ.map_source hxs, by rwa [κ.left_inv hxs]⟩
  have hpos : ∀ y ∈ D, y ≠ κ 0 → 0 < coordinateNorm (κ.symm y) := fun y hy hne => by
    refine coordinateNorm_pos fun h => hne ?_
    rw [← κ.right_inv (hDx y hy).1, h]
  have honO : ∀ y ∈ D, y ∉ O → coordinateNorm (κ.symm y) = 1 := fun y hy hn => by
    refine le_antisymm (hDx y hy).2 (le_of_not_gt fun h => hn ⟨κ.symm y, h, ?_⟩)
    exact κ.right_inv (hDx y hy).1
  set Y : Set V := {κ 0}ᶜ with hY
  set a : I → V → ℝ := fun t y => (1 - (t : ℝ)) * (coordinateNorm (κ.symm y))⁻¹ + t with ha
  have ha0 : ∀ (t : I) y, y ∈ D → y ≠ κ 0 → 0 < a t y ∧
      coordinateNorm (a t y • κ.symm y) = (1 - (t : ℝ)) + t * coordinateNorm (κ.symm y) := by
    intro t y hy hne
    have h₁ := hpos y hy hne
    have h₂ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    have h₃ : 0 < a t y := by
      rcases t.2.1.lt_or_eq with h | h
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h₂ (inv_nonneg.2 h₁.le)) h
      · change 0 < (1 - (t : ℝ)) * (coordinateNorm (κ.symm y))⁻¹ + t
        rw [← h, sub_zero, one_mul, add_zero]
        exact inv_pos.2 h₁
    refine ⟨h₃, ?_⟩
    rw [coordinateNorm_smul h₃.le]
    change ((1 - (t : ℝ)) * (coordinateNorm (κ.symm y))⁻¹ + t) * coordinateNorm (κ.symm y) = _
    rw [add_mul, mul_assoc, inv_mul_cancel₀ h₁.ne', mul_one]
  have ha1 : ∀ (t : I) y, y ∈ D → y ≠ κ 0 → coordinateNorm (a t y • κ.symm y) ≤ 1 := by
    intro t y hy hne
    rw [(ha0 t y hy hne).2]
    have h₁ := mul_le_mul_of_nonneg_left (hDx y hy).2 t.2.1
    linarith
  have hane : ∀ (t : I) y, y ∈ D → y ≠ κ 0 → κ (a t y • κ.symm y) ≠ κ 0 := by
    intro t y hy hne h
    have h₁ := κ.injOn (hsph _ (lt_of_le_of_lt (ha1 t y hy hne) (by norm_num))) h0 h
    rcases smul_eq_zero.1 h₁ with h₂ | h₂
    · exact (ha0 t y hy hne).1.ne' h₂
    · have := hpos y hy hne
      rw [h₂, coordinateNorm_zero] at this
      exact lt_irrefl _ this
  classical
  set H : I × Y → Y := fun p =>
    if h : p.2.1 ∈ D then ⟨κ (a p.1 p.2.1 • κ.symm p.2.1), hane p.1 p.2.1 h p.2.2⟩ else p.2
    with hH
  have hHD : ∀ p : I × Y, p.2.1 ∈ D → (H p).1 = κ (a p.1 p.2.1 • κ.symm p.2.1) :=
    fun p hp => congrArg Subtype.val (dite_eq_left hp)
  have hHO : ∀ p : I × Y, p.2.1 ∉ O → H p = p.2 := fun p hp => by
    by_cases h : p.2.1 ∈ D
    · refine Subtype.ext ((hHD p h).trans ?_)
      have h₁ := honO _ h hp
      have h₂ : a p.1 p.2.1 = 1 := by
        change (1 - (p.1 : ℝ)) * (coordinateNorm (κ.symm p.2.1))⁻¹ + p.1 = 1
        rw [h₁, inv_one, mul_one, sub_add_cancel]
      rw [h₂, one_smul, κ.right_inv (hDx _ h).1]
    · exact dite_eq_right h
  have hHc : Continuous H := by
    rw [← continuousOn_univ]
    have e : (univ : Set (I × Y)) = {p | p.2.1 ∈ D} ∪ {p | p.2.1 ∉ O} := by
      refine (eq_univ_of_forall fun p => ?_).symm
      by_cases h : p.2.1 ∈ O
      · refine Or.inl ?_
        obtain ⟨x, hx, h'⟩ := h
        exact ⟨x, show coordinateNorm x ≤ 1 from le_of_lt hx, h'⟩
      · exact Or.inr h
    have hv : Continuous fun p : I × Y => p.2.1 := continuous_subtype_val.comp continuous_snd
    rw [e]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hDc.preimage hv) (hOo.isClosed_compl.preimage hv)
    · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      refine ContinuousOn.congr (f := fun p : I × Y => κ (a p.1 p.2.1 • κ.symm p.2.1)) ?_
        fun p hp => hHD p hp
      have hsy : ContinuousOn (fun p : I × Y => κ.symm p.2.1) {p | p.2.1 ∈ D} :=
        κ.continuousOn_symm.comp hv.continuousOn fun p hp => (hDx _ hp).1
      have hac : ContinuousOn (fun p : I × Y => a p.1 p.2.1) {p | p.2.1 ∈ D} := by
        have ht : Continuous fun p : I × Y => (p.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        refine ((continuous_const.sub ht).continuousOn.mul
          ((continuous_coordinateNorm.comp_continuousOn hsy).inv₀ fun p hp => ?_)).add
          ht.continuousOn
        exact (hpos _ hp p.2.2).ne'
      exact κ.continuousOn.comp (hac.smul hsy) fun p hp =>
        hsph _ (lt_of_le_of_lt (ha1 _ _ hp p.2.2) (by norm_num))
    · exact continuous_snd.continuousOn.congr fun p hp => hHO p hp
  have hr : ∀ y : Y, (H (1, y)) = y := fun y => by
    by_cases h : y.1 ∈ D
    · refine Subtype.ext ((hHD (1, y) h).trans ?_)
      have h₂ : a 1 y.1 = 1 := by
        change (1 - ((1 : I) : ℝ)) * (coordinateNorm (κ.symm y.1))⁻¹ + ((1 : I) : ℝ) = 1
        simp
      change κ (a 1 y.1 • κ.symm y.1) = y.1
      rw [h₂, one_smul, κ.right_inv (hDx _ h).1]
    · exact dite_eq_right h
  have hr0 : ∀ y : Y, (H (0, y)).1 ∉ O := fun y => by
    by_cases h : y.1 ∈ D
    · rw [hHD (0, y) h]
      rintro ⟨x, hx, h'⟩
      have h₁ : coordinateNorm (a 0 y.1 • κ.symm y.1) = 1 := by
        rw [(ha0 0 y.1 h y.2).2]
        simp
      have hx' : coordinateNorm x < 1 := hx
      rw [κ.injOn (hsph x (by linarith)) (hsph _ (by rw [h₁]; norm_num)) h', h₁] at hx'
      exact lt_irrefl _ hx'
    · have e' : H (0, y) = y := dite_eq_right h
      rw [e']
      rintro ⟨x, hx, h'⟩
      exact h ⟨x, show coordinateNorm x ≤ 1 from le_of_lt hx, h'⟩
  have hOne : ∀ w : V, w ∉ O → w ≠ κ 0 := fun w hw h => by
    refine hw (h ▸ ⟨0, ?_, rfl⟩)
    change coordinateNorm (0 : Fin (n + 1) → ℝ) < 1
    rw [coordinateNorm_zero]
    exact one_pos
  set i : C((Oᶜ : Set V), Y) := ⟨fun w => ⟨w.1, hOne w.1 w.2⟩,
    continuous_subtype_val.subtype_mk _⟩ with hi
  set r : C(Y, (Oᶜ : Set V)) := ⟨fun y => ⟨(H (0, y)).1, hr0 y⟩,
    (continuous_subtype_val.comp (hHc.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
    with hr'
  have hri : r.comp i = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun w => Subtype.ext ?_
    change (H (0, i w)).1 = (i w).1
    exact congrArg Subtype.val (hHO (0, i w) w.2)
  have hir : (i.comp r).Homotopic (ContinuousMap.id Y) :=
    ⟨{ toContinuousMap := ⟨H, hHc⟩
       map_zero_left := fun y => Subtype.ext rfl
       map_one_left := hr }⟩
  exact ⟨⟨i, r, hri ▸ ContinuousMap.Homotopic.refl _, hir⟩, fun _ => rfl⟩

theorem isPathConnected_punctureBall (m : ℕ) (hm : 1 ≤ m) :
    IsPathConnected {y : Fin (m + 1) → ℝ | 0 < coordinateNorm y ∧ coordinateNorm y < 2} := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < m + 1)
  set P : Set (Fin (m + 1) → ℝ) := {y | 0 < coordinateNorm y ∧ coordinateNorm y < 2} with hP
  set S : Set (Fin (m + 1) → ℝ) := (discCoords (m + 1)).symm '' sphere 0 1 with hS
  have hSc : IsPathConnected S :=
    (isPathConnected_sphere hrank 0 zero_le_one).image (discCoords (m + 1)).symm.continuous
  have hS1 : ∀ y ∈ S, coordinateNorm y = 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [coordinateNorm_eq_norm, (discCoords (m + 1)).apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 hx
  have hSP : S ⊆ P := fun y hy => by
    change 0 < coordinateNorm y ∧ coordinateNorm y < 2
    rw [hS1 y hy]
    norm_num
  obtain ⟨s₀, hs₀, hs⟩ := hSc
  refine ⟨s₀, hSP hs₀, fun {y} hy => ?_⟩
  have hn := hy.1
  set y₁ := (coordinateNorm y)⁻¹ • y with hy₁
  have hy₁S : y₁ ∈ S := by
    refine ⟨discCoords (m + 1) y₁, ?_, (discCoords (m + 1)).symm_apply_apply _⟩
    rw [mem_sphere_zero_iff_norm, ← coordinateNorm_eq_norm, hy₁,
      coordinateNorm_smul (inv_nonneg.2 hn.le), inv_mul_cancel₀ hn.ne']
  have h₁ : JoinedIn P s₀ y₁ := (hs hy₁S).mono hSP
  have h₂ : JoinedIn P y₁ y := by
    refine JoinedIn.of_segment_subset fun z hz => ?_
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have e : a • y₁ + b • y = (a * (coordinateNorm y)⁻¹ + b) • y := by
      rw [hy₁, smul_smul, add_smul]
    have h₃ : 0 ≤ a * (coordinateNorm y)⁻¹ + b :=
      add_nonneg (mul_nonneg ha (inv_nonneg.2 hn.le)) hb
    have h₄ : coordinateNorm (a • y₁ + b • y) = a + b * coordinateNorm y := by
      rw [e, coordinateNorm_smul h₃, add_mul, mul_assoc, inv_mul_cancel₀ hn.ne', mul_one]
    change 0 < coordinateNorm _ ∧ coordinateNorm _ < 2
    rw [h₄]
    have h₅ := hy.2
    have ha1 : a = 1 - b := by linarith
    rw [ha1]
    have hb1 : b ≤ 1 := by linarith
    refine ⟨?_, ?_⟩
    · rcases hb1.lt_or_eq with h | h
      · have := mul_nonneg hb hn.le
        linarith
      · rw [h, sub_self, zero_add, one_mul]
        exact hn
    · rcases hb.lt_or_eq with h | h
      · have := mul_lt_mul_of_pos_left h₅ h
        linarith
      · rw [← h, sub_zero, zero_mul, add_zero]
        norm_num
  exact h₁.trans h₂

theorem pathConnectedSpace_puncture {V : Type*} [TopologicalSpace V] [T2Space V]
    [PathConnectedSpace V] {m : ℕ} (hm : 1 ≤ m) (κ : OpenPartialHomeomorph (Fin (m + 1) → ℝ) V)
    (hsrc : κ.source = {y | coordinateNorm y < 3}) : PathConnectedSpace ({κ 0}ᶜ : Set V) := by
  have hsph : ∀ y, coordinateNorm y < 3 → y ∈ κ.source := fun y hy => by rw [hsrc]; exact hy
  have h0 : (0 : Fin (m + 1) → ℝ) ∈ κ.source := hsph 0 (by rw [coordinateNorm_zero]; norm_num)
  set P : Set (Fin (m + 1) → ℝ) := {y | 0 < coordinateNorm y ∧ coordinateNorm y < 2} with hP
  have hPs : P ⊆ κ.source := fun y hy => hsph y (by linarith [hy.2])
  have hPc : IsPathConnected (κ '' P) :=
    (isPathConnected_punctureBall m hm).image' (κ.continuousOn.mono hPs)
  have hPY : κ '' P ⊆ {κ 0}ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ h
    have h₁ := κ.injOn (hPs hy) h0 h
    have h₂ := hy.1
    rw [h₁, coordinateNorm_zero] at h₂
    exact lt_irrefl _ h₂
  set D : Set V := κ '' {y : Fin (m + 1) → ℝ | coordinateNorm y ≤ 1} with hD
  set O : Set V := κ '' {y : Fin (m + 1) → ℝ | coordinateNorm y < 1} with hO
  have hDc : IsClosed D := by
    refine (IsCompact.image_of_continuousOn ?_ (κ.continuousOn.mono fun y hy =>
      hsph y (lt_of_le_of_lt hy (by norm_num)))).isClosed
    refine (isCompact_closedBall (0 : Fin (m + 1) → ℝ) 1).of_isClosed_subset
      (isClosed_le continuous_coordinateNorm continuous_const) fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    exact (norm_le_coordinateNorm y).trans hy
  have hOo : IsOpen O := κ.isOpen_image_of_subset_source
    (isOpen_lt continuous_coordinateNorm continuous_const)
    fun y (hy : coordinateNorm y < 1) => hsph y (by linarith)
  have hOD : O ⊆ D := image_mono fun y (hy : coordinateNorm y < 1) => le_of_lt hy
  have hc0 : κ 0 ∈ O := ⟨0, by
    change coordinateNorm (0 : Fin (m + 1) → ℝ) < 1
    rw [coordinateNorm_zero]
    exact one_pos, rfl⟩
  have key : ∀ y : V, y ≠ κ 0 → ∃ p ∈ κ '' P, JoinedIn {κ 0}ᶜ y p := by
    intro y hy
    by_cases hyD : y ∈ D
    · obtain ⟨x, hx, rfl⟩ := hyD
      have hx' : coordinateNorm x ≤ 1 := hx
      have hx0 : x ≠ 0 := fun h => hy (by rw [h])
      have hxP : x ∈ P := ⟨coordinateNorm_pos hx0, lt_of_le_of_lt hx' (by norm_num)⟩
      exact ⟨κ x, mem_image_of_mem κ hxP, JoinedIn.refl hy⟩
    obtain ⟨γ⟩ := PathConnectedSpace.joined y (κ 0)
    set T : Set I := γ ⁻¹' D with hT
    have hTc : IsClosed T := hDc.preimage γ.continuous
    have hTn : T.Nonempty := ⟨1, by
      change γ 1 ∈ D
      rw [γ.target]
      exact hOD hc0⟩
    set t := sInf T with ht
    have htT : t ∈ T := hTc.sInf_mem hTn
    have hbefore : ∀ s : I, s < t → γ s ∉ D := fun s hs h => not_le.2 hs (sInf_le h)
    have ht0 : 0 < t := by
      refine lt_of_le_of_ne t.2.1 fun h => hyD ?_
      have h' : t = 0 := h.symm
      have h₁ : γ t ∈ D := htT
      rwa [h', γ.source] at h₁
    have htO : γ t ∉ O := fun h => by
      have h₁ : ∀ᶠ s in 𝓝[<] t, γ s ∈ O :=
        (γ.continuous.continuousAt.eventually_mem (hOo.mem_nhds h)).filter_mono
          nhdsWithin_le_nhds
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
      obtain ⟨s, hs, hst⟩ := (h₁.and self_mem_nhdsWithin).exists
      exact hbefore s hst (hOD hs)
    have htP : γ t ∈ κ '' P := by
      obtain ⟨x, hx, h⟩ : γ t ∈ D := htT
      have hx' : coordinateNorm x ≤ 1 := hx
      have h1 : coordinateNorm x = 1 := le_antisymm hx' (le_of_not_gt fun h' => htO ⟨x, h', h⟩)
      exact ⟨x, ⟨by rw [h1]; exact one_pos, by rw [h1]; norm_num⟩, h⟩
    have hseg : ∀ s : I, s * t ≤ t := fun s => mul_le_of_le_one_left t.2.1 s.2.2
    have hne : ∀ s : I, γ (s * t) ≠ κ 0 := fun s h => by
      rcases (hseg s).lt_or_eq with h' | h'
      · exact hbefore _ h' (h.symm ▸ hOD hc0)
      · rw [h'] at h
        exact htO (h.symm ▸ hc0)
    refine ⟨γ t, htP, ⟨⟨⟨fun s => γ (s * t), γ.continuous.comp
      (continuous_id.mul continuous_const)⟩, ?_, ?_⟩, hne⟩⟩
    · change γ (0 * t) = y
      rw [zero_mul, γ.source]
    · change γ (1 * t) = γ t
      rw [one_mul]
  refine isPathConnected_iff_pathConnectedSpace.1 ?_
  obtain ⟨b, hb, hbj⟩ := hPc
  refine ⟨b, hPY hb, fun {y} hy => ?_⟩
  obtain ⟨p, hp, hyp⟩ := key y hy
  exact ((hbj hp).mono hPY).trans hyp.symm

theorem simplyConnectedSpace_puncture {V : Type*} [TopologicalSpace V] [T2Space V]
    [SimplyConnectedSpace V] {m : ℕ} (hm : 2 ≤ m)
    (κ : OpenPartialHomeomorph (Fin (m + 1) → ℝ) V)
    (hsrc : κ.source = {y | coordinateNorm y < 3}) : SimplyConnectedSpace ({κ 0}ᶜ : Set V) := by
  have : PathConnectedSpace ({κ 0}ᶜ : Set V) := pathConnectedSpace_puncture (by omega) κ hsrc
  set F := EuclideanSpace ℝ (Fin (m + 1)) with hF
  have hsph : ∀ y, coordinateNorm y < 3 → y ∈ κ.source := fun y hy => by rw [hsrc]; exact hy
  set b := OpenPartialHomeomorph.univBall (0 : F) 2 with hb
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hbt : b.target = ball 0 2 := OpenPartialHomeomorph.univBall_target _ (by norm_num)
  have hb0 : b 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hbm : ∀ x, (discCoords (m + 1)).symm (b x) ∈ κ.source := fun x => by
    refine hsph _ ?_
    rw [coordinateNorm_eq_norm, (discCoords (m + 1)).apply_symm_apply]
    have h₁ : b x ∈ b.target := b.map_source (hbs ▸ mem_univ x)
    rw [hbt, mem_ball_zero_iff] at h₁
    linarith
  set f : F → V := fun x => κ ((discCoords (m + 1)).symm (b x)) with hf
  have hfe : IsOpenEmbedding f := by
    have hbe : IsOpenEmbedding b := b.isOpenEmbedding hbs
    have h₁ : IsOpenEmbedding fun x => (discCoords (m + 1)).symm (b x) :=
      (discCoords (m + 1)).symm.toHomeomorph.isOpenEmbedding.comp hbe
    have h₂ : IsOpenEmbedding (κ.source.domRestrict κ) := κ.isOpenEmbedding_restrict
    have h₃ : IsOpenEmbedding (codRestrict (fun x => (discCoords (m + 1)).symm (b x))
        κ.source hbm) := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap (h₁.continuous.codRestrict hbm)
        (fun x y h => h₁.injective (congrArg Subtype.val h)) fun s hs => ?_
      have e : codRestrict (fun x => (discCoords (m + 1)).symm (b x)) κ.source hbm '' s =
          Subtype.val ⁻¹' ((fun x => (discCoords (m + 1)).symm (b x)) '' s) := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, h⟩
          exact ⟨x, hx, Subtype.ext h⟩
      rw [e]
      exact (h₁.isOpenMap s hs).preimage continuous_subtype_val
    exact h₂.comp h₃
  have hf0 : f 0 = κ 0 := by
    change κ ((discCoords (m + 1)).symm (b 0)) = κ 0
    rw [hb0, map_zero]
  have hthin : SmoothCobordism.LevelGroup.IsThinAt ({0} : Set F) 0 := by
    have h₁ := (SmoothCobordism.LevelGroup.isThinAt_and_isSliceAt_snd (E := Fin 0 → ℝ) (F := F)).1
      (by
        change 3 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        rw [finrank_euclideanSpace_fin]
        omega)
    set h := Homeomorph.uniqueProd (Fin 0 → ℝ) F with hh
    have e : h ⁻¹' {0} = {z : (Fin 0 → ℝ) × F | z.2 = 0} := rfl
    have h₂ := SmoothCobordism.LevelGroup.IsThinAt.image (f := h) h.isOpenEmbedding (S := ({0} : Set F))
      (x := 0) (e ▸ h₁)
    exact h₂
  have hthin' : SmoothCobordism.LevelGroup.IsThinAt ({κ 0} : Set V) (κ 0) := by
    have e : f ⁻¹' {κ 0} = {0} := by
      ext x
      exact ⟨fun h => hfe.injective (h.trans hf0.symm), fun h => by
        rw [mem_singleton_iff] at h
        rw [h]
        exact hf0⟩
    have h₂ := SmoothCobordism.LevelGroup.IsThinAt.image hfe (S := {κ 0}) (x := 0) (e ▸ hthin)
    rwa [hf0] at h₂
  have hR := SmoothCobordism.LevelGroup.reflects_of_isThinAt (S := ({κ 0} : Set V)) isClosed_singleton
    (fun x hx => by
      rw [mem_singleton_iff] at hx
      rw [hx]
      exact hthin')
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨this, fun x p => ?_⟩
  exact hR x p (SimplyConnectedSpace.paths_homotopic _ _)

theorem exists_puncturedBallEquiv {S : Type*} [TopologicalSpace S]
    [ChartedSpace (Fin n → ℝ) S] (Φ : S ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1))
    {T : Set {y : Fin (n + 1) → ℝ // coordinateNorm y < 2}} (hT : ∀ b, b ∈ T ↔ b.1 ≠ 0) :
    ∃ e : ContinuousMap.HomotopyEquiv S T, ∀ s, (e.toFun s).1.1 = sphereCoords Φ s := by
  have h1 : ∀ s, coordinateNorm (sphereCoords Φ s) = 1 := coordinateNorm_sphereCoords Φ
  have h2 : ∀ s, coordinateNorm (sphereCoords Φ s) < 2 := fun s => by rw [h1]; norm_num
  have h3 : ∀ s, sphereCoords Φ s ≠ 0 := fun s h => by
    have := h1 s
    rw [h, coordinateNorm_zero] at this
    exact zero_ne_one this
  have h4 : ∀ t : T, t.1.1 ≠ 0 := fun t => (hT _).1 t.2
  set i : C(S, T) := ⟨fun s => ⟨⟨sphereCoords Φ s, h2 s⟩, (hT _).2 (h3 s)⟩,
    ((contMDiff_sphereCoords Φ).continuous.subtype_mk _).subtype_mk _⟩ with hi
  set r : C(T, S) := ⟨fun t => Φ.symm (sphereNormalize n t.1.1), by
    refine Φ.symm.continuous.comp (continuous_iff_continuousAt.2 fun t => ?_)
    exact ContinuousAt.comp (g := sphereNormalize n) (f := fun t : T => t.1.1)
      (contMDiffAt_sphereNormalize (h4 t)).continuousAt
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt⟩ with hr
  have hri : r.comp i = ContinuousMap.id S := by
    refine ContinuousMap.ext fun s => ?_
    change Φ.symm (sphereNormalize n (sphereCoords Φ s)) = s
    have e : sphereNormalize n (sphereCoords Φ s) = Φ s := by
      refine Subtype.ext ?_
      rw [sphereNormalize_val (h3 s), h1, inv_one, one_smul, sphereCoords,
        (discCoords (n + 1)).apply_symm_apply]
    rw [e, Φ.symm_apply_apply]
  have hpos : ∀ t : T, 0 < coordinateNorm t.1.1 := fun t => coordinateNorm_pos (h4 t)
  have hir : ∀ t : T, (i (r t)).1.1 = (coordinateNorm t.1.1)⁻¹ • t.1.1 := fun t => by
    change sphereCoords Φ (Φ.symm (sphereNormalize n t.1.1)) = _
    rw [sphereCoords, Φ.apply_symm_apply, sphereNormalize_val (h4 t), map_smul,
      (discCoords (n + 1)).symm_apply_apply]
  set c : I → T → ℝ := fun s t => (1 - (s : ℝ)) * (coordinateNorm t.1.1)⁻¹ + s with hc
  have hc0 : ∀ (s : I) (t : T), 0 < c s t ∧ coordinateNorm (c s t • t.1.1) =
      (1 - (s : ℝ)) + s * coordinateNorm t.1.1 := by
    intro s t
    have h₁ := hpos t
    have h₂ : 0 ≤ 1 - (s : ℝ) := sub_nonneg.2 s.2.2
    have h₃ : 0 < c s t := by
      rcases s.2.1.lt_or_eq with h | h
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h₂ (inv_nonneg.2 h₁.le)) h
      · change 0 < (1 - (s : ℝ)) * (coordinateNorm t.1.1)⁻¹ + s
        rw [← h, sub_zero, one_mul, add_zero]
        exact inv_pos.2 h₁
    refine ⟨h₃, ?_⟩
    rw [coordinateNorm_smul h₃.le]
    change ((1 - (s : ℝ)) * (coordinateNorm t.1.1)⁻¹ + s) * coordinateNorm t.1.1 = _
    rw [add_mul, mul_assoc, inv_mul_cancel₀ h₁.ne', mul_one]
  have hc2 : ∀ (s : I) (t : T), coordinateNorm (c s t • t.1.1) < 2 := fun s t => by
    rw [(hc0 s t).2]
    have h₁ : coordinateNorm t.1.1 < 2 := t.1.2
    have h₂ := s.2.1
    have h₃ := s.2.2
    rcases h₂.lt_or_eq with h | h
    · have := mul_lt_mul_of_pos_left h₁ h
      linarith
    · rw [← h, sub_zero, zero_mul, add_zero]
      norm_num
  have hcne : ∀ (s : I) (t : T), c s t • t.1.1 ≠ 0 := fun s t =>
    smul_ne_zero (hc0 s t).1.ne' (h4 t)
  have hir' : (i.comp r).Homotopic (ContinuousMap.id T) := by
    refine ⟨{ toFun := fun p => ⟨⟨c p.1 p.2 • p.2.1.1, hc2 _ _⟩, (hT _).2 (hcne _ _)⟩
              continuous_toFun := ?_
              map_zero_left := fun t => ?_
              map_one_left := fun t => ?_ }⟩
    · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have hv : Continuous fun p : I × T => p.2.1.1 :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      have hs : Continuous fun p : I × T => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact (((continuous_const.sub hs).mul ((continuous_coordinateNorm.comp hv).inv₀
        fun p => (hpos p.2).ne')).add hs).smul hv
    · refine Subtype.ext (Subtype.ext ?_)
      refine Eq.trans ?_ (hir t).symm
      change ((1 - ((0 : I) : ℝ)) * (coordinateNorm t.1.1)⁻¹ + ((0 : I) : ℝ)) • t.1.1 = _
      simp
    · refine Subtype.ext (Subtype.ext ?_)
      change ((1 - ((1 : I) : ℝ)) * (coordinateNorm t.1.1)⁻¹ + ((1 : I) : ℝ)) • t.1.1 = t.1.1
      simp
  exact ⟨⟨i, r, hri ▸ ContinuousMap.Homotopic.refl _, hir'⟩, fun _ => rfl⟩

theorem isENR_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : IsEuclideanNeighborhoodRetract Y) :
    IsEuclideanNeighborhoodRetract X := by
  obtain ⟨N, V, hV, i, r, hr⟩ := h
  refine ⟨N, V, hV, i.comp ⟨e, e.continuous⟩, ContinuousMap.comp ⟨e.symm, e.symm.continuous⟩ r,
    fun x => ?_⟩
  change e.symm (r (i (e x))) = x
  rw [hr, e.symm_apply_apply]

theorem exists_homotopyEquiv_of_bijective_homology {X Z : Type u} [TopologicalSpace X]
    [TopologicalSpace Z] {X' Z' : Type} [TopologicalSpace X'] [TopologicalSpace Z']
    [CompactSpace X'] [CompactSpace Z'] [T2Space X'] [T2Space Z'] (eX : X' ≃ₜ X) (eZ : Z' ≃ₜ Z)
    [SimplyConnectedSpace X] [SimplyConnectedSpace Z]
    (hX : IsEuclideanNeighborhoodRetract X')
    (hZ : IsEuclideanNeighborhoodRetract Z') (i : C(X, Z))
    (h : ∀ k, Bijective (Homology.map ℤ i k)) :
    ∃ e : ContinuousMap.HomotopyEquiv X Z, ⇑e.toFun = i := by
  have : SimplyConnectedSpace X' := eX.toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace Z' := eZ.toHomotopyEquiv.simplyConnectedSpace
  set j : C(X', Z') := ContinuousMap.comp ⟨eZ.symm, eZ.symm.continuous⟩
    (i.comp ⟨eX, eX.continuous⟩) with hj
  have hbij : ∀ k, Bijective (Homology.map ℤ j k) := fun k => by
    rw [hj, Homology.map_comp, Homology.map_comp]
    exact (bijective_map_of_homotopyEquiv eZ.symm.toHomotopyEquiv k).comp
      ((h k).comp (bijective_map_of_homotopyEquiv eX.toHomotopyEquiv k))
  have hp : IsCoveringMap (ContinuousMap.id Z') :=
    isLocalHomeomorph_iff_isCoveringMap.1 (Homeomorph.refl Z').isLocalHomeomorph
  set q : X' ≃ₜ Fibering.Whitehead.PullbackCover j (ContinuousMap.id Z') :=
    { toFun := fun x => ⟨(x, j x), rfl⟩
      invFun := fun z => z.1.1
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Prod.ext rfl z.2)
      continuous_toFun := (continuous_id.prodMk j.continuous).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtype_val } with hq
  have : SimplyConnectedSpace (Fibering.Whitehead.PullbackCover j (ContinuousMap.id Z')) :=
    q.symm.toHomotopyEquiv.simplyConnectedSpace
  have hom : Fibering.Whitehead.IsHomologyIso
      (Fibering.Whitehead.pullbackSnd j (ContinuousMap.id Z')) := fun k => by
    have e : Fibering.Whitehead.pullbackSnd j (ContinuousMap.id Z') =
        j.comp ⟨q.symm, q.symm.continuous⟩ := by
      refine ContinuousMap.ext fun z => ?_
      exact z.2.symm
    have hb : Bijective (Homology.map ℤ
        (Fibering.Whitehead.pullbackSnd j (ContinuousMap.id Z')) k) := by
      rw [e, Homology.map_comp]
      exact (hbij k).comp (bijective_map_of_homotopyEquiv q.symm.toHomotopyEquiv k)
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    set f := Fibering.Whitehead.pullbackSnd j (ContinuousMap.id Z') with hf
    have hi : Bijective (integralHomologyMap (TopCat.ofHom f) k) := by
      have e₁ : ∀ a, OddSurgery.homologyEquiv Z' k (integralHomologyMap (TopCat.ofHom f) k a) =
          Homology.map ℤ f k (OddSurgery.homologyEquiv _ k a) :=
        fun a => OddSurgery.homologyEquiv_natural f k a
      have e₂ : ⇑(integralHomologyMap (TopCat.ofHom f) k) =
          (OddSurgery.homologyEquiv Z' k).symm ∘ Homology.map ℤ f k ∘
            OddSurgery.homologyEquiv _ k := by
        funext a
        exact ((OddSurgery.homologyEquiv Z' k).eq_symm_apply).2 (e₁ a)
      rw [e₂]
      exact (OddSurgery.homologyEquiv Z' k).symm.bijective.comp
        (hb.comp (OddSurgery.homologyEquiv _ k).bijective)
    exact hi
  obtain ⟨e', he'⟩ := Fibering.Whitehead.exists_homotopyEquiv_of_cover j (ContinuousMap.id Z') hp
    hX hZ hom
  refine ⟨eX.symm.toHomotopyEquiv.trans (e'.trans eZ.toHomotopyEquiv), funext fun x => ?_⟩
  change eZ (e'.toFun (eX.symm x)) = i x
  rw [he']
  change eZ (eZ.symm (i (eX (eX.symm x)))) = i x
  rw [eZ.apply_symm_apply, eX.apply_symm_apply]

theorem exists_shrink_closed (d : ℕ) (X : Type u) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [SecondCountableTopology X] [ChartedSpace (Fin d → ℝ) X] :
    ∃ (X' : Type) (_ : TopologicalSpace X') (_ : CompactSpace X') (_ : T2Space X') (_ : X' ≃ₜ X),
      IsEuclideanNeighborhoodRetract X' := by
  have := small_of_secondCountable X
  let S := Shrink.{0} X
  let : TopologicalSpace S := TopologicalSpace.induced (equivShrink X).symm inferInstance
  let g : S ≃ₜ X := (equivShrink X).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : T2Space S := g.symm.t2Space
  have : CompactSpace S := g.symm.compactSpace
  let := chartedSpaceOfHomeomorph (H := Fin d → ℝ) g
  exact ⟨S, inferInstance, inferInstance, inferInstance, g,
    isEuclideanNeighborhoodRetract_of_compactManifold d S⟩

theorem exists_shrink_bounded (W : CompactManifold.{u} (manifoldModel (n + 1))) :
    ∃ (X' : Type) (_ : TopologicalSpace X') (_ : CompactSpace X') (_ : T2Space X')
      (_ : X' ≃ₜ W), IsEuclideanNeighborhoodRetract X' := by
  have := small_of_secondCountable W
  let S := Shrink.{0} W
  let : TopologicalSpace S := TopologicalSpace.induced (equivShrink W).symm inferInstance
  let g : S ≃ₜ W := (equivShrink W).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : T2Space S := g.symm.t2Space
  have : CompactSpace S := g.symm.compactSpace
  have : SecondCountableTopology S := g.isInducing.secondCountableTopology
  let := chartedSpaceOfHomeomorph (H := ManifoldHalfSpace (n + 1)) g
  have := isManifold_chartedSpaceOfHomeomorph (manifoldModel (n + 1)) g
  let Z : CompactManifold.{0} (manifoldModel (n + 1)) := { carrier := S }
  exact ⟨S, inferInstance, inferInstance, inferInstance, g,
    Fibering.Finiteness.isEuclideanNeighborhoodRetract_compactManifold_halfSpace Z⟩

theorem isUnit_fundamentalClass (N : OrientedHomotopySphere.{u} n)
    (i : integralHomology N.space n ≃ₗ[ℤ] ℤ) : IsUnit (i N.fundamentalClass) := by
  have : PathConnectedSpace N.space ∨ IsEmpty N.space ∨ Nonempty N.space := by
    by_cases h : Nonempty N.space
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (not_nonempty_iff.1 h))
  have hx : Nonempty N.space := by
    obtain ⟨e⟩ := N.homotopyEquivSphere
    exact ⟨e.invFun ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨x⟩ := hx
  obtain ⟨e, he⟩ := N.localOrientation x
  set ψ : integralHomology N.space n →ₗ[ℤ] ℤ :=
    e.toLinearMap.comp (localIntegralHomologyMap N.space x n) with hψ
  set a := i N.fundamentalClass with ha
  have h₁ : N.fundamentalClass = a • i.symm 1 := by
    refine i.injective ?_
    rw [map_zsmul, i.apply_symm_apply, smul_eq_mul, mul_one]
  have h₂ : a * ψ (i.symm 1) = 1 := by
    have h₃ : ψ N.fundamentalClass = 1 := he
    rw [h₁, map_zsmul, smul_eq_mul] at h₃
    exact h₃
  exact IsUnit.of_mul_eq_one _ h₂

theorem hCobordant_of_contractible_bound (hn : 5 ≤ n) (M S : OrientedHomotopySphere.{u} n)
    (V : CompactManifold.{u} (manifoldModel (n + 1)))
    (β : BoundaryParametrization M.toCompactManifold V) [ContractibleSpace V]
    (Φ : S.space ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1)) : HCobordant M S := by
  have : NeZero n := ⟨by omega⟩
  have : PathConnectedSpace M.space := M.pathConnectedSpace (by omega)
  obtain ⟨x₀⟩ : Nonempty M.space := inferInstance
  have : Nonempty V := ⟨β.toFun x₀⟩
  have : Nonempty M.toCompactManifold := ⟨x₀⟩
  obtain ⟨κ, hsrc, hκsm, hκsymm, hint⟩ := exists_interiorBallChart V
  obtain ⟨W, j, inl, inr, hj, hjr, hjinl, hjinr, hel, her, hbd⟩ :=
    exists_holedManifold V β Φ κ hsrc hκsm hκsymm hint
  have hsph : ∀ y, coordinateNorm y < 3 → y ∈ κ.source := fun y hy => by rw [hsrc]; exact hy
  have h0 : (0 : Fin (n + 1) → ℝ) ∈ κ.source := hsph 0 (by rw [coordinateNorm_zero]; norm_num)
  set c : V := κ 0 with hc
  set Y : Set V := {c}ᶜ with hY
  have hYo : IsOpen Y := isOpen_compl_singleton
  obtain ⟨eP, heP⟩ := exists_punctureEquiv κ hsrc
  set h₀ := hj.toHomeomorph.trans (Homeomorph.setCongr hjr) with hh₀
  set eW : ContinuousMap.HomotopyEquiv W Y := h₀.toHomotopyEquiv.trans eP with heW
  have heWv : ∀ w, (eW.toFun w).1 = j w := fun w => by
    change (eP.toFun (h₀ w)).1 = j w
    rw [heP]
    rfl
  set B := {y : Fin (n + 1) → ℝ // coordinateNorm y < 2} with hB
  have hBs : ∀ b : B, b.1 ∈ κ.source := fun b => hsph _ (lt_trans b.2 (by norm_num))
  set f : C(B, V) := ⟨fun b => κ b.1,
    κ.continuousOn.comp_continuous continuous_subtype_val hBs⟩ with hf
  have hBo : IsOpen {y : Fin (n + 1) → ℝ | coordinateNorm y < 2} :=
    isOpen_lt continuous_coordinateNorm continuous_const
  have hfe : IsOpenEmbedding f := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap f.continuous
      (fun a b h => Subtype.ext (κ.injOn (hBs a) (hBs b) h)) fun O hO => ?_
    have e : f '' O = κ '' (Subtype.val '' O) := by
      rw [image_image]
      rfl
    rw [e]
    refine κ.isOpen_image_of_subset_source (hBo.isOpenMap_subtype_val O hO) ?_
    rintro _ ⟨b, -, rfl⟩
    exact hBs b
  have hfc : range f ∪ Y = univ := by
    refine eq_univ_of_forall fun v => ?_
    by_cases h : v = c
    · refine Or.inl ⟨⟨0, by rw [coordinateNorm_zero]; norm_num⟩, ?_⟩
      exact h.symm
    · exact Or.inr h
  have hf0 : ∀ b : B, b ∈ f ⁻¹' Y ↔ b.1 ≠ 0 := fun b => by
    change κ b.1 ≠ κ 0 ↔ b.1 ≠ 0
    exact ⟨fun h h' => h (by rw [h']), fun h h' => h (κ.injOn (hBs b) h0 h')⟩
  set g : C(f ⁻¹' Y, Y) := ⟨fun b => ⟨f b.1, b.2⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ with hg
  obtain ⟨s₀, hs₀⟩ := exists_puncturedBallEquiv Φ (T := f ⁻¹' Y) hf0
  have : ContractibleSpace B := by
    have h₁ : Convex ℝ {y : Fin (n + 1) → ℝ | coordinateNorm y < 2} := by
      have e : {y : Fin (n + 1) → ℝ | coordinateNorm y < 2} =
          (discCoords (n + 1)).toLinearEquiv.toLinearMap ⁻¹' ball 0 2 := by
        ext y
        change coordinateNorm y < 2 ↔ discCoords (n + 1) y ∈ ball 0 2
        rw [mem_ball_zero_iff, coordinateNorm_eq_norm]
      rw [e]
      exact (convex_ball 0 2).linear_preimage _
    exact h₁.contractibleSpace ⟨0, show coordinateNorm (0 : Fin (n + 1) → ℝ) < 2 by
      rw [coordinateNorm_zero]; norm_num⟩
  have : SimplyConnectedSpace V := inferInstance
  have : PathConnectedSpace Y := pathConnectedSpace_puncture (by omega) κ hsrc
  have : SimplyConnectedSpace Y := simplyConnectedSpace_puncture (by omega) κ hsrc
  have : SimplyConnectedSpace W := eW.simplyConnectedSpace
  have : PathConnectedSpace (f ⁻¹' Y) := by
    have h₁ : PathConnectedSpace S.space := S.pathConnectedSpace (by omega)
    have h₂ : ∀ t : (f ⁻¹' Y), Joined (s₀.toFun (s₀.invFun t)) t := fun t => by
      obtain ⟨H⟩ := s₀.right_inv
      exact ⟨⟨⟨fun s => H (s, t), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        H.apply_zero t, H.apply_one t⟩⟩
    have : Nonempty (f ⁻¹' Y) := by
      obtain ⟨s⟩ : Nonempty S.space := inferInstance
      exact ⟨s₀.toFun s⟩
    exact ⟨this, fun a b => (h₂ a).symm.trans
      (((PathConnectedSpace.joined (s₀.invFun a) (s₀.invFun b)).map s₀.toFun.continuous).trans
        (h₂ b))⟩
  obtain ⟨eM⟩ := M.homotopyEquivSphere
  set eMS : ContinuousMap.HomotopyEquiv M.space S.space :=
    eM.trans Φ.toHomeomorph.symm.toHomotopyEquiv with heMS
  set eMT : ContinuousMap.HomotopyEquiv M.space (f ⁻¹' Y) := eMS.trans s₀ with heMT
  have : SimplyConnectedSpace M.space :=
    have := simplyConnectedSpace_model M (by omega)
    (modelHomeomorph M).toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace S.space :=
    have := simplyConnectedSpace_model S (by omega)
    (modelHomeomorph S).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z : Chains ℤ V (m + 2),
      LefschetzDuality.IsFundamentalChain (range β.toFun) (m + 1) z := by
    subst hm
    exact EvenSurgery.exists_relativeFundamentalChain (n := m) β
  have hcβ : c ∉ range β.toFun := by
    intro h
    rw [β.range_eq] at h
    exact disjoint_left.1 (manifoldModel (n + 1)).disjoint_interior_boundary
      (hint (κ.map_source h0)) h
  have hV0 : ∀ d, Subsingleton (Homology ℤ V (d + 1)) := fun d =>
    Chains.subsingleton_of_contractible ℤ d
  set E : ∀ d, Homology ℤ (f ⁻¹' Y) (d + 1) ≃ₗ[ℤ] Homology ℤ Y (d + 1) := fun d =>
    (Relative.connectingEquiv ℤ (f ⁻¹' Y) d).symm.trans
      ((ChainMap.homologyEquiv _ (Relative.excision ℤ f hYo hfe hfc) (d + 2)).trans
        (Relative.connectingEquiv ℤ Y d)) with hE
  have hTM : ∀ d, d + 1 ≠ n → Subsingleton (Homology ℤ M.space (d + 1)) := fun d hd => by
    have := subsingleton_homology_model M (by omega) d hd
    exact (LinearEquiv.ofBijective _ (bijective_map_of_homotopyEquiv
      (modelHomeomorph M).toHomotopyEquiv (d + 1))).toEquiv.subsingleton
  obtain ⟨hzc, eloc, -⟩ := hz.isLocalGenerator c hcβ
  have hfin : ∀ d, Nonempty (Homology ℤ Y (d + 1) ≃ₗ[ℤ] ℤ) ∨
      Subsingleton (Homology ℤ Y (d + 1)) := fun d => by
    by_cases hd : d + 1 = n
    · obtain rfl : d = m := by omega
      exact Or.inl ⟨(Relative.connectingEquiv ℤ Y d).symm.trans eloc⟩
    · have := hTM d hd
      exact Or.inr (((LinearEquiv.ofBijective _
        (bijective_map_of_homotopyEquiv eMT (d + 1))).trans (E d)).symm.toEquiv.subsingleton)
  have hg : ∀ k, Bijective (Homology.map ℤ g k) := fun k => by
    cases k with
    | zero => exact Homology.bijective_map_zero ℤ g
    | succ d =>
      have := hV0 d
      exact bijective_of_surjective_of_linearEquiv _ (E d)
        (surjective_homology_of_excision f hfe hYo hfc g (fun _ => rfl) d) (hfin d)
  have hgs : (eW.toFun).comp inr = g.comp s₀.toFun := by
    refine ContinuousMap.ext fun s => Subtype.ext ?_
    change (eW.toFun (inr s)).1 = κ (s₀.toFun s).1.1
    rw [heWv, hjinr, hs₀]
  have hinr : ∀ k, Bijective (Homology.map ℤ inr k) := fun k => by
    have h₁ : Bijective (Homology.map ℤ ((eW.toFun).comp inr) k) := by
      rw [hgs, Homology.map_comp]
      exact (hg k).comp (bijective_map_of_homotopyEquiv s₀ k)
    rw [Homology.map_comp] at h₁
    exact (Bijective.of_comp_iff' (bijective_map_of_homotopyEquiv eW k) _).1 h₁
  set β' : C(M.space, Y) := (eW.toFun).comp inl with hβ'
  have hβ'v : ∀ x, (β' x).1 = β.toFun x := fun x => by
    change (eW.toFun (inl x)).1 = β.toFun x
    rw [heWv, hjinl]
  have hinl : ∀ k, Bijective (Homology.map ℤ inl k) := fun k => by
    have h₁ : Bijective (Homology.map ℤ β' k) := by
      cases k with
      | zero => exact Homology.bijective_map_zero ℤ β'
      | succ d =>
        refine bijective_of_surjective_of_linearEquiv _
          ((LinearEquiv.ofBijective _ (bijective_map_of_homotopyEquiv eMT (d + 1))).trans (E d))
          ?_ (hfin d)
        by_cases hd : d + 1 = n
        · obtain rfl : d = m := by omega
          have := hV0 d
          exact surjective_homology_of_fundamentalChain
            ⟨β.toFun, β.isSmoothEmbedding.isEmbedding.continuous⟩ β.isSmoothEmbedding.isEmbedding
            d z hz.boundary_mem (hz.isLocalGenerator c hcβ) β' hβ'v
        · have := hTM d hd
          have h₂ : Subsingleton (Homology ℤ Y (d + 1)) :=
            ((LinearEquiv.ofBijective _ (bijective_map_of_homotopyEquiv eMT (d + 1))).trans
              (E d)).symm.toEquiv.subsingleton
          exact fun a => ⟨0, Subsingleton.elim _ _⟩
    rw [hβ', Homology.map_comp] at h₁
    exact (Bijective.of_comp_iff' (bijective_map_of_homotopyEquiv eW k) _).1 h₁
  obtain ⟨M', _, _, _, gM, hM'⟩ := exists_shrink_closed n M.space
  obtain ⟨S', _, _, _, gS, hS'⟩ := exists_shrink_closed n S.space
  obtain ⟨W', _, _, _, gW, hW'⟩ := exists_shrink_bounded W
  obtain ⟨El, hEl⟩ := exists_homotopyEquiv_of_bijective_homology gM gW hM' hW' inl hinl
  obtain ⟨Er, hEr⟩ := exists_homotopyEquiv_of_bijective_homology gS gW hS' hW' inr hinr
  have hbij : ∀ {N : Type u} [TopologicalSpace N] (i : C(N, W)),
      Bijective (Homology.map ℤ i n) →
      Bijective (integralHomologyMap (TopCat.ofHom i) n) := by
    intro N _ i hi
    have e₂ : ⇑(integralHomologyMap (TopCat.ofHom i) n) =
        (OddSurgery.homologyEquiv W n).symm ∘ Homology.map ℤ i n ∘
          OddSurgery.homologyEquiv N n := by
      funext a
      exact ((OddSurgery.homologyEquiv W n).eq_symm_apply).2
        (OddSurgery.homologyEquiv_natural i n a)
    rw [e₂]
    exact (OddSurgery.homologyEquiv W n).symm.bijective.comp
      (hi.comp (OddSurgery.homologyEquiv N n).bijective)
  set Il := LinearEquiv.ofBijective _ (hbij inl (hinl n)) with hIl
  set Ir := LinearEquiv.ofBijective _ (hbij inr (hinr n)) with hIr
  obtain ⟨iM⟩ : Nonempty (integralHomology M.space n ≃ₗ[ℤ] ℤ) := by
    subst hm
    exact ⟨(OddSurgery.homologyEquiv M.space (m + 1)).trans
      ((LinearEquiv.ofBijective _ (bijective_map_of_homotopyEquiv eMT (m + 1))).trans
        ((E m).trans ((Relative.connectingEquiv ℤ Y m).symm.trans eloc)))⟩
  set iW : integralHomology (TopCat.of W) n ≃ₗ[ℤ] ℤ := Il.symm.trans iM with hiW
  have hu : iW (Il M.fundamentalClass) = iM M.fundamentalClass := by
    change iM (Il.symm (Il M.fundamentalClass)) = _
    rw [Il.symm_apply_apply]
  have huu := isUnit_fundamentalClass M iM
  have hvu : IsUnit (iW (Ir S.fundamentalClass)) :=
    isUnit_fundamentalClass S (Ir.trans iW)
  have hsign : Ir S.fundamentalClass = Il M.fundamentalClass ∨
      Ir S.fundamentalClass = -Il M.fundamentalClass := by
    rcases Int.isUnit_iff.1 hvu with h₁ | h₁ <;>
      rcases Int.isUnit_iff.1 (hu ▸ huu : IsUnit (iW (Il M.fundamentalClass))) with h₂ | h₂
    · exact Or.inl (iW.injective (h₁.trans h₂.symm))
    · exact Or.inr (iW.injective (by rw [map_neg, h₁, h₂, neg_neg]))
    · exact Or.inr (iW.injective (by rw [map_neg, h₁, h₂]))
    · exact Or.inl (iW.injective (h₁.trans h₂.symm))
  have hinlinj : Disjoint (range inl) (range inr) := by
    refine disjoint_range_iff.2 fun x s h => ?_
    have h₁ : β.toFun x = κ (sphereCoords Φ s) := by rw [← hjinl, h, hjinr]
    have h₂ : β.toFun x ∈ (manifoldModel (n + 1)).boundary V := by
      rw [← β.range_eq]
      exact mem_range_self x
    have h₃ : β.toFun x ∈ (manifoldModel (n + 1)).interior V := by
      rw [h₁]
      exact hint (κ.map_source (hsph _ (by rw [coordinateNorm_sphereCoords]; norm_num)))
    exact disjoint_left.1 (manifoldModel (n + 1)).disjoint_interior_boundary h₃ h₂
  have hfinal : ∀ (r : C(S.space, W)) (Er : ContinuousMap.HomotopyEquiv S.space W),
      ⇑Er.toFun = r →
      Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ r →
      range r = range inr →
      integralHomologyMap (TopCat.ofHom r) n S.fundamentalClass = Il M.fundamentalClass →
      HCobordant M S := by
    intro r Er hEr hr hrr hfc'
    have e₁ : El.toFun = inl := ContinuousMap.ext (congrFun hEl)
    have e₂ : Er.toFun = r := ContinuousMap.ext (congrFun hEr)
    refine ⟨{ total := W, inl := El, inr := Er, inl_isSmoothEmbedding := ?_,
              inr_isSmoothEmbedding := ?_, disjoint_range := ?_, boundary_total := ?_,
              map_fundamentalClass := ?_ }⟩
    · rw [e₁]
      exact hel
    · rw [e₂]
      exact hr
    · change Disjoint (range El.toFun) (range Er.toFun)
      rw [e₁, e₂, hrr]
      exact hinlinj
    · rw [e₁, e₂, hrr]
      exact hbd
    · rw [e₁, e₂, hfc']
      rfl
  rcases hsign with h | h
  · refine hfinal inr Er hEr her rfl ?_
    exact h
  · obtain ⟨ρ, hρ⟩ := exists_reversing_diffeomorph hn S Φ
    set ρ' : C(S.space, S.space) := ⟨ρ, ρ.continuous⟩ with hρ'
    refine hfinal (inr.comp ρ') (ρ.toHomeomorph.toHomotopyEquiv.trans Er) ?_ ?_ ?_ ?_
    · funext s
      exact congrFun hEr (ρ s)
    · exact isSmoothEmbedding_comp_diffeomorph her ρ
    · exact ρ.surjective.range_comp inr
    · have e₃ : TopCat.ofHom (inr.comp ρ') = TopCat.ofHom ρ' ≫ TopCat.ofHom inr := rfl
      have e₄ : integralHomologyMap (TopCat.ofHom (inr.comp ρ')) n S.fundamentalClass =
          Ir (integralHomologyMap (TopCat.ofHom ρ') n S.fundamentalClass) := by
        rw [e₃]
        unfold integralHomologyMap
        rw [Functor.map_comp]
        rfl
      rw [e₄, hρ, map_neg, h, neg_neg]

end Novikov.HomotopySphere
