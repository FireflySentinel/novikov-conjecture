module

public import Novikov.WallSurgery.Odd.TubeModel
public import Novikov.WallSurgery.Even.Inputs

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel deckAction sphereClass
  sphereSign sphereSplit Orientation op_single_smul_coverHomology)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Restriction

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {M : Type u}
  [TopologicalSpace M] {U : UniversalCover π Y} {φ : C(M, Y)} {k : ℕ}

def coverRestrict {C C' : Set M} (h : C ⊆ C') :
    C(Cover U (offMap φ C'), Cover U (offMap φ C)) :=
  ⟨fun x => ⟨(⟨x.1.1.1, fun hx => x.1.1.2 (h hx)⟩, x.1.2), x.2⟩,
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

theorem isEmbedding_coverRestrict {C C' : Set M} (h : C ⊆ C') :
    IsEmbedding (coverRestrict (U := U) (φ := φ) h) := by
  have hbase : ∀ D : Set M, IsEmbedding fun x : Cover U (offMap φ D) => (x.1.1.1, x.1.2) :=
    fun D => (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal
  have hc : Continuous fun x : Cover U (offMap φ C) => (x.1.1.1, x.1.2) := (hbase C).continuous
  exact IsEmbedding.of_comp (coverRestrict h).continuous hc (hbase C')

theorem range_coverRestrict {C C' : Set M} (h : C ⊆ C') :
    range (coverRestrict (U := U) (φ := φ) h) = {p | p.1.1.1 ∉ C'} := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨x, rfl⟩
    exact x.1.1.2
  · exact ⟨⟨(⟨p.1.1.1, hp⟩, p.1.2), p.2⟩, rfl⟩

theorem op_single_smul (g : π) (n : ℤ) (y : Homology ℤ (Cover U φ) k) :
    (op (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g n) :
      OrientedGroupRing w)) • y = n • deckAction U φ k g⁻¹ y := by
  change (MonoidAlgebra.lift ℤ (Module.End ℤ (Homology ℤ (Cover U φ) k))ᵐᵒᵖ π _
    (MonoidAlgebra.single g n)).unop y = _
  rw [MonoidAlgebra.lift_single]
  rfl

theorem map_op_smul_of_equivariant {M' : Type u} [TopologicalSpace M'] {φ' : C(M', Y)}
    (h : C(Cover U φ', Cover U φ)) (heq : ∀ (g : π) x, h (g • x) = g • h x)
    (a : OrientedGroupRing w) (y : Homology ℤ (Cover U φ') k) :
    Homology.map ℤ h k (op a • y) = op a • Homology.map ℤ h k y := by
  have key : ∀ b : MonoidAlgebra ℤ π,
      Homology.map ℤ h k (op ((OrientedGroupRing.toGroupRing (w := w)).symm b) • y) =
        op ((OrientedGroupRing.toGroupRing (w := w)).symm b) • Homology.map ℤ h k y := by
    intro b
    induction b using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero, op_zero, zero_smul, zero_smul, map_zero]
    | add b c hb hc =>
      rw [map_add, op_add, add_smul, add_smul, map_add, hb, hc]
    | single g n =>
      rw [op_single_smul, op_single_smul, map_zsmul]
      refine congrArg _ ?_
      have e : h.comp (LefschetzDuality.translate π g⁻¹) =
          (LefschetzDuality.translate π g⁻¹).comp h := ContinuousMap.ext fun x => heq _ x
      change (Homology.map ℤ h k).comp
          (Homology.map ℤ (LefschetzDuality.translate π g⁻¹) k) y =
        (Homology.map ℤ (LefschetzDuality.translate π g⁻¹) k).comp (Homology.map ℤ h k) y
      rw [← Homology.map_comp, ← Homology.map_comp, e]
  have h' := key (OrientedGroupRing.toGroupRing a)
  rwa [(OrientedGroupRing.toGroupRing (w := w)).symm_apply_apply] at h'

theorem map_sphereImage {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] (h : C(X, Z))
    (g : C(HandleSphere (k + 1), X)) :
    Homology.map ℤ h k (sphereImage g) = sphereImage (h.comp g) := by
  change (Homology.map ℤ h k).comp (Homology.map ℤ g k) (sphereClass k) =
    Homology.map ℤ (h.comp g) k (sphereClass k)
  rw [Homology.map_comp]

theorem sphereImage_comp_eq_zero {X Z : Type*} [TopologicalSpace X] [ContractibleSpace X]
    [TopologicalSpace Z] (hk : 1 ≤ k) (a : C(HandleSphere (k + 1), X)) (b : C(X, Z)) :
    sphereImage (b.comp a) = 0 := by
  have h : Subsingleton (Homology ℤ X k) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact subsingleton_of_contractible ℤ m
  rw [← map_sphereImage, h.elim (sphereImage a) 0, map_zero]

end Restriction

section Sheets

variable {π : Type} [Group π] [TopologicalSpace π] [DiscreteTopology π] {w : π →* ℤˣ}
  {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M] {U : UniversalCover π Y}
  {φ : C(M, Y)} {k : ℕ} {C : Set M}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "V" => Fin (2 * k + 1) → ℝ

variable {G : C(Fin (2 * k + 1) → ℝ, M)} {lam : C(Fin (2 * k + 1) → ℝ, Cover U φ)}

def sheets (hlam : ∀ v, (lam v).1.1 = G v) (hGC : ∀ v, G v ∉ C) :
    C(π × V, Cover U (offMap φ C)) :=
  ⟨fun q => q.1 • ⟨(⟨G q.2, hGC q.2⟩, (lam q.2).1.2), by
      change φ (G q.2) = U.proj (lam q.2).1.2
      rw [← hlam]
      exact (lam q.2).2⟩,
    continuous_prod_of_discrete_left.2 fun g => (continuous_const_smul g).comp
      (((G.continuous.subtype_mk _).prodMk (continuous_snd.comp
        (continuous_subtype_val.comp lam.continuous))).subtype_mk _)⟩

variable (hlam : ∀ v, (lam v).1.1 = G v) (hGC : ∀ v, G v ∉ C)

def sheet (g : π) : C(V, Cover U (offMap φ C)) :=
  (sheets hlam hGC).comp ⟨Prod.mk g, Continuous.prodMk_right g⟩

omit [TopologicalSpace π] [DiscreteTopology π] in
theorem proj_lift_eq (hlam : ∀ v, (lam v).1.1 = G v) (v : V) :
    φ (G v) = U.proj (lam v).1.2 := by
  rw [← hlam]
  exact (lam v).2

theorem injective_sheets (hGo : IsOpenEmbedding G) : Injective (sheets (π := π) hlam hGC) := by
  rintro ⟨g, v⟩ ⟨g', v'⟩ h
  have h₁ : v = v' := hGo.injective (congrArg (fun p : Cover U (offMap φ C) => p.1.1.1) h)
  subst h₁
  have h₂ : g • (lam v).1.2 = g' • (lam v).1.2 :=
    congrArg (fun p : Cover U (offMap φ C) => p.1.2) h
  have h₃ : (g'⁻¹ * g) • (lam v).1.2 = (lam v).1.2 := by
    rw [mul_smul, h₂, inv_smul_smul]
  have h₄ := U.eq_one_of_smul_eq _ _ h₃
  rw [(inv_mul_eq_one.1 h₄)]

theorem isOpenMap_sheet (hGo : IsOpenEmbedding G) (g : π) : IsOpenMap (sheet hlam hGC g) := by
  intro W hW
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨v₀, hv₀, rfl⟩
  have cov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  obtain ⟨e, he, hpe⟩ := cov.isLocalHomeomorph (g • (lam v₀).1.2)
  have hsc : Continuous fun v => g • (lam v).1.2 :=
    (continuous_const_smul g).comp
      (continuous_snd.comp (continuous_subtype_val.comp lam.continuous))
  set W' := W ∩ (fun v => g • (lam v).1.2) ⁻¹' e.source with hW'
  have hW'o : IsOpen W' := hW.inter (e.open_source.preimage hsc)
  have hbc : Continuous fun p : Cover U (offMap φ C) => p.1.1.1 :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hsnd : Continuous fun p : Cover U (offMap φ C) => p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  refine ⟨{p | p.1.1.1 ∈ G '' W' ∧ p.1.2 ∈ e.source}, ?_,
    ((hGo.isOpenMap W' hW'o).preimage hbc).inter (e.open_source.preimage hsnd),
    ⟨v₀, ⟨hv₀, he⟩, rfl⟩, he⟩
  rintro p ⟨⟨v, hv, hGv⟩, hp⟩
  refine ⟨v, hv.1, ?_⟩
  have h1 : U.proj p.1.2 = U.proj (g • (lam v).1.2) := by
    rw [U.proj_smul, ← proj_lift_eq hlam, hGv]
    exact p.2.symm
  have h2 : p.1.2 = g • (lam v).1.2 :=
    e.injOn hp hv.2 ((congrFun hpe _).symm.trans (h1.trans (congrFun hpe _)))
  exact Subtype.ext (Prod.ext (Subtype.ext hGv) h2.symm)

theorem isOpenEmbedding_sheet (hGo : IsOpenEmbedding G) (g : π) :
    IsOpenEmbedding (sheet hlam hGC g) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (sheet hlam hGC g).continuous
    (fun _ _ h => (Prod.ext_iff.1 (injective_sheets hlam hGC hGo h)).2)
    (isOpenMap_sheet hlam hGC hGo g)

theorem isOpenEmbedding_sheets (hGo : IsOpenEmbedding G) :
    IsOpenEmbedding (sheets (π := π) hlam hGC) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (sheets hlam hGC).continuous
    (injective_sheets hlam hGC hGo) fun W hW => ?_
  have e : sheets hlam hGC '' W = ⋃ g : π, sheet hlam hGC g '' (Prod.mk g ⁻¹' W) := by
    ext p
    simp only [mem_image, mem_iUnion, mem_preimage, Prod.exists]
    rfl
  rw [e]
  exact isOpen_iUnion fun g =>
    isOpenMap_sheet hlam hGC hGo g _ (hW.preimage (Continuous.prodMk_right g))

theorem image_sheets (T : Set V) :
    sheets (π := π) hlam hGC '' (univ ×ˢ T) = {p | p.1.1.1 ∈ G '' T} := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨⟨g, v⟩, ⟨-, hv⟩, rfl⟩
    exact ⟨v, hv, rfl⟩
  · obtain ⟨v, hv, hGv⟩ := hp
    have h1 : U.proj p.1.2 = U.proj (lam v).1.2 := by
      rw [← proj_lift_eq hlam, hGv]
      exact p.2.symm
    obtain ⟨g, hg⟩ := U.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 h1
    exact ⟨(g, v), ⟨mem_univ _, hv⟩, Subtype.ext (Prod.ext (Subtype.ext hGv) hg)⟩

theorem isClosed_image_sheets [T2Space M] (T : Set V) (hT : IsCompact T) :
    IsClosed (sheets (π := π) hlam hGC '' (univ ×ˢ T)) := by
  rw [image_sheets]
  exact (hT.image G.continuous).isClosed.preimage
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

theorem isClosed_image_sheet [T2Space M] (hGo : IsOpenEmbedding G) (g : π) (T : Set V)
    (hT : IsCompact T) : IsClosed (sheet hlam hGC g '' T) := by
  have e : sheet hlam hGC g '' T = sheets hlam hGC '' (univ ×ˢ T) ∩
      (⋃ h ∈ {h : π | h ≠ g}, range (sheet hlam hGC h))ᶜ := by
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨(g, v), ⟨mem_univ _, hv⟩, rfl⟩, ?_⟩
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      rintro h hh ⟨v', hv'⟩
      have e := injective_sheets hlam hGC hGo
        (show sheets hlam hGC (h, v') = sheets hlam hGC (g, v) from hv')
      exact hh (Prod.ext_iff.1 e).1
    · rintro ⟨⟨⟨h, v⟩, ⟨-, hv⟩, rfl⟩, hp⟩
      by_cases hh : h = g
      · subst hh
        exact ⟨v, hv, rfl⟩
      · exact absurd (mem_biUnion (s := {h : π | h ≠ g})
          (t := fun h => range (sheet hlam hGC h)) hh (mem_range_self v)) hp
  rw [e]
  exact (isClosed_image_sheets hlam hGC T hT).inter
    (isOpen_biUnion fun h _ => (isOpenEmbedding_sheet hlam hGC hGo h).isOpen_range).isClosed_compl

theorem subsingleton_relativeHomology_sheets [T2Space M] (hGo : IsOpenEmbedding G) (B : Set V)
    (hB : IsCompact B) (n : ℕ) (h₁ : Subsingleton (Homology ℤ V (n + 1)))
    (h₂ : Subsingleton (Homology ℤ (Bᶜ : Set V) n)) :
    Subsingleton (Relative.Homology ℤ (sheets (π := π) hlam hGC '' (univ ×ˢ B))ᶜ (n + 1)) :=
  subsingleton_relativeHomology_compl_image _ (isOpenEmbedding_sheets hlam hGC hGo) B
    (isClosed_image_sheets hlam hGC B hB) n h₁ h₂

theorem subsingleton_relativeHomology_sheet [T2Space M] (hGo : IsOpenEmbedding G) (g : π)
    (B : Set V) (hB : IsCompact B) (n : ℕ) (h₁ : Subsingleton (Homology ℤ V (n + 1)))
    (h₂ : Subsingleton (Homology ℤ (Bᶜ : Set V) n)) :
    Subsingleton (Relative.Homology ℤ (sheet hlam hGC g '' B)ᶜ (n + 1)) := by
  set Ψ : C(Unit × V, Cover U (offMap φ C)) :=
    (sheet hlam hGC g).comp ⟨Prod.snd, continuous_snd⟩ with hΨ
  have hΨo : IsOpenEmbedding Ψ :=
    (isOpenEmbedding_sheet hlam hGC hGo g).comp (Homeomorph.uniqueProd Unit V).isOpenEmbedding
  have e : Ψ '' (univ ×ˢ B) = sheet hlam hGC g '' B := by
    ext p
    constructor
    · rintro ⟨⟨u, v⟩, ⟨-, hv⟩, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨((), v), ⟨mem_univ _, hv⟩, rfl⟩
  rw [← e]
  exact subsingleton_relativeHomology_compl_image Ψ hΨo B
    (e ▸ isClosed_image_sheet hlam hGC hGo g B hB) n h₁ h₂

end Sheets

section Independence

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {M : Type u}
  [TopologicalSpace M] [T2Space M] {U : UniversalCover π Y} {φ : C(M, Y)} {k s : ℕ}
  {C C' : Set M}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "V" => Fin (2 * k + 1) → ℝ

variable {G : C(Fin (2 * k + 1) → ℝ, M)} {lam : C(Fin (2 * k + 1) → ℝ, Cover U φ)}

theorem subsingleton_homology_model_succ : Subsingleton (Homology ℤ V (k + 1)) :=
  subsingleton_of_contractible ℤ k

theorem subsingleton_homology_model_self (hk : 1 ≤ k) : Subsingleton (Homology ℤ V k) := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have : Subsingleton (Homology ℤ V (m + 1)) := subsingleton_of_contractible ℤ m
  rw [← hm] at this
  exact this

theorem exists_ball_of_cores (s : ℕ) : ∃ R : ℝ, 0 < R ∧
    IsCompact {v : V | ‖WithLp.toLp 2 v‖ ≤ R} ∧
      ∀ j : Fin s, modelCore k j ⊆ {v : V | ‖WithLp.toLp 2 v‖ ≤ R} := by
  have hcores : IsCompact (⋃ j : Fin s, modelCore k j) :=
    isCompact_iUnion fun j => isCompact_modelCore _
  have hnorm : Continuous fun v : V => ‖WithLp.toLp 2 v‖ := (PiLp.continuous_toLp 2 _).norm
  obtain ⟨R₀, hR₀⟩ := hcores.exists_bound_of_continuousOn hnorm.continuousOn
  refine ⟨max R₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_, fun j v hv => ?_⟩
  · have h : {v : V | ‖WithLp.toLp 2 v‖ ≤ max R₀ 1} =
        (WithLp.ofLp : EuclideanSpace ℝ (Fin (2 * k + 1)) → V) '' closedBall 0 (max R₀ 1) := by
      ext v
      constructor
      · intro hv
        exact ⟨WithLp.toLp 2 v, mem_closedBall_zero_iff.2 hv, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact mem_closedBall_zero_iff.1 hx
    rw [h]
    exact (isCompact_closedBall _ _).image (PiLp.continuous_ofLp 2 _)
  · have h := hR₀ v (mem_iUnion.2 ⟨j, hv⟩)
    rw [norm_norm] at h
    exact h.trans (le_max_left _ _)

theorem injective_coverRestrict_of_ball (hk : 1 ≤ k) (hlam : ∀ v, (lam v).1.1 = G v)
    (hGC : ∀ v, G v ∉ C) (hGo : IsOpenEmbedding G) {R : ℝ} (hR : 0 < R)
    (hB : IsCompact {v : V | ‖WithLp.toLp 2 v‖ ≤ R}) {C'' : Set M}
    (hC'' : C'' = C ∪ G '' {v : V | ‖WithLp.toLp 2 v‖ ≤ R}) (h : C ⊆ C'') :
    Injective (Homology.map ℤ (coverRestrict (U := U) (φ := φ) h) k) := by
  let : TopologicalSpace π := ⊥
  have : DiscreteTopology π := ⟨rfl⟩
  refine injective_homology_of_isEmbedding _ (isEmbedding_coverRestrict h)
    (sheets (π := π) hlam hGC '' (univ ×ˢ {v : V | ‖WithLp.toLp 2 v‖ ≤ R}))ᶜ ?_ k
    (subsingleton_relativeHomology_sheets hlam hGC hGo _ hB k subsingleton_homology_model_succ
      (subsingleton_homology_compl_ball hk hR))
  rw [range_coverRestrict, image_sheets, hC'']
  ext p
  constructor
  · exact fun h h' => h (Or.inr h')
  · rintro h (h' | h')
    · exact p.1.1.2 h'
    · exact h h'

omit [T2Space M] in
theorem sphereImage_parallel (hk : 1 ≤ k) (hlam : ∀ v, (lam v).1.1 = G v)
    (hGC : ∀ v, G v ∉ C) (hGo : IsOpenEmbedding G)
    (hC' : C' = C ∪ ⋃ j : Fin s, G '' modelCore k j) (j : Fin s)
    (ν : C(HandleSphere (k + 1), Cover U (offMap φ C')))
    (hν₁ : ∀ a, (ν a).1.1.1 = G (modelTube k j (a, (basePoint k).1)))
    (hν₂ : ∀ a, (ν a).1.2 = (lam (modelTube k j (a, (basePoint k).1))).1.2) :
    sphereImage ν = 0 := by
  set τ : ℝ := fibreHalf k (basePoint k).1 0 with hτ
  set N : Set V := (⋃ j : Fin s, modelCore k j)ᶜ with hN
  have hNC : ∀ v ∈ N, G v ∉ C' := by
    intro v hv h
    rw [hC'] at h
    rcases h with h | h
    · exact hGC v h
    · obtain ⟨i, v', hv', e⟩ := mem_iUnion.1 h
      exact hv (mem_iUnion.2 ⟨i, hGo.injective e ▸ hv'⟩)
  set d : F₁ → V := fun x => modelSplit k (tubeCenter k j + (1 - τ) • x, 0) with hd
  have hbp : (basePoint k).1 = EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) := rfl
  have hτ0 : 0 < τ := by
    have h : τ = (2 * √(1 + ‖(basePoint k).1‖ ^ 2))⁻¹ * (basePoint k).1 0 := rfl
    rw [h, mem_sphere_zero_iff_norm.1 (basePoint k).2, hbp, PiLp.single_apply,
      ite_eq_left rfl, mul_one]
    exact inv_pos.2 (mul_pos two_pos (Real.sqrt_pos.2 (by positivity)))
  have hτ1 : τ < 1 := by
    have h := (abs_lt.1 (abs_fibreHalf_zero_lt (k := k) (basePoint k).1)).2
    linarith
  have hdN : ∀ x ∈ closedBall (0 : F₁) 1, d x ∈ N := by
    intro x hx h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    have h₂ := (mem_modelCore_iff.1 hi).2
    rw [hd] at h₂
    dsimp only at h₂
    rw [ContinuousLinearEquiv.symm_apply_apply] at h₂
    have hx1 : ‖(1 - τ) • x‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ)]
      have h := mem_closedBall_zero_iff.1 hx
      have := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 1 - τ)
      linarith
    by_cases hij : (j : ℕ) = (i : ℕ)
    · rw [hij, add_sub_cancel_left] at h₂
      linarith
    · have h₃ := five_le_norm_tubeCenter_sub (k := k) hij
      have h₄ := norm_sub_le (tubeCenter k j + (1 - τ) • x - tubeCenter k i) ((1 - τ) • x)
      rw [show tubeCenter k j + (1 - τ) • x - tubeCenter k i - (1 - τ) • x =
        tubeCenter k j - tubeCenter k i by abel, h₂] at h₄
      linarith
  have hdc : Continuous d := (modelSplit k).continuous.comp
    ((continuous_const.add (continuous_const_smul (1 - τ))).prodMk continuous_const)
  have hmemN : ∀ v : N, φ (G v.1) = U.proj (lam v.1).1.2 := fun v => proj_lift_eq hlam v.1
  set liftN : C(N, Cover U (offMap φ C')) :=
    ⟨fun v => ⟨(⟨G v.1, hNC v.1 v.2⟩, (lam v.1).1.2), hmemN v⟩,
      (((G.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp
          (lam.continuous.comp continuous_subtype_val)))).subtype_mk _⟩ with hlift
  set dN : C(closedBall (0 : F₁) 1, N) :=
    ⟨fun x => ⟨d x.1, hdN x.1 x.2⟩, (hdc.comp continuous_subtype_val).subtype_mk _⟩ with hdN'
  have : ContractibleSpace (closedBall (0 : F₁) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have hsb : Continuous (sphereToBall (q := k + 1)) := continuous_subtype_val.subtype_mk _
  have e : ν = liftN.comp (dN.comp ⟨sphereToBall, hsb⟩) := by
    refine ContinuousMap.ext fun a => ?_
    have hm : modelTube k j (a, (basePoint k).1) = d a.1 := by
      have h2 : (splitHead k (fibreHalf k (basePoint k).1)).2 = 0 := by
        ext i
        change (2 * √(1 + ‖(basePoint k).1‖ ^ 2))⁻¹ * (basePoint k).1 i.succ = 0
        rw [hbp, PiLp.single_apply, ite_eq_right (Fin.succ_ne_zero i), mul_zero]
      change modelSplit k (tubeCenter k j + (1 - τ) • (a : F₁),
        (splitHead k (fibreHalf k (basePoint k).1)).2) = _
      rw [h2]
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · exact (hν₁ a).trans (congrArg G hm)
    · exact (hν₂ a).trans (congrArg (fun v => (lam v).1.2) hm)
  have h : sphereImage (dN.comp ⟨sphereToBall, hsb⟩) = 0 :=
    sphereImage_comp_eq_zero hk _ _
  rw [e, ← map_sphereImage, h, map_zero]

theorem meridians_independent (hk : 2 ≤ k) (hlam : ∀ v, (lam v).1.1 = G v)
    (hGC : ∀ v, G v ∉ C) (hGo : IsOpenEmbedding G)
    (hC' : C' = C ∪ ⋃ j : Fin s, G '' modelCore k j) (h : C ⊆ C')
    (μ : Fin s → C(HandleSphere (k + 1), Cover U (offMap φ C')))
    (hμ₁ : ∀ j a, (μ j a).1.1.1 = G (modelTube k j (basePoint k, a.1)))
    (hμ₂ : ∀ j a, (μ j a).1.2 = (lam (modelTube k j (basePoint k, a.1))).1.2)
    (m : Fin s → OrientedGroupRing w)
    (hm : ∑ j, op (m j) • (sphereImage (μ j) : Homology ℤ (Cover U (offMap φ C')) k) = 0)
    (j₀ : Fin s) : m j₀ = 0 := by
  have hk1 : 1 ≤ k := le_trans one_le_two hk
  let : TopologicalSpace π := ⊥
  have : DiscreteTopology π := ⟨rfl⟩
  obtain ⟨R, hR0, hBc, hcoreB⟩ := exists_ball_of_cores (k := k) s
  set B : Set V := {v : V | ‖WithLp.toLp 2 v‖ ≤ R} with hB
  have coef : ∀ g₀ : π, (OrientedGroupRing.toGroupRing (m j₀)).coeff g₀⁻¹ = 0 := by
    intro g₀
    set K₀ := modelCore k j₀ with hK₀
    set sh : π → C(V, Cover U (offMap φ C)) := fun g => sheet hlam hGC g with hsh
    have hsho : ∀ g, IsOpenEmbedding (sh g) := fun g => isOpenEmbedding_sheet hlam hGC hGo g
    have hK₀c : IsClosed (sh g₀ '' K₀) :=
      isClosed_image_sheet hlam hGC hGo g₀ _ (isCompact_modelCore _)
    have hι : ∀ x, coverRestrict (U := U) (φ := φ) h x ∈ (sh g₀ '' K₀)ᶜ := by
      rintro x ⟨v, hv, e⟩
      have h₁ : G v = x.1.1.1 := congrArg (fun p : Cover U (offMap φ C) => p.1.1.1) e
      refine x.1.1.2 ?_
      have h₂ : G v ∈ C' := by
        rw [hC']
        exact Or.inr (mem_iUnion.2 ⟨j₀, v, hv, rfl⟩)
      rwa [h₁] at h₂
    set ι₀ : C(Cover U (offMap φ C'), ((sh g₀ '' K₀)ᶜ : Set _)) :=
      ⟨fun x => ⟨coverRestrict h x, hι x⟩, (coverRestrict h).continuous.subtype_mk _⟩ with hι₀
    have hfK' : ∀ v : (K₀ᶜ : Set V), sh g₀ v.1 ∈ (sh g₀ '' K₀)ᶜ := by
      rintro v ⟨v', hv', e⟩
      exact v.2 ((hsho g₀).injective e ▸ hv')
    set fK : C((K₀ᶜ : Set V), ((sh g₀ '' K₀)ᶜ : Set _)) :=
      ⟨fun v => ⟨sh g₀ v.1, hfK' v⟩,
        ((sh g₀).continuous.comp continuous_subtype_val).subtype_mk _⟩ with hfKdef
    set mer : Fin s → C(HandleSphere (k + 1), V) := fun j =>
      (⟨modelTube k j, (contMDiff_modelTube j).continuous⟩ :
        C(HandleSphere (k + 1) × F₁, V)).comp (meridian k) with hmer
    have hmerK : ∀ a, mer j₀ a ∈ K₀ᶜ := fun a => by
      refine notMem_modelCore (Or.inr ?_)
      exact ne_zero_of_mem_unit_sphere a
    set merK : C(HandleSphere (k + 1), (K₀ᶜ : Set V)) :=
      ⟨fun a => ⟨mer j₀ a, hmerK a⟩, (mer j₀).continuous.subtype_mk _⟩ with hmerKdef
    have zero_of : ∀ (p : π) (j : Fin s) (X : Set V), ContractibleSpace X →
        ∀ c : C(HandleSphere (k + 1), X), (∀ v ∈ X, sh p v ∈ (sh g₀ '' K₀)ᶜ) →
        (∀ a, (c a).1 = mer j a) →
        sphereImage (ι₀.comp ((LefschetzDuality.translate π p).comp (μ j))) = 0 := by
      intro p j X _ c hX hc
      set b : C(X, ((sh g₀ '' K₀)ᶜ : Set _)) :=
        ⟨fun v => ⟨sh p v.1, hX v.1 v.2⟩,
          ((sh p).continuous.comp continuous_subtype_val).subtype_mk _⟩ with hb
      have e : ι₀.comp ((LefschetzDuality.translate π p).comp (μ j)) = b.comp c := by
        refine ContinuousMap.ext fun a => Subtype.ext (Subtype.ext (Prod.ext
          (Subtype.ext ?_) ?_))
        · change (μ j a).1.1.1 = G (c a).1
          rw [hc, hμ₁]
          rfl
        · change p • (μ j a).1.2 = p • (lam (c a).1).1.2
          rw [hc, hμ₂]
          rfl
      rw [e]
      exact sphereImage_comp_eq_zero hk1 _ _
    have hsheets : ∀ p : π, p ≠ g₀ → ∀ v, sh p v ∈ (sh g₀ '' K₀)ᶜ := by
      rintro p hp v ⟨v', -, e⟩
      have h₁ := injective_sheets hlam hGC hGo
        (show sheets hlam hGC (g₀, v') = sheets hlam hGC (p, v) from e)
      exact hp (Prod.ext_iff.1 h₁).1.symm
    classical
    have other : ∀ (q : π) (j : Fin s), ¬(j = j₀ ∧ q = g₀⁻¹) →
        sphereImage (ι₀.comp ((LefschetzDuality.translate π q⁻¹).comp (μ j))) = 0 := by
      intro q j hjq
      by_cases hj : j = j₀
      · have hq' : q⁻¹ ≠ g₀ := fun h => hjq ⟨hj, inv_eq_iff_eq_inv.1 h⟩
        exact zero_of q⁻¹ j univ (Homeomorph.Set.univ V).contractibleSpace
          ⟨fun a => ⟨mer j a, mem_univ _⟩,
          (mer j).continuous.subtype_mk _⟩ (fun v _ => hsheets _ hq' v) fun _ => rfl
      set D : Set V := modelSplit k '' (closedBall (tubeCenter k j) 2 ×ˢ univ) with hD
      have hDc : Convex ℝ D :=
        ((convex_closedBall _ _).prod convex_univ).linear_image
          (modelSplit k).toLinearEquiv.toLinearMap
      have hmerD : ∀ a : HandleSphere (k + 1), mer j a ∈ D := by
        intro a
        refine ⟨(modelSplit k).symm (mer j a), ⟨?_, mem_univ _⟩,
          (modelSplit k).apply_symm_apply _⟩
        rw [mem_closedBall, dist_eq_norm]
        change ‖((modelSplit k).symm (modelTube k j (basePoint k, a.1))).1 -
          tubeCenter k j‖ ≤ 2
        rw [norm_modelTube_fst]
        have h := (abs_lt.1 (abs_fibreHalf_zero_lt (k := k) a.1)).1
        linarith
      have hDct : ContractibleSpace D := hDc.contractibleSpace ⟨_, hmerD (basePoint k)⟩
      have hDK : ∀ v ∈ D, v ∉ K₀ := by
        rintro _ ⟨y, ⟨hy, -⟩, rfl⟩ h
        have h₂ := (mem_modelCore_iff.1 h).2
        rw [ContinuousLinearEquiv.symm_apply_apply] at h₂
        have h₃ := five_le_norm_tubeCenter_sub (k := k)
          (i := (j : ℕ)) (j := (j₀ : ℕ)) (fun e => hj (Fin.ext e))
        rw [mem_closedBall, dist_eq_norm] at hy
        have h₄ := norm_sub_le_norm_sub_add_norm_sub (tubeCenter k j) y.1 (tubeCenter k j₀)
        rw [norm_sub_rev (tubeCenter k j) y.1, h₂] at h₄
        linarith
      have hX : ∀ v ∈ D, sh q⁻¹ v ∈ (sh g₀ '' K₀)ᶜ := by
        intro v hv
        by_cases hq' : q⁻¹ = g₀
        · rw [hq']
          exact hfK' ⟨v, hDK v hv⟩
        · exact hsheets _ hq' v
      exact zero_of q⁻¹ j D hDct ⟨fun a => ⟨mer j a, hmerD a⟩, (mer j).continuous.subtype_mk _⟩
        hX fun _ => rfl
    have same : ι₀.comp ((LefschetzDuality.translate π (g₀⁻¹)⁻¹).comp (μ j₀)) =
        fK.comp merK := by
      refine ContinuousMap.ext fun a => Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) ?_))
      · exact hμ₁ _ _
      · change (g₀⁻¹)⁻¹ • (μ j₀ a).1.2 = g₀ • (lam (mer j₀ a)).1.2
        rw [inv_inv, hμ₂]
        rfl
    have claim : ∀ (b : MonoidAlgebra ℤ π) (j : Fin s),
        Homology.map ℤ ι₀ k (op ((OrientedGroupRing.toGroupRing (w := w)).symm b) •
          sphereImage (μ j)) =
        if j = j₀ then b.coeff g₀⁻¹ • Homology.map ℤ fK k (sphereImage merK) else 0 := by
      intro b j
      induction b using MonoidAlgebra.induction_linear with
      | zero =>
        have h₀ : (0 : MonoidAlgebra ℤ π).coeff g₀⁻¹ = 0 := rfl
        rw [map_zero, op_zero, zero_smul, map_zero, h₀, zero_smul, ite_self]
      | add b c hb hc =>
        have h₀ : (b + c).coeff g₀⁻¹ = b.coeff g₀⁻¹ + c.coeff g₀⁻¹ := rfl
        rw [map_add, op_add, add_smul, map_add, hb, hc, h₀, add_smul]
        split_ifs
        · rfl
        · exact add_zero 0
      | single q n =>
        have e₁ : Homology.map ℤ ι₀ k (deckAction U (offMap φ C') k q⁻¹ (sphereImage (μ j))) =
            sphereImage (ι₀.comp ((LefschetzDuality.translate π q⁻¹).comp (μ j))) :=
          (congrArg _ (map_sphereImage _ _)).trans (map_sphereImage _ _)
        have hcoeff : (MonoidAlgebra.single q n).coeff g₀⁻¹ = if q = g₀⁻¹ then n else 0 := by
          classical
          exact Finsupp.single_apply
        rw [op_single_smul, map_zsmul, e₁, hcoeff]
        by_cases hjq : j = j₀ ∧ q = g₀⁻¹
        · obtain ⟨rfl, rfl⟩ := hjq
          rw [ite_eq_left rfl, ite_eq_left rfl, same, ← map_sphereImage]
        rw [other q j hjq]
        refine Eq.trans (zsmul_zero n) ?_
        split_ifs with h₁ h₂
        · exact absurd ⟨h₁, h₂⟩ hjq
        · rw [zero_smul]
        · rfl
    have h' := congrArg (Homology.map ℤ ι₀ k) hm
    rw [map_sum, map_zero] at h'
    have e : ∀ j, Homology.map ℤ ι₀ k (op (m j) • sphereImage (μ j)) =
        if j = j₀ then (OrientedGroupRing.toGroupRing (m j)).coeff g₀⁻¹ •
          Homology.map ℤ fK k (sphereImage merK) else 0 := fun j => by
      have h := claim (OrientedGroupRing.toGroupRing (m j)) j
      rwa [(OrientedGroupRing.toGroupRing (w := w)).symm_apply_apply] at h
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_ite_eq' Finset.univ j₀,
      ite_eq_left (Finset.mem_univ _)] at h'
    have h₃ : (OrientedGroupRing.toGroupRing (m j₀)).coeff g₀⁻¹ • sphereImage merK = 0 := by
      refine eq_zero_of_map_compl_image (sh g₀) (hsho g₀) K₀ B (hcoreB j₀) hK₀c k
        (subsingleton_relativeHomology_sheet hlam hGC hGo g₀ B hBc k
          subsingleton_homology_model_succ (subsingleton_homology_compl_ball hk1 hR0))
        (subsingleton_homology_model_self hk1) fK (fun _ => rfl) _ ?_
      rw [map_zsmul]
      exact h'
    obtain ⟨r, hr⟩ := exists_retraction_modelCore (k := k) j₀
    have h₄ := congrArg (Homology.map ℤ r k) h₃
    rw [map_zsmul, map_zero, map_sphereImage] at h₄
    have e' : r.comp merK = ContinuousMap.id _ :=
      ContinuousMap.ext fun a => hr a (hmerK a)
    have e'' : sphereImage (ContinuousMap.id (HandleSphere (k + 1))) = sphereClass k := by
      change Homology.map ℤ (ContinuousMap.id _) k (sphereClass k) = _
      rw [Homology.map_id]
      rfl
    rw [e', e''] at h₄
    exact eq_zero_of_zsmul_sphereClass hk _ h₄
  have h0m : OrientedGroupRing.toGroupRing (m j₀) = 0 := by
    refine MonoidAlgebra.ext (Finsupp.ext fun q => ?_)
    have h := coef q⁻¹
    rwa [inv_inv] at h
  exact (map_eq_zero_iff _ (OrientedGroupRing.toGroupRing (w := w)).injective).1 h0m

end Independence

end Novikov.WallSurgery.Odd
