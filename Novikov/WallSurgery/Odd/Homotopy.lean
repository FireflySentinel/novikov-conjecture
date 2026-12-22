module

public import Novikov.WallSurgery.Even.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace CategoryTheory unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped ContinuousMap

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Pullback

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  (U : UniversalCover π Y)

def coverPrecomp {N : Type*} [TopologicalSpace N] (φ : C(M, Y)) (f : C(N, M)) :
    C(Cover U (φ.comp f), Cover U φ) :=
  ⟨fun x => ⟨(f x.1.1, x.1.2), x.2⟩,
    ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

theorem bijective_homology_coverPrecomp (φ : C(M, Y)) (f : C(M, M))
    (hf : f.Homotopic (ContinuousMap.id M)) (k : ℕ) :
    Bijective (Homology.map ℤ (coverPrecomp U φ f) k) := by
  obtain ⟨H⟩ := hf
  have cov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  let base (ψ : C(M, Y)) : C(Cover U ψ, M) := Cover.base U ψ
  let K : C(I × Cover U φ, Y) := ⟨fun z => φ (H (σ z.1, z.2.1.1)),
    φ.continuous.comp (H.continuous.comp ((continuous_symm.comp continuous_fst).prodMk
      ((base φ).continuous.comp continuous_snd)))⟩
  have hK0 : ∀ x, K (0, x) = U.proj (Cover.map U φ x) := by
    intro x
    change φ (H (σ 0, x.1.1)) = U.proj x.1.2
    rw [symm_zero, H.apply_one]
    exact x.2
  set Kl := cov.liftHomotopy K (Cover.map U φ) hK0 with hKl
  have hKp : ∀ t x, U.proj (Kl (t, x)) = φ (H (σ t, x.1.1)) := fun t x =>
    congrFun (cov.liftHomotopy_lifts K (Cover.map U φ) hK0) (t, x)
  have hKz : ∀ x, Kl (0, x) = x.1.2 := fun x =>
    cov.liftHomotopy_zero K (Cover.map U φ) hK0 x
  let L : C(I × Cover U (φ.comp f), Y) := ⟨fun z => φ (H (z.1, z.2.1.1)),
    φ.continuous.comp (H.continuous.comp (continuous_fst.prodMk
      ((base (φ.comp f)).continuous.comp continuous_snd)))⟩
  have hL0 : ∀ y, L (0, y) = U.proj (Cover.map U (φ.comp f) y) := by
    intro y
    change φ (H (0, y.1.1)) = U.proj y.1.2
    rw [H.apply_zero]
    exact y.2
  set Ll := cov.liftHomotopy L (Cover.map U (φ.comp f)) hL0 with hLl
  have hLp : ∀ t y, U.proj (Ll (t, y)) = φ (H (t, y.1.1)) := fun t y =>
    congrFun (cov.liftHomotopy_lifts L (Cover.map U (φ.comp f)) hL0) (t, y)
  have hLz : ∀ y, Ll (0, y) = y.1.2 := fun y =>
    cov.liftHomotopy_zero L (Cover.map U (φ.comp f)) hL0 y
  have hαmem : ∀ x : Cover U φ, (φ.comp f) x.1.1 = U.proj (Kl (1, x)) := by
    intro x
    rw [hKp, symm_one, H.apply_zero]
    rfl
  let α : C(Cover U φ, Cover U (φ.comp f)) := ⟨fun x => ⟨(x.1.1, Kl (1, x)), hαmem x⟩,
    ((base φ).continuous.prodMk
      (Kl.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hβmem : ∀ y : Cover U (φ.comp f), φ y.1.1 = U.proj (Ll (1, y)) := by
    intro y
    rw [hLp, H.apply_one]
    rfl
  let β : C(Cover U (φ.comp f), Cover U φ) := ⟨fun y => ⟨(y.1.1, Ll (1, y)), hβmem y⟩,
    ((base (φ.comp f)).continuous.prodMk
      (Ll.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hsymm : ∀ (γ₁ γ₂ : C(I, U.space)), (∀ t, U.proj (γ₁ t) = U.proj (γ₂ t)) →
      γ₁ 0 = γ₂ 0 → γ₁ 1 = γ₂ 1 := fun γ₁ γ₂ h h0 =>
    congrFun (cov.eq_of_comp_eq γ₁.continuous γ₂.continuous (funext h) 0 h0) 1
  have hαβ : α.comp β = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun y => Subtype.ext (Prod.ext rfl ?_)
    change Kl (1, β y) = y.1.2
    have h := hsymm ⟨fun t => Kl (t, β y), Kl.continuous.comp
        (continuous_id.prodMk continuous_const)⟩
      ⟨fun t => Ll (σ t, y), Ll.continuous.comp (continuous_symm.prodMk continuous_const)⟩
      (fun t => by
        change U.proj (Kl (t, β y)) = U.proj (Ll (σ t, y))
        rw [hKp, hLp]
        rfl)
      (by
        change Kl (0, β y) = Ll (σ 0, y)
        rw [hKz, symm_zero]
        rfl)
    change Kl (1, β y) = Ll (σ 1, y) at h
    rw [h, symm_one, hLz]
  have hβα : β.comp α = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun x => Subtype.ext (Prod.ext rfl ?_)
    change Ll (1, α x) = x.1.2
    have h := hsymm ⟨fun t => Ll (t, α x), Ll.continuous.comp
        (continuous_id.prodMk continuous_const)⟩
      ⟨fun t => Kl (σ t, x), Kl.continuous.comp (continuous_symm.prodMk continuous_const)⟩
      (fun t => by
        change U.proj (Ll (t, α x)) = U.proj (Kl (σ t, x))
        rw [hLp, hKp, symm_symm]
        rfl)
      (by
        change Ll (0, α x) = Kl (σ 0, x)
        rw [hLz, symm_zero]
        rfl)
    change Ll (1, α x) = Kl (σ 1, x) at h
    rw [h, symm_one, hKz]
  have hcα : ((coverPrecomp U φ f).comp α).Homotopic (ContinuousMap.id (Cover U φ)) := by
    have hmem : ∀ z : I × Cover U φ, φ (H (z.1, z.2.1.1)) = U.proj (Kl (σ z.1, z.2)) := by
      intro z
      rw [hKp, symm_symm]
    refine ⟨⟨⟨fun z => ⟨(H (z.1, z.2.1.1), Kl (σ z.1, z.2)), hmem z⟩, ?_⟩, ?_, ?_⟩⟩
    · refine Continuous.subtype_mk (Continuous.prodMk (H.continuous.comp (continuous_fst.prodMk
        ((base φ).continuous.comp continuous_snd))) (Kl.continuous.comp
          ((continuous_symm.comp continuous_fst).prodMk continuous_snd))) _
    · intro x
      refine Subtype.ext (Prod.ext (H.apply_zero _) ?_)
      change Kl (σ 0, x) = Kl (1, x)
      rw [symm_zero]
    · intro x
      refine Subtype.ext (Prod.ext (H.apply_one _) ?_)
      change Kl (σ 1, x) = x.1.2
      rw [symm_one, hKz]
  have hα : Bijective (Homology.map ℤ α k) := by
    have h₁ : (Homology.map ℤ α k).comp (Homology.map ℤ β k) = LinearMap.id := by
      rw [← Homology.map_comp, hαβ, Homology.map_id]
    have h₂ : (Homology.map ℤ β k).comp (Homology.map ℤ α k) = LinearMap.id := by
      rw [← Homology.map_comp, hβα, Homology.map_id]
    exact ⟨LeftInverse.injective (g := Homology.map ℤ β k) fun x => DFunLike.congr_fun h₂ x,
      RightInverse.surjective (g := Homology.map ℤ β k) fun x => DFunLike.congr_fun h₁ x⟩
  have h : (Homology.map ℤ (coverPrecomp U φ f) k).comp (Homology.map ℤ α k) = LinearMap.id := by
    rw [← Homology.map_comp, Homology.map_eq_of_homotopic ℤ hcα, Homology.map_id]
  refine (Bijective.of_comp_iff _ hα).1 ?_
  have e : (Homology.map ℤ (coverPrecomp U φ f) k) ∘ (Homology.map ℤ α k) = id :=
    funext fun x => DFunLike.congr_fun h x
  rw [e]
  exact bijective_id

theorem injective_homology_coverMap (e : M ≃ₕ Y) (k : ℕ) :
    Injective (Homology.map ℤ (Cover.map U e.toFun) k) := by
  set φ := e.toFun with hφ
  set ψ := e.invFun with hψ
  have h₁ : Bijective (Homology.map ℤ (coverPrecomp U (ContinuousMap.id Y) (φ.comp ψ)) k) :=
    bijective_homology_coverPrecomp U _ _ e.right_inv k
  have h₂ : Bijective (Homology.map ℤ (coverPrecomp U φ (ψ.comp φ)) k) :=
    bijective_homology_coverPrecomp U _ _ e.left_inv k
  let a : C(Cover U (φ.comp (ψ.comp φ)), Cover U (φ.comp ψ)) :=
    coverPrecomp U (φ.comp ψ) φ
  let b : C(Cover U (φ.comp ψ), Cover U φ) := coverPrecomp U φ ψ
  let c : C(Cover U φ, U.space) := Cover.map U φ
  let d : C(Cover U (ContinuousMap.id Y), U.space) := Cover.map U (ContinuousMap.id Y)
  have hba : b.comp a = coverPrecomp U φ (ψ.comp φ) := rfl
  have hcb : c.comp b = d.comp (coverPrecomp U (ContinuousMap.id Y) (φ.comp ψ)) := rfl
  have hd : Bijective (Homology.map ℤ d k) := by
    let d' : C(U.space, Cover U (ContinuousMap.id Y)) := ⟨fun x => ⟨(U.proj x, x), rfl⟩,
      (U.proj.continuous.prodMk continuous_id).subtype_mk _⟩
    have h₃ : d.comp d' = ContinuousMap.id _ := rfl
    have h₄ : d'.comp d = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun x => Subtype.ext (Prod.ext ?_ rfl)
      exact x.2.symm
    have h₅ : (Homology.map ℤ d k).comp (Homology.map ℤ d' k) = LinearMap.id := by
      rw [← Homology.map_comp, h₃, Homology.map_id]
    have h₆ : (Homology.map ℤ d' k).comp (Homology.map ℤ d k) = LinearMap.id := by
      rw [← Homology.map_comp, h₄, Homology.map_id]
    exact ⟨LeftInverse.injective (g := Homology.map ℤ d' k) fun x => DFunLike.congr_fun h₆ x,
      RightInverse.surjective (g := Homology.map ℤ d' k) fun x => DFunLike.congr_fun h₅ x⟩
  have hb : Surjective (Homology.map ℤ b k) := by
    intro y
    obtain ⟨x, hx⟩ := h₂.2 y
    refine ⟨Homology.map ℤ a k x, ?_⟩
    rw [← hx, ← hba, Homology.map_comp]
    rfl
  have hm : Homology.map ℤ (c.comp b) k =
      (Homology.map ℤ d k).comp
        (Homology.map ℤ (coverPrecomp U (ContinuousMap.id Y) (φ.comp ψ)) k) :=
    Homology.map_comp ℤ (coverPrecomp U (ContinuousMap.id Y) (φ.comp ψ)) d k
  have hcb' : Injective (Homology.map ℤ (c.comp b) k) := by
    rw [hm]
    exact hd.1.comp h₁.1
  intro x y hxy
  obtain ⟨x', rfl⟩ := hb x
  obtain ⟨y', rfl⟩ := hb y
  refine congrArg _ (hcb' ?_)
  rw [Homology.map_comp]
  exact hxy

theorem surgeryKernel_eq_bot (w : π →* ℤˣ) (e : M ≃ₕ Y) (k : ℕ) :
    surgeryKernel w U e.toFun k = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => injective_homology_coverMap U e k ?_
  rw [map_zero]
  exact hx

end Pullback

section Connected

variable {M : Type u} {Y : Type v} [TopologicalSpace M] [TopologicalSpace Y]

theorem exists_path_map_homotopic {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) {a a' : A} (δ : Path (e a) (e a')) :
    ∃ γ : Path a a', (γ.map e.toFun.continuous).Homotopic δ := by
  obtain ⟨g, hg⟩ := (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor
    |>.map_surjective (X := ⟨a⟩) (Y := ⟨a'⟩) (Path.Homotopic.Quotient.mk δ)
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g
  refine ⟨γ, Path.Homotopic.Quotient.eq.1 ?_⟩
  rw [← hγ] at hg
  exact hg

def postcompEquiv {Z : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z] (e : M ≃ₕ Y) :
    C(Z, M) ≃ₕ C(Z, Y) where
  toFun := ⟨fun f => e.toFun.comp f, ContinuousMap.continuous_postcomp _⟩
  invFun := ⟨fun f => e.invFun.comp f, ContinuousMap.continuous_postcomp _⟩
  left_inv := by
    obtain ⟨H⟩ := e.left_inv
    refine ⟨⟨(⟨fun p : (I × C(Z, M)) × Z => H (p.1.1, p.1.2 p.2), H.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_eval.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩ :
          C((I × C(Z, M)) × Z, M)).curry, fun f => ?_, fun f => ?_⟩⟩
    · exact ContinuousMap.ext fun z => H.apply_zero _
    · exact ContinuousMap.ext fun z => H.apply_one _
  right_inv := by
    obtain ⟨H⟩ := e.right_inv
    refine ⟨⟨(⟨fun p : (I × C(Z, Y)) × Z => H (p.1.1, p.1.2 p.2), H.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_eval.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩ :
          C((I × C(Z, Y)) × Z, Y)).curry, fun f => ?_, fun f => ?_⟩⟩
    · exact ContinuousMap.ext fun z => H.apply_zero _
    · exact ContinuousMap.ext fun z => H.apply_one _

theorem isTrivial_of_homotopyEquiv (e : M ≃ₕ Y) {q : ℕ} (α : SphereDatum e.toFun q) :
    α.IsTrivial := by
  rcases isEmpty_or_nonempty (HandleSphere q) with hq | hq
  · have : Subsingleton (closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) := by
      cases q with
      | zero => exact inferInstance
      | succ n =>
        exact (hq.false (⟨EuclideanSpace.single 0 1, by simp⟩ : HandleSphere (n + 1))).elim
    let x₀ : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    refine ⟨ContinuousMap.const _ (e.invFun (α.disc x₀)), fun z => (hq.false z).elim, ?_⟩
    obtain ⟨G⟩ := e.right_inv
    refine ⟨⟨⟨fun p => G (p.1, α.disc p.2), G.continuous.comp
      (continuous_fst.prodMk (α.disc.continuous.comp continuous_snd))⟩, fun x => ?_, fun x => ?_⟩,
      fun t x hx => ?_⟩
    · change G (0, α.disc x) = e.toFun (e.invFun (α.disc x₀))
      rw [G.apply_zero, Subsingleton.elim x x₀]
      rfl
    · exact G.apply_one _
    · obtain ⟨z, _⟩ := hx
      exact (hq.false z).elim
  obtain ⟨z₀⟩ := hq
  have : CompactSpace (HandleSphere q) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hmem : ∀ p : I × HandleSphere q,
      (1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin q)) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 := by
    intro p
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 p.2.2, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)]
    linarith [p.1.2.1]
  let ρ : C(I × HandleSphere q, closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
    ⟨fun p => ⟨_, hmem p⟩, ((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk hmem⟩
  have hρs : Surjective ρ := by
    intro x
    have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    by_cases h0 : x.1 = 0
    · exact ⟨(1, z₀), Subtype.ext (by
        change (1 - ((1 : I) : ℝ)) • (z₀ : EuclideanSpace ℝ (Fin q)) = x.1
        rw [Icc.coe_one, sub_self, zero_smul, h0])⟩
    have hn : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 h0
    refine ⟨(⟨1 - ‖x.1‖, sub_nonneg.2 hx, sub_le_self _ (norm_nonneg _)⟩,
      ⟨‖x.1‖⁻¹ • x.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩),
      Subtype.ext ?_⟩
    change (1 - (1 - ‖x.1‖)) • ‖x.1‖⁻¹ • x.1 = x.1
    rw [sub_sub_cancel, smul_inv_smul₀ hn]
  have hρq : IsQuotientMap ρ := ρ.continuous.isClosedMap.isQuotientMap ρ.continuous hρs
  have hρ1 : ∀ a b : I × HandleSphere q, ρ a = ρ b → a = b ∨ (a.1 = 1 ∧ b.1 = 1) := by
    intro a b h
    have h' : (1 - (a.1 : ℝ)) • (a.2 : EuclideanSpace ℝ (Fin q)) =
        (1 - (b.1 : ℝ)) • (b.2 : EuclideanSpace ℝ (Fin q)) := congrArg Subtype.val h
    have hn := congrArg norm h'
    rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 a.2.2, mem_sphere_zero_iff_norm.1 b.2.2,
      mul_one, mul_one, Real.norm_of_nonneg (sub_nonneg.2 a.1.2.2),
      Real.norm_of_nonneg (sub_nonneg.2 b.1.2.2)] at hn
    have hab : a.1 = b.1 := Subtype.ext (by linarith)
    by_cases h1 : a.1 = 1
    · exact Or.inr ⟨h1, hab ▸ h1⟩
    refine Or.inl (Prod.ext hab (Subtype.ext ?_))
    have h2 : (1 - (a.1 : ℝ)) ≠ 0 := fun h0 => h1 (Subtype.ext (by
      rw [Icc.coe_one]; linarith))
    rw [← hab] at h'
    exact smul_right_injective _ h2 h'
  let φ := e.toFun
  let E := postcompEquiv (Z := HandleSphere q) e
  let y₀ : Y := α.disc ⟨0, mem_closedBall_self zero_le_one⟩
  let m₀ : M := e.invFun y₀
  obtain ⟨G⟩ := e.right_inv
  have hρ0 : ∀ z, ρ (0, z) = sphereToBall z := fun z => Subtype.ext (by
    change (1 - ((0 : I) : ℝ)) • (z : EuclideanSpace ℝ (Fin q)) = z.1
    rw [Icc.coe_zero, sub_zero, one_smul])
  have hρz : ∀ z, ρ (1, z) = ⟨0, mem_closedBall_self zero_le_one⟩ := fun z => Subtype.ext (by
    change (1 - ((1 : I) : ℝ)) • (z : EuclideanSpace ℝ (Fin q)) = 0
    rw [Icc.coe_one, sub_self, zero_smul])
  let δ₁ : Path (E α.sphere) (ContinuousMap.const (HandleSphere q) y₀) :=
    { toFun := fun t => ⟨fun z => α.disc (ρ (t, z)),
        α.disc.continuous.comp (ρ.continuous.comp (continuous_const.prodMk continuous_id))⟩
      continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _
        (α.disc.continuous.comp ρ.continuous)
      source' := ContinuousMap.ext fun z => by
        change α.disc (ρ (0, z)) = φ (α.sphere z)
        rw [hρ0, α.disc_sphere]
      target' := ContinuousMap.ext fun z => by
        change α.disc (ρ (1, z)) = y₀
        rw [hρz] }
  let κ : Path (φ m₀) y₀ :=
    { toFun := fun t => G (t, y₀)
      continuous_toFun := G.continuous.comp (continuous_id.prodMk continuous_const)
      source' := G.apply_zero _
      target' := G.apply_one _ }
  let κ' : Path (ContinuousMap.const (HandleSphere q) (φ m₀))
      (ContinuousMap.const (HandleSphere q) y₀) :=
    { toFun := fun t => ContinuousMap.const _ (κ t)
      continuous_toFun := ContinuousMap.continuous_const'.comp κ.continuous
      source' := ContinuousMap.ext fun _ => κ.source
      target' := ContinuousMap.ext fun _ => κ.target }
  have hc : E (ContinuousMap.const (HandleSphere q) m₀) =
      ContinuousMap.const (HandleSphere q) (φ m₀) := rfl
  obtain ⟨γ, hγ⟩ := exists_path_map_homotopic E (a := α.sphere)
    (a' := ContinuousMap.const (HandleSphere q) m₀) ((δ₁.trans κ'.symm).cast rfl hc)
  let g : C(I × HandleSphere q, M) :=
    ⟨fun p => γ p.1 p.2, continuous_eval.comp
      ((γ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have hg : ∀ a b, ρ a = ρ b → g a = g b := by
    rintro a b h
    rcases hρ1 a b h with rfl | ⟨ha, hb⟩
    · rfl
    change γ a.1 a.2 = γ b.1 b.2
    rw [ha, hb, γ.target]
    rfl
  let h : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, M) := hρq.lift g hg
  have hh : ∀ p, h (ρ p) = γ p.1 p.2 := fun p =>
    DFunLike.congr_fun (hρq.lift_comp g hg) p
  have hsphere : ∀ z, h (sphereToBall z) = α.sphere z := by
    intro z
    rw [← hρ0, hh, γ.source]
  refine ⟨h, hsphere, ?_⟩
  let ρ₂ : C(I × (I × HandleSphere q), I × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
    (ContinuousMap.id I).prodMap ρ
  have hquot : IsQuotientMap ρ₂ :=
    ρ₂.continuous.isClosedMap.isQuotientMap ρ₂.continuous (surjective_id.prodMap hρs)
  have step : ∀ (β : C(I × HandleSphere q, Y)) (hβ : ∀ a b, ρ a = ρ b → β a = β b),
      ∀ p, hρq.lift β hβ (ρ p) = β p := fun β hβ p =>
    DFunLike.congr_fun (hρq.lift_comp β hβ) p
  let β : C(I × HandleSphere q, Y) :=
    ⟨fun p => ((δ₁.trans κ'.symm) p.1) p.2, continuous_eval.comp
      (((δ₁.trans κ'.symm).continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have hβ : ∀ a b, ρ a = ρ b → β a = β b := by
    rintro a b hab
    rcases hρ1 a b hab with rfl | ⟨ha, hb⟩
    · rfl
    change ((δ₁.trans κ'.symm) a.1) a.2 = ((δ₁.trans κ'.symm) b.1) b.2
    rw [ha, hb, (δ₁.trans κ'.symm).target]
    rfl
  let d₁ : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Y) := hρq.lift β hβ
  have first : (φ.comp h).HomotopicRel d₁ (range sphereToBall) := by
    obtain ⟨F⟩ := hγ
    let B : C(I × (I × HandleSphere q), Y) :=
      ⟨fun p => F (p.1, p.2.1) p.2.2, continuous_eval.comp
        ((F.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))⟩
    have hB : ∀ a b, ρ₂ a = ρ₂ b → B a = B b := by
      rintro ⟨s, a⟩ ⟨s', b⟩ hab
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
      change s = s' at h1
      subst h1
      rcases hρ1 a b h2 with rfl | ⟨ha, hb⟩
      · rfl
      change F (s, a.1) a.2 = F (s, b.1) b.2
      rw [ha, hb, F.target]
      rfl
    have hF : ∀ p, hquot.lift B hB (ρ₂ p) = B p := fun p =>
      DFunLike.congr_fun (hquot.lift_comp B hB) p
    refine ⟨⟨⟨hquot.lift B hB, fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩⟩
    · obtain ⟨p, rfl⟩ := hρs x
      change hquot.lift B hB (ρ₂ (0, p)) = φ (h (ρ p))
      rw [hF, hh]
      change F (0, p.1) p.2 = _
      rw [F.apply_zero]
      rfl
    · obtain ⟨p, rfl⟩ := hρs x
      change hquot.lift B hB (ρ₂ (1, p)) = d₁ (ρ p)
      rw [hF, step]
      change F (1, p.1) p.2 = _
      rw [F.apply_one]
      rfl
    · obtain ⟨z, rfl⟩ := hx
      rw [← hρ0 z]
      change hquot.lift B hB (ρ₂ (t, (0, z))) = φ (h (ρ (0, z)))
      rw [hF, hh]
      change F (t, 0) z = φ (γ 0 z)
      rw [F.source, γ.source]
      rfl
  have second : d₁.HomotopicRel α.disc (range sphereToBall) := by
    let P : I × (I × HandleSphere q) → Y := fun p =>
      if (p.2.1 : ℝ) ≤ (1 + p.1) / 2 then
        α.disc (ρ (projIcc 0 1 zero_le_one (2 * p.2.1 / (1 + p.1)), p.2.2))
      else G (projIcc 0 1 zero_le_one (2 + p.1 - 2 * p.2.1), y₀)
    have hden : ∀ p : I × (I × HandleSphere q), (1 + (p.1 : ℝ)) ≠ 0 := fun p =>
      (add_pos_of_pos_of_nonneg one_pos p.1.2.1).ne'
    have hτ : Continuous fun p : I × (I × HandleSphere q) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have ht : Continuous fun p : I × (I × HandleSphere q) => (p.2.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have hy₀ : α.disc ⟨0, mem_closedBall_self zero_le_one⟩ = y₀ := rfl
    have hP : Continuous P := by
      refine continuous_if_le ht ((continuous_const.add hτ).div_const 2) ?_ ?_ ?_
      · exact (α.disc.continuous.comp (ρ.continuous.comp ((continuous_projIcc.comp
          ((continuous_const.mul ht).div (continuous_const.add hτ) hden)).prodMk
            (continuous_snd.comp continuous_snd)))).continuousOn
      · exact (G.continuous.comp ((continuous_projIcc.comp
          ((continuous_const.add hτ).sub (continuous_const.mul ht))).prodMk
            continuous_const)).continuousOn
      · intro p hp
        have h1 : 2 * (p.2.1 : ℝ) / (1 + p.1) = 1 := by
          rw [hp, div_eq_one_iff_eq (hden p)]
          ring
        have h2 : 2 + (p.1 : ℝ) - 2 * p.2.1 = 1 := by
          rw [hp]
          ring
        rw [h1, h2, projIcc_right, show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1 from rfl,
          hρz, G.apply_one, hy₀]
        rfl
    have hrel : ∀ (τ : I) (a b : I × HandleSphere q), ρ a = ρ b → P (τ, a) = P (τ, b) := by
      intro τ a b hab
      rcases hρ1 a b hab with rfl | ⟨ha, hb⟩
      · rfl
      simp only [P, ha, hb, Icc.coe_one]
      split_ifs with h
      · have h1 : 2 * (1 : ℝ) / (1 + τ) = 1 := by
          have : (τ : ℝ) = 1 := le_antisymm τ.2.2 (by linarith)
          rw [this]
          norm_num
        rw [h1, projIcc_right, show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1 from rfl, hρz,
          hρz]
      · rfl
    let B : C(I × (I × HandleSphere q), Y) := ⟨P, hP⟩
    have hB : ∀ a b, ρ₂ a = ρ₂ b → B a = B b := by
      rintro ⟨τ, a⟩ ⟨τ', b⟩ hab
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
      change τ = τ' at h1
      subst h1
      exact hrel τ a b h2
    have hF : ∀ p, hquot.lift B hB (ρ₂ p) = P p := fun p =>
      DFunLike.congr_fun (hquot.lift_comp B hB) p
    have hd₁ : ∀ p : I × HandleSphere q, d₁ (ρ p) = P (0, p) := by
      intro p
      change hρq.lift β hβ (ρ p) = _
      rw [step]
      change ((δ₁.trans κ'.symm) p.1) p.2 = _
      rw [Path.trans_apply]
      simp only [P, Icc.coe_zero, add_zero, div_one]
      split_ifs with h
      · change α.disc (ρ (⟨2 * (p.1 : ℝ), _⟩, p.2)) = _
        refine congrArg (fun t : I => α.disc (ρ (t, p.2))) ?_
        rw [projIcc_of_mem zero_le_one (x := 2 * (p.1 : ℝ))
          ⟨mul_nonneg zero_le_two p.1.2.1, by linarith⟩]
      · change G (σ ⟨2 * (p.1 : ℝ) - 1, _⟩, y₀) = _
        refine congrArg (fun t : I => G (t, y₀)) ?_
        rw [projIcc_of_mem zero_le_one (x := 2 - 2 * (p.1 : ℝ))
          ⟨by linarith [p.1.2.2], by linarith⟩]
        exact Subtype.ext (by
          change 1 - (2 * (p.1 : ℝ) - 1) = 2 - 2 * p.1
          ring)
    have hzero : ∀ (τ : I) (z : HandleSphere q), P (τ, (0, z)) = α.disc (sphereToBall z) := by
      intro τ z
      have h : (0 : ℝ) ≤ (1 + τ) / 2 := by linarith [τ.2.1]
      simp only [P, Icc.coe_zero, ite_eq_left h, mul_zero, zero_div, projIcc_left]
      rw [show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, hρ0]
    refine ⟨⟨⟨hquot.lift B hB, fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩⟩
    · obtain ⟨p, rfl⟩ := hρs x
      change hquot.lift B hB (ρ₂ (0, p)) = d₁ (ρ p)
      rw [hF, hd₁]
    · obtain ⟨p, rfl⟩ := hρs x
      change hquot.lift B hB (ρ₂ (1, p)) = α.disc (ρ p)
      have h : (p.1 : ℝ) ≤ (1 + ((1 : I) : ℝ)) / 2 := by
        rw [Icc.coe_one]
        linarith [p.1.2.2]
      rw [hF]
      simp only [P, ite_eq_left h]
      refine congrArg (fun t : I => α.disc (ρ (t, p.2))) ?_
      rw [Icc.coe_one, show 2 * (p.1 : ℝ) / (1 + 1) = p.1 by ring, projIcc_val]
    · obtain ⟨z, rfl⟩ := hx
      rw [← hρ0 z]
      change hquot.lift B hB (ρ₂ (t, (0, z))) = d₁ (ρ (0, z))
      rw [hF, hd₁, hzero, hzero]
  exact first.trans second

theorem isConnectedMap_of_homotopyEquiv (e : M ≃ₕ Y) (d : ℕ) : IsConnectedMap d e.toFun :=
  fun _ _ α => isTrivial_of_homotopyEquiv e α

end Connected

end Novikov.WallSurgery.Odd
