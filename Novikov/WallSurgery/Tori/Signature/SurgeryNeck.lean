module

public import Novikov.WallSurgery.Tori.Signature.SurgeryChains

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

attribute [local instance] ClosedOrientedManifold.charts

open PontryaginDef

variable {d r q : ℕ}

abbrev neck (q : ℕ) : Set (EuclideanSpace ℝ (Fin q)) := {w | 1 < ‖w‖ ∧ ‖w‖ < 2}

def neckStretch : C(Torus r × neck q, Torus r × EuclideanSpace ℝ (Fin q)) :=
  ⟨fun x => (x.1, (2 / ‖x.2.1‖) • x.2.1), by
    refine continuous_fst.prodMk ((continuous_const.div
      (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) fun x => ?_).smul
      (continuous_subtype_val.comp continuous_snd))
    exact (zero_lt_one.trans x.2.2.1).ne'⟩

def neckBox {M : Type} [TopologicalSpace M] (j : C(Torus r × EuclideanSpace ℝ (Fin q), M))
    (hj : IsOpenEmbedding j) : C(Torus r × neck q, ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ)) :=
  ⟨fun x => ⟨j (x.1, x.2.1), fun ⟨z, hz, h⟩ => by
      have e := congrArg Prod.snd (hj.injective h)
      have hz' := mem_closedBall_zero_iff.mp hz.2
      rw [e] at hz'
      exact absurd x.2.2.1 (not_lt.mpr hz')⟩,
    (j.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

theorem isOpenEmbedding_neckBox {M : Type} [TopologicalSpace M] [T2Space M]
    (j : C(Torus r × EuclideanSpace ℝ (Fin q), M)) (hj : IsOpenEmbedding j) :
    IsOpenEmbedding (neckBox j hj) := by
  have hn : IsOpen (neck q) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have h : IsOpenEmbedding (Subtype.val ∘ neckBox j hj) :=
    hj.comp (IsOpenEmbedding.id.prodMap hn.isOpenEmbedding_subtypeVal)
  have hU : IsOpen ((j '' (univ ×ˢ closedBall 0 1))ᶜ) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image j.continuous).isClosed.isOpen_compl
  refine .of_continuous_injective_isOpenMap (neckBox j hj).continuous
    (fun x y e => h.injective (congrArg Subtype.val e)) fun W hW => ?_
  have e : neckBox j hj '' W = Subtype.val ⁻¹' ((Subtype.val ∘ neckBox j hj) '' W) := by
    rw [image_comp, preimage_image_eq _ Subtype.val_injective]
  rw [e]
  exact (h.isOpenMap W hW).preimage continuous_subtype_val

theorem exists_surgeryLift {m : ℕ} (M : ClosedOrientedManifold.{0} (m + 1))
    (j : C(Torus r × EuclideanSpace ℝ (Fin q), M.space)) (hj : IsOpenEmbedding j)
    (z : Chains ℤ M.space (m + 1)) (hz : z ∈ (singularComplex ℤ M.space).cycles (m + 1)) :
    ∃ (s : Chains ℤ (boxComplement M j) (m + 1)) (τ : Chains ℤ (Torus r × neck q) m)
      (zi : Chains ℤ M.space (m + 1)) (y₁ : Chains ℤ M.space (m + 1 + 1)),
      zi ∈ supportedIn ℤ (openBox M j 2) (m + 1) ∧
      z = push ℤ ⟨Subtype.val, continuous_subtype_val⟩ (m + 1) s + zi + boundary ℤ (m + 1) y₁ ∧
      boundary ℤ m s = push ℤ (neckBox j hj) m τ ∧
      boundary ℤ m s ∈ supportedIn ℤ
        ((Subtype.val : boxComplement M j → M.space) ⁻¹' openBox M j 2) m := by
  have := M.hausdorff
  let U : Set M.space := boxComplement M j
  let val : C(U, M.space) := ⟨Subtype.val, continuous_subtype_val⟩
  have hbox (ρ : ℝ) : IsClosed (j '' (univ ×ˢ closedBall 0 ρ)) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image j.continuous).isClosed
  let A₁ : Set M.space := (j '' (univ ×ˢ closedBall 0 (3 / 2)))ᶜ
  let A₂ : Set M.space := openBox M j 2
  have hA₂ : IsOpen A₂ := hj.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hA : A₁ ∪ A₂ = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ j '' (univ ×ˢ closedBall 0 (3 / 2))
    · obtain ⟨p, hp, rfl⟩ := hx
      exact Or.inr ⟨p, ⟨mem_univ _, closedBall_subset_ball (by norm_num) hp.2⟩, rfl⟩
    · exact Or.inl hx
  have hAU : A₁ ⊆ U := compl_subset_compl.mpr
    (image_mono (prod_mono subset_rfl (closedBall_subset_closedBall (by norm_num))))
  obtain ⟨zo, hzo, zi, hzi, y₁, hsplit⟩ :=
    exists_chain_decomposition A₁ A₂ (hbox _).isOpen_compl hA₂ hA (m + 1) z hz
  have hAv : val '' (val ⁻¹' A₁) = A₁ := by
    rw [image_preimage_eq_of_subset]
    exact hAU.trans (by
      intro x hx
      exact ⟨⟨x, hx⟩, rfl⟩)
  obtain ⟨s, hs, hsz⟩ := exists_push_eq val IsInducing.subtypeVal (val ⁻¹' A₁) (hAv.symm ▸ hzo)
  have hdz : boundary ℤ m zo = -boundary ℤ m zi := by
    have e : boundary ℤ m z = 0 := hz
    rw [hsplit, map_add, map_add] at e
    have d : boundary ℤ m (boundary ℤ (m + 1) y₁) = 0 := (singularComplex ℤ M.space).d_sq m y₁
    rw [d, add_zero] at e
    exact eq_neg_of_add_eq_zero_left e
  have hds₁ : boundary ℤ m s ∈ supportedIn ℤ (val ⁻¹' A₁) m :=
    (Chains.supportedComplex ℤ (val ⁻¹' A₁)).d_mem hs
  have hds₂ : boundary ℤ m s ∈ supportedIn ℤ (val ⁻¹' A₂) m := by
    have h₂ : boundary ℤ m zo ∈ supportedIn ℤ A₂ m := by
      rw [hdz]
      exact Submodule.neg_mem _ ((Chains.supportedComplex ℤ A₂).d_mem hzi)
    have h₃ : boundary ℤ m zo ∈ supportedIn ℤ (val '' (val ⁻¹' A₂)) m := by
      have e : val '' (val ⁻¹' A₂) = A₂ ∩ U := by
        rw [image_preimage_eq_inter_range]
        exact congrArg (A₂ ∩ ·) Subtype.range_coe
      rw [e]
      refine mem_supportedIn_inter h₂ ?_
      have h₄ : boundary ℤ m zo ∈ supportedIn ℤ A₁ m :=
        (Chains.supportedComplex ℤ A₁).d_mem hzo
      exact chains_supportedIn_mono hAU h₄
    obtain ⟨b, hb, he⟩ := exists_push_eq val IsInducing.subtypeVal _ h₃
    have e : b = boundary ℤ m s := by
      refine Chains.injective_push ℤ val Subtype.val_injective m ?_
      rw [he, push_boundary, hsz]
    exact e ▸ hb
  have hds : boundary ℤ m s ∈ supportedIn ℤ (neckBox j hj '' univ) m := by
    refine chains_supportedIn_mono ?_ (mem_supportedIn_inter hds₁ hds₂)
    rintro x ⟨h₁, p, hp, hx⟩
    have h1 : 1 < ‖p.2‖ := by
      by_contra h
      exact x.2 ⟨p, ⟨mem_univ _, mem_closedBall_zero_iff.mpr (not_lt.mp h)⟩, hx⟩
    exact ⟨(p.1, ⟨p.2, h1, mem_ball_zero_iff.mp hp.2⟩), mem_univ _, Subtype.ext hx⟩
  obtain ⟨τ, -, hτ⟩ := exists_push_eq (neckBox j hj)
    (isOpenEmbedding_neckBox j hj).isInducing univ hds
  have hfinal : z = push ℤ val (m + 1) s + zi + boundary ℤ (m + 1) y₁ := by
    rw [show push ℤ val (m + 1) s = zo from hsz]
    exact hsplit
  exact ⟨s, τ, zi, y₁, hzi, hfinal, hτ.symm, hds₂⟩

end Novikov.WallSurgery.Tori
