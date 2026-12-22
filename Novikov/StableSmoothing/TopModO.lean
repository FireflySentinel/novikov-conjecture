module

public import Novikov.StableSmoothing.SmoothingExistence
public import Novikov.StableSmoothing.SmoothingStraighten
public import Novikov.StableSmoothing.SphereStructures

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric
open scoped Simplicial

namespace Novikov.StableSmoothing

open DiffStructure

theorem exists_stabilization {k d D : ℕ} (h : d ≤ D) (x : TopModOSphere d k) :
    ∃ y : TopModOSphere D k, (Quot.mk (TopModORel k) ⟨D,y⟩ : TopModOHomotopyGroup k) =
      Quot.mk (TopModORel k) ⟨d,x⟩ := by
  induction h with
  | refl => exact ⟨x,rfl⟩
  | @step D _ ih =>
    obtain ⟨y,hy⟩ := ih
    have hmem : ∀ (m : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌), m < k →
        germRestrict f (FiberGerm.realStabilize D y.val) ∈ orthogonalGerms (D+1) ⦋m⦌ := by
      intro m f hm
      obtain ⟨a,ha⟩ := y.property m f hm
      have e : germRestrict f (FiberGerm.realStabilize D y.val) =
          FiberGerm.realStabilize D (germRestrict f y.val) :=
        DFunLike.congr_fun (FiberGerm.realStabilize_changeBase D (simplexWeightsMap f)) y.val
      rw [e,← ha]
      exact ⟨OrthogonalFiberHomeomorphism.stabilize D a,
        (DFunLike.congr_fun (FiberGerm.realStabilize_fromFiberHomeomorphism
          (X := SimplexWeight ⦋m⦌) D) (Subtype.val a)).symm⟩
    have r : TopModORel k ⟨D,y⟩ ⟨D+1,⟨_,hmem⟩⟩ := Or.inr ⟨rfl,rfl⟩
    exact ⟨⟨_,hmem⟩,(Quot.sound r).symm.trans hy⟩

theorem exists_norm_sub_le {k n : ℕ} (ψ : TorusCover k n ≃ₜ TorusCover k n)
    (hp : ∀ (a : Fin n → ℤ) z, ψ (latticeTranslation a z) = latticeTranslation a (ψ z)) (R : ℝ)
    (hR : ∀ z : TorusCover k n, R ≤ ‖z.1‖ → ψ z = z) : ∃ B, ∀ z, ‖ψ z - z‖ ≤ B := by
  have hK : IsCompact ((closedBall (0 : Fin k → ℝ) R) ×ˢ
      (univ.pi fun _ : Fin n => Icc (0:ℝ) 1)) :=
    (isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hc : Continuous fun z => ψ z - z := ψ.continuous.sub continuous_id
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0,fun z => ?_⟩
  by_cases h : R ≤ ‖z.1‖
  · rw [hR z h,sub_self,norm_zero]
    exact le_max_right _ _
  let a : Fin n → ℤ := fun i => ⌊z.2 i⌋
  let w := latticeTranslation (k := k) (-a) z
  have hwv (i : Fin n) : w.2 i = Int.fract (z.2 i) := by
    change z.2 i + (((-a) i : ℤ) : ℝ) = _
    rw [Pi.neg_apply,Int.cast_neg,← sub_eq_add_neg]
    rfl
  have hw : latticeTranslation a w = z := Prod.ext rfl (funext fun i => by
    change w.2 i + (a i : ℝ) = z.2 i
    rw [hwv]
    exact Int.fract_add_floor _)
  have e : ψ z - z = ψ w - w := by
    conv_lhs => rw [← hw,hp]
    refine Prod.ext rfl (funext fun i => ?_)
    change ((ψ w).2 i + (a i:ℝ)) - (w.2 i + (a i:ℝ)) = (ψ w).2 i - w.2 i
    ring
  rw [e]
  refine le_trans (hB w ⟨?_,fun i _ => ?_⟩) (le_max_left _ _)
  · exact mem_closedBall_zero_iff.mpr (le_of_lt (not_le.mp h))
  · rw [hwv]
    exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

theorem finite_topModOHomotopyGroup_of_invariant {k n m : ℕ} (hk : k ≠ 0) (hm : 4 ≤ m)
    (h : k + n = m+1) {T : Type*} [Finite T]
    (inv : ∀ σ : TorusCoverStructure k n, IsRelTorusStructure σ → IsCoveringInvariant σ → T)
    (hinv : ∀ (σ τ : TorusCoverStructure k n) (hσ : IsRelTorusStructure σ)
      (hiσ : IsCoveringInvariant σ) (hτ : IsRelTorusStructure τ) (hiτ : IsCoveringInvariant τ),
      inv σ hσ hiσ = inv τ hτ hiτ →
      ∃ (R : ℝ) (ψ : TorusCover k n ≃ₜ TorusCover k n),
        (∀ (a : Fin n → ℤ) z, ψ (latticeTranslation a z) = latticeTranslation a (ψ z)) ∧
        (∀ z : TorusCover k n, R ≤ ‖z.1‖ → ψ z = z) ∧ τ.comap ψ ψ.isOpenEmbedding = σ) :
    Finite (TopModOHomotopyGroup k) := by
  refine not_infinite_iff_finite.mp fun _ => ?_
  have := Fintype.ofFinite T
  let f (i : Fin (Fintype.card T + 1)) : TopModOHomotopyGroup k :=
    Infinite.natEmbedding (TopModOHomotopyGroup k) i.val
  have hf : Injective f := (Infinite.natEmbedding _).injective.comp Fin.val_injective
  have rep (i) : ∃ d, ∃ x : TopModOSphere d k,
      (Quot.mk (TopModORel k) ⟨d,x⟩ : TopModOHomotopyGroup k) = f i := by
    obtain ⟨⟨d,x⟩,h⟩ := Quot.exists_rep (f i)
    exact ⟨d,x,h⟩
  choose d x hx using rep
  let D := Finset.univ.sup d + 1
  have stab (i) : ∃ y : TopModOSphere D k,
      (Quot.mk (TopModORel k) ⟨D,y⟩ : TopModOHomotopyGroup k) = f i := by
    have hle : d i ≤ D := le_trans (Finset.le_sup (Finset.mem_univ i)) (Nat.le_succ _)
    obtain ⟨y,hy⟩ := exists_stabilization hle (x i)
    exact ⟨y,hy.trans (hx i)⟩
  choose y hy using stab
  obtain ⟨c,hc,hN⟩ := exists_normalForm D hk
  choose N hNy using fun i => hN (y i)
  have S (i) : TorusSmoothing (N i) n :=
    Classical.choice (nonempty_torusSmoothing (Nat.le_add_left _ _) hm h (N i))
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => inv (S i).structure' (S i).isRel (S i).isCoveringInvariant)
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨R,ψ,hp,hR,hψ⟩ := hinv _ _ _ _ _ _ e
  obtain ⟨B,hB⟩ := exists_norm_sub_le ψ hp R hR
  have q := quot_eq_of_torusSmoothing c hc (y i) (y j) (N i) (N j) (hNy i) (hNy j) (S i) (S j)
    R ψ hR B hB hψ
  exact hij (hf (by rw [← hy i,← hy j]; exact q))

theorem finite_topModOHomotopyGroup (k : ℕ) : Finite (TopModOHomotopyGroup k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have := subsingleton_topModOHomotopyGroup_zero
    infer_instance
  by_cases h5 : 5 ≤ k
  · obtain ⟨ι,_,f,hf⟩ := exists_finite_sphere_invariant h5
    refine finite_topModOHomotopyGroup_of_invariant (n := 0) (m := k-1) hk (by omega) (by omega)
      (fun σ hσ _ => f ⟨σ,hσ⟩) fun σ τ hσ _ hτ _ e => ?_
    obtain ⟨R,ψ,hR,hψ⟩ := hf ⟨σ,hσ⟩ ⟨τ,hτ⟩ e
    have h (a : Fin 0 → ℤ) (z : TorusCover k 0) : latticeTranslation a z = z :=
      Prod.ext rfl (Subsingleton.elim _ _)
    exact ⟨R,ψ,fun a z => by rw [h,h],hR,hψ⟩
  obtain ⟨S,hS⟩ := finite_coveringInvariant_relTorusStructures (k := k) (n := 6-k) (by omega)
    (by omega) (by omega)
  refine finite_topModOHomotopyGroup_of_invariant (n := 6-k) (m := 5) hk (by omega) (by omega)
    (T := S) (fun σ hσ hi => ⟨(hS σ hσ hi).choose,(hS σ hσ hi).choose_spec.1⟩)
    fun σ τ hσ hiσ hτ hiτ e => ?_
  obtain ⟨h1,p1,i1,e1⟩ := (hS σ hσ hiσ).choose_spec.2
  have r2 : RelTorusEquivalent τ (hS σ hσ hiσ).choose := by
    have e' : (hS σ hσ hiσ).choose = (hS τ hτ hiτ).choose := congrArg Subtype.val e
    rw [e']
    exact (hS τ hτ hiτ).choose_spec.2
  obtain ⟨h2,p2,i2,e2⟩ := r2
  have p2' (a : Fin (6-k) → ℤ) (w) :
      h2.symm (latticeTranslation a w) = latticeTranslation a (h2.symm w) := by
    apply h2.injective
    rw [h2.apply_symm_apply,p2,h2.apply_symm_apply]
  refine ⟨1,h1.trans h2.symm,fun a z => ?_,fun z hz => ?_,?_⟩
  · change h2.symm (h1 (latticeTranslation a z)) = latticeTranslation a (h2.symm (h1 z))
    rw [p1,p2']
  · change h2.symm (h1 z) = z
    rw [i1 z hz]
    apply h2.injective
    rw [h2.apply_symm_apply,i2 z hz]
  · have hc : (h2 : TorusCover k (6-k) → TorusCover k (6-k)) ∘ (h1.trans h2.symm) = h1 :=
      funext fun z => h2.apply_symm_apply (h1 z)
    rw [← e2,comap_comp]
    refine Eq.trans ?_ e1
    congr 1

end Novikov.StableSmoothing
