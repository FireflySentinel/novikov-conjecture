module

public import Novikov.WallSurgery.Odd.Relations
public import Novikov.WallSurgery.Even.Inputs
public import Novikov.WallSurgery.Odd.LocalClass
public import Novikov.HomotopySphere.Disc.Homotopy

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

section Chains

variable {X Y E D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  [TopologicalSpace D]

theorem push_injective (f : C(X, Y)) (hf : Injective f) (n : ℕ) : Injective (push ℤ f n) := by
  have h : push ℤ f n = Finsupp.lmapDomain ℤ ℤ fun σ : SingularSimplex X n => f.comp σ := by
    refine Chains.hom_ext fun σ => ?_
    rw [push_generator]
    exact (Finsupp.mapDomain_single).symm
  rw [h]
  exact Finsupp.mapDomain_injective fun σ τ e =>
    ContinuousMap.ext fun x => hf (DFunLike.congr_fun e x)

theorem subsingleton_homology_discrete_prod [DiscreteTopology D] (n : ℕ)
    (h : Subsingleton (Homology ℤ X n)) : Subsingleton (Homology ℤ (D × X) n) := by
  classical
  rw [OAI.Topology.SingularHomology.Complex.subsingleton_homology_iff] at h ⊢
  intro z hz
  let pr : C(D × X, X) := ⟨Prod.snd, continuous_snd⟩
  let inc : D → C(X, D × X) := fun d => (ContinuousMap.const X d).prodMk (ContinuousMap.id X)
  have const : ∀ (m : ℕ) (σ : SingularSimplex (D × X) m) (a b : Simplex m),
      (σ a).1 = (σ b).1 := by
    intro m σ a b
    exact PreconnectedSpace.constant inferInstance (continuous_fst.comp σ.continuous)
  let p : D → (m : ℕ) → Chains ℤ (D × X) m →ₗ[ℤ] Chains ℤ X m := fun d m =>
    linearExtend fun σ => if (σ (vertex 0)).1 = d then generator (pr.comp σ) else 0
  have pgen : ∀ d m (σ : SingularSimplex (D × X) m),
      p d m (generator σ) = if (σ (vertex 0)).1 = d then generator (pr.comp σ) else 0 :=
    fun d m σ => linearExtend_generator _ _
  have comm : ∀ d m (c : Chains ℤ (D × X) (m + 1)),
      p d m (boundary ℤ m c) = boundary ℤ m (p d (m + 1) c) := by
    intro d m c
    refine DFunLike.congr_fun (show (p d m).comp (boundary ℤ m) =
      (boundary ℤ m).comp (p d (m + 1)) from Chains.hom_ext fun σ => ?_) c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, boundary_generator, map_sum, pgen]
    have e : ∀ i : Fin (m + 2), ((σ.comp (facet i)) (vertex 0)).1 = (σ (vertex 0)).1 :=
      fun i => const _ σ _ _
    simp only [map_smul, pgen, e]
    split_ifs
    · rw [boundary_generator]
      rfl
    · simp
  have dec : ∀ (c : Chains ℤ (D × X) n) (S : Finset D),
      (∀ σ ∈ c.support, (σ (vertex 0)).1 ∈ S) → ∑ d ∈ S, push ℤ (inc d) n (p d n c) = c := by
    intro c S hS
    have gen : ∀ σ : SingularSimplex (D × X) n, (σ (vertex 0)).1 ∈ S →
        ∑ d ∈ S, push ℤ (inc d) n (p d n (generator σ)) = generator σ := by
      intro σ hσ
      rw [Finset.sum_eq_single (σ (vertex 0)).1]
      · rw [pgen, ite_eq_left rfl, push_generator]
        exact congrArg _ (ContinuousMap.ext fun a => Prod.ext (const _ σ _ _) rfl)
      · intro d _ hd
        rw [pgen, ite_eq_right (Ne.symm hd), map_zero]
      · exact fun h => absurd hσ h
    have hc : c = ∑ σ ∈ c.support, c σ • generator σ := by
      conv_lhs => rw [← Finsupp.sum_single c]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [generator, Finsupp.smul_single, smul_eq_mul, mul_one]
    conv_rhs => rw [hc]
    conv_lhs => rw [hc]
    simp only [map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [← Finset.smul_sum, gen σ (hS σ hσ)]
  have cyc : ∀ d, p d n z ∈ (singularComplex ℤ X).cycles n := by
    intro d
    cases n with
    | zero => exact trivial
    | succ m =>
      refine (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).2 ?_
      have hz' := (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).1 hz
      exact (comm d m z).symm.trans ((congrArg (p d m) hz').trans (map_zero _))
  have hex : ∀ d, ∃ b : Chains ℤ X (n + 1), boundary ℤ n b = p d n z := fun d => h (cyc d)
  choose b hb using hex
  set c : Chains ℤ (D × X) n := z with hcz
  set S := c.support.image fun σ => (σ (vertex 0)).1
  refine ⟨∑ d ∈ S, push ℤ (inc d) (n + 1) (b d), ?_⟩
  change boundary ℤ n (∑ d ∈ S, push ℤ (inc d) (n + 1) (b d)) = c
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_)
    (dec c S fun σ hσ => Finset.mem_image_of_mem _ hσ)
  exact (push_boundary ℤ (inc d) n (b d)).symm.trans (congrArg _ (hb d))

theorem subsingleton_relativeHomology_of_subsingleton (V : Set Y) (n : ℕ)
    (h₁ : Subsingleton (Homology ℤ Y (n + 1))) (h₂ : Subsingleton (Homology ℤ V n)) :
    Subsingleton (Relative.Homology ℤ V (n + 1)) := by
  have zero : ∀ a : Relative.Homology ℤ V (n + 1), a = 0 := by
    intro a
    have h : (supportedComplex ℤ V).shortExact.connecting n a = 0 :=
      (Relative.subspaceEquiv ℤ V n).symm.injective (h₂.elim _ _)
    obtain ⟨b, rfl⟩ := ((supportedComplex ℤ V).shortExact.exact_right n a).1 h
    rw [h₁.elim b 0, map_zero]
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

theorem subsingleton_relativeHomology_compl_image [DiscreteTopology D] (Φ : C(D × X, E))
    (hΦ : IsOpenEmbedding Φ) (B : Set X) (hB : IsClosed (Φ '' (univ ×ˢ B))) (n : ℕ)
    (h₁ : Subsingleton (Homology ℤ X (n + 1)))
    (h₂ : Subsingleton (Homology ℤ (Bᶜ : Set X) n)) :
    Subsingleton (Relative.Homology ℤ (Φ '' (univ ×ˢ B))ᶜ (n + 1)) := by
  have hpre : Φ ⁻¹' (Φ '' (univ ×ˢ B))ᶜ = univ ×ˢ (Bᶜ : Set X) := by
    rw [preimage_compl, hΦ.injective.preimage_image]
    ext q
    simp
  have hq := Relative.excision ℤ Φ hB.isOpen_compl hΦ (eq_univ_of_forall fun y => by
    by_cases hy : y ∈ Φ '' (univ ×ˢ B)
    · exact Or.inl (image_subset_range _ _ hy)
    · exact Or.inr hy) (n + 1)
  have h : Subsingleton (Relative.Homology ℤ (Φ ⁻¹' (Φ '' (univ ×ˢ B))ᶜ) (n + 1)) := by
    rw [hpre]
    refine subsingleton_relativeHomology_of_subsingleton _ n
      (subsingleton_homology_discrete_prod _ h₁) ?_
    have := subsingleton_homology_discrete_prod (D := D) n h₂
    exact Novikov.HomotopySphere.subsingleton_homology_of_homotopyEquiv
      ((Homeomorph.Set.prod univ (Bᶜ : Set X)).trans
        ((Homeomorph.Set.univ D).prodCongr (Homeomorph.refl _))).toHomotopyEquiv n
  exact hq.2.subsingleton

theorem injective_homology_of_isEmbedding (f : C(Y, E)) (hf : IsEmbedding f) (V : Set E)
    (hr : range f = V) (k : ℕ) (h : Subsingleton (Relative.Homology ℤ V (k + 1))) :
    Injective (Homology.map ℤ f k) := by
  let e : Y ≃ₜ V := hf.toHomeomorph.trans (Homeomorph.setCongr hr)
  let val : C(V, E) := ⟨Subtype.val, continuous_subtype_val⟩
  have hv : Injective (Homology.map ℤ val k) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    refine (Relative.subspaceEquiv ℤ V k).injective ?_
    rw [map_zero]
    have h' := (Relative.inclusion_subspaceEquiv ℤ V k a).trans ha
    obtain ⟨d, hd⟩ := ((supportedComplex ℤ V).shortExact.exact_left k _).1 h'
    rw [← hd, h.elim d 0, map_zero]
  have hfe : f = val.comp (e : C(Y, V)) := rfl
  have he : Injective (Homology.map ℤ (e : C(Y, V)) k) := by
    refine (Homology.quasiIso_of_homotopy_inverse ℤ (e : C(Y, V)) (e.symm : C(V, Y)) ?_ ?_
      k).injective
    · rw [show (e.symm : C(V, Y)).comp (e : C(Y, V)) = ContinuousMap.id _ from
        ContinuousMap.ext e.symm_apply_apply]
    · rw [show (e : C(Y, V)).comp (e.symm : C(V, Y)) = ContinuousMap.id _ from
        ContinuousMap.ext e.apply_symm_apply]
  rw [hfe, Homology.map_comp]
  exact hv.comp he

theorem eq_zero_of_map_compl_image (Ψ : C(X, E)) (hΨ : IsOpenEmbedding Ψ) (K B : Set X)
    (hKB : K ⊆ B) (hK : IsClosed (Ψ '' K)) (k : ℕ)
    (h₁ : Subsingleton (Relative.Homology ℤ (Ψ '' B)ᶜ (k + 1)))
    (h₂ : Subsingleton (Homology ℤ X k)) (f : C((Kᶜ : Set X), ((Ψ '' K)ᶜ : Set E)))
    (hf : ∀ x, (f x).1 = Ψ x.1) (a : Homology ℤ (Kᶜ : Set X) k)
    (ha : Homology.map ℤ f k a = 0) : a = 0 := by
  have hrep : ∃ (c : Chains ℤ (Kᶜ : Set X) k)
      (hc : c ∈ (singularComplex ℤ (Kᶜ : Set X)).cycles k),
      (singularComplex ℤ (Kᶜ : Set X)).cycleClass c hc = a :=
    (singularComplex ℤ (Kᶜ : Set X)).exists_representative k a
  obtain ⟨c, hc, rfl⟩ := hrep
  have ha' : (singularComplex ℤ ((Ψ '' K)ᶜ : Set E)).cycleClass (push ℤ f k c)
      ((inducedMap ℤ f).maps_cycles hc) = 0 := ha
  have hbx : ∃ b : Chains ℤ ((Ψ '' K)ᶜ : Set E) (k + 1), boundary ℤ k b = push ℤ f k c :=
    (OAI.Topology.SingularHomology.Complex.cycleClass_eq_zero_iff _ _).1 ha'
  obtain ⟨b, hb⟩ := hbx
  let vK : C((Kᶜ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  let vE : C(((Ψ '' K)ᶜ : Set E), E) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcomp : Ψ.comp vK = vE.comp f := ContinuousMap.ext fun x => (hf x).symm
  have hcyc : push ℤ vK k c ∈ (singularComplex ℤ X).cycles k :=
    (inducedMap ℤ vK).maps_cycles hc
  have h₂' := (OAI.Topology.SingularHomology.Complex.subsingleton_homology_iff _ _).1 h₂
  have hwx : ∃ w : Chains ℤ X (k + 1), boundary ℤ k w = push ℤ vK k c := h₂' hcyc
  obtain ⟨w, hw⟩ := hwx
  have hsupp : ∀ (T : Set X) (hT : T = Kᶜ) (m : ℕ) (x : Chains ℤ (Kᶜ : Set X) m),
      push ℤ vK m x ∈ supportedIn ℤ T m := by
    rintro T rfl m x
    exact push_supportedIn ℤ vK (A := univ) (fun y _ => y.2) m (mem_supportedIn_univ x)
  have hsuppE : ∀ (m : ℕ) (x : Chains ℤ ((Ψ '' K)ᶜ : Set E) m),
      push ℤ vE m x ∈ supportedIn ℤ (Ψ '' K)ᶜ m := fun m x =>
    push_supportedIn ℤ vE (A := univ) (fun y _ => y.2) m (mem_supportedIn_univ x)
  have hwz : boundary ℤ k w ∈ supportedIn ℤ (Kᶜ : Set X) k := hw ▸ hsupp _ rfl k c
  have hm : MapsTo Ψ (Kᶜ : Set X) (Ψ '' K)ᶜ := fun x hx ⟨y, hy, e⟩ => hx (hΨ.injective e ▸ hy)
  have hq : (Relative.inducedMap ℤ (Kᶜ : Set X) (Ψ '' K)ᶜ Ψ hm).QuasiIso := by
    have key : ∀ T : Set X, T = Ψ ⁻¹' (Ψ '' K)ᶜ → ∀ hT : MapsTo Ψ T (Ψ '' K)ᶜ,
        (Relative.inducedMap ℤ T (Ψ '' K)ᶜ Ψ hT).QuasiIso := by
      rintro T rfl hT
      refine Relative.excision ℤ Ψ hK.isOpen_compl hΨ (eq_univ_of_forall fun y => ?_)
      by_cases hy : y ∈ Ψ '' K
      · exact Or.inl (image_subset_range _ _ hy)
      · exact Or.inr hy
    refine key _ ?_ hm
    rw [preimage_compl, hΨ.injective.preimage_image]
  have hz : boundary ℤ k (push ℤ Ψ (k + 1) w - push ℤ vE (k + 1) b) = 0 := by
    have h : push ℤ Ψ k (push ℤ vK k c) = push ℤ vE k (push ℤ f k c) :=
      (OAI.Topology.SingularHomology.push_comp ℤ vK Ψ k c).trans
        ((congrArg (fun g => push ℤ g k c) hcomp).trans
          (OAI.Topology.SingularHomology.push_comp ℤ f vE k c).symm)
    rw [map_sub, ← push_boundary, ← push_boundary, hw, hb, h, sub_self]
  have hzB : boundary ℤ k (push ℤ Ψ (k + 1) w - push ℤ vE (k + 1) b) ∈
      supportedIn ℤ (Ψ '' B)ᶜ k := by
    rw [hz]
    exact zero_mem _
  have h0 := (setClass_eq_zero_iff (Ψ '' B)ᶜ _ hzB).1 (h₁.elim _ _)
  have hle : supportedIn ℤ (Ψ '' B)ᶜ (k + 1) ≤ supportedIn ℤ (Ψ '' K)ᶜ (k + 1) :=
    supportedComplex_mono (compl_subset_compl.2 (image_mono hKB)) (k + 1)
  have hβ : setClass (Kᶜ : Set X) w hwz = 0 := by
    refine (hq (k + 1)).injective ?_
    obtain ⟨hz', e⟩ := relativeMap_setClass (Kᶜ : Set X) (Ψ '' K)ᶜ Ψ hm w hwz
    rw [e, map_zero, setClass_eq_zero_iff]
    have h1 := sup_le_sup_left hle _ h0
    have h2 := Submodule.add_mem _ h1 (Submodule.mem_sup_right (hsuppE (k + 1) b))
    rwa [sub_add_cancel] at h2
  obtain ⟨_, ⟨t, rfl⟩, s, hs, hts⟩ := Submodule.mem_sup.1 ((setClass_eq_zero_iff _ _ hwz).1 hβ)
  have hs' : s ∈ (supportedIn ℤ (univ : Set (Kᶜ : Set X)) (k + 1)).map (push ℤ vK (k + 1)) := by
    rw [map_supportedIn ℤ vK IsInducing.subtypeVal, image_univ]
    have e : range vK = (Kᶜ : Set X) := Subtype.range_val
    rw [e]
    exact hs
  obtain ⟨s', -, rfl⟩ := hs'
  have hcs : boundary ℤ k s' = c := by
    refine push_injective vK Subtype.val_injective k ?_
    rw [push_boundary, ← hw, ← hts, map_add]
    have h := (singularComplex ℤ X).d_sq k t
    change boundary ℤ k (boundary ℤ (k + 1) t) = 0 at h
    rw [h, zero_add]
  exact (OAI.Topology.SingularHomology.Complex.cycleClass_eq_zero_iff _ _).2 ⟨s', hcs⟩

end Chains

end Novikov.WallSurgery.Odd
