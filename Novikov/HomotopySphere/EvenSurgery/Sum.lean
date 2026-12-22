module

public import Novikov.HomotopySphere.BoundarySum
public import Novikov.HomotopySphere.EvenSurgery.Spheres
public import Novikov.HomotopySphere.EvenSurgery.FundamentalChain
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.ChartedSpace

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (CompactManifold BoundaryParametrization)
open OddSurgery (IsConnectedBelow)
open LefschetzDuality (compactCocycles compactClass capAt intCast coboundary frontFace backFace)

universe u

variable {n k : ℕ}

theorem exists_sum_equiv (hk : 3 ≤ k) (h : k + k = n + 1) {M₁ M₂ M : OrientedHomotopySphere.{u} n}
    (F₁ : Filling k M₁) (F₂ : Filling k M₂) (F : Filling k M)
    (ι₁ : C(F₁.total, F.total)) (ι₂ : C(F₂.total, F.total)) (E : Set F.total)
    [PathConnectedSpace E]
    (hzE : F.chain - push ℤ ι₁ (n + 1) F₁.chain - push ℤ ι₂ (n + 1) F₂.chain ∈
      supportedIn ℤ E (n + 1))
    (hβE : range F.boundary.toFun ⊆ E) (h₁E : range (ι₁ ∘ F₁.boundary.toFun) ⊆ E)
    (h₂E : range (ι₂ ∘ F₂.boundary.toFun) ⊆ E)
    (hE : ∀ i, 0 < i → i < n → Subsingleton (Homology ℤ E i))
    (hg : Bijective ((Homology.map ℤ ι₁ k).coprod (Homology.map ℤ ι₂ k)))
    (U₁ : TopologicalSpace.Opens F₁.total)
    (hU₁ : (U₁ : Set F₁.total) = (manifoldModel (n + 1)).interior F₁.total)
    (hι₁ : SmoothCobordism.IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1))
      fun x : U₁ => ι₁ x.1)
    (U₂ : TopologicalSpace.Opens F₂.total)
    (hU₂ : (U₂ : Set F₂.total) = (manifoldModel (n + 1)).interior F₂.total)
    (hι₂ : SmoothCobordism.IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1))
      fun x : U₂ => ι₂ x.1) :
    ∃ e : F.homology ≃ₗ[ℤ] F₁.homology × F₂.homology,
      (∀ a b, F.form a b = sumForm F₁.form F₂.form (e a) (e b)) ∧
        (∀ (a : F₁.homology) (f : C(SmoothCobordism.HandleSphere (k + 1), F₁.total)),
          F₁.IsEmbeddedSphere f → F₁.Carries f a →
          ∃ g : C(SmoothCobordism.HandleSphere (k + 1), F.total), F.IsEmbeddedSphere g ∧
            F.Carries g (e.symm (a, 0)) ∧ (F.Extends g → F₁.Extends f)) ∧
        ∀ (b : F₂.homology) (f : C(SmoothCobordism.HandleSphere (k + 1), F₂.total)),
          F₂.IsEmbeddedSphere f → F₂.Carries f b →
          ∃ g : C(SmoothCobordism.HandleSphere (k + 1), F.total), F.IsEmbeddedSphere g ∧
            F.Carries g (e.symm (0, b)) ∧ (F.Extends g → F₂.Extends f) := by
  let g : F₁.homology × F₂.homology →ₗ[ℤ] F.homology :=
    (Homology.map ℤ ι₁ k).coprod (Homology.map ℤ ι₂ k)
  let e : F.homology ≃ₗ[ℤ] F₁.homology × F₂.homology := (LinearEquiv.ofBijective g hg).symm
  have ge : ∀ c, g (e c) = c := fun c => (LinearEquiv.ofBijective g hg).apply_symm_apply c
  have eg : ∀ c, e (g c) = c := fun c => (LinearEquiv.ofBijective g hg).symm_apply_apply c
  have push_boundary_supported {N₀ : OrientedHomotopySphere.{u} n} (F₀ : Filling k N₀)
      (ι : C(F₀.total, F.total)) (hι : range (ι ∘ F₀.boundary.toFun) ⊆ E) (a : Chains ℤ F₀.total k)
      (ha : a ∈ supportedIn ℤ (range F₀.boundaryMap) k) : push ℤ ι k a ∈ supportedIn ℤ E k := by
    refine push_supportedIn ℤ ι (A := range F₀.boundaryMap) (fun y hy => ?_) k ha
    obtain ⟨x, rfl⟩ := hy
    exact hι ⟨x, rfl⟩
  have key : ∀ w : (singularComplex ℤ F.total).cycles k,
      ∃ (φ : compactCocycles ℤ (∅ : Set F.total) k)
        (φ₁ : compactCocycles ℤ (∅ : Set F₁.total) k)
        (φ₂ : compactCocycles ℤ (∅ : Set F₂.total) k)
        (u₁ : (singularComplex ℤ F₁.total).cycles k)
        (u₂ : (singularComplex ℤ F₂.total).cycles k),
        F.Related h w φ ∧ φ₁.1 = φ.1.comp (push ℤ ι₁ k) ∧ φ₂.1 = φ.1.comp (push ℤ ι₂ k) ∧
          F₁.Related h u₁ φ₁ ∧ F₂.Related h u₂ φ₂ ∧
          (singularComplex ℤ F.total).cycleClass w.1 w.2 =
            g ((singularComplex ℤ F₁.total).cycleClass u₁.1 u₁.2,
              (singularComplex ℤ F₂.total).cycleClass u₂.1 u₂.2) := by
    intro w
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    subst hj
    obtain ⟨ψ, hψ⟩ := F.exists_related hk h w
    obtain ⟨φ, hclass, hvan⟩ := F.exists_vanishing_representative j E
      EvenSurgery.projective_homology_zero (fun i h0 hi => hE i h0 (by omega)) ψ
    have hr : F.Related h w φ := F.related_of_compactClass_eq h hclass hψ
    have hcoc : coboundary ℤ (j + 1) φ.1 = 0 := LinearMap.mem_ker.1 φ.2.2
    have pull {X : Type u} [TopologicalSpace X] [CompactSpace X] (ι : C(X, F.total)) :
        φ.1.comp (push ℤ ι (j + 1)) ∈ compactCocycles ℤ (∅ : Set X) (j + 1) := by
      refine ⟨by rw [compactCochains_empty]; exact Submodule.mem_top, LinearMap.mem_ker.2 ?_⟩
      refine LinearMap.ext fun c => ?_
      change φ.1 (push ℤ ι (j + 1) (Chains.boundary ℤ (j + 1) c)) = 0
      rw [push_boundary]
      exact LinearMap.congr_fun hcoc (push ℤ ι (j + 2) c)
    let φ₁ : compactCocycles ℤ (∅ : Set F₁.total) (j + 1) := ⟨_, pull ι₁⟩
    let φ₂ : compactCocycles ℤ (∅ : Set F₂.total) (j + 1) := ⟨_, pull ι₂⟩
    obtain ⟨u₁, h₁⟩ := F₁.exists_cycle_related hk h φ₁
    obtain ⟨u₂, h₂⟩ := F₂.exists_cycle_related hk h φ₂
    refine ⟨φ, φ₁, φ₂, u₁, u₂, hr, rfl, rfl, h₁, h₂, ?_⟩
    have cast {X : Type u} [TopologicalSpace X] (m : ℕ) (c : Chains ℤ X m) :
        intCast ℤ m c = c := Finsupp.ext fun _ => rfl
    obtain ⟨hx, hc, he⟩ := hr
    obtain ⟨b, hb⟩ := exists_boundary_of_relative_cycleClass_eq (range F.boundaryMap) j _ _ hx hc he
    obtain ⟨hx₁, hc₁, he₁⟩ := h₁
    obtain ⟨b₁, hb₁⟩ := exists_boundary_of_relative_cycleClass_eq (range F₁.boundaryMap) j _ _
      hx₁ hc₁ he₁
    obtain ⟨hx₂, hc₂, he₂⟩ := h₂
    obtain ⟨b₂, hb₂⟩ := exists_boundary_of_relative_cycleClass_eq (range F₂.boundaryMap) j _ _
      hx₂ hc₂ he₂
    rw [cast] at hb hb₁ hb₂
    have hcap : capAt ℤ (j + 1) (j + 1) (n + 1) h φ.1 F.chain =
        push ℤ ι₁ (j + 1) (capAt ℤ (j + 1) (j + 1) (n + 1) h φ₁.1 F₁.chain) +
          push ℤ ι₂ (j + 1) (capAt ℤ (j + 1) (j + 1) (n + 1) h φ₂.1 F₂.chain) := by
      have h0 := cap_eq_zero E (j + 1) (j + 1) (n + 1) h φ.1 hvan _ hzE
      rw [map_sub, map_sub, cap_push, cap_push, sub_sub, sub_eq_zero] at h0
      exact h0
    let wc : Chains ℤ F.total (j + 1) := w.1
    let a₁ : Chains ℤ F₁.total (j + 1) := u₁.1
    let a₂ : Chains ℤ F₂.total (j + 1) := u₂.1
    let v : Chains ℤ F.total (j + 1) :=
      wc - push ℤ ι₁ (j + 1) a₁ - push ℤ ι₂ (j + 1) a₂
    let c : Chains ℤ F.total (j + 2) := b - push ℤ ι₁ (j + 2) b₁ - push ℤ ι₂ (j + 2) b₂
    have hE' : v - Chains.boundary ℤ (j + 1) c ∈ supportedIn ℤ E (j + 1) := by
      have hb' : wc - capAt ℤ (j + 1) (j + 1) (n + 1) h φ.1 F.chain - Chains.boundary ℤ (j + 1) b ∈
          supportedIn ℤ E (j + 1) := supportedComplex_mono hβE (j + 1) hb
      have h1' := push_boundary_supported F₁ ι₁ h₁E _ hb₁
      have h2' := push_boundary_supported F₂ ι₂ h₂E _ hb₂
      have e : v - Chains.boundary ℤ (j + 1) c =
          (wc - capAt ℤ (j + 1) (j + 1) (n + 1) h φ.1 F.chain - Chains.boundary ℤ (j + 1) b) -
          push ℤ ι₁ (j + 1) (a₁ - capAt ℤ (j + 1) (j + 1) (n + 1) h φ₁.1 F₁.chain -
            Chains.boundary ℤ (j + 1) b₁) -
          push ℤ ι₂ (j + 1) (a₂ - capAt ℤ (j + 1) (j + 1) (n + 1) h φ₂.1 F₂.chain -
            Chains.boundary ℤ (j + 1) b₂) := by
        simp only [v, c, map_sub, push_boundary, hcap]
        abel
      rw [e]
      exact sub_mem (sub_mem hb' h1') h2'
    have vcycle : Chains.boundary ℤ j v = 0 := by
      have w0 : Chains.boundary ℤ j wc = 0 := ((singularComplex ℤ F.total).mem_cycles_succ j _).1 w.2
      have u10 : Chains.boundary ℤ j a₁ = 0 :=
        ((singularComplex ℤ F₁.total).mem_cycles_succ j _).1 u₁.2
      have u20 : Chains.boundary ℤ j a₂ = 0 :=
        ((singularComplex ℤ F₂.total).mem_cycles_succ j _).1 u₂.2
      change Chains.boundary ℤ j
        (wc - push ℤ ι₁ (j + 1) a₁ - push ℤ ι₂ (j + 1) a₂) = 0
      rw [map_sub, map_sub, ← push_boundary, ← push_boundary, w0, u10, u20, map_zero, map_zero,
        sub_zero, sub_zero]
    have vbound : ∃ d : Chains ℤ F.total (j + 2), Chains.boundary ℤ (j + 1) d = v := by
      rw [← range_push_inclusion] at hE'
      obtain ⟨a, ha⟩ := hE'
      have acycle : Chains.boundary ℤ j a = 0 := by
        apply injective_push ℤ (Chains.inclusion E) Subtype.val_injective j
        rw [map_zero, push_boundary, ha, map_sub, vcycle, zero_sub, neg_eq_zero]
        exact (singularComplex ℤ F.total).d_sq j c
      have h0 : (singularComplex ℤ E).cycleClass a
          (((singularComplex ℤ E).mem_cycles_succ j a).2 acycle) = 0 :=
        (hE (j + 1) j.succ_pos (by omega)).elim _ _
      obtain ⟨d, hd⟩ := (Submodule.Quotient.mk_eq_zero
        ((singularComplex ℤ E).boundariesInCycles (j + 1))).1 h0
      let d' : Chains ℤ E (j + 2) := d
      have hd' : Chains.boundary ℤ (j + 1) d' = a := hd
      refine ⟨push ℤ (Chains.inclusion E) (j + 2) d' + c, ?_⟩
      rw [map_add, ← push_boundary, hd', ha, sub_add_cancel]
    obtain ⟨d, hd⟩ := vbound
    have hw : wc - (push ℤ ι₁ (j + 1) a₁ + push ℤ ι₂ (j + 1) a₂) ∈
        (singularComplex ℤ F.total).boundaries (j + 1) := ⟨d, by
      change Chains.boundary ℤ (j + 1) d = _
      rw [hd, ← sub_sub]⟩
    have hmem₁ := (inducedMap ℤ ι₁).maps_cycles u₁.2
    have hmem₂ := (inducedMap ℤ ι₂).maps_cycles u₂.2
    exact ((singularComplex ℤ F.total).cycleClass_eq_iff w.2 (add_mem hmem₁ hmem₂)).2 hw
  refine ⟨e, fun a b => ?_, fun a f hf hfa => ?_, fun b f hf hfb => ?_⟩
  · have ge : g (e b) = b := ge b
    obtain ⟨w, hw, rfl⟩ := (singularComplex ℤ F.total).exists_representative k a
    obtain ⟨φ, φ₁, φ₂, u₁, u₂, hr, e₁, e₂, h₁, h₂, hcl⟩ := key ⟨w, hw⟩
    have ha : e ((singularComplex ℤ F.total).cycleClass w hw) =
        ((singularComplex ℤ F₁.total).cycleClass u₁.1 u₁.2,
          (singularComplex ℤ F₂.total).cycleClass u₂.1 u₂.2) := by
      refine (congrArg e hcl).trans ?_
      exact eg _
    rw [ha, sumForm_apply]
    obtain ⟨y₁, hy₁, q₁⟩ := (singularComplex ℤ F₁.total).exists_representative k (e b).1
    obtain ⟨y₂, hy₂, q₂⟩ := (singularComplex ℤ F₂.total).exists_representative k (e b).2
    have hb : b = (singularComplex ℤ F.total).cycleClass (push ℤ ι₁ k y₁ + push ℤ ι₂ k y₂)
        (add_mem ((inducedMap ℤ ι₁).maps_cycles hy₁) ((inducedMap ℤ ι₂).maps_cycles hy₂)) := by
      refine ge.symm.trans ?_
      change Homology.map ℤ ι₁ k (e b).1 + Homology.map ℤ ι₂ k (e b).2 = _
      rw [← q₁, ← q₂]
      rfl
    have f₁ := F₁.form_of_related hk h h₁ ⟨y₁, hy₁⟩
    have f₂ := F₂.form_of_related hk h h₂ ⟨y₂, hy₂⟩
    have f := F.form_of_related hk h hr
      ⟨push ℤ ι₁ k y₁ + push ℤ ι₂ k y₂,
        add_mem ((inducedMap ℤ ι₁).maps_cycles hy₁) ((inducedMap ℤ ι₂).maps_cycles hy₂)⟩
    rw [← q₁, ← q₂, f₁, f₂, e₁, e₂]
    refine (congrArg (F.form ((singularComplex ℤ F.total).cycleClass w hw)) hb).trans (f.trans ?_)
    exact map_add φ.1 _ _
  · have e₁ : e.symm (a, 0) = Homology.map ℤ ι₁ k a := by
      change Homology.map ℤ ι₁ k a + Homology.map ℤ ι₂ k 0 = _
      rw [map_zero, add_zero]
    rw [e₁]
    exact ⟨ι₁.comp f, F.isEmbeddedSphere_comp_openEmbedding U₁ hU₁ ι₁ hι₁ a f hf hfa⟩
  · have e₂ : e.symm (0, b) = Homology.map ℤ ι₂ k b := by
      change Homology.map ℤ ι₁ k 0 + Homology.map ℤ ι₂ k b = _
      rw [map_zero, zero_add]
    rw [e₂]
    exact ⟨ι₂.comp f, F.isEmbeddedSphere_comp_openEmbedding U₂ hU₂ ι₂ hι₂ b f hf hfb⟩

theorem exists_filling_sum (hk : 3 ≤ k) (h : k + k = n + 1) (hn : 5 ≤ n)
    {M₁ M₂ : OrientedHomotopySphere.{u} n} (F₁ : Filling k M₁) (F₂ : Filling k M₂) :
    letI := thetaAddCommGroup.{u} n hn
    ∃ M : OrientedHomotopySphere.{u} n, Theta.mk M = Theta.mk M₁ + Theta.mk M₂ ∧
      ∃ (F : Filling k M) (e : F.homology ≃ₗ[ℤ] F₁.homology × F₂.homology),
        (∀ a b, F.form a b = sumForm F₁.form F₂.form (e a) (e b)) ∧
          (∀ (a : F₁.homology) (f : C(SmoothCobordism.HandleSphere (k + 1), F₁.total)),
            F₁.IsEmbeddedSphere f → F₁.Carries f a →
            ∃ g : C(SmoothCobordism.HandleSphere (k + 1), F.total), F.IsEmbeddedSphere g ∧
              F.Carries g (e.symm (a, 0)) ∧ (F.Extends g → F₁.Extends f)) ∧
          ∀ (b : F₂.homology) (f : C(SmoothCobordism.HandleSphere (k + 1), F₂.total)),
            F₂.IsEmbeddedSphere f → F₂.Carries f b →
            ∃ g : C(SmoothCobordism.HandleSphere (k + 1), F.total), F.IsEmbeddedSphere g ∧
              F.Carries g (e.symm (0, b)) ∧ (F.Extends g → F₂.Extends f) := by
  let := thetaAddCommGroup.{u} n hn
  have := F₁.isConnectedBelow.1
  have := F₂.isConnectedBelow.1
  obtain ⟨M, V, β, ι₁, ι₂, hsum, hpar, hconn, hsc, hg,
      ⟨E, hEpc, hβE, h₁E, h₂E, hE, hchain⟩, ⟨U₁, hU₁, hι₁⟩, ⟨U₂, hU₂, hι₂⟩⟩ :=
    exists_boundaryConnectedSum hn F₁.total F₂.total F₁.boundary F₂.boundary
      F₁.isParallelizable F₂.isParallelizable
  have hΘ : Theta.mk M = Theta.mk M₁ + Theta.mk M₂ :=
    (exists_addCommGroup_theta.{u} n hn).choose_spec _ _ _ hsum
  have : PathConnectedSpace V := pathConnectedSpace_of_connected (n + 1) V
  have s₁ : SimplyConnectedSpace F₁.total :=
    simplyConnectedSpace_of_subsingleton_pi (F₁.isConnectedBelow.2 1 one_pos (by omega))
  have s₂ : SimplyConnectedSpace F₂.total :=
    simplyConnectedSpace_of_subsingleton_pi (F₂.isConnectedBelow.2 1 one_pos (by omega))
  have : SimplyConnectedSpace V := hsc s₁ s₂
  have hH (i : ℕ) (h0 : 0 < i) (hi : i < k) : Subsingleton (Homology ℤ V i) := by
    have := F₁.subsingleton_homology h0 hi
    have := F₂.subsingleton_homology h0 hi
    exact (hg i h0).surjective.subsingleton
  have hcb : IsConnectedBelow k V := by
    refine ⟨inferInstance, fun i h0 hi x => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact subsingleton_homotopyGroup_of_homology k hH m hi x
  obtain ⟨z₀, hz₀⟩ := exists_isFundamentalChain (by omega) h M V β hH
  obtain ⟨z, hz, hzE⟩ := hchain z₀ F₁.chain F₂.chain hz₀ F₁.isFundamentalChain
    F₂.isFundamentalChain
  let F : Filling k M := ⟨V, β, hpar, hcb, z, hz⟩
  exact ⟨M, hΘ, F, exists_sum_equiv hk h F₁ F₂ F ι₁ ι₂ E hzE hβE h₁E h₂E hE
    (hg k (by omega)) U₁ hU₁ hι₁ U₂ hU₂ hι₂⟩

end Novikov.HomotopySphere.EvenSurgery
