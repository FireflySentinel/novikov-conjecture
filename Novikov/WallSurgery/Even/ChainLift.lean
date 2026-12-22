module

public import Novikov.LefschetzDuality.Cap
public import Novikov.WallSurgery.Even.Defs

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Even

open _root_.Set Filter Function
open scoped _root_.Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality

universe u

variable {π : Type} [Group π] {E M : Type u} [TopologicalSpace E] [TopologicalSpace M]
  [MulAction π E] [ContinuousConstSMul π E] {p : C(E, M)}

def chainLift (hp : IsQuotientCoveringMap p π) (k : ℕ) : Chains ℤ M k →ₗ[ℤ] Chains ℤ E k :=
  linearExtend fun σ => generator (exists_lift_simplex hp σ).choose

omit [ContinuousConstSMul π E] in
theorem push_chainLift (hp : IsQuotientCoveringMap p π) (k : ℕ) (c : Chains ℤ M k) :
    push ℤ p k (chainLift hp k c) = c := by
  refine DFunLike.congr_fun (show (push ℤ p k).comp (chainLift hp k) = LinearMap.id from
    hom_ext fun σ => ?_) c
  rw [LinearMap.comp_apply, chainLift, linearExtend_generator, push_generator,
    (exists_lift_simplex hp σ).choose_spec, LinearMap.id_apply]

omit [ContinuousConstSMul π E] in
theorem chainLift_supportedIn (hp : IsQuotientCoveringMap p π) {k : ℕ} {B : Set M}
    {r : Chains ℤ M k} (hr : r ∈ supportedIn ℤ B k) :
    chainLift hp k r ∈ supportedIn ℤ (p ⁻¹' B) k := by
  have h : supportedIn ℤ B k ≤ (supportedIn ℤ (p ⁻¹' B) k).comap (chainLift hp k) := by
    refine supported_le fun σ hσ => ?_
    change chainLift hp k (generator σ) ∈ supportedIn ℤ (p ⁻¹' B) k
    rw [chainLift, linearExtend_generator]
    refine Finsupp.single_mem_supported ℤ 1 fun t => ?_
    have e := DFunLike.congr_fun (exists_lift_simplex hp σ).choose_spec t
    change p ((exists_lift_simplex hp σ).choose t) ∈ B
    rw [ContinuousMap.comp_apply] at e
    rw [e]
    exact hσ t
  exact h hr

theorem sub_chainLift_push_mem (hp : IsQuotientCoveringMap p π) (k : ℕ) (w : Chains ℤ E k) :
    w - chainLift hp k (push ℤ p k w) ∈ twistRelations (E := E) (1 : π →* ℤˣ) k := by
  induction w using Chains.induction with
  | z =>
    rw [map_zero, map_zero, sub_zero]
    exact zero_mem _
  | add x y hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hx hy
  | unit τ r =>
    rw [map_smul, map_smul, ← smul_sub]
    refine Submodule.smul_mem _ r ?_
    rw [push_generator, chainLift, linearExtend_generator]
    obtain ⟨g, hg⟩ := comp_eq_iff_translate (τ := τ)
      (τ' := (exists_lift_simplex hp (p.comp τ)).choose) hp
      (exists_lift_simplex hp (p.comp τ)).choose_spec.symm
    refine Submodule.subset_span
      ⟨(g, generator (exists_lift_simplex hp (p.comp τ)).choose), ?_⟩
    change push ℤ (translate π g) k (generator _) - (((1 : π →* ℤˣ) g : ℤˣ) : ℤ) • generator _ = _
    rw [push_generator, ← hg, MonoidHom.one_apply, Units.val_one, one_smul]

theorem mem_twistRelations_of_push_eq_zero (hp : IsQuotientCoveringMap p π) {k : ℕ}
    {w : Chains ℤ E k} (h : push ℤ p k w = 0) :
    w ∈ twistRelations (E := E) (1 : π →* ℤˣ) k := by
  have h' := sub_chainLift_push_mem hp k w
  rwa [h, map_zero, sub_zero] at h'

theorem mem_supportedIn_sup_twistRelations (hp : IsQuotientCoveringMap p π) {k : ℕ} {B : Set M}
    {w : Chains ℤ E k} (h : push ℤ p k w ∈ supportedIn ℤ B k) :
    w ∈ supportedIn ℤ (p ⁻¹' B) k ⊔ twistRelations (E := E) (1 : π →* ℤˣ) k :=
  Submodule.mem_sup.2 ⟨_, chainLift_supportedIn hp h, _, sub_chainLift_push_mem hp k w,
    add_sub_cancel _ _⟩

theorem mem_range_sup_supportedIn_sup_twistRelations (hp : IsQuotientCoveringMap p π) {k : ℕ}
    {B : Set M} {w : Chains ℤ E k}
    (h : push ℤ p k w ∈ LinearMap.range (boundary ℤ k) ⊔ supportedIn ℤ B k) :
    w ∈ LinearMap.range (boundary ℤ k) ⊔ supportedIn ℤ (p ⁻¹' B) k ⊔
      twistRelations (E := E) (1 : π →* ℤˣ) k := by
  obtain ⟨_, ⟨b, rfl⟩, r, hr, e⟩ := Submodule.mem_sup.1 h
  refine Submodule.mem_sup.2 ⟨boundary ℤ k (chainLift hp (k + 1) b) + chainLift hp k r,
    Submodule.add_mem_sup ⟨_, rfl⟩ (chainLift_supportedIn hp hr),
    w - (boundary ℤ k (chainLift hp (k + 1) b) + chainLift hp k r), ?_, add_sub_cancel _ _⟩
  refine mem_twistRelations_of_push_eq_zero hp ?_
  rw [map_sub, map_add, push_boundary, push_chainLift, push_chainLift, e, sub_self]

omit [ContinuousConstSMul π E] in
theorem eq_one_of_smul_eq (hp : IsQuotientCoveringMap p π) {g : π} {x : E} (h : g • x = x) :
    g = 1 := by
  obtain ⟨U, hU, hdis⟩ := hp.disjoint x
  exact hdis g ⟨x, ⟨x, mem_of_mem_nhds hU, h⟩, mem_of_mem_nhds hU⟩

omit [ContinuousConstSMul π E] in
theorem finite_setOf_smul_eq [T1Space M] (hp : IsQuotientCoveringMap p π) {k : ℕ}
    (σ : SingularSimplex E k) (x : E) : {g : π | ∃ a, g • σ a = x}.Finite := by
  set K : Set E := range σ ∩ p ⁻¹' {p x} with hK
  have hKc : IsCompact K := (isCompact_range σ.continuous).inter_right
    (isClosed_singleton.preimage p.continuous)
  choose U hU hdis using fun e => hp.disjoint e
  obtain ⟨t, htK, hcover⟩ := hKc.elim_nhds_subcover U fun e _ => hU e
  have hKt : K ⊆ t := by
    intro f hf
    obtain ⟨e, het, hfe⟩ := mem_iUnion₂.1 (hcover hf)
    obtain ⟨g, hg⟩ : ∃ g : π, g • f = e := by
      have h : p e = p f := by rw [(htK e het).2, hf.2]
      exact hp.apply_eq_iff_mem_orbit.1 h
    have h1 : g⁻¹ = 1 := hdis e g⁻¹ ⟨f, ⟨e, mem_of_mem_nhds (hU e), by
      rw [← hg]; exact inv_smul_smul g f⟩, hfe⟩
    rw [inv_eq_one.1 h1, one_smul] at hg
    exact hg ▸ het
  have hfin : K.Finite := t.finite_toSet.subset hKt
  have hinj : Injective fun g : π => g⁻¹ • x := fun g h e => by
    have h1 : (h * g⁻¹) • x = x := by
      rw [mul_smul]
      rw [show g⁻¹ • x = h⁻¹ • x from e, smul_inv_smul]
    exact (mul_inv_eq_one.1 (eq_one_of_smul_eq hp h1)).symm
  refine (hfin.preimage hinj.injOn).subset ?_
  rintro g ⟨a, ha⟩
  have e : g⁻¹ • x = σ a := by rw [← ha, inv_smul_smul]
  change g⁻¹ • x ∈ K
  rw [e]
  refine ⟨mem_range_self a, ?_⟩
  change p (σ a) = p x
  exact hp.apply_eq_iff_mem_orbit.2 ⟨g⁻¹, e⟩

theorem finite_setOf_push_translate_notMem [T1Space M] (hp : IsQuotientCoveringMap p π) {k : ℕ}
    (y : Chains ℤ E k) (x : E) :
    {g : π | push ℤ (translate π g) k y ∉ supportedIn ℤ ({x}ᶜ : Set E) k}.Finite := by
  induction y using Chains.induction with
  | z => simp
  | add u v hu hv =>
    refine (hu.union hv).subset fun g hg => ?_
    by_contra h
    rw [mem_union, not_or] at h
    refine hg ?_
    rw [map_add]
    exact add_mem (not_not.1 h.1) (not_not.1 h.2)
  | unit σ r =>
    refine (finite_setOf_smul_eq hp σ x).subset fun g hg => ?_
    by_contra h
    refine hg ?_
    rw [map_smul, push_generator]
    refine Submodule.smul_mem _ r (Finsupp.single_mem_supported ℤ 1 fun a => ?_)
    exact fun e => h ⟨a, e⟩

theorem eventually_sum_translate_mem [T1Space M] (hp : IsQuotientCoveringMap p π) {k : ℕ}
    {t : Chains ℤ E k} (ht : t ∈ twistRelations (E := E) (1 : π →* ℤˣ) k) (x : E) :
    ∀ᶠ S : Finset π in atTop,
      ∑ g ∈ S, push ℤ (translate π g) k t ∈ supportedIn ℤ ({x}ᶜ : Set E) k := by
  classical
  refine Submodule.span_induction (p := fun t _ => ∀ᶠ S : Finset π in atTop,
    ∑ g ∈ S, push ℤ (translate π g) k t ∈ supportedIn ℤ ({x}ᶜ : Set E) k) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨⟨h, y⟩, rfl⟩
    have hF := finite_setOf_push_translate_notMem hp y x
    refine eventually_atTop.2 ⟨hF.toFinset ∪ hF.toFinset.image (· * h⁻¹), fun S hS => ?_⟩
    set Q := supportedIn ℤ ({x}ᶜ : Set E) k with hQ
    set u : π → Chains ℤ E k ⧸ Q := fun g => Q.mkQ (push ℤ (translate π g) k y) with hu
    have h0 : ∀ g ∉ hF.toFinset, u g = 0 := fun g hg => by
      rw [hF.mem_toFinset] at hg
      exact (Submodule.Quotient.mk_eq_zero Q).2 (not_not.1 hg)
    have h1 : ∑ g ∈ S, u g = ∑ g ∈ hF.toFinset, u g :=
      (Finset.sum_subset (Finset.union_subset_left hS) fun g _ hg => h0 g hg).symm
    have h2 : ∑ g ∈ S, u (g * h) = ∑ g ∈ hF.toFinset, u g := by
      have e : ∑ g ∈ S.map (Equiv.mulRight h).toEmbedding, u g = ∑ g ∈ S, u (g * h) :=
        Finset.sum_map _ _ _
      rw [← e]
      refine (Finset.sum_subset (fun g hg => ?_) fun g _ hg => h0 g hg).symm
      refine Finset.mem_map.2 ⟨g * h⁻¹, ?_, inv_mul_cancel_right g h⟩
      exact Finset.union_subset_right hS (Finset.mem_image_of_mem _ hg)
    refine (Submodule.Quotient.mk_eq_zero Q).1 ?_
    change Q.mkQ (∑ g ∈ S, push ℤ (translate π g) k
      (push ℤ (translate π h) k y - (((1 : π →* ℤˣ) h : ℤˣ) : ℤ) • y)) = 0
    have e : ∀ g : π, push ℤ (translate π g) k
        (push ℤ (translate π h) k y - (((1 : π →* ℤˣ) h : ℤˣ) : ℤ) • y) =
        push ℤ (translate π (g * h)) k y - push ℤ (translate π g) k y := fun g => by
      rw [MonoidHom.one_apply, Units.val_one, one_smul, map_sub, push_translate_push]
    rw [Finset.sum_congr rfl fun g _ => e g, Finset.sum_sub_distrib, map_sub, map_sum, map_sum]
    exact sub_eq_zero.2 (h2.trans h1.symm)
  · exact Eventually.of_forall fun S => by
      simp only [map_zero, Finset.sum_const_zero]
      exact zero_mem _
  · intro a b _ _ ha hb
    filter_upwards [ha, hb] with S h1 h2
    simp only [map_add, Finset.sum_add_distrib]
    exact add_mem h1 h2
  · intro r a _ ha
    filter_upwards [ha] with S h1
    simp only [map_smul, ← Finset.smul_sum]
    exact Submodule.smul_mem _ r h1

theorem eventually_sum_sub_mem [T1Space M] (hp : IsQuotientCoveringMap p π) {n : ℕ}
    (c : Chains ℤ E (n + 1)) (σ : SingularSimplex E (n + 1)) (x : E) (s : ℤ)
    (hfib : ∀ a, p (σ a) = p x → σ a = x)
    (h : push ℤ p (n + 1) c - s • generator (p.comp σ) ∈
      LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ ({p x}ᶜ : Set M) (n + 1)) :
    ∀ᶠ S : Finset π in atTop,
      ∑ g ∈ S, (((1 : π →* ℤˣ) g : ℤˣ) : ℤ) • push ℤ (translate π g) (n + 1) c -
          s • generator σ ∈
        LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ ({x}ᶜ : Set E) (n + 1) := by
  classical
  obtain ⟨_, ⟨b, rfl⟩, r, hr, e⟩ := Submodule.mem_sup.1 h
  set B := chainLift hp (n + 2) b with hB
  set R := chainLift hp (n + 1) r with hR
  set w := c - s • generator σ - boundary ℤ (n + 1) B - R with hw
  have hwt : w ∈ twistRelations (E := E) (1 : π →* ℤˣ) (n + 1) := by
    refine mem_twistRelations_of_push_eq_zero hp ?_
    rw [hw, map_sub, map_sub, map_sub, map_smul, push_generator, push_boundary, hB, hR,
      push_chainLift, push_chainLift, ← e]
    abel
  have hc : c = s • generator σ + boundary ℤ (n + 1) B + R + w := by
    rw [hw]
    abel
  filter_upwards [eventually_sum_translate_mem hp hwt x, eventually_ge_atTop {1}] with S hS h1
  have h1S : (1 : π) ∈ S := h1 (Finset.mem_singleton_self 1)
  have hsum : ∑ g ∈ S, (((1 : π →* ℤˣ) g : ℤˣ) : ℤ) • push ℤ (translate π g) (n + 1) c -
        s • generator σ =
      boundary ℤ (n + 1) (∑ g ∈ S, push ℤ (translate π g) (n + 2) B) +
        (s • (∑ g ∈ S, generator ((translate π g : C(E, E)).comp σ) - generator σ) +
          ∑ g ∈ S, push ℤ (translate π g) (n + 1) R +
          ∑ g ∈ S, push ℤ (translate π g) (n + 1) w) := by
    have e1 : ∀ g : π, (((1 : π →* ℤˣ) g : ℤˣ) : ℤ) • push ℤ (translate π g) (n + 1) c =
        s • generator ((translate π g : C(E, E)).comp σ) +
          boundary ℤ (n + 1) (push ℤ (translate π g) (n + 2) B) +
          push ℤ (translate π g) (n + 1) R + push ℤ (translate π g) (n + 1) w := fun g => by
      rw [MonoidHom.one_apply, Units.val_one, one_smul]
      conv_lhs => rw [hc]
      rw [map_add, map_add, map_add, map_smul, push_generator, push_boundary]
    rw [Finset.sum_congr rfl fun g _ => e1 g, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum, smul_sub]
    abel
  rw [hsum]
  refine Submodule.add_mem_sup ⟨_, rfl⟩ (add_mem (add_mem ?_ ?_) hS)
  · refine Submodule.smul_mem _ s ?_
    have e0 : (translate π (1 : π) : C(E, E)).comp σ = σ :=
      ContinuousMap.ext fun a => one_smul π (σ a)
    rw [← Finset.sum_erase_add S _ h1S, e0, add_sub_cancel_right]
    refine sum_mem fun g hg => Finsupp.single_mem_supported ℤ 1 fun a => ?_
    intro hga
    change g • σ a = x at hga
    have hpa : p (σ a) = p x := by
      rw [← hga]
      exact hp.apply_eq_iff_mem_orbit.2 ⟨g⁻¹, inv_smul_smul g (σ a)⟩
    rw [hfib a hpa] at hga
    exact (Finset.mem_erase.1 hg).1 (eq_one_of_smul_eq hp hga)
  · refine sum_mem fun g _ => ?_
    refine push_supportedIn ℤ (translate π g : C(E, E)) (A := p ⁻¹' ({p x}ᶜ : Set M)) ?_ _
      (chainLift_supportedIn hp hr)
    intro y hy hgy
    change g • y = x at hgy
    refine hy ?_
    change p y = p x
    rw [← hgy]
    exact hp.apply_eq_iff_mem_orbit.2 ⟨g⁻¹, inv_smul_smul g y⟩

end Novikov.WallSurgery.Even
