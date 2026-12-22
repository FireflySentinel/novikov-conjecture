module

public import Novikov.WallSurgery.Odd.Reversal
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Even (sphereClass)

namespace Novikov.WallSurgery.Odd

universe w

variable {k : ℕ}

private theorem push_eq_of_eqOn {S : Type*} {Z : Type*} [TopologicalSpace S] [TopologicalSpace Z]
    (g h : C(S, Z)) {A : Set S} (hgh : EqOn g h A) {n : ℕ} {x : Chains ℤ S n}
    (hx : x ∈ supportedIn ℤ A n) : push ℤ g n x = push ℤ h n x := by
  have hle : supported ℤ (simplicesIn A n) ≤ LinearMap.eqLocus (push ℤ g n) (push ℤ h n) :=
    supported_le fun c hc => by
      change push ℤ g n (generator c) = push ℤ h n (generator c)
      rw [push_generator, push_generator]
      exact congrArg generator (ContinuousMap.ext fun s => hgh (hc s))
  exact hle hx

private theorem push_push {S : Type*} {T : Type*} {Z : Type*} [TopologicalSpace S]
    [TopologicalSpace T] [TopologicalSpace Z] (g : C(S, T)) (h : C(T, Z)) {n : ℕ}
    (x : Chains ℤ S n) : push ℤ h n (push ℤ g n x) = push ℤ (h.comp g) n x :=
  (congrArg (fun F => F.f n x) (inducedMap_comp ℤ g h)).symm

private theorem push_sub_push {S : Type*} {T : Type*} {Y : Type*} {Z : Type*} [TopologicalSpace S]
    [TopologicalSpace T] [TopologicalSpace Y] [TopologicalSpace Z] {B : Set S} (i : C(T, S))
    (g₁ g₂ : C(T, Y)) (l : C(Y, Z)) (l₁ l₂ : C(S, Z)) (hl : EqOn l₁ l₂ Bᶜ)
    (e₁ : l.comp g₁ = l₁.comp i) (e₂ : l.comp g₂ = l₂.comp i) {n : ℕ} (a : Chains ℤ T n)
    (b : Chains ℤ S n) (hb : b ∈ supportedIn ℤ Bᶜ n) :
    push ℤ l n (push ℤ g₁ n a - push ℤ g₂ n a) =
      push ℤ l₁ n (push ℤ i n a + b) - push ℤ l₂ n (push ℤ i n a + b) := by
  rw [map_sub, push_push, push_push, e₁, e₂, ← push_push, ← push_push, map_add, map_add,
    push_eq_of_eqOn l₁ l₂ hl hb, add_sub_add_right_eq_sub]

private theorem exists_small_cycle {S : Type*} [TopologicalSpace S] {U V : Set S}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {m : ℕ} (x : Chains ℤ S (m + 1))
    (hx : boundary ℤ m x = 0) :
    ∃ a ∈ supportedIn ℤ U (m + 1), ∃ b ∈ supportedIn ℤ V (m + 1),
      ∃ t : Chains ℤ S (m + 1 + 1), a + b + boundary ℤ (m + 1) t = x := by
  have htop : x ∈ Excision.unionChains ℤ U V (m + 1) := by
    change x ∈ supportedIn ℤ (U ∪ V) (m + 1)
    rw [hUV]
    exact mem_supportedIn_univ x
  have hproj : (Excision.smallComplex ℤ U V).projection.f (m + 1) x ∈
      (Excision.smallComplex ℤ U V).quotientComplex.cycles (m + 1) :=
    (Subcomplex.projection_mem_cycles _).2
      (show boundary ℤ m x ∈ Excision.smallChains ℤ U V m by rw [hx]; exact zero_mem _)
  obtain ⟨t, -, ht⟩ := Excision.exists_small_representative hU hV x htop hproj
  rw [Excision.smallChains_eq_sup] at ht
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 ht
  exact ⟨a, ha, b, hb, t, (congrArg (· + boundary ℤ (m + 1) t) hab).trans (sub_add_cancel _ _)⟩

private theorem cycleClass_eq_sub (A : Complex ℤ) {n : ℕ} {d u v : A.M n} (hd : d ∈ A.cycles n)
    (hu : u ∈ A.cycles n) (hv : v ∈ A.cycles n) (h : d = u - v) :
    A.cycleClass d hd = A.cycleClass u hu - A.cycleClass v hv := by
  subst h
  exact map_sub (A.quotientMap n) ⟨u, hu⟩ ⟨v, hv⟩

theorem sphereImage_sub_sphereImage (hk : 1 ≤ k) {X : Type w} [TopologicalSpace X]
    (f₁ f₂ : C(HandleSphere (k + 1), X)) (W : Set X) (B B' : Set (HandleSphere (k + 1)))
    (hB : IsClosed B) (hB' : IsOpen B') (hBB : B ⊆ B') (heq : ∀ a ∉ B, f₁ a = f₂ a)
    (h1 : MapsTo f₁ B' W) (h2 : MapsTo f₂ B' W) (ρ : C(W, HandleSphere (k + 1)))
    (q₁ q₂ : C(HandleSphere (k + 1), HandleSphere (k + 1))) (hq : ∀ a ∉ B, q₁ a = q₂ a)
    (hq1 : ∀ a (ha : a ∈ B'), q₁ a = ρ ⟨f₁ a, h1 ha⟩)
    (hq2 : ∀ a (ha : a ∈ B'), q₂ a = ρ ⟨f₂ a, h2 ha⟩) (hρ : Bijective (Homology.map ℤ ρ k))
    (y : Homology ℤ W k)
    (hy : Homology.map ℤ ρ k y = (sphereImage q₁ : Homology ℤ (HandleSphere (k + 1)) k) -
      sphereImage q₂)
    (j : C(W, X)) (hj : ∀ x, j x = x.1) :
    (sphereImage f₁ : Homology ℤ X k) - sphereImage f₂ = Homology.map ℤ j k y := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨x, hx, hc⟩ : ∃ (x : Chains ℤ (HandleSphere (m + 1 + 1)) (m + 1))
      (hx : x ∈ (singularComplex ℤ (HandleSphere (m + 1 + 1))).cycles (m + 1)),
      (singularComplex ℤ (HandleSphere (m + 1 + 1))).cycleClass x hx = sphereClass (m + 1) :=
    (singularComplex ℤ (HandleSphere (m + 1 + 1))).exists_representative (m + 1)
      (sphereClass (m + 1))
  have hU : B' ∪ Bᶜ = univ :=
    eq_univ_of_forall fun a => (em (a ∈ B)).imp (fun h => hBB h) id
  obtain ⟨a, ha, b, hb, t, ht⟩ :=
    exists_small_cycle hB' hB.isOpen_compl hU x hx
  have hz : a + b ∈
      (singularComplex ℤ (HandleSphere (m + 1 + 1))).cycles (m + 1) := by
    change boundary ℤ m (a + b) = 0
    rw [eq_sub_of_add_eq ht, map_sub, show boundary ℤ m x = 0 from hx, zero_sub, neg_eq_zero]
    exact (singularComplex ℤ (HandleSphere (m + 1 + 1))).d_sq m t
  have hcls : sphereClass (m + 1) =
      (singularComplex ℤ (HandleSphere (m + 1 + 1))).cycleClass (a + b) hz :=
    hc.symm.trans (((singularComplex ℤ (HandleSphere (m + 1 + 1))).cycleClass_eq_iff hx hz).2
      ⟨t, eq_sub_of_add_eq' ht⟩)
  obtain ⟨a', rfl⟩ : a ∈ LinearMap.range (push ℤ (Chains.inclusion B') (m + 1)) := by
    rwa [range_push_inclusion]
  let g₁ : C(B', W) := ⟨fun s => ⟨f₁ s.1, h1 s.2⟩, by fun_prop⟩
  let g₂ : C(B', W) := ⟨fun s => ⟨f₂ s.1, h2 s.2⟩, by fun_prop⟩
  have hjw := push_sub_push (Chains.inclusion B') g₁ g₂ j f₁ f₂ heq
    (ContinuousMap.ext fun s => hj _) (ContinuousMap.ext fun s => hj _) a' b hb
  have hρw := push_sub_push (Chains.inclusion B') g₁ g₂ ρ q₁ q₂ hq
    (ContinuousMap.ext fun s => (hq1 s.1 s.2).symm)
    (ContinuousMap.ext fun s => (hq2 s.1 s.2).symm) a' b hb
  have hinj : Injective j := fun u v h => Subtype.ext (by rwa [hj, hj] at h)
  have hw : push ℤ g₁ (m + 1) a' - push ℤ g₂ (m + 1) a' ∈
      (singularComplex ℤ W).cycles (m + 1) := by
    refine injective_push ℤ j hinj m ?_
    change push ℤ j m (boundary ℤ m (push ℤ g₁ (m + 1) a' - push ℤ g₂ (m + 1) a')) =
      push ℤ j m 0
    have h₁ := (inducedMap ℤ f₁).maps_cycles hz
    have h₂ := (inducedMap ℤ f₂).maps_cycles hz
    rw [push_boundary, hjw, map_zero, map_sub]
    exact (congrArg₂ (· - ·) h₁ h₂).trans (sub_self 0)
  have hy' : y = (singularComplex ℤ W).cycleClass _ hw := by
    refine hρ.1 (hy.trans ?_)
    rw [sphereImage, sphereImage, hcls]
    exact (cycleClass_eq_sub _ ((inducedMap ℤ ρ).maps_cycles hw)
      ((inducedMap ℤ q₁).maps_cycles hz) ((inducedMap ℤ q₂).maps_cycles hz) hρw).symm
  rw [hy', sphereImage, sphereImage, hcls]
  exact (cycleClass_eq_sub _ ((inducedMap ℤ j).maps_cycles hw)
    ((inducedMap ℤ f₁).maps_cycles hz) ((inducedMap ℤ f₂).maps_cycles hz) hjw).symm

theorem sphereImage_comp_reflection (hk : 1 ≤ k) {Z : Type w} [TopologicalSpace Z]
    (v : EuclideanSpace ℝ (Fin (k + 1))) (hv : v ≠ 0) (g : C(HandleSphere (k + 1), Z))
    (σ : C(HandleSphere (k + 1), HandleSphere (k + 1)))
    (hσ : ∀ a, (σ a).1 = (ℝ ∙ v)ᗮ.reflection a.1) :
    (sphereImage (g.comp σ) : Homology ℤ Z k) = -sphereImage g := by
  let e : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single (Fin.last k) 1
  let u : EuclideanSpace ℝ (Fin (k + 1)) := ‖v‖⁻¹ • v
  let O : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    (ℝ ∙ (e - u))ᗮ.reflection
  have hO : ∀ z : HandleSphere (k + 1),
      O z.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := fun z => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]
  let o : C(HandleSphere (k + 1), HandleSphere (k + 1)) :=
    ⟨fun z => ⟨O z.1, hO z⟩,
      (O.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hoo : o.comp o = ContinuousMap.id _ :=
    ContinuousMap.ext fun z => Subtype.ext (Submodule.reflection_reflection _ z.1)
  have heu : ‖e‖ = ‖u‖ := by
    rw [show ‖u‖ = 1 from norm_smul_inv_norm hv]
    simp [e]
  have hOe : O e = u := Submodule.reflection_sub heu
  have hlast : ∀ x : EuclideanSpace ℝ (Fin (k + 1)),
      lastReflection k x = x - (2 * x (Fin.last k)) • e := fun x => by
    ext i
    rw [lastReflection_apply]
    by_cases h : i = Fin.last k
    · subst h
      simp [e]
      ring
    · simp [e, h]
  have hconj : σ = o.comp ((⟨sphereReflection k, (sphereReflection k).continuous⟩ :
      C(HandleSphere (k + 1), HandleSphere (k + 1))).comp o) := by
    refine ContinuousMap.ext fun a => Subtype.ext ?_
    change (σ a).1 = O (lastReflection k (O a.1))
    have hcoord : O a.1 (Fin.last k) = inner ℝ u a.1 := by
      have h : inner ℝ e (O a.1) = O a.1 (Fin.last k) := by
        simp [e, EuclideanSpace.inner_single_left]
      rw [← h, ← O.inner_map_map e, hOe,
        show O (O a.1) = a.1 from Submodule.reflection_reflection _ a.1]
    rw [hσ, hlast, map_sub, map_smul, hOe, hcoord,
      show O (O a.1) = a.1 from Submodule.reflection_reflection _ a.1,
      Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp only [u, real_inner_smul_left, RCLike.ofReal_real_eq_id, id_eq]
    module
  have hmap : ∀ c : Homology ℤ (HandleSphere (k + 1)) k,
      Homology.map ℤ σ k c = -c := fun c => by
    have hr : ∀ d : Homology ℤ (HandleSphere (k + 1)) k,
        Homology.map ℤ (⟨sphereReflection k, (sphereReflection k).continuous⟩ :
          C(HandleSphere (k + 1), HandleSphere (k + 1))) k d = -d :=
      homology_sphereReflection k hk
    rw [hconj, Homology.map_comp, Homology.map_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, hr, map_neg, ← LinearMap.comp_apply, ← Homology.map_comp, hoo,
      Homology.map_id, LinearMap.id_apply]
  change Homology.map ℤ (g.comp σ) k (sphereClass k) = -Homology.map ℤ g k (sphereClass k)
  rw [Homology.map_comp, LinearMap.comp_apply, hmap, map_neg]

end Novikov.WallSurgery.Odd
