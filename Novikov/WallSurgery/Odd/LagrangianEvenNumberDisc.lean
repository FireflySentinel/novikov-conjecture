module

public import Novikov.WallSurgery.Odd.LagrangianEvenNumberLocal
public import Novikov.HomotopySphere.EvenSurgery.SphereDegree
public import Novikov.LefschetzDuality.Universal

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.LefschetzDuality
open Novikov.SmoothCobordism (HandleSphere)

variable (k : ℕ)

abbrev HandleOpen : Type :=
  {q : handleDisc k × handleDisc k // ‖(q.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1}

def handleOpenBoundary : Set (HandleOpen k) :=
  {q | ‖(q.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1}

theorem norm_handleDisc_le (b : handleDisc k) : ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 b.2

def sphereDisc : C(HandleSphere (k + 1), handleDisc k) :=
  ⟨fun s => ⟨s.1, sphere_subset_closedBall s.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem sphereClass_unit (hk : 2 ≤ k) :
    ∃ e : Homology ℤ (HandleSphere (k + 1)) k ≃ₗ[ℤ] ℤ,
      (∀ x, ∃ n : ℤ, x = n • Novikov.WallSurgery.Even.sphereClass k) ∧
        (e (Novikov.WallSurgery.Even.sphereClass k) = 1 ∨
          e (Novikov.WallSurgery.Even.sphereClass k) = -1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨e, he⟩ := Novikov.HomotopySphere.EvenSurgery.exists_sphere_generator m
  have hg : ∀ x, ∃ n : ℤ, x = n • Novikov.WallSurgery.Even.sphereClass (m + 2) := by
    have h : ∃ z : Homology ℤ (HandleSphere (m + 3)) (m + 2), ∀ y, ∃ n : ℤ, y = n • z :=
      ⟨e.symm 1, fun y => ⟨e y, he y⟩⟩
    exact Classical.epsilon_spec h
  refine ⟨e, hg, ?_⟩
  obtain ⟨n, hn⟩ := hg (e.symm 1)
  have h : n * e (Novikov.WallSurgery.Even.sphereClass (m + 2)) = 1 := by
    have := congrArg e hn
    rw [e.apply_symm_apply, map_zsmul, smul_eq_mul] at this
    exact this.symm
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one n (by rwa [mul_comm]))

theorem exists_sphereCycle :
    ∃ c : (singularComplex ℤ (HandleSphere (k + 1))).cycles k,
      (singularComplex ℤ (HandleSphere (k + 1))).cycleClass c.1 c.2 =
        Novikov.WallSurgery.Even.sphereClass k := by
  obtain ⟨c, hc, h⟩ := (singularComplex ℤ (HandleSphere (k + 1))).exists_representative k
    (Novikov.WallSurgery.Even.sphereClass k)
  exact ⟨⟨c, hc⟩, h⟩

def sphereCycle : Chains ℤ (HandleSphere (k + 1)) k := (exists_sphereCycle k).choose.1

theorem sphereCycle_mem : sphereCycle k ∈ (singularComplex ℤ (HandleSphere (k + 1))).cycles k :=
  (exists_sphereCycle k).choose.2

theorem cycleClass_sphereCycle :
    (singularComplex ℤ (HandleSphere (k + 1))).cycleClass (sphereCycle k) (sphereCycle_mem k) =
      Novikov.WallSurgery.Even.sphereClass k :=
  (exists_sphereCycle k).choose_spec

instance : ContractibleSpace (handleDisc k) :=
  (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)

theorem exists_boundary_of_contractible {Z : Type*} [TopologicalSpace Z] [ContractibleSpace Z]
    (n : ℕ) (z : Chains ℤ Z (n + 1)) (hz : boundary ℤ n z = 0) :
    ∃ w, boundary ℤ (n + 1) w = z := by
  have : Subsingleton (Homology ℤ Z (n + 1)) :=
    Chains.subsingleton_of_contractible ℤ n
  exact ((singularComplex ℤ Z).cycleClass_eq_zero_iff (show z ∈ (singularComplex ℤ Z).cycles
    (n + 1) from hz)).1 (Subsingleton.elim (α := Homology ℤ Z (n + 1)) _ _)

theorem exists_discFilling (hk : 2 ≤ k) :
    ∃ d : Chains ℤ (handleDisc k) (k + 1),
      boundary ℤ k d = push ℤ (sphereDisc k) k (sphereCycle k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine exists_boundary_of_contractible m _ ?_
  rw [← push_boundary]
  have h : boundary ℤ m (sphereCycle (m + 1)) = 0 := sphereCycle_mem (m + 1)
  rw [h, map_zero]

def discFilling (hk : 2 ≤ k) : Chains ℤ (handleDisc k) (k + 1) := (exists_discFilling k hk).choose

theorem boundary_discFilling (hk : 2 ≤ k) :
    boundary ℤ k (discFilling k hk) = push ℤ (sphereDisc k) k (sphereCycle k) :=
  (exists_discFilling k hk).choose_spec

def discSphere : Set (handleDisc k) := {b | ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1}

theorem range_sphereDisc : range (sphereDisc k) = discSphere k := by
  ext b
  constructor
  · rintro ⟨s, rfl⟩
    exact mem_sphere_zero_iff_norm.1 s.2
  · intro hb
    exact ⟨⟨b.1, mem_sphere_zero_iff_norm.2 hb⟩, rfl⟩

theorem injective_sphereDisc : Injective (sphereDisc k) := fun _ _ h =>
  Subtype.ext (congrArg (fun x : handleDisc k => x.1) h)

theorem isInducing_sphereDisc : IsInducing (sphereDisc k) :=
  ((sphereDisc k).continuous.isClosedEmbedding (injective_sphereDisc k)).isInducing

theorem exists_multiple_discChain (hk : 2 ≤ k) (z : Chains ℤ (handleDisc k) (k + 1))
    (hz : boundary ℤ k z ∈ supportedIn ℤ (discSphere k) k) :
    ∃ n : ℤ, z - n • discFilling k hk ∈ LinearMap.range (boundary ℤ (k + 1)) ⊔
      supportedIn ℤ (discSphere k) (k + 1) := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hr : ∀ j, (supportedIn ℤ (univ : Set (HandleSphere (k + 1))) j).map
      (push ℤ (sphereDisc k) j) = supportedIn ℤ (discSphere k) j := fun j => by
    rw [map_supportedIn ℤ (sphereDisc k) (isInducing_sphereDisc k), image_univ, range_sphereDisc]
  rw [← hr] at hz
  obtain ⟨w, -, hw⟩ := hz
  have hwc : w ∈ (singularComplex ℤ (HandleSphere (k + 1))).cycles k := by
    subst hm
    change boundary ℤ m w = 0
    refine injective_push ℤ (sphereDisc (m + 1)) (injective_sphereDisc _) m ?_
    rw [push_boundary, hw, map_zero]
    exact (singularComplex ℤ (handleDisc (m + 1))).d_sq m z
  obtain ⟨-, hgen, -⟩ := sphereClass_unit k hk
  obtain ⟨n, hn⟩ := hgen ((singularComplex ℤ (HandleSphere (k + 1))).cycleClass w hwc)
  rw [← cycleClass_sphereCycle] at hn
  have hn' := hn.trans ((singularComplex ℤ (HandleSphere (k + 1))).cycleClass_smul n
    (sphereCycle_mem k)).symm
  obtain ⟨s, hs'⟩ : ∃ s : Chains ℤ (HandleSphere (k + 1)) (k + 1),
      boundary ℤ k s = w - n • sphereCycle k :=
    ((singularComplex ℤ (HandleSphere (k + 1))).cycleClass_eq_iff hwc
      (Submodule.smul_mem _ n (sphereCycle_mem k))).1 hn'
  have hcyc : boundary ℤ k (z - n • discFilling k hk - push ℤ (sphereDisc k) (k + 1) s) = 0 := by
    rw [map_sub, map_sub, map_zsmul, boundary_discFilling, ← push_boundary, hs', map_sub,
      map_zsmul, hw]
    abel
  obtain ⟨t, ht⟩ : ∃ t, boundary ℤ (k + 1) t =
      z - n • discFilling k hk - push ℤ (sphereDisc k) (k + 1) s :=
    exists_boundary_of_contractible k _ hcyc
  refine ⟨n, Submodule.mem_sup.2 ⟨_, ⟨t, rfl⟩, push ℤ (sphereDisc k) (k + 1) s, ?_, ?_⟩⟩
  · rw [← hr]
    exact Submodule.mem_map_of_mem (mem_supportedIn_univ _)
  · rw [ht]
    abel

def discZero : handleDisc k := ⟨0, mem_closedBall_self zero_le_one⟩

theorem norm_discZero_lt : ‖(discZero k : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1 := by
  change ‖(0 : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1
  rw [norm_zero]
  exact one_pos

def handleCore : C(handleDisc k, HandleOpen k) :=
  ⟨fun b => ⟨(discZero k, b), norm_discZero_lt k⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩

def handleSnd : C(HandleOpen k, handleDisc k) :=
  ⟨fun q => q.1.2, continuous_snd.comp continuous_subtype_val⟩

theorem exists_multiple_cocore (hk : 2 ≤ k) (z : Chains ℤ (HandleOpen k) (k + 1))
    (hz : boundary ℤ k z ∈ supportedIn ℤ (handleOpenBoundary k) k) :
    ∃ n : ℤ, z - n • push ℤ (handleCore k) (k + 1) (discFilling k hk) ∈
      LinearMap.range (boundary ℤ (k + 1)) ⊔
        supportedIn ℤ (handleOpenBoundary k) (k + 1) := by
  have hmem : ∀ (τ : I) (q : HandleOpen k),
      ‖(τ : ℝ) • (q.1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1 := fun τ q => by
    rw [norm_smul, Real.norm_of_nonneg τ.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) τ.2.2) q.2
  let H : C(I × HandleOpen k, HandleOpen k) :=
    ⟨fun p => ⟨(⟨(p.1 : ℝ) • (p.2.1.1 : EuclideanSpace ℝ (Fin (k + 1))),
        mem_closedBall_zero_iff.2 (hmem p.1 p.2).le⟩, p.2.1.2), hmem p.1 p.2⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
      · exact (continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp (continuous_fst.comp
            (continuous_subtype_val.comp continuous_snd)))
      · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)⟩
  let T : ContinuousMap.Homotopy ((handleCore k).comp (handleSnd k))
      (ContinuousMap.id (HandleOpen k)) :=
    { toContinuousMap := H
      map_zero_left := fun q => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
        change ((0 : I) : ℝ) • (q.1.1 : EuclideanSpace ℝ (Fin (k + 1))) = 0
        rw [Set.Icc.coe_zero, zero_smul]
      map_one_left := fun q => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
        change ((1 : I) : ℝ) • (q.1.1 : EuclideanSpace ℝ (Fin (k + 1))) = q.1.1
        rw [Set.Icc.coe_one, one_smul] }
  have h₁ := push_sub_mem ℤ T (k + 1) (S := handleOpenBoundary k)
    (S₀ := handleOpenBoundary k) (fun _ _ hx => hx) z (fun a e => by
      obtain rfl : k = a := by omega
      exact hz)
  rw [push_id] at h₁
  have hz' : boundary ℤ k (push ℤ (handleSnd k) (k + 1) z) ∈ supportedIn ℤ (discSphere k) k := by
    rw [← push_boundary]
    exact push_supportedIn ℤ (handleSnd k) (fun _ hx => hx) _ hz
  obtain ⟨n, hn⟩ := exists_multiple_discChain k hk _ hz'
  have h₂ : push ℤ (handleCore k) (k + 1)
      (push ℤ (handleSnd k) (k + 1) z - n • discFilling k hk) ∈
        LinearMap.range (boundary ℤ (k + 1)) ⊔
          supportedIn ℤ (handleOpenBoundary k) (k + 1) := by
    obtain ⟨a, ⟨b, rfl⟩, r, hr, e⟩ := Submodule.mem_sup.1 hn
    rw [← e, map_add, push_boundary]
    exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
      (Submodule.mem_sup_right (push_supportedIn ℤ (handleCore k)
        (A := discSphere k) (U := handleOpenBoundary k) (fun _ hx => hx) _ hr))
  rw [map_sub, map_zsmul, push_comp] at h₂
  refine ⟨n, ?_⟩
  have := sub_mem h₂ h₁
  convert this using 1
  abel

def outerAnnulus (r : ℝ) : Set (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  {a | r < ‖(a : EuclideanSpace ℝ (Fin (k + 1)))‖}

instance : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  (convex_ball _ _).contractibleSpace (nonempty_ball.2 one_pos)

def annulusProj {r : ℝ} (hr : 0 ≤ r) : C(outerAnnulus k r, HandleSphere (k + 1)) :=
  have h : ∀ a : outerAnnulus k r, ‖(a.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ ≠ 0 := fun a =>
    (lt_of_le_of_lt hr a.2).ne'
  ⟨fun a => ⟨‖(a.1 : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ • (a.1 : EuclideanSpace ℝ (Fin (k + 1))),
    mem_sphere_zero_iff_norm.2 (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h a)])⟩, by
    have c : Continuous fun a : outerAnnulus k r =>
        (a.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact Continuous.subtype_mk ((c.norm.inv₀ h).smul c) _⟩

theorem norm_smul_sphere {s : ℝ} (hs : 0 ≤ s) (a : HandleSphere (k + 1)) :
    ‖s • (a.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = s := by
  rw [norm_smul, Real.norm_of_nonneg hs, mem_sphere_zero_iff_norm.1 a.2, mul_one]

theorem smul_sphere_mem {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) (a : HandleSphere (k + 1)) :
    s • (a.1 : EuclideanSpace ℝ (Fin (k + 1))) ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
  rw [mem_ball_zero_iff, norm_smul_sphere k hs]
  exact hs1

theorem smul_sphere_outer {r s : ℝ} (hr : 0 ≤ r) (hs : r < s) (hs1 : s < 1)
    (a : HandleSphere (k + 1)) :
    (⟨s • (a.1 : EuclideanSpace ℝ (Fin (k + 1))), smul_sphere_mem k (hr.trans hs.le) hs1 a⟩ :
      ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ∈ outerAnnulus k r := by
  change r < ‖s • (a.1 : EuclideanSpace ℝ (Fin (k + 1)))‖
  rw [norm_smul_sphere k (hr.trans hs.le)]
  exact hs

def annulusSphere {r s : ℝ} (hr : 0 ≤ r) (hs : r < s) (hs1 : s < 1) :
    C(HandleSphere (k + 1), outerAnnulus k r) :=
  ⟨fun a => ⟨⟨s • (a.1 : EuclideanSpace ℝ (Fin (k + 1))),
      smul_sphere_mem k (hr.trans hs.le) hs1 a⟩, smul_sphere_outer k hr hs hs1 a⟩,
    Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.const_smul s) _) _⟩

theorem annulusProj_comp_annulusSphere {r s : ℝ} (hr : 0 ≤ r) (hs : r < s) (hs1 : s < 1) :
    (annulusProj k hr).comp (annulusSphere k hr hs hs1) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun a => Subtype.ext ?_
  have h : ‖s • (a.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg (hr.trans hs.le), mem_sphere_zero_iff_norm.1 a.2, mul_one]
  change ‖s • (a.1 : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ • s • (a.1 : EuclideanSpace ℝ (Fin (k + 1)))
    = a.1
  rw [h, inv_smul_smul₀ (lt_of_le_of_lt hr hs).ne']

theorem homotopic_annulusSphere_comp {r s : ℝ} (hr : 0 ≤ r) (hs : r < s) (hs1 : s < 1) :
    ((annulusSphere k hr hs hs1).comp (annulusProj k hr)).Homotopic (ContinuousMap.id _) := by
  have h : ∀ a : outerAnnulus k r, 0 < ‖(a.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ := fun a =>
    lt_of_le_of_lt hr a.2
  have h1 : ∀ a : outerAnnulus k r, ‖(a.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1 := fun a =>
    mem_ball_zero_iff.1 a.1.2
  set t : I × outerAnnulus k r → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * s + (p.1 : ℝ) * ‖(p.2.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ with ht
  have htb : ∀ p, r < t p ∧ t p < 1 := fun p => by
    have m := (convex_Ioo r 1) (x := s) (y := ‖(p.2.1 : EuclideanSpace ℝ (Fin (k + 1)))‖)
      ⟨hs, hs1⟩ ⟨p.2.2, h1 p.2⟩ (a := 1 - (p.1 : ℝ)) (b := (p.1 : ℝ))
      (by linarith [p.1.2.2]) p.1.2.1 (by ring)
    exact m
  set v : I × outerAnnulus k r → EuclideanSpace ℝ (Fin (k + 1)) := fun p =>
    t p • ‖(p.2.1 : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
      (p.2.1 : EuclideanSpace ℝ (Fin (k + 1))) with hv
  have hn : ∀ p, ‖v p‖ = t p := fun p => by
    rw [hv]
    simp only
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h p.2).ne', mul_one,
      Real.norm_of_nonneg (hr.trans (htb p).1.le)]
  have c₂ : Continuous fun p : I × outerAnnulus k r =>
      (p.2.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have ct : Continuous t :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul c₂.norm)
  have cv : Continuous v := ct.smul ((c₂.norm.inv₀ fun p => (h p.2).ne').smul c₂)
  have hvb : ∀ p, v p ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := fun p =>
    mem_ball_zero_iff.2 (by
      rw [hn]
      exact (htb p).2)
  have hva : ∀ p, (⟨v p, hvb p⟩ : ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ∈
      outerAnnulus k r := fun p => by
    change r < ‖v p‖
    rw [hn]
    exact (htb p).1
  refine ⟨{
    toFun := fun p => ⟨⟨v p, hvb p⟩, hva p⟩
    continuous_toFun := (cv.subtype_mk hvb).subtype_mk hva
    map_zero_left := fun a => ?_
    map_one_left := fun a => ?_ }⟩
  · refine Subtype.ext (Subtype.ext ?_)
    change t (0, a) • ‖(a.1 : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
      (a.1 : EuclideanSpace ℝ (Fin (k + 1))) =
      s • ‖(a.1 : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ • (a.1 : EuclideanSpace ℝ (Fin (k + 1)))
    simp [ht]
  · refine Subtype.ext (Subtype.ext ?_)
    change t (1, a) • ‖(a.1 : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
      (a.1 : EuclideanSpace ℝ (Fin (k + 1))) = (a.1 : EuclideanSpace ℝ (Fin (k + 1)))
    simp [ht, smul_inv_smul₀ (h a).ne']

theorem injective_annulus_inclusion (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (n : ℕ)
    (hn : n < k) :
    Injective (Homology.map ℤ (Chains.inclusion (outerAnnulus k r)) n) := by
  obtain ⟨s, hs, hs1⟩ := exists_between hr1
  have hpc : PathConnectedSpace (HandleSphere (k + 1)) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < k + 1)) 0 zero_le_one)
  have hid : ∀ x : Homology ℤ (outerAnnulus k r) n,
      Homology.map ℤ (annulusSphere k hr hs hs1) n (Homology.map ℤ (annulusProj k hr) n x) = x := by
    intro x
    have h := Homology.map_eq_of_homotopic ℤ (homotopic_annulusSphere_comp k hr hs hs1) n
    have h' := LinearMap.congr_fun h x
    rw [Homology.map_comp, Homology.map_id] at h'
    exact h'
  cases n with
  | zero =>
    have : PathConnectedSpace (outerAnnulus k r) := by
      have h := (homotopic_annulusSphere_comp k hr hs hs1)
      obtain ⟨H⟩ := h
      refine ⟨⟨annulusSphere k hr hs hs1 (Classical.arbitrary _)⟩, fun a b => ?_⟩
      have p : Joined (annulusSphere k hr hs hs1 (annulusProj k hr a))
          (annulusSphere k hr hs hs1 (annulusProj k hr b)) :=
        (hpc.joined _ _).map (annulusSphere k hr hs hs1).continuous
      exact Joined.trans (Joined.symm ⟨(H.evalAt a).cast (by rfl) rfl⟩)
        (p.trans ⟨(H.evalAt b).cast (by rfl) rfl⟩)
    exact Homology.injective_map_zero ℤ (Chains.inclusion (outerAnnulus k r))
  | succ n =>
    have : Subsingleton (Homology ℤ (HandleSphere (k + 1)) (n + 1)) :=
      Novikov.HomotopySphere.EvenSurgery.subsingleton_homology_sphere n.succ_pos hn
    intro a b _
    rw [← hid a, ← hid b]
    exact congrArg _ (Subsingleton.elim
      (α := Homology ℤ (HandleSphere (k + 1)) (n + 1)) _ _)

theorem relAcyclic_annulus (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (q : ℕ)
    (hq : q < k + 1) :
    let := trivialDeck (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    RelAcyclic ℤ (outerAnnulus k r) univ q := by
  intro _ z hz
  set A := outerAnnulus k r
  set ι := Chains.inclusion A with hι
  have hrange : ∀ j, (supportedIn ℤ (univ : Set A) j).map (push ℤ ι j) = supportedIn ℤ A j :=
    fun j => by
      rw [map_supportedIn ℤ ι IsInducing.subtypeVal, image_univ]
      exact congrArg (fun S => supportedIn ℤ S j) Subtype.range_coe
  obtain ⟨s, hs, hs1⟩ := exists_between hr1
  have : Nonempty A := by
    have e : Nonempty (HandleSphere (k + 1)) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    exact e.map (annulusSphere k hr hs hs1)
  cases q with
  | zero =>
    obtain ⟨y, hy⟩ := Homology.surjective_map_zero ℤ ι
      ((singularComplex ℤ (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)).cycleClass z
        (Complex.mem_cycles_zero _ _))
    obtain ⟨a, ha, rfl⟩ := (singularComplex ℤ A).exists_representative 0 y
    change (inducedMap ℤ ι).homologyMap 0 _ = _ at hy
    rw [ChainMap.homologyMap_cycleClass] at hy
    obtain ⟨w, hw⟩ := ((singularComplex ℤ _).cycleClass_eq_iff _ _).1 hy.symm
    have hw' : boundary ℤ 0 w = z - push ℤ ι 0 a := hw
    refine ⟨w, mem_supportedIn_univ _, ?_⟩
    rw [hw', sub_sub_cancel, ← hrange]
    exact Submodule.mem_map_of_mem (mem_supportedIn_univ _)
  | succ q =>
    have hbd : boundary ℤ q z ∈ supportedIn ℤ A q := hz.2
    rw [← hrange] at hbd
    obtain ⟨w, -, hw⟩ := hbd
    have hwc : w ∈ (singularComplex ℤ A).cycles q := by
      cases q with
      | zero => exact Complex.mem_cycles_zero _ _
      | succ q =>
        change boundary ℤ q w = 0
        refine injective_push ℤ ι Subtype.val_injective q ?_
        rw [push_boundary, hw, map_zero]
        exact (singularComplex ℤ _).d_sq q z
    have h0 : (singularComplex ℤ A).cycleClass w hwc = 0 := by
      refine injective_annulus_inclusion k hk hr hr1 q (by omega) ?_
      rw [map_zero]
      refine (ChainMap.homologyMap_cycleClass (inducedMap ℤ ι) hwc).trans ?_
      exact (Complex.cycleClass_eq_zero_iff _ _).2 ⟨z, hw.symm⟩
    obtain ⟨t, ht⟩ := ((singularComplex ℤ A).cycleClass_eq_zero_iff hwc).1 h0
    have ht' : boundary ℤ q t = w := ht
    have hc : boundary ℤ q (z - push ℤ ι (q + 1) t) = 0 := by
      erw [map_sub, ← push_boundary, ht', hw, sub_self]
    obtain ⟨v, hv⟩ := exists_boundary_of_contractible q _ hc
    refine ⟨v, mem_supportedIn_univ _, ?_⟩
    rw [hv, sub_sub_cancel, ← hrange]
    exact Submodule.mem_map_of_mem (mem_supportedIn_univ _)

theorem exists_annulusCocycle (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ u : LefschetzDuality.Cochain ℤ (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (k + 1),
      coboundary ℤ (k + 1) u = 0 ∧
      (∀ c ∈ supportedIn ℤ (outerAnnulus k r) (k + 1), u c = 0) ∧
      ∀ (c : Chains ℤ (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (k + 1))
        (s : ℝ) (hs : r < s) (hs1 : s < 1),
        boundary ℤ k c = push ℤ ((Chains.inclusion (outerAnnulus k r)).comp
          (annulusSphere k hr hs hs1)) k (sphereCycle k) → u c = 1 ∨ u c = -1 := by
  let := trivialDeck (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
  have : ContinuousConstSMul PUnit.{1} (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨fun _ => continuous_id⟩
  set A := outerAnnulus k r with hA
  set ι := Chains.inclusion A with hι
  obtain ⟨e, -, he⟩ := sphereClass_unit k hk
  have hinj : ∀ j, Injective (push ℤ ι j) := fun j => injective_push ℤ ι Subtype.val_injective j
  have hrange : ∀ j, LinearMap.range (push ℤ ι j) = supportedIn ℤ A j := fun j =>
    range_push_inclusion ℤ A
  let E : ∀ j, Chains ℤ A j ≃ₗ[ℤ] supportedIn ℤ A j := fun j =>
    (LinearEquiv.ofInjective (push ℤ ι j) (hinj j)).trans (LinearEquiv.ofEq _ _ (hrange j))
  have hE : ∀ j (y : supportedIn ℤ A j), push ℤ ι j ((E j).symm y) = y.1 := fun j y =>
    congrArg Subtype.val ((E j).apply_symm_apply y)
  let B : relCycles ℤ A univ (k + 1) →ₗ[ℤ] supportedIn ℤ A k :=
    ((boundary ℤ k).comp (relCycles ℤ A univ (k + 1)).subtype).codRestrict _ fun z => z.2.2
  let W : relCycles ℤ A univ (k + 1) →ₗ[ℤ] (singularComplex ℤ A).cycles k :=
    ((E k).symm.toLinearMap.comp B).codRestrict _ fun z => by
      obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have key : ∀ j (y : Chains ℤ A j), j = k → push ℤ ι j y ∈ LinearMap.range (boundary ℤ j) →
          y ∈ (singularComplex ℤ A).cycles j := by
        intro j y _ hy
        cases j with
        | zero => exact Complex.mem_cycles_zero _ _
        | succ j =>
          change boundary ℤ j y = 0
          refine hinj j ?_
          obtain ⟨t, ht⟩ := hy
          rw [push_boundary, ← ht, map_zero]
          exact (singularComplex ℤ _).d_sq j t
      exact key k _ rfl ⟨z.1, (hE k (B z)).symm⟩
  let F : relCycles ℤ A univ (k + 1) →ₗ[ℤ] MonoidAlgebra ℤ PUnit.{1} :=
    (MonoidAlgebra.lsingle (1 : PUnit.{1})).comp (e.toLinearMap.comp
      ((Homology.map ℤ (annulusProj k hr) k).comp
        (((singularComplex ℤ A).boundariesInCycles k).mkQ.comp W)))
  have hW : ∀ z : relCycles ℤ A univ (k + 1), push ℤ ι k (W z).1 = boundary ℤ k z.1 :=
    fun z => hE k (B z)
  have hinv : ∀ (g : PUnit.{1}) (x : ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1),
      x ∈ A → g • x ∈ A := fun _ _ h => h
  have hF : ∀ (z : relCycles ℤ A univ (k + 1))
      (w : Chains ℤ (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (k + 1 + 1))
      (a : Chains ℤ (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (k + 1)),
      w ∈ supportedIn ℤ univ (k + 1 + 1) → a ∈ supportedIn ℤ A (k + 1) →
        z.1 = boundary ℤ (k + 1) w + a → F z = 0 := by
    intro z w a _ ha hz
    rw [← hrange] at ha
    obtain ⟨a', ha'⟩ := ha
    have h0 : (singularComplex ℤ A).cycleClass (W z).1 (W z).2 = 0 := by
      refine ((singularComplex ℤ A).cycleClass_eq_zero_iff (W z).2).2 ⟨a', ?_⟩
      change boundary ℤ k a' = (W z).1
      refine hinj k ?_
      have h₂ : boundary ℤ k (boundary ℤ (k + 1) w) = 0 :=
        (singularComplex ℤ (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)).d_sq k w
      rw [push_boundary, ha', hW, hz, map_add, h₂, zero_add]
    change MonoidAlgebra.single 1 (e (Homology.map ℤ (annulusProj k hr) k
      ((singularComplex ℤ A).cycleClass (W z).1 (W z).2))) = 0
    rw [h0, map_zero, map_zero, MonoidAlgebra.single_zero]
  obtain ⟨α, -, hαA, hαB, hαF⟩ := exists_cochain_of_hom (R := ℤ) (π := PUnit.{1})
    (E := ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (A := A) (B := univ) (n := k + 1)
    hinv (fun _ _ _ => mem_univ _) (fun g _ _ => Subsingleton.elim g 1)
    (fun q hq => relAcyclic_annulus k hk hr hr1 q hq) F hF
    (fun g z z' h => by
      have e1 : (translate (E := ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) PUnit.{1} g) =
          ContinuousMap.id _ := rfl
      rw [e1, push_id] at h
      obtain rfl : z' = z := Subtype.ext h
      rw [Subsingleton.elim g 1, ← MonoidAlgebra.one_def, one_mul])
  obtain ⟨u, hu⟩ := trivialCochain_surjective ℤ α
  have hu' : ∀ c, α c = MonoidAlgebra.single 1 (u c) := fun c => by
    rw [← hu]
    rfl
  have hu0 : ∀ c, α c = 0 → u c = 0 := fun c h => by
    rw [hu'] at h
    exact MonoidAlgebra.single_eq_zero.1 h
  refine ⟨u, LinearMap.ext fun c => ?_, fun c hc => hu0 c (hαA c hc), fun c s hs hs1 hc => ?_⟩
  · exact hu0 _ (hαB c (mem_supportedIn_univ _))
  have hbd : boundary ℤ k c ∈ supportedIn ℤ A k := by
    rw [hc, ← push_comp, ← hrange]
    exact LinearMap.mem_range_self _ _
  have hrel : c ∈ relCycles ℤ A univ (k + 1) := ⟨mem_supportedIn_univ _, hbd⟩
  have hsc : push ℤ (annulusSphere k hr hs hs1) k (sphereCycle k) ∈
      (singularComplex ℤ A).cycles k :=
    (inducedMap ℤ (annulusSphere k hr hs hs1)).maps_cycles (sphereCycle_mem k)
  have hWc : W ⟨c, hrel⟩ = ⟨_, hsc⟩ := by
    refine Subtype.ext (hinj k ?_)
    rw [hW, hc, ← push_comp]
  have hval : α c = MonoidAlgebra.single 1
      (e (Novikov.WallSurgery.Even.sphereClass k)) := by
    refine (hαF ⟨c, hrel⟩).trans ?_
    change MonoidAlgebra.single 1 (e (Homology.map ℤ (annulusProj k hr) k
      ((singularComplex ℤ A).cycleClass (W ⟨c, hrel⟩).1 (W ⟨c, hrel⟩).2))) = _
    congr 2
    have h₁ : (singularComplex ℤ A).cycleClass (W ⟨c, hrel⟩).1 (W ⟨c, hrel⟩).2 =
        Homology.map ℤ (annulusSphere k hr hs hs1) k (Novikov.WallSurgery.Even.sphereClass k) := by
      rw [← cycleClass_sphereCycle]
      refine Eq.trans ?_ (ChainMap.homologyMap_cycleClass
        (inducedMap ℤ (annulusSphere k hr hs hs1)) (sphereCycle_mem k)).symm
      congr 1
      exact congrArg Subtype.val hWc
    rw [h₁]
    have h₂ := Homology.map_comp ℤ (annulusSphere k hr hs hs1) (annulusProj k hr) k
    rw [annulusProj_comp_annulusSphere, Homology.map_id] at h₂
    exact (LinearMap.congr_fun h₂ _).symm
  have huc : u c = e (Novikov.WallSurgery.Even.sphereClass k) := by
    have := (hu' c).symm.trans hval
    have h' := congrArg (fun a : MonoidAlgebra ℤ PUnit.{1} => a.coeff 1) this
    simpa using h'
  rw [huc]
  exact he

end Novikov.WallSurgery.Odd
