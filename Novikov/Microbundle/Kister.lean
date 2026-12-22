module

public import Novikov.Microbundle.Germ
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RCLike.Real

@[expose] public section

noncomputable section

open Set Topology Filter Metric Function

namespace Novikov.Kister

variable {n : ℕ} {P : Type*} [TopologicalSpace P]

local notation "V" => (Fin n → ℝ)

structure Family (n : ℕ) (P : Type*) [TopologicalSpace P] where
  toFun : P → (Fin n → ℝ) → (Fin n → ℝ)
  continuous_uncurry : Continuous fun w : P × (Fin n → ℝ) => toFun w.1 w.2
  injective : ∀ p, Injective (toFun p)
  map_zero : ∀ p, toFun p 0 = 0

instance : CoeFun (Family n P) fun _ => P → (Fin n → ℝ) → (Fin n → ℝ) := ⟨Family.toFun⟩

namespace Family

variable (e f : Family n P)

theorem continuous_apply (p : P) : Continuous (e p) :=
  e.continuous_uncurry.comp (Continuous.prodMk_right p)

theorem isOpen_image_uncurry {O : Set (P × (Fin n → ℝ))} (hO : IsOpen O) :
    IsOpen ((fun w : P × (Fin n → ℝ) => (w.1, e w.1 w.2)) '' O) :=
  TopologicalMicrobundle.isOpen_image_of_fiber_injective hO
    (continuous_fst.prodMk e.continuous_uncurry).continuousOn (fun _ _ => rfl)
    fun w _ v _ h => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      refine Prod.ext h₁ (e.injective w.1 (h₂.trans ?_))
      rw [h₁]

theorem isOpenMap (p : P) : IsOpenMap (e p) := fun _ hs =>
  OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl (e.continuous_apply p).continuousOn
    (e.injective p).injOn hs

def inv (p : P) (y : Fin n → ℝ) : Fin n → ℝ := invFun (e p) y

theorem inv_apply (p : P) (x : Fin n → ℝ) : e.inv p (e p x) = x :=
  leftInverse_invFun (e.injective p) x

theorem apply_inv {p : P} {y : Fin n → ℝ} (hy : y ∈ range (e p)) : e p (e.inv p y) = y :=
  invFun_eq hy

theorem inv_zero (p : P) : e.inv p 0 = 0 := by
  conv_lhs => rw [← e.map_zero p]
  exact e.inv_apply p 0

def graph : Set (P × (Fin n → ℝ)) := {w | w.2 ∈ range (e w.1)}

theorem isOpen_graph : IsOpen e.graph := by
  have h : e.graph = (fun w : P × (Fin n → ℝ) => (w.1, e w.1 w.2)) '' univ := by
    ext ⟨p, y⟩
    constructor
    · rintro ⟨x, hx⟩; exact ⟨(p, x), mem_univ _, Prod.ext rfl hx⟩
    · rintro ⟨⟨q, x⟩, -, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨x, rfl⟩
  rw [h]
  exact e.isOpen_image_uncurry isOpen_univ

theorem continuousOn_inv : ContinuousOn (fun w : P × (Fin n → ℝ) => e.inv w.1 w.2) e.graph := by
  rw [continuousOn_open_iff e.isOpen_graph]
  intro t ht
  have h : e.graph ∩ (fun w : P × (Fin n → ℝ) => e.inv w.1 w.2) ⁻¹' t =
      (fun w : P × (Fin n → ℝ) => (w.1, e w.1 w.2)) '' (Prod.snd ⁻¹' t) := by
    ext ⟨p, y⟩
    constructor
    · rintro ⟨hy, ht'⟩
      exact ⟨(p, e.inv p y), ht', Prod.ext rfl (e.apply_inv hy)⟩
    · rintro ⟨⟨q, x⟩, hx, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨⟨x, rfl⟩, by rw [mem_preimage, e.inv_apply]; exact hx⟩
  rw [h]
  exact e.isOpen_image_uncurry (ht.preimage continuous_snd)

theorem isClosed_image_closedBall {b : P → ℝ} (hb : Continuous b) (hb0 : ∀ p, 0 ≤ b p) :
    IsClosed {w : P × (Fin n → ℝ) | w.2 ∈ e w.1 '' closedBall 0 (b w.1)} := by
  have hK : IsCompact (closedBall (0 : Fin n → ℝ) 1) := isCompact_closedBall _ _
  have : CompactSpace (closedBall (0 : Fin n → ℝ) 1) := isCompact_iff_compactSpace.mp hK
  have hc : IsClosed {w : (P × (Fin n → ℝ)) × closedBall (0 : Fin n → ℝ) 1 |
      e w.1.1 (b w.1.1 • w.2.1) = w.1.2} :=
    isClosed_eq (e.continuous_uncurry.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((hb.comp (continuous_fst.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd))))
      (continuous_snd.comp continuous_fst)
  convert isClosedMap_fst_of_compactSpace _ hc using 1
  ext ⟨p, y⟩
  have h : closedBall (0 : Fin n → ℝ) (b p) = (fun u => b p • u) '' closedBall 0 1 := by
    have h := smul_unitClosedBall_of_nonneg (E := Fin n → ℝ) (hb0 p)
    exact h.symm
  constructor
  · rintro ⟨x, hx, hxy⟩
    change x ∈ closedBall 0 (b p) at hx
    rw [h] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨((p, y), ⟨u, hu⟩), hxy, rfl⟩
  · rintro ⟨⟨w, u⟩, hw, rfl⟩
    change e p (b p • u.1) = y at hw
    exact ⟨b p • u.1, h ▸ mem_image_of_mem _ u.2, hw⟩

end Family

def radius (k : (Fin n → ℝ) → (Fin n → ℝ)) (a : ℝ) : ℝ :=
  sInf ((fun u => ‖k (a • u)‖) '' sphere (0 : Fin n → ℝ) 1)

section Radius

variable [NeZero n] {k : (Fin n → ℝ) → (Fin n → ℝ)}

theorem sphere_one_nonempty : (sphere (0 : Fin n → ℝ) 1).Nonempty :=
  NormedSpace.sphere_nonempty.mpr zero_le_one

theorem radius_le {a : ℝ} (ha : 0 ≤ a) {x : Fin n → ℝ} (hx : ‖x‖ = a) :
    radius k a ≤ ‖k x‖ := by
  have hbdd : BddBelow ((fun u => ‖k (a • u)‖) '' sphere (0 : Fin n → ℝ) 1) :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact norm_nonneg _⟩
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ sphere (0 : Fin n → ℝ) 1, x = a • u := by
    rcases ha.lt_or_eq with h | h
    · refine ⟨a⁻¹ • x, ?_, (smul_inv_smul₀ h.ne' x).symm⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg ha, hx,
        inv_mul_cancel₀ h.ne']
    · obtain ⟨u, hu⟩ := sphere_one_nonempty (n := n)
      refine ⟨u, hu, ?_⟩
      rw [← h, zero_smul]
      exact norm_eq_zero.mp (hx.trans h.symm)
  exact csInf_le hbdd ⟨u, hu, rfl⟩

omit [NeZero n] in
theorem radius_nonneg (a : ℝ) : 0 ≤ radius k a :=
  Real.sInf_nonneg (by rintro _ ⟨u, -, rfl⟩; exact norm_nonneg _)

theorem exists_radius_eq {a : ℝ} (ha : 0 ≤ a) (hk : ContinuousOn k (closedBall 0 a)) :
    ∃ x : Fin n → ℝ, ‖x‖ = a ∧ ‖k x‖ = radius k a := by
  have hm : MapsTo (fun u => a • u) (sphere (0 : Fin n → ℝ) 1) (closedBall 0 a) := fun u hu => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ha,
      mem_sphere_zero_iff_norm.mp hu, mul_one]
  have hc : IsCompact ((fun u => ‖k (a • u)‖) '' sphere (0 : Fin n → ℝ) 1) :=
    (isCompact_sphere _ _).image_of_continuousOn
      (hk.comp (continuous_const_smul a).continuousOn hm).norm
  obtain ⟨u, hu, h⟩ := hc.sInf_mem (sphere_one_nonempty.image _)
  refine ⟨a • u, ?_, h⟩
  rw [norm_smul, Real.norm_of_nonneg ha, mem_sphere_zero_iff_norm.mp hu, mul_one]

theorem radius_pos {a : ℝ} (ha : 0 < a) (hk : ContinuousOn k (closedBall 0 a))
    (hi : InjOn k (closedBall 0 a)) (h0 : k 0 = 0) : 0 < radius k a := by
  obtain ⟨x, hx, h⟩ := exists_radius_eq ha.le hk
  rw [← h, norm_pos_iff]
  intro hkx
  have : x = 0 := hi (mem_closedBall_zero_iff.mpr hx.le) (mem_closedBall_self ha.le)
    (hkx.trans h0.symm)
  rw [this, norm_zero] at hx
  exact ha.ne hx

theorem closedBall_radius_subset {a : ℝ} (ha : 0 ≤ a) (hk : ContinuousOn k (closedBall 0 a))
    (hi : InjOn k (closedBall 0 a)) (h0 : k 0 = 0) :
    closedBall 0 (radius k a) ⊆ k '' closedBall 0 a := by
  rcases ha.lt_or_eq with ha' | rfl
  swap
  · have h : radius k 0 = 0 := le_antisymm
      (by simpa [h0] using radius_le (k := k) le_rfl (x := (0 : Fin n → ℝ)) norm_zero)
      (radius_nonneg _)
    rw [h, closedBall_zero, image_singleton, h0]
  have hm : 0 < radius k a := radius_pos ha' hk hi h0
  have hcl : IsClosed (k '' closedBall 0 a) :=
    ((isCompact_closedBall _ _).image_of_continuousOn hk).isClosed
  have hball : ball 0 (radius k a) ⊆ k '' ball 0 a := by
    refine (convex_ball _ _).isPreconnected.subset_left_of_subset_union
      (OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl (hk.mono ball_subset_closedBall)
        (hi.mono ball_subset_closedBall) isOpen_ball) hcl.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) ?_
      ⟨0, mem_ball_self hm, 0, mem_ball_self ha', h0⟩
    intro y hy
    by_cases h : y ∈ k '' closedBall 0 a
    · obtain ⟨x, hx, rfl⟩ := h
      rcases (mem_closedBall_zero_iff.mp hx).lt_or_eq with hlt | heq
      · exact Or.inl ⟨x, mem_ball_zero_iff.mpr hlt, rfl⟩
      · exact absurd (mem_ball_zero_iff.mp hy) (not_lt.mpr (radius_le ha heq))
    · exact Or.inr h
  rw [← closure_ball _ hm.ne']
  exact closure_minimal (hball.trans (image_mono ball_subset_closedBall)) hcl

theorem closedBall_subset_image_iff {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hk : ContinuousOn k (closedBall 0 a)) (hi : InjOn k (closedBall 0 a)) (h0 : k 0 = 0) :
    closedBall 0 r ⊆ k '' closedBall 0 a ↔ r ≤ radius k a := by
  refine ⟨fun h => ?_, fun h => (closedBall_subset_closedBall h).trans
    (closedBall_radius_subset ha hk hi h0)⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x, hx, hkx⟩ := exists_radius_eq ha hk
  have hxa : x ∈ closedBall (0 : Fin n → ℝ) a := mem_closedBall_zero_iff.mpr hx.le
  have hr0 : 0 < r := lt_of_le_of_lt (radius_nonneg _) hlt
  have ha' : 0 < a := by
    rcases ha.lt_or_eq with h' | h'
    · exact h'
    obtain ⟨u, hu⟩ := NormedSpace.sphere_nonempty (x := (0 : Fin n → ℝ)).mpr hr
    obtain ⟨z, hz, hzu⟩ := h (sphere_subset_closedBall hu)
    rw [← h', closedBall_zero, mem_singleton_iff] at hz
    rw [hz, h0] at hzu
    rw [← hzu, mem_sphere_zero_iff_norm, norm_zero] at hu
    exact absurd hu.symm hr0.ne'
  let l : (Fin n → ℝ) → (Fin n → ℝ) := invFunOn k (closedBall 0 a)
  have hl : ∀ y ∈ ball (0 : Fin n → ℝ) r, l y ∈ closedBall 0 a ∧ k (l y) = y := fun y hy =>
    invFunOn_pos (h (ball_subset_closedBall hy))
  have hli : InjOn l (ball 0 r) := fun y hy z hz e => by
    rw [← (hl y hy).2, ← (hl z hz).2, e]
  have hlc : ContinuousOn l (ball 0 r) := by
    have : CompactSpace (closedBall (0 : Fin n → ℝ) a) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hemb : IsClosedEmbedding ((closedBall (0 : Fin n → ℝ) a).domRestrict k) :=
      (continuousOn_iff_continuous_domRestrict.mp hk).isClosedEmbedding
        (fun y z e => Subtype.ext (hi y.2 z.2 e))
    rw [continuousOn_iff_continuous_domRestrict]
    let m : ball (0 : Fin n → ℝ) r → closedBall (0 : Fin n → ℝ) a := fun y =>
      ⟨l y.1, (hl y.1 y.2).1⟩
    have hm : Continuous m := by
      rw [hemb.isInducing.continuous_iff]
      exact continuous_subtype_val.congr fun y => ((hl y.1 y.2).2).symm
    exact continuous_subtype_val.comp hm
  have hopen : IsOpen (l '' ball 0 r) :=
    OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl hlc hli isOpen_ball
  have hsub : l '' ball 0 r ⊆ closedBall 0 a := image_subset_iff.mpr fun y hy => (hl y hy).1
  have hkxr : k x ∈ ball (0 : Fin n → ℝ) r := mem_ball_zero_iff.mpr (hkx.trans_lt hlt)
  have hlx : l (k x) = x := hi (hl _ hkxr).1 hxa (hl _ hkxr).2
  have hint : x ∈ interior (closedBall (0 : Fin n → ℝ) a) :=
    interior_maximal hsub hopen ⟨k x, hkxr, hlx⟩
  rw [interior_closedBall _ ha'.ne', mem_ball_zero_iff, hx] at hint
  exact lt_irrefl _ hint

theorem radius_strictMono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hk : ContinuousOn k (closedBall 0 b)) (hi : InjOn k (closedBall 0 b)) (h0 : k 0 = 0) :
    radius k a < radius k b := by
  have hsa : closedBall (0 : Fin n → ℝ) a ⊆ closedBall 0 b := closedBall_subset_closedBall hab.le
  have hsub : closedBall 0 (radius k a) ⊆ k '' ball 0 b :=
    (closedBall_radius_subset ha (hk.mono hsa) (hi.mono hsa) h0).trans
      (image_mono (closedBall_subset_ball hab))
  have hopen : IsOpen (k '' ball 0 b) :=
    OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl (hk.mono ball_subset_closedBall)
      (hi.mono ball_subset_closedBall) isOpen_ball
  obtain ⟨δ, hδ, h⟩ :=
    (isCompact_closedBall (0 : Fin n → ℝ) (radius k a)).exists_cthickening_subset_open hopen hsub
  rw [cthickening_closedBall hδ.le (radius_nonneg _)] at h
  have := (closedBall_subset_image_iff (ha.trans hab.le) (add_nonneg hδ.le (radius_nonneg _))
    hk hi h0).mp (h.trans (image_mono ball_subset_closedBall))
  linarith

end Radius

def radial (ρ : ℝ → ℝ) (x : Fin n → ℝ) : Fin n → ℝ := (ρ ‖x‖ / ‖x‖) • x

theorem norm_radial {ρ : ℝ → ℝ} (h0 : ρ 0 = 0) (hρ : ∀ s, 0 ≤ s → 0 ≤ ρ s) (x : Fin n → ℝ) :
    ‖radial ρ x‖ = ρ ‖x‖ := by
  by_cases hx : x = 0
  · simp [radial, hx, h0]
  · rw [radial, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (hρ _ (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

theorem radial_radial {ρ ρ' : ℝ → ℝ} (hρ : ∀ s, 0 < s → 0 < ρ' s)
    (hinv : ∀ s, 0 < s → ρ (ρ' s) = s) (x : Fin n → ℝ) : radial ρ (radial ρ' x) = x := by
  by_cases hx : x = 0
  · simp [radial, hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h : ‖radial ρ' x‖ = ρ' ‖x‖ := by
    rw [radial, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (hρ _ hn).le,
      div_mul_cancel₀ _ hn.ne']
  rw [radial, h, hinv _ hn, radial, smul_smul]
  have : ‖x‖ / ρ' ‖x‖ * (ρ' ‖x‖ / ‖x‖) = 1 := by
    have := (hρ _ hn).ne'
    field_simp
  rw [this, one_smul]

theorem radial_of_eq {ρ : ℝ → ℝ} {x : Fin n → ℝ} (h : ρ ‖x‖ = ‖x‖) : radial ρ x = x := by
  by_cases hx : x = 0
  · simp [radial, hx]
  · rw [radial, h, div_self (norm_ne_zero_iff.mpr hx), one_smul]

theorem continuous_radial {Q : Type*} [TopologicalSpace Q] {ρ : Q → ℝ → ℝ} {x : Q → Fin n → ℝ}
    (hρ : Continuous fun w : Q × ℝ => ρ w.1 w.2) (h0 : ∀ q, ρ q 0 = 0)
    (hx : Continuous x) : Continuous fun q => radial (ρ q) (x q) := by
  have hρx : Continuous fun q => ρ q ‖x q‖ := hρ.comp (continuous_id.prodMk hx.norm)
  refine continuous_iff_continuousAt.mpr fun q₀ => ?_
  by_cases hq : x q₀ = 0
  · have h₀ : radial (ρ q₀) (x q₀) = 0 := by simp [radial, hq]
    rw [ContinuousAt, h₀]
    have habs : Tendsto (fun q => |ρ q ‖x q‖|) (𝓝 q₀) (𝓝 0) := by
      have := (hρx.abs).tendsto q₀
      rwa [show |ρ q₀ ‖x q₀‖| = 0 by rw [hq, norm_zero, h0, abs_zero]] at this
    refine squeeze_zero_norm (fun q => ?_) habs
    by_cases hx0 : x q = 0
    · simp [radial, hx0]
    · rw [radial, norm_smul, norm_div, norm_norm, Real.norm_eq_abs,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx0)]
  · exact (hρx.continuousAt.div hx.norm.continuousAt (norm_ne_zero_iff.mpr hq)).smul
      hx.continuousAt

def profile (a b c d r : ℝ) : ℝ := r + (c - b) * max 0 (min ((r - a) / (b - a)) ((d - r) / (d - b)))

section Profile

variable {a b c d r : ℝ} (hab : a < b) (hbd : b < d)
include hab hbd

omit hbd in
theorem profile_of_le (hr : r ≤ a) : profile a b c d r = r := by
  have h : (r - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [profile, max_eq_left ((min_le_left _ _).trans h), mul_zero, add_zero]

omit hab in
theorem profile_of_ge (hr : d ≤ r) : profile a b c d r = r := by
  have h : (d - r) / (d - b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [profile, max_eq_left ((min_le_right _ _).trans h), mul_zero, add_zero]

theorem profile_of_mem_left (h₁ : a ≤ r) (h₂ : r ≤ b) :
    profile a b c d r = a + (r - a) * ((c - a) / (b - a)) := by
  have hb : 0 < b - a := by linarith
  have hd : 0 < d - b := by linarith
  have h0 : 0 ≤ (r - a) / (b - a) := div_nonneg (by linarith) hb.le
  have h1 : (r - a) / (b - a) ≤ 1 := (div_le_one hb).mpr (by linarith)
  have h2 : 1 ≤ (d - r) / (d - b) := (one_le_div hd).mpr (by linarith)
  rw [profile, min_eq_left (h1.trans h2), max_eq_right h0]
  field_simp
  ring

theorem profile_of_mem_right (h₁ : b ≤ r) (h₂ : r ≤ d) :
    profile a b c d r = c + (r - b) * ((d - c) / (d - b)) := by
  have hb : 0 < b - a := by linarith
  have hd : 0 < d - b := by linarith
  have h0 : 0 ≤ (d - r) / (d - b) := div_nonneg (by linarith) hd.le
  have h1 : (d - r) / (d - b) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have h2 : 1 ≤ (r - a) / (b - a) := (one_le_div hb).mpr (by linarith)
  rw [profile, min_eq_right (h1.trans h2), max_eq_right h0]
  field_simp
  ring

theorem profile_profile (hac : a < c) (hcd : c < d) (r : ℝ) :
    profile a c b d (profile a b c d r) = r := by
  have hb : 0 < b - a := by linarith
  have hd : 0 < d - b := by linarith
  have hc : 0 < c - a := by linarith
  have hdc : 0 < d - c := by linarith
  rcases le_total r a with h | h
  · rw [profile_of_le hab h, profile_of_le hac h]
  rcases le_total r b with h' | h'
  · have h₁ : a ≤ a + (r - a) * ((c - a) / (b - a)) :=
      le_add_of_nonneg_right (mul_nonneg (by linarith) (div_nonneg hc.le hb.le))
    have h₂ : a + (r - a) * ((c - a) / (b - a)) ≤ c := by
      have : (r - a) * ((c - a) / (b - a)) ≤ (b - a) * ((c - a) / (b - a)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc.le hb.le)
      rw [mul_div_cancel₀ _ hb.ne'] at this
      linarith
    rw [profile_of_mem_left hab hbd h h', profile_of_mem_left hac hcd h₁ h₂]
    field_simp
    ring
  rcases le_total r d with h'' | h''
  · have h₁ : c ≤ c + (r - b) * ((d - c) / (d - b)) :=
      le_add_of_nonneg_right (mul_nonneg (by linarith) (div_nonneg hdc.le hd.le))
    have h₂ : c + (r - b) * ((d - c) / (d - b)) ≤ d := by
      have : (r - b) * ((d - c) / (d - b)) ≤ (d - b) * ((d - c) / (d - b)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hdc.le hd.le)
      rw [mul_div_cancel₀ _ hd.ne'] at this
      linarith
    rw [profile_of_mem_right hab hbd h' h'', profile_of_mem_right hac hcd h₁ h₂]
    field_simp
    ring
  · rw [profile_of_ge hbd h'', profile_of_ge hcd h'']

theorem profile_le_of_le (hac : a < c) (hr : r ≤ b) : profile a b c d r ≤ c := by
  rcases le_total r a with h | h
  · rw [profile_of_le hab h]; exact h.trans hac.le
  rw [profile_of_mem_left hab hbd h hr]
  have hb : 0 < b - a := by linarith
  have : (r - a) * ((c - a) / (b - a)) ≤ (b - a) * ((c - a) / (b - a)) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by linarith) hb.le)
  rw [mul_div_cancel₀ _ hb.ne'] at this
  linarith

omit hbd in
theorem profile_zero (ha : 0 ≤ a) : profile a b c d 0 = 0 :=
  profile_of_le hab ha

theorem profile_pos (ha : 0 ≤ a) (hac : a < c) (hr : 0 < r) (hcd : c < d) :
    0 < profile a b c d r := by
  rcases le_total r a with h | h
  · rwa [profile_of_le hab h]
  rcases le_total r b with h' | h'
  · rw [profile_of_mem_left hab hbd h h']
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg ha'
        (mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith)))
    · exact add_pos_of_nonneg_of_pos ha
        (mul_pos (by linarith) (div_pos (by linarith) (by linarith)))
  rcases le_total r d with h'' | h''
  · rw [profile_of_mem_right hab hbd h' h'']
    exact add_pos_of_pos_of_nonneg (by linarith)
      (mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith)))
  · rwa [profile_of_ge hbd h'']

end Profile

theorem continuous_profile {Q : Type*} [TopologicalSpace Q] {a b c d r : Q → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (hr : Continuous r) (hab : ∀ q, a q < b q) (hbd : ∀ q, b q < d q) :
    Continuous fun q => profile (a q) (b q) (c q) (d q) (r q) :=
  hr.add ((hc.sub hb).mul (continuous_const.max
    (((hr.sub ha).div (hb.sub ha) fun q => (sub_pos.mpr (hab q)).ne').min
      ((hd.sub hr).div (hd.sub hb) fun q => (sub_pos.mpr (hbd q)).ne'))))

namespace Family

variable (e : Family n P)

open Classical in
def conj (ρ : P → ℝ → ℝ) (p : P) (y : Fin n → ℝ) : Fin n → ℝ :=
  if y ∈ range (e p) then e p (radial (ρ p) (e.inv p y)) else y

theorem conj_apply (ρ : P → ℝ → ℝ) (p : P) (x : Fin n → ℝ) :
    e.conj ρ p (e p x) = e p (radial (ρ p) x) := by
  rw [conj, ite_eq_left (mem_range_self x), e.inv_apply]

theorem conj_of_notMem (ρ : P → ℝ → ℝ) (p : P) {y : Fin n → ℝ} (hy : y ∉ range (e p)) :
    e.conj ρ p y = y := ite_eq_right hy

theorem conj_of_notMem_closedBall {ρ : P → ℝ → ℝ} {p : P} {B : ℝ} (hB : ∀ s, B ≤ s → ρ p s = s)
    {y : Fin n → ℝ} (hy : y ∉ e p '' closedBall 0 B) : e.conj ρ p y = y := by
  by_cases h : y ∈ range (e p)
  · obtain ⟨x, rfl⟩ := h
    have hx : B ≤ ‖x‖ := by
      by_contra hx
      exact hy ⟨x, mem_closedBall_zero_iff.mpr (not_le.mp hx).le, rfl⟩
    rw [e.conj_apply, radial_of_eq (hB _ hx)]
  · exact e.conj_of_notMem ρ p h

theorem conj_conj {ρ ρ' : P → ℝ → ℝ} {p : P} (hρ : ∀ s, 0 < s → 0 < ρ' p s)
    (hinv : ∀ s, 0 < s → ρ p (ρ' p s) = s) (y : Fin n → ℝ) :
    e.conj ρ p (e.conj ρ' p y) = y := by
  by_cases h : y ∈ range (e p)
  · obtain ⟨x, rfl⟩ := h
    rw [e.conj_apply, e.conj_apply, radial_radial hρ hinv]
  · rw [e.conj_of_notMem ρ' p h, e.conj_of_notMem ρ p h]

theorem continuous_conj {Q : Type*} [TopologicalSpace Q] {g : Q → P} (hg : Continuous g)
    {ρ : Q → ℝ → ℝ} (hρ : Continuous fun w : Q × ℝ => ρ w.1 w.2) (h0 : ∀ q, ρ q 0 = 0)
    {B : Q → ℝ} (hB : Continuous B) (hB0 : ∀ q, 0 ≤ B q) (hid : ∀ q s, B q ≤ s → ρ q s = s)
    {y : Q → Fin n → ℝ} (hy : Continuous y) {σ : P → ℝ → ℝ} {f : Q → Fin n → ℝ}
    (hσ : ∀ q, σ (g q) = ρ q) (hf : ∀ q, f q = e.conj σ (g q) (y q)) : Continuous f := by
  let O₁ : Set Q := (fun q => (g q, y q)) ⁻¹' e.graph
  let O₂ : Set Q := (fun q => (q, y q)) ⁻¹'
    {w : Q × (Fin n → ℝ) | w.2 ∈ e (g w.1) '' closedBall 0 (B w.1)}ᶜ
  have hO₁ : IsOpen O₁ := e.isOpen_graph.preimage (hg.prodMk hy)
  have hO₂ : IsOpen O₂ := by
    let e' : Family n Q :=
      ⟨fun q => e (g q), e.continuous_uncurry.comp
        ((hg.comp continuous_fst).prodMk continuous_snd), fun q => e.injective _,
        fun q => e.map_zero _⟩
    exact (e'.isClosed_image_closedBall hB hB0).isOpen_compl.preimage (continuous_id.prodMk hy)
  have hcover : O₁ ∪ O₂ = univ := by
    refine eq_univ_of_forall fun q => ?_
    by_cases h : y q ∈ range (e (g q))
    · exact Or.inl h
    · exact Or.inr fun ⟨x, _, hx⟩ => h ⟨x, hx⟩
  have h₁ : ContinuousOn f O₁ := by
    have hi : ContinuousOn (fun q => e.inv (g q) (y q)) O₁ :=
      e.continuousOn_inv.comp (hg.prodMk hy).continuousOn fun q hq => hq
    have hr : ContinuousOn (fun q => radial (ρ q) (e.inv (g q) (y q))) O₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_radial (Q := O₁) (ρ := fun q => ρ q.1)
        (hρ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
        (fun q => h0 _) hi.domRestrict
    refine (e.continuous_uncurry.comp_continuousOn (hg.continuousOn.prodMk hr)).congr
      fun q hq => ?_
    rw [hf, conj, ite_eq_left (show y q ∈ range (e (g q)) from hq), hσ]
    rfl
  have h₂ : ContinuousOn f O₂ := hy.continuousOn.congr fun q hq => by
    rw [hf]
    exact e.conj_of_notMem_closedBall (B := B q) (fun s hs => by rw [hσ]; exact hid q s hs) hq
  rw [← continuousOn_univ, ← hcover]
  exact h₁.union_of_isOpen h₂ hO₁ hO₂

end Family

structure Isotopy (n : ℕ) (P : Type*) [TopologicalSpace P] where
  toFun : P → ℝ → (Fin n → ℝ) → (Fin n → ℝ)
  invFun : P → ℝ → (Fin n → ℝ) → (Fin n → ℝ)
  continuous_toFun : Continuous fun w : P × ℝ × (Fin n → ℝ) => toFun w.1 w.2.1 w.2.2
  left_inv : ∀ p t y, invFun p t (toFun p t y) = y
  right_inv : ∀ p t y, toFun p t (invFun p t y) = y
  zero : ∀ p y, toFun p 0 y = y

section Lemma

variable [NeZero n] (g h : Family n P) (hsub : ∀ p, range (h p) ⊆ range (g p))

def pull (p : P) (x : Fin n → ℝ) : Fin n → ℝ := g.inv p (h p x)

include hsub

omit [NeZero n] in
theorem apply_pull (p : P) (x : Fin n → ℝ) : g p (pull g h p x) = h p x :=
  g.apply_inv (hsub p (mem_range_self x))

omit [NeZero n] in
theorem continuous_pull : Continuous fun w : P × (Fin n → ℝ) => pull g h w.1 w.2 :=
  g.continuousOn_inv.comp_continuous (continuous_fst.prodMk h.continuous_uncurry)
    fun w => hsub w.1 (mem_range_self w.2)

omit [NeZero n] in
theorem injective_pull (p : P) : Injective (pull g h p) := fun x y hxy => by
  have := congrArg (g p) hxy
  rw [apply_pull g h hsub, apply_pull g h hsub] at this
  exact h.injective p this

omit [NeZero n] hsub in
theorem pull_zero (p : P) : pull g h p 0 = 0 := by
  rw [pull, h.map_zero, g.inv_zero]

theorem image_closedBall_subset_iff {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (p : P) :
    g p '' closedBall 0 r ⊆ h p '' closedBall 0 a ↔ r ≤ radius (pull g h p) a := by
  have e : h p '' closedBall 0 a = g p '' (pull g h p '' closedBall 0 a) := by
    rw [image_image]
    exact image_congr fun x _ => (apply_pull g h hsub p x).symm
  rw [e, image_subset_image_iff (g.injective p)]
  exact closedBall_subset_image_iff ha hr
    ((continuous_pull g h hsub).comp (Continuous.prodMk_right p)).continuousOn
    (injective_pull g h hsub p).injOn (pull_zero g h p)

omit [NeZero n] in
theorem continuous_radius_pull {a : P → ℝ} (ha : Continuous a) :
    Continuous fun p => radius (pull g h p) (a p) := by
  refine (isCompact_sphere (0 : Fin n → ℝ) 1).continuous_sInf
    (f := fun p u => ‖pull g h p (a p • u)‖) ?_
  exact ((continuous_pull g h hsub).comp
    (continuous_fst.prodMk ((ha.comp continuous_fst).smul continuous_snd))).norm

omit hsub

theorem exists_isotopy (hsub : ∀ p, range (h p) ⊆ range (g p)) {a b c d : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hcd : c < d) (hbc : ∀ p, h p '' closedBall 0 b ⊆ g p '' closedBall 0 c) :
    ∃ φ : Isotopy n P,
      (∀ p, g p '' closedBall 0 c ⊆ φ.toFun p 1 '' (h p '' closedBall 0 b)) ∧
      (∀ p t, ∀ y ∉ g p '' closedBall 0 d, φ.toFun p t y = y) ∧
      ∀ p t, ∀ y ∈ h p '' closedBall 0 a, φ.toFun p t y = y := by
  have hb0 : 0 ≤ b := ha.trans hab.le
  let a' : P → ℝ := fun p => radius (pull g h p) a
  let b' : P → ℝ := fun p => radius (pull g h p) b
  have hk : ∀ p, Continuous (pull g h p) := fun p =>
    (continuous_pull g h hsub).comp (Continuous.prodMk_right p)
  have ha'c : Continuous a' := continuous_radius_pull g h hsub continuous_const
  have hb'c : Continuous b' := continuous_radius_pull g h hsub continuous_const
  have ha'0 : ∀ p, 0 ≤ a' p := fun p => radius_nonneg _
  have hab' : ∀ p, a' p < b' p := fun p =>
    radius_strictMono ha hab (hk p).continuousOn (injective_pull g h hsub p).injOn
      (pull_zero g h p)
  have hgb' : ∀ p, g p '' closedBall 0 (b' p) ⊆ h p '' closedBall 0 b := fun p =>
    (image_closedBall_subset_iff g h hsub hb0 (radius_nonneg _) p).mpr le_rfl
  have hga' : ∀ p, g p '' closedBall 0 (a' p) ⊆ h p '' closedBall 0 a := fun p =>
    (image_closedBall_subset_iff g h hsub ha (radius_nonneg _) p).mpr le_rfl
  have hb'c' : ∀ p, b' p ≤ c := fun p => by
    have h₁ : closedBall (0 : Fin n → ℝ) (b' p) ⊆ closedBall 0 c :=
      (image_subset_image_iff (g.injective p)).mp ((hgb' p).trans (hbc p))
    obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := (0 : Fin n → ℝ)).mpr (radius_nonneg
      (k := pull g h p) b)
    have := mem_closedBall_zero_iff.mp (h₁ (sphere_subset_closedBall hx))
    rwa [mem_sphere_zero_iff_norm.mp hx] at this
  have hσ : ∃ (σ τ : P → (Fin n → ℝ) → (Fin n → ℝ)),
      Continuous (fun w : P × (Fin n → ℝ) => σ w.1 w.2) ∧
      Continuous (fun w : P × (Fin n → ℝ) => τ w.1 w.2) ∧
      (∀ p y, τ p (σ p y) = y) ∧ (∀ p y, σ p (τ p y) = y) ∧
      (∀ p, ∀ y ∉ h p '' closedBall 0 b, σ p y = y ∧ τ p y = y) ∧
      (∀ p, ∀ y ∈ h p '' closedBall 0 a, σ p y ∈ g p '' closedBall 0 (a' p)) := by
    rcases ha.lt_or_eq with ha' | ha'
    swap
    · refine ⟨fun _ y => y, fun _ y => y, continuous_snd, continuous_snd, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun p y hy => ?_⟩
      rw [← ha', closedBall_zero, image_singleton, h.map_zero, mem_singleton_iff] at hy
      refine ⟨0, mem_closedBall_self (ha'0 p), ?_⟩
      rw [g.map_zero, hy]
    have hpos : ∀ p, 0 < a' p := fun p =>
      radius_pos ha' (hk p).continuousOn (injective_pull g h hsub p).injOn (pull_zero g h p)
    let k₂ : P → (Fin n → ℝ) → (Fin n → ℝ) := fun p x => h.inv p (g p x)
    have hgh : ∀ p, ∀ x ∈ closedBall (0 : Fin n → ℝ) (a' p), g p x ∈ h p '' closedBall 0 a :=
      fun p x hx => hga' p ⟨x, hx, rfl⟩
    have hk₂c : ContinuousOn (fun w : P × (Fin n → ℝ) => k₂ w.1 w.2)
        {w | g w.1 w.2 ∈ range (h w.1)} :=
      h.continuousOn_inv.comp (continuous_fst.prodMk g.continuous_uncurry).continuousOn
        fun w hw => hw
    have hk₂ : ∀ p, ContinuousOn (k₂ p) (closedBall 0 (a' p)) := fun p =>
      hk₂c.comp (Continuous.prodMk_right p).continuousOn fun x hx =>
        image_subset_range _ _ (hgh p x hx)
    have hk₂i : ∀ p, InjOn (k₂ p) (closedBall 0 (a' p)) := fun p x hx y hy hxy => by
      refine g.injective p ?_
      rw [← h.apply_inv (image_subset_range _ _ (hgh p x hx)),
        ← h.apply_inv (image_subset_range _ _ (hgh p y hy))]
      exact congrArg (h p) hxy
    have hk₂0 : ∀ p, k₂ p 0 = 0 := fun p => by
      change h.inv p (g p 0) = 0
      rw [g.map_zero, h.inv_zero]
    let a'' : P → ℝ := fun p => radius (k₂ p) (a' p)
    have ha''c : Continuous a'' := by
      have : CompactSpace (sphere (0 : Fin n → ℝ) 1) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
      have e : a'' = fun p =>
          sInf ((fun u : sphere (0 : Fin n → ℝ) 1 => ‖k₂ p (a' p • u.1)‖) '' univ) := by
        funext p
        change sInf _ = sInf _
        rw [image_univ]
        exact congrArg sInf (image_eq_range _ _)
      rw [e]
      refine isCompact_univ.continuous_sInf
        (f := fun p (u : sphere (0 : Fin n → ℝ) 1) => ‖k₂ p (a' p • u.1)‖) ?_
      have hm : Continuous fun w : P × sphere (0 : Fin n → ℝ) 1 => (w.1, a' w.1 • w.2.1) :=
        continuous_fst.prodMk ((ha'c.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))
      refine (hk₂c.comp_continuous hm fun w => ?_).norm
      refine image_subset_range _ _ (hgh w.1 _ ?_)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (ha'0 _),
        mem_sphere_zero_iff_norm.mp w.2.2, mul_one]
    have ha''0 : ∀ p, 0 < a'' p := fun p => radius_pos (hpos p) (hk₂ p) (hk₂i p) (hk₂0 p)
    have hsubk : ∀ p, closedBall 0 (a'' p) ⊆ k₂ p '' closedBall 0 (a' p) := fun p =>
      closedBall_radius_subset (ha'0 p) (hk₂ p) (hk₂i p) (hk₂0 p)
    have hk₂a : ∀ p, k₂ p '' closedBall 0 (a' p) ⊆ closedBall 0 a := fun p => by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hgh p x hx
      change h.inv p (g p x) ∈ _
      rw [← hzx, h.inv_apply]
      exact hz
    have ha''a : ∀ p, a'' p ≤ a := fun p => by
      obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := (0 : Fin n → ℝ)).mpr (ha''0 p).le
      have := mem_closedBall_zero_iff.mp
        (hk₂a p (hsubk p (sphere_subset_closedBall hx)))
      rwa [mem_sphere_zero_iff_norm.mp hx] at this
    have ha''b : ∀ p, a'' p < b := fun p => (ha''a p).trans_lt hab
    let ρ : P → ℝ → ℝ := fun p s => profile 0 a (a'' p) b s
    let ρ' : P → ℝ → ℝ := fun p s => profile 0 (a'' p) a b s
    have hρc : Continuous fun w : (P × (Fin n → ℝ)) × ℝ => ρ w.1.1 w.2 :=
      continuous_profile continuous_const continuous_const
        (ha''c.comp (continuous_fst.comp continuous_fst)) continuous_const continuous_snd
        (fun _ => ha') (fun _ => hab)
    have hρ'c : Continuous fun w : (P × (Fin n → ℝ)) × ℝ => ρ' w.1.1 w.2 :=
      continuous_profile continuous_const (ha''c.comp (continuous_fst.comp continuous_fst))
        continuous_const continuous_const continuous_snd (fun w => ha''0 w.1.1)
        (fun w => ha''b w.1.1)
    have hρ0 : ∀ p, ρ p 0 = 0 := fun p => profile_zero ha' le_rfl
    have hρ'0 : ∀ p, ρ' p 0 = 0 := fun p => profile_zero (ha''0 p) le_rfl
    have hρid : ∀ p s, b ≤ s → ρ p s = s := fun p s hs => profile_of_ge hab hs
    have hρ'id : ∀ p s, b ≤ s → ρ' p s = s := fun p s hs => profile_of_ge (ha''b p) hs
    refine ⟨fun p y => h.conj ρ p y, fun p y => h.conj ρ' p y, ?_, ?_, fun p y => ?_,
      fun p y => ?_, fun p y hy => ⟨?_, ?_⟩, fun p y hy => ?_⟩
    · exact h.continuous_conj (Q := P × (Fin n → ℝ)) (g := Prod.fst) continuous_fst
        (ρ := fun q => ρ q.1) hρc (fun q => hρ0 _) (B := fun _ => b) continuous_const
        (fun _ => hb0) (fun q => hρid _) (y := Prod.snd) continuous_snd (σ := ρ)
        (fun _ => rfl) (fun _ => rfl)
    · exact h.continuous_conj (Q := P × (Fin n → ℝ)) (g := Prod.fst) continuous_fst
        (ρ := fun q => ρ' q.1) hρ'c (fun q => hρ'0 _) (B := fun _ => b) continuous_const
        (fun _ => hb0) (fun q => hρ'id _) (y := Prod.snd) continuous_snd (σ := ρ')
        (fun _ => rfl) (fun _ => rfl)
    · exact h.conj_conj (fun s hs => profile_pos ha' hab le_rfl (ha''0 p) hs (ha''b p))
        (fun s _ => profile_profile ha' hab (ha''0 p) (ha''b p) s) y
    · exact h.conj_conj
        (fun s hs => profile_pos (ha''0 p) (ha''b p) le_rfl ha' hs hab)
        (fun s _ => profile_profile (ha''0 p) (ha''b p) ha' hab s) y
    · exact h.conj_of_notMem_closedBall (hρid p) hy
    · exact h.conj_of_notMem_closedBall (hρ'id p) hy
    · obtain ⟨x, hx, rfl⟩ := hy
      change h.conj ρ p (h p x) ∈ _
      rw [h.conj_apply]
      have hn : ‖radial (ρ p) x‖ ≤ a'' p := by
        rw [norm_radial (hρ0 p)]
        · exact profile_le_of_le ha' hab (ha''0 p) (mem_closedBall_zero_iff.mp hx)
        · intro s hs
          rcases hs.lt_or_eq with hs' | rfl
          · exact (profile_pos ha' hab le_rfl (ha''0 p) hs' (ha''b p)).le
          · exact (hρ0 p).ge
      obtain ⟨z, hz, hzx⟩ := hsubk p (mem_closedBall_zero_iff.mpr hn)
      refine ⟨z, hz, ?_⟩
      rw [← hzx]
      exact (h.apply_inv (image_subset_range _ _ (hgh p z hz))).symm
  obtain ⟨σ, τ, hσc, hτc, hτσ, hστ, hσout, hσa⟩ := hσ
  have hσmem : ∀ (σ₁ σ₂ : P → (Fin n → ℝ) → (Fin n → ℝ)), (∀ p y, σ₂ p (σ₁ p y) = y) →
      (∀ p, ∀ y ∉ h p '' closedBall 0 b, σ₁ p y = y) →
      ∀ p, ∀ S : Set (Fin n → ℝ), h p '' closedBall 0 b ⊆ S → ∀ y ∈ S, σ₁ p y ∈ S := by
    intro σ₁ σ₂ h₂₁ hout p S hS y hy
    by_cases hyb : y ∈ h p '' closedBall 0 b
    · refine hS (by_contra fun hn => hn ?_)
      have e : σ₁ p y = y := by
        have := congrArg (σ₂ p) (hout p _ hn)
        rwa [h₂₁, h₂₁] at this
      rwa [e]
    · rwa [hout p y hyb]
  let τt : ℝ → ℝ := fun t => max 0 (min t 1)
  have hτt0 : ∀ t, 0 ≤ τt t := fun t => le_max_left _ _
  have hτt1 : ∀ t, τt t ≤ 1 := fun t => max_le zero_le_one (min_le_right _ _)
  have hτtc : Continuous τt := continuous_const.max (continuous_id.min continuous_const)
  let ct : P → ℝ → ℝ := fun p t => b' p + τt t * (c - b' p)
  have hctb : ∀ p t, b' p ≤ ct p t := fun p t =>
    le_add_of_nonneg_right (mul_nonneg (hτt0 t) (sub_nonneg.mpr (hb'c' p)))
  have hctc : ∀ p t, ct p t ≤ c := fun p t => by
    have := mul_le_mul_of_nonneg_right (hτt1 t) (sub_nonneg.mpr (hb'c' p))
    simp only [ct]
    linarith
  have hact : ∀ p t, a' p < ct p t := fun p t => (hab' p).trans_le (hctb p t)
  have hctd : ∀ p t, ct p t < d := fun p t => (hctc p t).trans_lt hcd
  have hb'd : ∀ p, b' p < d := fun p => (hb'c' p).trans_lt hcd
  have hctcont : Continuous fun w : P × ℝ => ct w.1 w.2 :=
    (hb'c.comp continuous_fst).add ((hτtc.comp continuous_snd).mul
      (continuous_const.sub (hb'c.comp continuous_fst)))
  let π : P × ℝ → ℝ → ℝ := fun w s => profile (a' w.1) (b' w.1) (ct w.1 w.2) d s
  let π' : P × ℝ → ℝ → ℝ := fun w s => profile (a' w.1) (ct w.1 w.2) (b' w.1) d s
  have hπ0 : ∀ w, π w 0 = 0 := fun w => profile_zero (hab' _) (ha'0 _)
  have hπ'0 : ∀ w, π' w 0 = 0 := fun w => profile_zero (hact _ _) (ha'0 _)
  have hπid : ∀ w s, d ≤ s → π w s = s := fun w s hs => profile_of_ge (hb'd _) hs
  have hπ'id : ∀ w s, d ≤ s → π' w s = s := fun w s hs => profile_of_ge (hctd _ _) hs
  have hd0 : ∀ p : P, 0 ≤ d := fun p => (ha'0 p).trans ((hab' p).trans (hb'd p)).le
  let e : Family n (P × ℝ) :=
    ⟨fun w => g w.1, g.continuous_uncurry.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd),
      fun w => g.injective _, fun w => g.map_zero _⟩
  have hconj : ∀ (ρ : P × ℝ → ℝ → ℝ), Continuous (fun w : (P × ℝ) × ℝ => ρ w.1 w.2) →
      (∀ w, ρ w 0 = 0) → (∀ w s, d ≤ s → ρ w s = s) →
      ∀ (y : P × ℝ × (Fin n → ℝ) → Fin n → ℝ), Continuous y →
      Continuous fun q : P × ℝ × (Fin n → ℝ) => e.conj ρ (q.1, q.2.1) (y q) := by
    intro ρ hρ hρ0 hρid y hy
    have hq : Continuous fun q : P × ℝ × (Fin n → ℝ) => (q.1, q.2.1) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    exact e.continuous_conj (g := fun q => (q.1, q.2.1)) hq (ρ := fun q => ρ (q.1, q.2.1))
      (hρ.comp ((hq.comp continuous_fst).prodMk continuous_snd)) (fun q => hρ0 _)
      (B := fun _ => d) continuous_const (fun q => hd0 q.1) (fun q => hρid _) hy (σ := ρ)
      (fun _ => rfl) (fun _ => rfl)
  have hπc : Continuous fun w : (P × ℝ) × ℝ => π w.1 w.2 :=
    continuous_profile (ha'c.comp (continuous_fst.comp continuous_fst))
      (hb'c.comp (continuous_fst.comp continuous_fst)) (hctcont.comp continuous_fst)
      continuous_const continuous_snd (fun w => hab' _) (fun w => hb'd _)
  have hπ'c : Continuous fun w : (P × ℝ) × ℝ => π' w.1 w.2 :=
    continuous_profile (ha'c.comp (continuous_fst.comp continuous_fst))
      (hctcont.comp continuous_fst) (hb'c.comp (continuous_fst.comp continuous_fst))
      continuous_const continuous_snd (fun w => hact _ _) (fun w => hctd _ _)
  have hππ' : ∀ (w : P × ℝ) (y : Fin n → ℝ), e.conj π w (e.conj π' w y) = y := fun w y =>
    e.conj_conj
      (fun s hs => profile_pos (hact _ _) (hctd _ _) (ha'0 _) (hab' _) hs (hb'd _))
      (fun s _ => profile_profile (hact _ _) (hctd _ _) (hab' _) (hb'd _) s) y
  have hπ'π : ∀ (w : P × ℝ) (y : Fin n → ℝ), e.conj π' w (e.conj π w y) = y := fun w y =>
    e.conj_conj
      (fun s hs => profile_pos (hab' _) (hb'd _) (ha'0 _) (hact _ _) hs (hctd _ _))
      (fun s _ => profile_profile (hab' _) (hb'd _) (hact _ _) (hctd _ _) s) y
  let φ : Isotopy n P :=
    { toFun := fun p t y => τ p (e.conj π (p, t) (σ p y))
      invFun := fun p t y => τ p (e.conj π' (p, t) (σ p y))
      continuous_toFun := by
        have h₁ : Continuous fun q : P × ℝ × (Fin n → ℝ) => σ q.1 q.2.2 :=
          hσc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
        exact hτc.comp (continuous_fst.prodMk (hconj π hπc hπ0 hπid _ h₁))
      left_inv := fun p t y => by
        rw [hστ, hπ'π, hτσ]
      right_inv := fun p t y => by
        rw [hστ, hππ', hτσ]
      zero := fun p y => by
        have h : e.conj π (p, 0) (σ p y) = σ p y := by
          have hid : ∀ x : Fin n → ℝ, radial (π (p, 0)) x = x := fun x => by
            refine radial_of_eq ?_
            have : ct p 0 = b' p := by
              have h0 : τt 0 = 0 := by simp [τt]
              simp only [ct, h0, zero_mul, add_zero]
            simp only [π, profile, this, sub_self, zero_mul, add_zero]
          by_cases hy : σ p y ∈ range (e (p, 0))
          · obtain ⟨x, hx⟩ := hy
            rw [← hx, e.conj_apply, hid]
          · exact e.conj_of_notMem _ _ hy
        rw [h, hτσ] }
  have hfix : ∀ p t (y : Fin n → ℝ), y ∉ g p '' closedBall 0 d → e.conj π (p, t) y = y :=
    fun p t y hy => e.conj_of_notMem_closedBall (p := (p, t)) (hπid (p, t)) hy
  have hbd : ∀ p, h p '' closedBall 0 b ⊆ g p '' closedBall 0 d := fun p =>
    (hbc p).trans (image_mono (closedBall_subset_closedBall hcd.le))
  refine ⟨φ, fun p y hy => ?_, fun p t y hy => ?_, fun p t y hy => ?_⟩
  · have hz : σ p y ∈ g p '' closedBall 0 c :=
      hσmem σ τ hτσ (fun p y hy => (hσout p y hy).1) p _ (hbc p) y hy
    obtain ⟨x, hx, hxz⟩ := hz
    have hinv : e.conj π' (p, 1) (σ p y) ∈ g p '' closedBall 0 (b' p) := by
      rw [← hxz]
      change e.conj π' (p, 1) (e (p, 1) x) ∈ _
      rw [e.conj_apply]
      refine ⟨_, mem_closedBall_zero_iff.mpr ?_, rfl⟩
      have h1 : ct p 1 = c := by
        have h0 : τt 1 = 1 := by simp [τt]
        simp only [ct, h0, one_mul, add_sub_cancel]
      rw [norm_radial (hπ'0 _)]
      · exact profile_le_of_le (hact _ _) (hctd _ _) (hab' _)
          ((mem_closedBall_zero_iff.mp hx).trans h1.ge)
      · intro s hs
        rcases hs.lt_or_eq with hs' | rfl
        · exact (profile_pos (hact _ _) (hctd _ _) (ha'0 _) (hab' _) hs' (hb'd _)).le
        · exact (hπ'0 _).ge
    refine ⟨τ p (e.conj π' (p, 1) (σ p y)),
      hσmem τ σ hστ (fun p y hy => (hσout p y hy).2) p _ Subset.rfl _ (hgb' p hinv), ?_⟩
    change τ p (e.conj π (p, 1) (σ p (τ p (e.conj π' (p, 1) (σ p y))))) = y
    rw [hστ, hππ', hτσ]
  · have hyb : y ∉ h p '' closedBall 0 b := fun h' => hy (hbd p h')
    change τ p (e.conj π (p, t) (σ p y)) = y
    rw [(hσout p y hyb).1, hfix p t y hy, (hσout p y hyb).2]
  · have hz : e.conj π (p, t) (σ p y) = σ p y := by
      obtain ⟨x, hx, hxz⟩ := hσa p y hy
      rw [← hxz]
      change e.conj π (p, t) (e (p, t) x) = e (p, t) x
      rw [e.conj_apply, radial_of_eq]
      exact profile_of_le (hab' _) (mem_closedBall_zero_iff.mp hx)
    change τ p (e.conj π (p, t) (σ p y)) = y
    rw [hz, hτσ]

end Lemma

abbrev Embeddings (n : ℕ) : Type :=
  {g : C(Fin n → ℝ, Fin n → ℝ) // Injective g ∧ g 0 = 0}

def family (n : ℕ) : Family n (Embeddings n) where
  toFun g x := g.1 x
  continuous_uncurry := continuous_eval.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  injective g := g.2.1
  map_zero g := g.2.2

def step (m : ℕ) (t : ℝ) : ℝ := max 0 (min 1 ((t - (1 - (2 : ℝ)⁻¹ ^ m)) * 2 ^ (m + 1)))

theorem continuous_step (m : ℕ) : Continuous (step m) :=
  continuous_const.max (continuous_const.min
    ((continuous_id.sub continuous_const).mul continuous_const))

theorem step_nonneg (m : ℕ) (t : ℝ) : 0 ≤ step m t := le_max_left _ _

theorem step_le_one (m : ℕ) (t : ℝ) : step m t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem step_eq_zero {m : ℕ} {t : ℝ} (h : t ≤ 1 - (2 : ℝ)⁻¹ ^ m) : step m t = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem step_eq_one {m : ℕ} {t : ℝ} (h : 1 - (2 : ℝ)⁻¹ ^ (m + 1) ≤ t) : step m t = 1 := by
  have e : ((1 - (2 : ℝ)⁻¹ ^ (m + 1)) - (1 - (2 : ℝ)⁻¹ ^ m)) * 2 ^ (m + 1) = 1 := by
    have h2 : (2 : ℝ)⁻¹ ^ (m + 1) * 2 ^ (m + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    have h3 : (2 : ℝ)⁻¹ ^ m = 2 * (2 : ℝ)⁻¹ ^ (m + 1) := by
      rw [pow_succ]; ring
    rw [h3]
    linear_combination h2
  have h1 : 1 ≤ (t - (1 - (2 : ℝ)⁻¹ ^ m)) * 2 ^ (m + 1) := by
    rw [← e]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [step, min_eq_left h1, max_eq_right zero_le_one]

theorem inv_two_pow_succ_le (m : ℕ) : (2 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) m.le_succ

theorem step_antitone (m : ℕ) (t : ℝ) : step (m + 1) t ≤ step m t := by
  rcases le_total t (1 - (2 : ℝ)⁻¹ ^ (m + 1)) with h | h
  · rw [step_eq_zero h]; exact step_nonneg _ _
  · rw [step_eq_one h]; exact step_le_one _ _

theorem exists_le_one_sub {t : ℝ} (ht : t < 1) : ∃ M : ℕ, t ≤ 1 - (2 : ℝ)⁻¹ ^ M := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr ht) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  exact ⟨M, by linarith⟩

section TheoremOne

variable (n) [NeZero n]

def radiusAt (g : Embeddings n) (i : ℕ) : ℝ := radius g.1 i

variable {n}

omit [NeZero n] in
theorem continuous_radiusAt (i : ℕ) : Continuous fun g : Embeddings n => radiusAt n g i := by
  refine (isCompact_sphere (0 : Fin n → ℝ) 1).continuous_sInf
    (f := fun (g : Embeddings n) u => ‖g.1 ((i : ℝ) • u)‖) ?_
  exact ((family n).continuous_uncurry.comp
    (continuous_fst.prodMk (continuous_snd.const_smul (i : ℝ)))).norm

theorem radiusAt_lt (g : Embeddings n) (i : ℕ) : radiusAt n g i < radiusAt n g (i + 1) :=
  radius_strictMono (Nat.cast_nonneg i) (by exact_mod_cast i.lt_succ_self) g.1.continuous.continuousOn
    g.2.1.injOn g.2.2

theorem radiusAt_zero (g : Embeddings n) : radiusAt n g 0 = 0 := by
  refine le_antisymm ?_ (radius_nonneg _)
  have := radius_le (k := g.1) (a := ((0 : ℕ) : ℝ)) (by simp) (x := (0 : Fin n → ℝ)) (by simp)
  simpa [radiusAt, g.2.2] using this

theorem monotone_radiusAt (g : Embeddings n) : Monotone (radiusAt n g) :=
  monotone_nat_of_le_succ fun i => (radiusAt_lt g i).le

theorem closedBall_radiusAt_subset (g : Embeddings n) (i : ℕ) :
    closedBall 0 (radiusAt n g i) ⊆ g.1 '' closedBall 0 i :=
  closedBall_radius_subset (Nat.cast_nonneg i) g.1.continuous.continuousOn g.2.1.injOn g.2.2

def segment (g : Embeddings n) (i : ℕ) (s : ℝ) : ℝ :=
  (radiusAt n g (i + 1) - radiusAt n g i) * max 0 (min (s - i) 1)

def stretch (g : Embeddings n) (s : ℝ) : ℝ := ∑ i ∈ Finset.range ⌈s⌉₊, segment g i s

omit [NeZero n] in
theorem segment_eq_zero (g : Embeddings n) {i : ℕ} {s : ℝ} (h : s ≤ i) : segment g i s = 0 := by
  rw [segment, max_eq_left ((min_le_left _ _).trans (by linarith)), mul_zero]

omit [NeZero n] in
theorem stretch_eq_sum (g : Embeddings n) {s : ℝ} {M : ℕ} (h : s ≤ M) :
    stretch g s = ∑ i ∈ Finset.range M, segment g i s := by
  refine Finset.sum_subset (Finset.range_subset_range.mpr (Nat.ceil_le.mpr h)) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  exact segment_eq_zero g (Nat.ceil_le.mp hi)

omit [NeZero n] in
theorem continuous_stretch : Continuous fun w : Embeddings n × ℝ => stretch w.1 w.2 := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt w.2
  have hc : Continuous fun v : Embeddings n × ℝ => ∑ i ∈ Finset.range M, segment v.1 i v.2 :=
    continuous_finsetSum _ fun i _ =>
      (((continuous_radiusAt (i + 1)).comp continuous_fst).sub
        ((continuous_radiusAt i).comp continuous_fst)).mul
        (continuous_const.max ((continuous_snd.sub continuous_const).min continuous_const))
  refine hc.continuousAt.congr ?_
  filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hM] with v hv
  exact (stretch_eq_sum v.1 (le_of_lt hv)).symm

theorem stretch_natCast (g : Embeddings n) (m : ℕ) : stretch g m = radiusAt n g m := by
  rw [stretch_eq_sum g le_rfl]
  have : ∀ i ∈ Finset.range m, segment g i m = radiusAt n g (i + 1) - radiusAt n g i := by
    intro i hi
    have h : (i : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hi
    rw [segment, min_eq_right (by linarith), max_eq_right zero_le_one, mul_one]
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub (radiusAt n g), radiusAt_zero, sub_zero]

theorem stretch_zero (g : Embeddings n) : stretch g 0 = 0 := by
  simpa [radiusAt_zero] using stretch_natCast g 0

theorem stretch_strictMono (g : Embeddings n) {s s' : ℝ} (hs : 0 ≤ s) (h : s < s') :
    stretch g s < stretch g s' := by
  obtain ⟨M, hM⟩ := exists_nat_gt s'
  rw [stretch_eq_sum g (h.trans hM).le, stretch_eq_sum g hM.le]
  have hd : ∀ i : ℕ, 0 ≤ radiusAt n g (i + 1) - radiusAt n g i := fun i =>
    sub_nonneg.mpr (radiusAt_lt g i).le
  refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (min_le_min (by linarith) le_rfl)) (hd i)) ⟨⌊s⌋₊, ?_, ?_⟩
  · rw [Finset.mem_range]
    exact_mod_cast (Nat.floor_le hs).trans_lt (h.trans hM)
  · refine mul_lt_mul_of_pos_left ?_ (sub_pos.mpr (radiusAt_lt g _))
    have h₁ : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs
    have h₂ : s < ⌊s⌋₊ + 1 := Nat.lt_floor_add_one s
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    exact lt_max_of_lt_right (lt_min (by linarith) (by linarith))

theorem stretch_nonneg (g : Embeddings n) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stretch g s := by
  rcases hs.lt_or_eq with h | rfl
  · exact (stretch_zero g).symm.le.trans (stretch_strictMono g le_rfl h).le
  · exact (stretch_zero g).ge

attribute [local irreducible] stretch radiusAt

def stage (g : Embeddings n) (m : ℕ) (s : ℝ) : ℝ :=
  min s m + (stretch g (max s m) - radiusAt n g m)

theorem stage_zero (g : Embeddings n) {s : ℝ} (hs : 0 ≤ s) : stage g 0 s = stretch g s := by
  simp [stage, max_eq_left hs, min_eq_right hs, radiusAt_zero]

theorem stage_of_le (g : Embeddings n) {m : ℕ} {s : ℝ} (h : s ≤ m) : stage g m s = s := by
  rw [stage, min_eq_left h, max_eq_right h, stretch_natCast, sub_self, add_zero]

theorem stage_strictMono (g : Embeddings n) (m : ℕ) {s s' : ℝ} (hs : 0 ≤ s) (h : s < s') :
    stage g m s < stage g m s' := by
  rcases le_or_gt s' m with hm | hm
  · rwa [stage_of_le g (h.le.trans hm), stage_of_le g hm]
  · refine add_lt_add_of_le_of_lt (min_le_min h.le le_rfl) (sub_lt_sub_right ?_ _)
    refine stretch_strictMono g (le_max_of_le_left hs) ?_
    rw [max_eq_left hm.le]
    exact max_lt h hm

theorem stretch_sub_le_stage (g : Embeddings n) {m M : ℕ} (hm : m ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    stretch g s - radiusAt n g M ≤ stage g m s := by
  have h₁ : stretch g s ≤ stretch g (max s m) := by
    rcases (le_max_left s (m : ℝ)).lt_or_eq with h | h
    · exact (stretch_strictMono g hs h).le
    · exact (congrArg (stretch g) h).le
  have h₂ := monotone_radiusAt g hm
  have h₃ : 0 ≤ min s (m : ℝ) := le_min hs (Nat.cast_nonneg m)
  rw [stage]
  linarith

omit [NeZero n] in
theorem continuous_stage (m : ℕ) : Continuous fun w : Embeddings n × ℝ => stage w.1 m w.2 :=
  (continuous_snd.min continuous_const).add
    ((continuous_stretch.comp (continuous_fst.prodMk (continuous_snd.max continuous_const))).sub
      ((continuous_radiusAt m).comp continuous_fst))

def interpolate (g : Embeddings n) (t : ℝ) : ℕ → ℝ → ℝ
  | 0, s => stretch g s
  | M + 1, s => interpolate g t M s + step M t * (stage g (M + 1) s - stage g M s)

def shrink (g : Embeddings n) (t s : ℝ) : ℝ := interpolate g t ⌈s⌉₊ s

theorem interpolate_stable (g : Embeddings n) (t : ℝ) {s : ℝ} {M M' : ℕ} (h : s ≤ M)
    (hM : M ≤ M') : interpolate g t M' s = interpolate g t M s := by
  induction M', hM using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have h₁ : s ≤ (k : ℝ) := h.trans (by exact_mod_cast hk)
    have h₂ : s ≤ ((k + 1 : ℕ) : ℝ) := h₁.trans (by exact_mod_cast k.le_succ)
    rw [interpolate, ih, stage_of_le g h₁, stage_of_le g h₂, sub_self, mul_zero, add_zero]

theorem shrink_eq (g : Embeddings n) (t : ℝ) {s : ℝ} {M : ℕ} (h : s ≤ M) :
    shrink g t s = interpolate g t M s :=
  (interpolate_stable g t (Nat.le_ceil s) (Nat.ceil_le.mpr h)).symm

omit [NeZero n] in
theorem continuous_interpolate (M : ℕ) :
    Continuous fun w : Embeddings n × ℝ × ℝ => interpolate w.1 w.2.1 M w.2.2 := by
  have h2 : Continuous fun w : Embeddings n × ℝ × ℝ => (w.1, w.2.2) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  induction M with
  | zero =>
    simp only [interpolate]
    exact continuous_stretch.comp h2
  | succ M ih =>
    simp only [interpolate]
    exact ih.add (((continuous_step M).comp (continuous_fst.comp continuous_snd)).mul
      (((continuous_stage (M + 1)).comp h2).sub ((continuous_stage M).comp h2)))

theorem continuous_shrink :
    Continuous fun w : Embeddings n × ℝ × ℝ => shrink w.1 w.2.1 w.2.2 := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt w.2.2
  refine (continuous_interpolate M).continuousAt.congr ?_
  filter_upwards [(isOpen_lt (continuous_snd.comp continuous_snd) continuous_const).mem_nhds hM]
    with v hv
  exact (shrink_eq v.1 v.2.1 (le_of_lt hv)).symm

theorem interpolate_spec (g : Embeddings n) (t : ℝ) {s s' : ℝ} (hs : 0 ≤ s) (h : s < s') (M : ℕ) :
    interpolate g t M s < interpolate g t M s' ∧
      step M t * (stage g M s' - stage g M s) ≤ interpolate g t M s' - interpolate g t M s := by
  induction M with
  | zero =>
    rw [stage_zero g hs, stage_zero g (hs.trans h.le)]
    have h₁ := stretch_strictMono g hs h
    exact ⟨h₁, mul_le_of_le_one_left (sub_nonneg.mpr h₁.le) (step_le_one _ _)⟩
  | succ M ih =>
    have hP := stage_strictMono g M hs h
    have hP' := stage_strictMono g (M + 1) hs h
    have h₁ : step (M + 1) t * (stage g (M + 1) s' - stage g (M + 1) s) ≤
        step M t * (stage g (M + 1) s' - stage g (M + 1) s) :=
      mul_le_mul_of_nonneg_right (step_antitone M t) (sub_nonneg.mpr hP'.le)
    have e : interpolate g t (M + 1) s' - interpolate g t (M + 1) s =
        (interpolate g t M s' - interpolate g t M s - step M t * (stage g M s' - stage g M s)) +
          step M t * (stage g (M + 1) s' - stage g (M + 1) s) := by
      simp only [interpolate]; ring
    refine ⟨?_, ?_⟩
    · rw [← sub_pos, e]
      rcases (step_nonneg M t).lt_or_eq with hpos | hzero
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ih.2)
          (mul_pos hpos (sub_pos.mpr hP'))
      · rw [← hzero, zero_mul, zero_mul, sub_zero, add_zero]
        exact sub_pos.mpr ih.1
    · rw [e]
      have := ih.2
      linarith

theorem shrink_strictMono (g : Embeddings n) (t : ℝ) {s s' : ℝ} (hs : 0 ≤ s) (h : s < s') :
    shrink g t s < shrink g t s' := by
  obtain ⟨M, hM⟩ := exists_nat_gt s'
  rw [shrink_eq g t (h.trans hM).le, shrink_eq g t hM.le]
  exact (interpolate_spec g t hs h M).1

theorem shrink_zero_right (g : Embeddings n) (t : ℝ) : shrink g t 0 = 0 := by
  rw [shrink_eq g t (M := 0) (by simp)]
  exact stretch_zero g

omit [NeZero n] in
theorem interpolate_at_zero (g : Embeddings n) {s : ℝ} (M : ℕ) :
    interpolate g 0 M s = stretch g s := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have h : step M 0 = 0 := step_eq_zero (by
      have : (2 : ℝ)⁻¹ ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith)
    rw [interpolate, ih, h, zero_mul, add_zero]

theorem interpolate_at_one (g : Embeddings n) {s : ℝ} (hs : 0 ≤ s) (M : ℕ) :
    interpolate g 1 M s = stage g M s := by
  induction M with
  | zero => exact (stage_zero g hs).symm
  | succ M ih =>
    have h : step M 1 = 1 := step_eq_one (by
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (M + 1) := by positivity
      linarith)
    rw [interpolate, ih, h, one_mul, add_sub_cancel]

theorem shrink_at_one (g : Embeddings n) {s : ℝ} (hs : 0 ≤ s) : shrink g 1 s = s := by
  rw [shrink, interpolate_at_one g hs, stage_of_le g (Nat.le_ceil s)]

theorem stretch_sub_le_interpolate (g : Embeddings n) (t : ℝ) {M : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    stretch g s - radiusAt n g M ≤ interpolate g t M s := by
  have key : ∀ k ≤ M, (stretch g s - radiusAt n g M ≤ interpolate g t k s) ∧
      stretch g s - radiusAt n g M ≤
        interpolate g t k s + (1 - step k t) * 0 ∧
      (1 - step k t) * (stretch g s - radiusAt n g M) +
        step k t * stage g k s ≤ interpolate g t k s := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : stretch g s - radiusAt n g M ≤ stretch g s := by
        have := monotone_radiusAt g (Nat.zero_le M)
        rw [radiusAt_zero] at this
        linarith
      refine ⟨h0, by simpa [interpolate] using h0, ?_⟩
      rw [stage_zero g hs]
      change _ ≤ stretch g s
      have := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr (step_le_one 0 t))
      linear_combination this
    | succ k ih =>
      intro hk
      obtain ⟨-, -, h₃⟩ := ih (k.le_succ.trans hk)
      have hS := stretch_sub_le_stage g (k.le_succ.trans hk) hs
      have hS' := stretch_sub_le_stage g hk hs
      set L := stretch g s - radiusAt n g M with hL
      have hanti := step_antitone k t
      have h₄ : (1 - step (k + 1) t) * L + step (k + 1) t * stage g (k + 1) s ≤
          interpolate g t (k + 1) s := by
        have e : interpolate g t (k + 1) s =
            interpolate g t k s + step k t * (stage g (k + 1) s - stage g k s) := rfl
        have : (step k t - step (k + 1) t) * L ≤
            (step k t - step (k + 1) t) * stage g (k + 1) s :=
          mul_le_mul_of_nonneg_left hS' (sub_nonneg.mpr hanti)
        rw [e]
        linear_combination h₃ + this
      have h₅ : L ≤ interpolate g t (k + 1) s := by
        refine le_trans ?_ h₄
        have := mul_le_mul_of_nonneg_left hS' (step_nonneg (k + 1) t)
        linear_combination this
      exact ⟨h₅, by simpa using h₅, h₄⟩
  exact (key M le_rfl).1

def radialFamily (g : Embeddings n) (x : Fin n → ℝ) : Fin n → ℝ := radial (stretch g) x

omit [NeZero n] in
theorem injective_radial {ρ : ℝ → ℝ} (h0 : ρ 0 = 0) (hρ : ∀ s s', 0 ≤ s → s < s' → ρ s < ρ s') :
    Injective (radial (n := n) ρ) := by
  have hpos : ∀ s, 0 < s → 0 < ρ s := fun s hs => h0 ▸ hρ 0 s le_rfl hs
  have hnn : ∀ s, 0 ≤ s → 0 ≤ ρ s := fun s hs => by
    rcases hs.lt_or_eq with h | rfl
    exacts [(hpos s h).le, h0.ge]
  intro x y hxy
  have hn : ‖x‖ = ‖y‖ := by
    have h := congrArg norm hxy
    rw [norm_radial h0 hnn, norm_radial h0 hnn] at h
    rcases lt_trichotomy ‖x‖ ‖y‖ with h' | h' | h'
    · exact absurd h (hρ _ _ (norm_nonneg _) h').ne
    · exact h'
    · exact absurd h (hρ _ _ (norm_nonneg _) h').ne'
  by_cases hx : x = 0
  · rw [hx, norm_zero] at hn
    rw [hx, norm_eq_zero.mp hn.symm]
  rw [radial, radial, hn] at hxy
  have hy : 0 < ‖y‖ := hn ▸ norm_pos_iff.mpr hx
  exact smul_right_injective _ (div_pos (hpos _ hy) hy).ne' hxy

omit [NeZero n] in
theorem surjective_radial {ρ : ℝ → ℝ} (h0 : ρ 0 = 0) (hρc : Continuous ρ)
    (hu : ∀ R, ∃ s, 0 ≤ s ∧ R ≤ ρ s) : Surjective (radial (n := n) ρ) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by simp [radial, hy]⟩
  obtain ⟨s, hs, hR⟩ := hu ‖y‖
  obtain ⟨r, hr, hry⟩ := intermediate_value_Icc hs hρc.continuousOn
    (show ‖y‖ ∈ Icc (ρ 0) (ρ s) from ⟨h0.le.trans (norm_nonneg _), hR⟩)
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hr0 : 0 < r := by
    rcases hr.1.lt_or_eq with h | h
    · exact h
    · rw [← h, h0] at hry
      exact absurd hry hy'.ne
  refine ⟨(r / ‖y‖) • y, ?_⟩
  have hn : ‖(r / ‖y‖) • y‖ = r := by
    rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg hr0.le, div_mul_cancel₀ _ hy'.ne']
  rw [radial, hn, hry, smul_smul]
  have : ‖y‖ / r * (r / ‖y‖) = 1 := by
    have := hy'.ne'
    have := hr0.ne'
    field_simp
  rw [this, one_smul]

variable (n) in
def initial : Family n (Embeddings n) where
  toFun := radialFamily
  continuous_uncurry := by
    have hρ : Continuous fun w : (Embeddings n × (Fin n → ℝ)) × ℝ => stretch w.1.1 w.2 := by
      have h : Continuous fun w : (Embeddings n × (Fin n → ℝ)) × ℝ => (w.1.1, w.2) :=
        (continuous_fst.comp continuous_fst).prodMk continuous_snd
      exact continuous_stretch.comp h
    simp only [radialFamily]
    exact continuous_radial (Q := Embeddings n × (Fin n → ℝ)) (ρ := fun w => stretch w.1) hρ
      (fun w => stretch_zero _) continuous_snd
  injective g := injective_radial (stretch_zero g) fun _ _ => stretch_strictMono g
  map_zero g := by simp [radialFamily, radial]

theorem initial_image_subset (g : Embeddings n) (k : ℕ) :
    initial n g '' closedBall 0 k ⊆ g.1 '' closedBall 0 k := by
  refine Subset.trans ?_ (closedBall_radiusAt_subset g k)
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff] at hx ⊢
  change ‖radial (stretch g) x‖ ≤ _
  rw [norm_radial (stretch_zero g) fun s => stretch_nonneg g, ← stretch_natCast]
  rcases hx.lt_or_eq with h | h
  · exact (stretch_strictMono g (norm_nonneg _) h).le
  · rw [h]

def Good (m : ℕ) (A : Family n (Embeddings n)) : Prop :=
  ∀ g : Embeddings n, ∀ k : ℕ, m + 1 ≤ k → A g '' closedBall 0 k ⊆ g.1 '' closedBall 0 k

omit [NeZero n] in
theorem Good.range_subset {m : ℕ} {A : Family n (Embeddings n)} (hA : Good m A)
    (g : Embeddings n) : range (A g) ⊆ range (family n g) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (max ‖x‖ (m + 1))
  have h₁ : m + 1 ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
  obtain ⟨z, -, hz⟩ := hA g k h₁ ⟨x, mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hk), rfl⟩
  exact ⟨z, hz⟩

omit [NeZero n] in
theorem Isotopy.mapsTo_of_fixes {Q : Type*} [TopologicalSpace Q] (φ : Isotopy n Q) (p : Q) (t : ℝ)
    {S T : Set (Fin n → ℝ)} (h : ∀ y ∉ S, φ.toFun p t y = y) (hST : S ⊆ T) :
    MapsTo (φ.toFun p t) T T := by
  intro y hy
  by_contra hn
  have h₁ : φ.toFun p t (φ.toFun p t y) = φ.toFun p t y := h _ fun hs => hn (hST hs)
  have h₂ := congrArg (φ.invFun p t) h₁
  rw [φ.left_inv, φ.left_inv] at h₂
  exact hn (by rwa [h₂])

theorem exists_next (m : ℕ) (A : Family n (Embeddings n)) (hA : Good m A)
    (hm : ∀ g : Embeddings n, A g '' closedBall 0 (m + 1 : ℕ) ⊆ g.1 '' closedBall 0 (m + 1 : ℕ)) :
    ∃ φ : Isotopy n (Embeddings n),
      (∀ g : Embeddings n, g.1 '' closedBall 0 (m + 1 : ℕ) ⊆
        φ.toFun g 1 '' (A g '' closedBall 0 (m + 1 : ℕ))) ∧
      (∀ (g : Embeddings n) t, ∀ y ∉ g.1 '' closedBall 0 (m + 2 : ℕ), φ.toFun g t y = y) ∧
      ∀ (g : Embeddings n) t, ∀ y ∈ A g '' closedBall 0 (m : ℕ), φ.toFun g t y = y :=
  exists_isotopy (family n) A hA.range_subset (a := (m : ℕ)) (b := (m + 1 : ℕ))
    (c := (m + 1 : ℕ)) (d := (m + 2 : ℕ)) (Nat.cast_nonneg m)
    (by exact_mod_cast m.lt_succ_self) (by exact_mod_cast (m + 1).lt_succ_self) hm

variable (n) in
structure Stage (m : ℕ) where
  family : Family n (Embeddings n)
  good : Good m family

omit [NeZero n] in
theorem Stage.image_subset {m : ℕ} (S : Stage n m) (g : Embeddings n) :
    S.family g '' closedBall 0 (m + 1 : ℕ) ⊆ g.1 '' closedBall 0 (m + 1 : ℕ) :=
  S.good g _ le_rfl

def Stage.isotopy {m : ℕ} (S : Stage n m) : Isotopy n (Embeddings n) :=
  (exists_next m S.family S.good S.image_subset).choose

theorem Stage.isotopy_spec {m : ℕ} (S : Stage n m) :
    (∀ g : Embeddings n, g.1 '' closedBall 0 (m + 1 : ℕ) ⊆
        S.isotopy.toFun g 1 '' (S.family g '' closedBall 0 (m + 1 : ℕ))) ∧
      (∀ (g : Embeddings n) t, ∀ y ∉ g.1 '' closedBall 0 (m + 2 : ℕ),
        S.isotopy.toFun g t y = y) ∧
      ∀ (g : Embeddings n) t, ∀ y ∈ S.family g '' closedBall 0 (m : ℕ),
        S.isotopy.toFun g t y = y :=
  (exists_next m S.family S.good S.image_subset).choose_spec

theorem Stage.fix_zero {m : ℕ} (S : Stage n m) (g : Embeddings n) (t : ℝ) :
    S.isotopy.toFun g t 0 = 0 :=
  S.isotopy_spec.2.2 g t 0 ⟨0, mem_closedBall_self (Nat.cast_nonneg m), S.family.map_zero g⟩

def Stage.next {m : ℕ} (S : Stage n m) : Stage n (m + 1) where
  family :=
    { toFun := fun g x => S.isotopy.toFun g 1 (S.family g x)
      continuous_uncurry := S.isotopy.continuous_toFun.comp
        (continuous_fst.prodMk (continuous_const.prodMk S.family.continuous_uncurry))
      injective := fun g => (LeftInverse.injective (S.isotopy.left_inv g 1)).comp
        (S.family.injective g)
      map_zero := fun g => by rw [S.family.map_zero, S.fix_zero] }
  good g k hk := by
    rintro _ ⟨x, hx, rfl⟩
    refine S.isotopy.mapsTo_of_fixes g 1 (S.isotopy_spec.2.1 g 1) (image_mono
      (closedBall_subset_closedBall (by exact_mod_cast hk))) ?_
    exact S.good g k (by omega) ⟨x, hx, rfl⟩

variable (n) in
def stages : (m : ℕ) → Stage n m
  | 0 => ⟨initial n, fun g k _ => initial_image_subset g k⟩
  | m + 1 => (stages m).next

def moving (g : Embeddings n) (t : ℝ) : ℕ → (Fin n → ℝ) → Fin n → ℝ
  | 0, x => initial n g x
  | M + 1, x => (stages n M).isotopy.toFun g (step M t) (moving g t M x)

theorem moving_of_le (g : Embeddings n) {t : ℝ} {M : ℕ} (h : 1 - (2 : ℝ)⁻¹ ^ M ≤ t)
    (x : Fin n → ℝ) : moving g t M x = (stages n M).family g x := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have h' : 1 - (2 : ℝ)⁻¹ ^ M ≤ t := le_trans (by
      have := inv_two_pow_succ_le M
      linarith) h
    rw [moving, ih h', step_eq_one h]
    rfl

theorem stages_stable (g : Embeddings n) {x : Fin n → ℝ} {M : ℕ} (h : ‖x‖ ≤ M) (t : ℝ) :
    (stages n M).isotopy.toFun g t ((stages n M).family g x) = (stages n M).family g x :=
  (stages n M).isotopy_spec.2.2 g t _ ⟨x, mem_closedBall_zero_iff.mpr h, rfl⟩

theorem moving_stable (g : Embeddings n) (t : ℝ) {x : Fin n → ℝ} {M M' : ℕ} (h : ‖x‖ ≤ M)
    (hM : M ≤ M') : moving g t M' x = moving g t M x := by
  induction M', hM using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hk' : ‖x‖ ≤ (k : ℝ) := h.trans (by exact_mod_cast hk)
    rcases le_total t (1 - (2 : ℝ)⁻¹ ^ k) with ht | ht
    · rw [moving, step_eq_zero ht, (stages n k).isotopy.zero, ih]
    · rw [moving, ← ih, moving_of_le g ht, stages_stable g hk']

def alpha (g : Embeddings n) (t : ℝ) (x : Fin n → ℝ) : Fin n → ℝ := moving g t ⌈‖x‖⌉₊ x

theorem alpha_eq (g : Embeddings n) (t : ℝ) {x : Fin n → ℝ} {M : ℕ} (h : ‖x‖ ≤ M) :
    alpha g t x = moving g t M x :=
  (moving_stable g t (Nat.le_ceil _) (Nat.ceil_le.mpr h)).symm

theorem continuous_moving (M : ℕ) :
    Continuous fun w : Embeddings n × ℝ × (Fin n → ℝ) => moving w.1 w.2.1 M w.2.2 := by
  induction M with
  | zero =>
    exact (initial n).continuous_uncurry.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  | succ M ih =>
    exact (stages n M).isotopy.continuous_toFun.comp (continuous_fst.prodMk
      (((continuous_step M).comp (continuous_fst.comp continuous_snd)).prodMk ih))

theorem continuous_alpha :
    Continuous fun w : Embeddings n × ℝ × (Fin n → ℝ) => alpha w.1 w.2.1 w.2.2 := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt ‖w.2.2‖
  refine (continuous_moving M).continuousAt.congr ?_
  filter_upwards [(isOpen_lt (continuous_snd.comp continuous_snd).norm
    continuous_const).mem_nhds hM] with v hv
  exact (alpha_eq v.1 v.2.1 (le_of_lt hv)).symm

theorem moving_injective (g : Embeddings n) (t : ℝ) (M : ℕ) : Injective (moving g t M) := by
  induction M with
  | zero => exact (initial n).injective g
  | succ M ih => exact (LeftInverse.injective ((stages n M).isotopy.left_inv g _)).comp ih

theorem injective_alpha (g : Embeddings n) (t : ℝ) : Injective (alpha g t) := by
  intro x y h
  obtain ⟨M, hM⟩ := exists_nat_ge (max ‖x‖ ‖y‖)
  rw [alpha_eq g t ((le_max_left _ _).trans hM), alpha_eq g t ((le_max_right _ _).trans hM)] at h
  exact moving_injective g t M h

theorem alpha_zero_right (g : Embeddings n) (t : ℝ) : alpha g t 0 = 0 := by
  rw [alpha_eq g t (M := 0) (by simp)]
  exact (initial n).map_zero g

theorem moving_at_zero (g : Embeddings n) (M : ℕ) (x : Fin n → ℝ) :
    moving g 0 M x = initial n g x := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have h : step M 0 = 0 := step_eq_zero (by
      have : (2 : ℝ)⁻¹ ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith)
    rw [moving, ih, h, (stages n M).isotopy.zero]

theorem alpha_one_eq (g : Embeddings n) {x : Fin n → ℝ} {M : ℕ} (h : ‖x‖ ≤ M) :
    alpha g 1 x = (stages n M).family g x := by
  rw [alpha_eq g 1 h, moving_of_le g]
  have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ M := by positivity
  linarith

theorem range_alpha_one (g : Embeddings n) : range (alpha g 1) = range g.1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨M, hM⟩ := exists_nat_ge ‖x‖
    rw [alpha_one_eq g hM]
    exact (stages n M).good.range_subset g (mem_range_self x)
  · rintro _ ⟨z, rfl⟩
    obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
    have hz : g.1 z ∈ g.1 '' closedBall 0 (m + 1 : ℕ) :=
      ⟨z, mem_closedBall_zero_iff.mpr (hm.trans (by exact_mod_cast m.le_succ)), rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := (stages n m).isotopy_spec.1 g hz
    refine ⟨x, ?_⟩
    rw [alpha_one_eq g (mem_closedBall_zero_iff.mp hx)]
    exact h

theorem surjective_alpha (g : Embeddings n) (hg : Surjective g.1) {t : ℝ} (ht : t ≤ 1) :
    Surjective (alpha g t) := by
  rcases ht.lt_or_eq with h | rfl
  swap
  · rw [← range_eq_univ, range_alpha_one, range_eq_univ]
    exact hg
  have hinit : Surjective (initial n g) := by
    refine surjective_radial (stretch_zero g) (continuous_stretch.comp
      (Continuous.prodMk_right g)) fun R => ?_
    have hK : IsCompact (closedBall (0 : Fin n → ℝ) (max R 0)) := isCompact_closedBall _ _
    have ho : IsOpenMap g.1 := (family n).isOpenMap g
    obtain ⟨m, hm⟩ := hK.elim_directed_cover (fun m : ℕ => g.1 '' ball 0 m) (fun m => ho _ isOpen_ball)
      (fun y _ => by
        obtain ⟨x, rfl⟩ := hg y
        obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
        exact mem_iUnion.mpr ⟨m, x, mem_ball_zero_iff.mpr hm, rfl⟩)
      (Monotone.directed_le fun a b hab =>
        image_mono (ball_subset_ball (by exact_mod_cast hab)))
    refine ⟨m, Nat.cast_nonneg m, (le_max_left R 0).trans ?_⟩
    rw [stretch_natCast]
    delta radiusAt
    exact (closedBall_subset_image_iff (Nat.cast_nonneg m) (le_max_right R 0)
      g.1.continuous.continuousOn g.2.1.injOn g.2.2).mp
      (hm.trans (image_mono ball_subset_closedBall))
  have hmoving : ∀ M, Surjective (moving g t M) := by
    intro M
    induction M with
    | zero => exact hinit
    | succ M ih => exact (RightInverse.surjective ((stages n M).isotopy.right_inv g _)).comp ih
  obtain ⟨M, hM⟩ := exists_le_one_sub h
  intro y
  obtain ⟨x, hx⟩ := hmoving M y
  obtain ⟨M', hM'⟩ := exists_nat_ge ‖x‖
  refine ⟨x, ?_⟩
  rw [alpha_eq g t (M := max M M') (hM'.trans (by exact_mod_cast le_max_right _ _)), ← hx]
  have key : ∀ k, M ≤ k → moving g t k x = moving g t M x := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have h0 : step k t = 0 := step_eq_zero (hM.trans (by
        have : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ M :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        linarith))
      rw [moving, h0, (stages n k).isotopy.zero, ih]
  exact key _ (le_max_left _ _)

def beta (g : Embeddings n) (t : ℝ) (x : Fin n → ℝ) : Fin n → ℝ := radial (shrink g t) x

theorem continuous_beta :
    Continuous fun w : Embeddings n × ℝ × (Fin n → ℝ) => beta w.1 w.2.1 w.2.2 :=
  continuous_radial (Q := Embeddings n × ℝ × (Fin n → ℝ)) (ρ := fun w => shrink w.1 w.2.1)
    (continuous_shrink.comp ((continuous_fst.comp continuous_fst).prodMk
      (((continuous_fst.comp continuous_snd).comp continuous_fst).prodMk continuous_snd)))
    (fun _ => shrink_zero_right _ _) (continuous_snd.comp continuous_snd)

theorem injective_beta (g : Embeddings n) (t : ℝ) : Injective (beta g t) :=
  injective_radial (shrink_zero_right g t) fun _ _ => shrink_strictMono g t

theorem beta_at_zero (g : Embeddings n) (x : Fin n → ℝ) : beta g 0 x = initial n g x := by
  have h : shrink g 0 = stretch g := funext fun s => interpolate_at_zero g _
  rw [beta, h]; rfl

theorem beta_at_one (g : Embeddings n) (x : Fin n → ℝ) : beta g 1 x = x :=
  radial_of_eq (shrink_at_one g (norm_nonneg x))

theorem surjective_beta (g : Embeddings n) (hg : Surjective g.1) {t : ℝ} (ht : t ≤ 1) :
    Surjective (beta g t) := by
  rcases ht.lt_or_eq with h | rfl
  swap
  · exact fun y => ⟨y, beta_at_one g y⟩
  refine surjective_radial (shrink_zero_right g t) (continuous_shrink.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))) fun R => ?_
  obtain ⟨M, hM⟩ := exists_le_one_sub h
  have hs : Surjective (initial n g) := by
    have h0 : (0 : ℝ) ≤ 1 := zero_le_one
    have h := surjective_alpha g hg h0
    have e : alpha g 0 = initial n g := funext fun x => moving_at_zero g _ x
    rwa [e] at h
  obtain ⟨u, hu⟩ := NormedSpace.sphere_nonempty (x := (0 : Fin n → ℝ)).mpr
    (le_max_right (R + radiusAt n g M) 0)
  obtain ⟨x, hx⟩ := hs u
  have hR : R + radiusAt n g M ≤ stretch g ‖x‖ := by
    have hn : ‖initial n g x‖ = stretch g ‖x‖ :=
      norm_radial (stretch_zero g) (fun s => stretch_nonneg g) x
    rw [← hn, hx, mem_sphere_zero_iff_norm.mp hu]
    exact le_max_left _ _
  have heq : shrink g t ‖x‖ = interpolate g t (max M ⌈‖x‖⌉₊) ‖x‖ :=
    shrink_eq g t ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _))
  have hstab : ∀ k, M ≤ k → interpolate g t k ‖x‖ = interpolate g t M ‖x‖ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have h0 : step k t = 0 := step_eq_zero (hM.trans (by
        have : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ M :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        linarith))
      rw [interpolate, h0, zero_mul, add_zero, ih]
  refine ⟨‖x‖, norm_nonneg _, ?_⟩
  rw [heq, hstab _ (le_max_left _ _)]
  have := stretch_sub_le_interpolate g t (M := M) (norm_nonneg x)
  linarith

theorem exists_deformation_of_neZero :
    ∃ F : C(Embeddings n × unitInterval, Embeddings n),
      (∀ g, F (g, 0) = g) ∧ (∀ g, Surjective (F (g, 1)).1) ∧
        ∀ g t, Surjective g.1 → Surjective (F (g, t)).1 := by
  let A : Family n (Embeddings n) :=
    ⟨fun g x => alpha g 1 x, continuous_alpha.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)),
      fun g => injective_alpha g 1, fun g => alpha_zero_right g 1⟩
  let k : Embeddings n → (Fin n → ℝ) → Fin n → ℝ := fun g x => A.inv g (g.1 x)
  have hmem : ∀ (g : Embeddings n) x, g.1 x ∈ range (A g) := fun g x => by
    change g.1 x ∈ range (alpha g 1)
    rw [range_alpha_one]; exact mem_range_self x
  have hk : ∀ g x, alpha g 1 (k g x) = g.1 x := fun g x => A.apply_inv (hmem g x)
  have hkc : Continuous fun w : Embeddings n × (Fin n → ℝ) => k w.1 w.2 :=
    A.continuousOn_inv.comp_continuous (continuous_fst.prodMk (family n).continuous_uncurry)
      fun w => hmem w.1 w.2
  have hki : ∀ g, Injective (k g) := fun g x y h => by
    have := congrArg (alpha g 1) h
    rw [hk, hk] at this
    exact g.2.1 this
  have hk0 : ∀ g, k g 0 = 0 := fun g => by
    change A.inv g (g.1 0) = 0
    rw [g.2.2, A.inv_zero]
  let H : Embeddings n → ℝ → (Fin n → ℝ) → Fin n → ℝ := fun g t x =>
    if t ≤ 1 / 2 then alpha g (1 - 2 * t) (k g x) else beta g (2 * t - 1) (k g x)
  have hHc : Continuous fun w : (Embeddings n × unitInterval) × (Fin n → ℝ) =>
      H w.1.1 (w.1.2 : ℝ) w.2 := by
    have ht : Continuous fun w : (Embeddings n × unitInterval) × (Fin n → ℝ) => (w.1.2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hg : Continuous fun w : (Embeddings n × unitInterval) × (Fin n → ℝ) => w.1.1 :=
      continuous_fst.comp continuous_fst
    have hkw : Continuous fun w : (Embeddings n × unitInterval) × (Fin n → ℝ) => k w.1.1 w.2 :=
      hkc.comp (hg.prodMk continuous_snd)
    refine Continuous.if_le
      (continuous_alpha.comp (hg.prodMk ((continuous_const.sub (ht.const_mul 2)).prodMk hkw)))
      (continuous_beta.comp (hg.prodMk (((ht.const_mul 2).sub continuous_const).prodMk hkw)))
      ht continuous_const fun w hw => ?_
    have h₁ : (1 : ℝ) - 2 * (w.1.2 : ℝ) = 0 := by rw [hw]; norm_num
    have h₂ : (2 : ℝ) * (w.1.2 : ℝ) - 1 = 0 := by rw [hw]; norm_num
    rw [h₁, h₂, beta_at_zero]
    exact moving_at_zero _ _ _
  have hHi : ∀ g t, Injective (H g t) := fun g t x y h => by
    simp only [H] at h
    split_ifs at h
    exacts [hki g (injective_alpha g _ h), hki g (injective_beta g _ h)]
  have hH0 : ∀ g t, H g t 0 = 0 := fun g t => by
    simp only [H, hk0]
    split_ifs
    exacts [alpha_zero_right _ _, by simp [beta, radial]]
  let F : C(Embeddings n × unitInterval, Embeddings n) :=
    ⟨fun w => ⟨⟨H w.1 w.2, hHc.comp (Continuous.prodMk_right w)⟩, hHi _ _, hH0 _ _⟩,
      (ContinuousMap.curry ⟨fun w : (Embeddings n × unitInterval) × (Fin n → ℝ) =>
        H w.1.1 w.1.2 w.2, hHc⟩).continuous.subtype_mk _⟩
  have hk1 : ∀ g : Embeddings n, Surjective (k g) := fun g y => by
    have : alpha g 1 y ∈ range g.1 := range_alpha_one g ▸ mem_range_self y
    obtain ⟨x, hx⟩ := this
    refine ⟨x, injective_alpha g 1 ?_⟩
    rw [hk, hx]
  refine ⟨F, fun g => ?_, fun g y => ?_, fun g t hg y => ?_⟩
  · refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    change H g ((0 : unitInterval) : ℝ) x = g.1 x
    simp only [H, Set.Icc.coe_zero, mul_zero, sub_zero]
    rw [ite_eq_left (by norm_num), hk]
  · obtain ⟨x, hx⟩ := hk1 g y
    refine ⟨x, ?_⟩
    change H g ((1 : unitInterval) : ℝ) x = y
    simp only [H, Set.Icc.coe_one, mul_one]
    rw [ite_eq_right (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, beta_at_one, hx]
  · change ∃ x, H g (t : ℝ) x = y
    have h₀ : (0 : ℝ) ≤ t := t.2.1
    have h₁ : (t : ℝ) ≤ 1 := t.2.2
    by_cases h : (t : ℝ) ≤ 1 / 2
    · obtain ⟨z, hz⟩ := surjective_alpha g hg (t := 1 - 2 * t) (by linarith) y
      obtain ⟨x, hx⟩ := hk1 g z
      refine ⟨x, ?_⟩
      simp only [H, ite_eq_left h]
      rw [hx, hz]
    · obtain ⟨z, hz⟩ := surjective_beta g hg (t := 2 * t - 1) (by linarith) y
      obtain ⟨x, hx⟩ := hk1 g z
      refine ⟨x, ?_⟩
      simp only [H, ite_eq_right h]
      rw [hx, hz]

end TheoremOne

theorem exists_deformation (n : ℕ) :
    ∃ F : C(Embeddings n × unitInterval, Embeddings n),
      (∀ g, F (g, 0) = g) ∧ (∀ g, Surjective (F (g, 1)).1) ∧
        ∀ g t, Surjective g.1 → Surjective (F (g, t)).1 := by
  by_cases hn : n = 0
  swap
  · have : NeZero n := ⟨hn⟩
    exact exists_deformation_of_neZero
  subst hn
  exact ⟨ContinuousMap.fst, fun _ => rfl, fun g y => ⟨y, Subsingleton.elim _ _⟩, fun _ _ h => h⟩

theorem exists_extension (n : ℕ) :
    ∃ Φ : Embeddings n × (Fin n → ℝ) → Fin n → ℝ, Continuous Φ ∧
      (∀ g, Bijective fun v => Φ (g, v)) ∧ (∀ g, Φ (g, 0) = 0) ∧
        ∀ g, ∀ᶠ w in 𝓝 (g, (0 : Fin n → ℝ)), Φ w = w.1.1 w.2 := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨fun w => w.1.1 w.2, continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd),
      fun g => ⟨g.2.1, fun y => ⟨y, Subsingleton.elim _ _⟩⟩, fun g => g.2.2,
      fun g => Eventually.of_forall fun _ => rfl⟩
  have : NeZero n := ⟨hn⟩
  let A : Family n (Embeddings n) :=
    ⟨fun g x => alpha g 1 x, continuous_alpha.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)),
      fun g => injective_alpha g 1, fun g => alpha_zero_right g 1⟩
  let k : Embeddings n → (Fin n → ℝ) → Fin n → ℝ := fun g x => A.inv g (g.1 x)
  have hmem : ∀ (g : Embeddings n) x, g.1 x ∈ range (A g) := fun g x => by
    change g.1 x ∈ range (alpha g 1)
    rw [range_alpha_one]; exact mem_range_self x
  have hk : ∀ g x, alpha g 1 (k g x) = g.1 x := fun g x => A.apply_inv (hmem g x)
  have hkc : Continuous fun w : Embeddings n × (Fin n → ℝ) => k w.1 w.2 :=
    A.continuousOn_inv.comp_continuous (continuous_fst.prodMk (family n).continuous_uncurry)
      fun w => hmem w.1 w.2
  have hk0 : ∀ g, k g 0 = 0 := fun g => by
    change A.inv g (g.1 0) = 0
    rw [g.2.2, A.inv_zero]
  have hkb : ∀ g, Bijective (k g) := fun g => by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · have := congrArg (alpha g 1) h
      rw [hk, hk] at this
      exact g.2.1 this
    have : alpha g 1 y ∈ range g.1 := range_alpha_one g ▸ mem_range_self y
    obtain ⟨x, hx⟩ := this
    refine ⟨x, injective_alpha g 1 ?_⟩
    rw [hk, hx]
  have hr : ∀ g : Embeddings n, radiusAt n g 1 ≠ 0 := fun g => by
    have h := radiusAt_lt g 0
    rw [radiusAt_zero] at h
    exact h.ne'
  let S := stages n 0
  refine ⟨fun w => S.isotopy.toFun w.1 1 (radiusAt n w.1 1 • k w.1 w.2),
    S.isotopy.continuous_toFun.comp (continuous_fst.prodMk (continuous_const.prodMk
      (((continuous_radiusAt 1).comp continuous_fst).smul hkc))), fun g => ?_, fun g => ?_,
    fun g => ?_⟩
  · have h1 : Bijective (S.isotopy.toFun g 1) :=
      ⟨LeftInverse.injective (S.isotopy.left_inv g 1),
        RightInverse.surjective (S.isotopy.right_inv g 1)⟩
    exact h1.comp ((MulAction.bijective₀ (hr g)).comp (hkb g))
  · change S.isotopy.toFun g 1 (radiusAt n g 1 • k g 0) = 0
    rw [hk0, smul_zero]
    exact S.fix_zero g 1
  · have h : ∀ᶠ w in 𝓝 (g, (0 : Fin n → ℝ)), ‖k w.1 w.2‖ < 1 := by
      refine hkc.norm.continuousAt.eventually_lt_const ?_
      change ‖k g 0‖ < 1
      rw [hk0, norm_zero]
      exact zero_lt_one
    filter_upwards [h] with w hw
    set x := k w.1 w.2 with hx
    have h1 : radialFamily w.1 x = radiusAt n w.1 1 • x := by
      by_cases h0 : x = 0
      · rw [h0, smul_zero]
        simp [radialFamily, radial]
      have hxp : 0 < ‖x‖ := norm_pos_iff.mpr h0
      have h2 : stretch w.1 ‖x‖ = radiusAt n w.1 1 * ‖x‖ := by
        rw [stretch_eq_sum w.1 (M := 1) (by rw [Nat.cast_one]; exact hw.le),
          Finset.sum_range_one, segment, Nat.cast_zero, sub_zero, min_eq_left hw.le,
          max_eq_right (norm_nonneg _), zero_add, radiusAt_zero, sub_zero]
      rw [radialFamily, radial, h2, mul_div_cancel_right₀ _ hxp.ne']
    have h3 : alpha w.1 1 x = S.isotopy.toFun w.1 1 (radialFamily w.1 x) := by
      rw [alpha_one_eq w.1 (M := 1) (by rw [Nat.cast_one]; exact hw.le)]
      rfl
    change S.isotopy.toFun w.1 1 (radiusAt n w.1 1 • x) = w.1.1 w.2
    rw [← h1, ← h3, hx, hk]

end Novikov.Kister
