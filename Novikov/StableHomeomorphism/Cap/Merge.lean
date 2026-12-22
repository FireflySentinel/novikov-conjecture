module

public import Novikov.StableHomeomorphism.Cap.Tube
public import Novikov.StableHomeomorphism.Cap.Bend

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Real
open scoped Manifold ContDiff

namespace Novikov.Cap

open SmoothCobordism (closedModel IsSmoothOpenEmbedding openUnitBall HandleSphere)
open HomotopySphere

variable {m : ℕ}

theorem exists_merge [NeZero m] (hm : 5 ≤ m) {P : Type} [TopologicalSpace P]
    [ChartedSpace (Fin (m + 1) → ℝ) P] [IsManifold (closedModel (m + 1)) ∞ P] [T2Space P]
    {ι : P → UnitAddTorus (Fin (m + 1))} (hι : IsOpenEmbedding ι)
    {f : P → Fin (m + 1) → ℝ}
    (hf : IsLocalDiffeomorph (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ f)
    {S₁ S₂ : OrientedHomotopySphere.{0} m} (E₁ : End ι S₁) (E₂ : End ι S₂)
    (hdisj : Disjoint E₁.region E₂.region)
    {F : Set (UnitAddTorus (Fin (m + 1)))} (hF : IsClosed F)
    (hF₁ : Disjoint F E₁.region) (hF₂ : Disjoint F E₂.region)
    (hW : IsPreconnected (ι ⁻¹' (E₁.hull 0 ∪ E₂.hull 0 ∪ F)ᶜ))
    {a₁ b : openUnitBall m → S₁.space} {a₂ : openUnitBall m → S₂.space}
    (ha₁ : IsSmoothOpenEmbedding (𝓡 m) (closedModel m) a₁)
    (hb : IsSmoothOpenEmbedding (𝓡 m) (closedModel m) b)
    (ha₂ : IsSmoothOpenEmbedding (𝓡 m) (closedModel m) a₂)
    (pa₁ : IsPositiveDisc ha₁) (pb : IsPositiveDisc hb) (pa₂ : IsPositiveDisc ha₂)
    (hab : Disjoint (range a₁) (range b))
    (hsign : 0 < E₁.jetDet f (discChart ha₁) 0 * E₂.jetDet f (discChart ha₂) 0) :
    ∃ (M : OrientedHomotopySphere.{0} m) (E : End ι M), Nonempty (ConnectedSum S₁ S₂ M) ∧
      E₁.core ∪ E₂.core ⊆ E.core ∧ Disjoint F E.region ∧
      ∃ (c : openUnitBall m → M.space)
        (hc : IsSmoothOpenEmbedding (𝓡 m) (closedModel m) c), IsPositiveDisc hc ∧
        0 < E.jetDet f (discChart hc) 0 * E₁.jetDet f (discChart ha₁) 0 := by
  classical
  have hb₂ := isSmoothOpenEmbedding_comp_ballReflect (M := S₂) ha₂
  obtain ⟨M, cs, hcs₁, hcs₂⟩ := exists_connectedSum_of_discs hm S₁ S₂ a₁ (a₂ ∘ ballReflect)
    ha₁ hb₂ pa₁ (isPositiveDisc_reflect_reflect ha₂ pa₂)
  obtain ⟨K, hK, e, hes, hesrc, hlow, hhigh, hout₁, hout₂, houtF⟩ :=
    exists_tube (by omega : 2 ≤ m) hι hf E₁ E₂ hdisj hF hF₁ hF₂ hW ha₁ ha₂ pa₁ pa₂ hsign
  set L := K + 2 with hL
  have hL0 : 0 < L := by
    rw [hL]
    linarith
  set A₁ := discChart ha₁ with hA₁
  set A₂ := discChart ha₂ with hA₂
  set rf : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) := coordinateReflection m with hrf
  have hA₁s : IsSmoothChart 𝓘(ℝ, Fin m → ℝ) (closedModel m) A₁ := isSmoothChart_discChart ha₁
  have hA₂s : IsSmoothChart 𝓘(ℝ, Fin m → ℝ) (closedModel m) A₂ := isSmoothChart_discChart ha₂
  have hA₁src : A₁.source = ballSet m 1 := discChart_source_eq ha₁
  have hA₂src : A₂.source = ballSet m 1 := discChart_source_eq ha₂
  have hrfe : ∀ x, euclid m (rf x) = euclid m x := fun x => euclid_reflection x
  have hrfrf : ∀ x, rf (rf x) = x := fun x => reflection_reflection x
  have hball0 : (0 : Fin m → ℝ) ∈ ballSet m 1 := zero_mem_ballSet one_pos
  have heuc : ∀ x : Fin m → ℝ, euclid m x = 0 → x = 0 := fun x h => by
    have h1 : discCoords m x = 0 := norm_eq_zero.1 h
    exact (discCoords m).injective (h1.trans (map_zero _).symm)
  have heuc0 : ∀ x : Fin m → ℝ, x ≠ 0 → 0 < euclid m x := fun x hx =>
    lt_of_le_of_ne (euclid_nonneg x) fun h => hx (heuc x h.symm)
  have heucs : ∀ x : Fin m → ℝ, x ≠ 0 → ContDiffAt ℝ ∞ (euclid m) x := fun x hx => by
    have h1 : discCoords m x ≠ 0 := fun h =>
      hx ((discCoords m).injective (h.trans (map_zero _).symm))
    exact (contDiffAt_norm ℝ h1).comp x (discCoords m).contDiff.contDiffAt
  set τ : (Fin m → ℝ) × ℝ → P := fun p => e (p.1, p.2 - 1) with hτ
  have hτlow : ∀ x ∈ ballSet m 1, ∀ u ≤ 0, τ (x, u) = E₁.map (A₁ x, u - 1) := fun x hx u hu =>
    hlow x hx (u - 1) (by linarith)
  have hτhigh : ∀ x ∈ ballSet m 1, ∀ u, L ≤ u → τ (x, u) = E₂.map (A₂ (rf x), L - u - 1) := by
    intro x hx u hu
    have h := hhigh x hx (u - 1) (by rw [hL] at hu; linarith)
    have e1 : K - (u - 1) = L - u - 1 := by
      rw [hL]
      ring
    rw [e1] at h
    exact h
  have hτout₁ : ∀ x ∈ ballSet m 1, ∀ u, 0 < u → ι (τ (x, u)) ∉ E₁.hull (-1) :=
    fun x hx u hu => hout₁ x hx (u - 1) (by linarith)
  have hτout₂ : ∀ x ∈ ballSet m 1, ∀ u < L, ι (τ (x, u)) ∉ E₂.hull (-1) :=
    fun x hx u hu => hout₂ x hx (u - 1) (by rw [hL] at hu; linarith)
  have hτF : ∀ x ∈ ballSet m 1, ∀ u, ι (τ (x, u)) ∉ F := fun x hx u => houtF x hx (u - 1)
  have hτsrc : ∀ x ∈ ballSet m 1, ∀ u : ℝ, ((x, u - 1) : (Fin m → ℝ) × ℝ) ∈ e.source :=
    fun x hx u => by
      rw [hesrc]
      exact ⟨hx, mem_univ _⟩
  have hτinj : InjOn τ (ballSet m 1 ×ˢ univ) := by
    rintro ⟨x, u⟩ ⟨hx, -⟩ ⟨x', u'⟩ ⟨hx', -⟩ h
    have h1 := e.injOn (hτsrc x hx u) (hτsrc x' hx' u') h
    obtain ⟨e1, e2⟩ := Prod.mk.inj h1
    exact Prod.ext e1 (by change u = u'; linarith)
  have hE₁pt : ∀ (y : S₁.space) (r : ℝ), ι (E₁.map (y, r)) = E₁.point (y, r) := fun _ _ => rfl
  have hE₂pt : ∀ (y : S₂.space) (r : ℝ), ι (E₂.map (y, r)) = E₂.point (y, r) := fun _ _ => rfl
  have hr₁ : ∀ (y : S₁.space) (r : ℝ), ι (E₁.map (y, r)) ∈ E₁.region := fun y r =>
    Or.inr (mem_range_self (f := E₁.point) (y, r))
  have hr₂ : ∀ (y : S₂.space) (r : ℝ), ι (E₂.map (y, r)) ∈ E₂.region := fun y r =>
    Or.inr (mem_range_self (f := E₂.point) (y, r))
  set Bs : Set (Fin m → ℝ) := {x | 0 < euclid m x ∧ euclid m x < 1} with hBs
  have hBso : IsOpen Bs := (isOpen_lt continuous_const continuous_euclid).inter
    (isOpen_lt continuous_euclid continuous_const)
  have hBsb : Bs ⊆ ballSet m 1 := fun x hx => hx.2
  have hBs0 : ∀ x ∈ Bs, x ≠ 0 := fun x hx h => by
    have := hx.1
    rw [h, euclid_zero] at this
    exact lt_irrefl _ this
  set κ : (Fin m → ℝ) → (Fin m → ℝ) := fun x => ((1 - euclid m x) / euclid m x) • rf x with hκ
  have hκe : ∀ x ∈ Bs, euclid m (κ x) = 1 - euclid m x := by
    intro x hx
    simp only [hκ]
    rw [euclid_smul, hrfe, abs_of_pos (div_pos (sub_pos.2 hx.2) hx.1), div_mul_cancel₀ _ hx.1.ne']
  have hκB : ∀ x ∈ Bs, κ x ∈ Bs := fun x hx => by
    refine ⟨?_, ?_⟩
    · rw [hκe x hx]
      exact sub_pos.2 hx.2
    · rw [hκe x hx]
      linarith [hx.1]
  have hκκ : ∀ x ∈ Bs, κ (κ x) = x := by
    intro x hx
    have h1 : κ (κ x) = ((1 - euclid m (κ x)) / euclid m (κ x)) • rf (κ x) := rfl
    have h2 : rf (κ x) = ((1 - euclid m x) / euclid m x) • x := by
      change rf (((1 - euclid m x) / euclid m x) • rf x) = _
      rw [map_smul, hrfrf]
    rw [h1, h2, hκe x hx, sub_sub_cancel, smul_smul]
    have h3 : euclid m x / (1 - euclid m x) * ((1 - euclid m x) / euclid m x) = 1 := by
      rw [div_mul_div_comm, mul_comm (euclid m x)]
      exact div_self (mul_pos (sub_pos.2 hx.2) hx.1).ne'
    rw [h3, one_smul]
  have hκs : ContDiffOn ℝ ∞ κ Bs := by
    intro x hx
    have he := heucs x (hBs0 x hx)
    exact (((contDiffAt_const.sub he).div he hx.1.ne').smul
      rf.contDiff.contDiffAt).contDiffWithinAt
  set Q : (Fin m → ℝ) × ℝ → (Fin m → ℝ) × ℝ := fun p =>
    ((bendWidth (euclid m p.1) p.2 / euclid m p.1) • p.1, bendHeight L (euclid m p.1) p.2)
    with hQ
  have hQe : ∀ x ∈ Bs, ∀ r, euclid m (Q (x, r)).1 = bendWidth (euclid m x) r := by
    intro x hx r
    simp only [hQ]
    rw [euclid_smul, abs_of_pos (div_pos (bendWidth_pos _ _) hx.1), div_mul_cancel₀ _ hx.1.ne']
  have hQB : ∀ x ∈ Bs, ∀ r < 0, (Q (x, r)).1 ∈ Bs := by
    intro x hx r hr
    refine ⟨?_, ?_⟩
    · rw [hQe x hx]
      exact bendWidth_pos _ _
    · rw [hQe x hx]
      exact bendWidth_lt_one hx.1 hx.2 hr.le
  set N : (Fin m → ℝ) × ℝ → P := fun p => τ (Q p) with hN
  have hQfar : ∀ x ∈ Bs, 7 / 8 ≤ euclid m x → ∀ r, Q (x, r) = (x, r) := by
    intro x hx h r
    have hb := bend_of_ge L h r
    obtain ⟨h1, h2⟩ := Prod.mk.inj hb
    simp only [hQ]
    rw [h1, h2, div_self hx.1.ne', one_smul]
  have hNfar₁ : ∀ x ∈ Bs, 7 / 8 ≤ euclid m x → ∀ r ≤ 0, N (x, r) = E₁.map (A₁ x, r - 1) := by
    intro x hx h r hr
    simp only [hN]
    rw [hQfar x hx h]
    exact hτlow x (hBsb hx) r hr
  have hNfar₂ : ∀ x ∈ Bs, 7 / 8 ≤ euclid m x → ∀ r ≤ 0, N (κ x, r) = E₂.map (A₂ x, r - 1) := by
    intro x hx h r hr
    have hbw : bendWidth (euclid m (κ x)) r = euclid m x := by
      rw [hκe x hx, bendWidth_one_sub]
      exact congrArg Prod.fst (bend_of_ge L h r)
    have hbh : bendHeight L (euclid m (κ x)) r = L - r := by
      rw [hκe x hx, bendHeight_one_sub]
      have := congrArg Prod.snd (bend_of_ge L h r)
      change bendHeight L (euclid m x) r = r at this
      rw [this]
    have h1 : (Q (κ x, r)).1 = rf x := by
      change (bendWidth (euclid m (κ x)) r / euclid m (κ x)) • κ x = rf x
      rw [hbw, hκe x hx]
      change (euclid m x / (1 - euclid m x)) • (((1 - euclid m x) / euclid m x) • rf x) = rf x
      rw [smul_smul]
      have h3 : euclid m x / (1 - euclid m x) * ((1 - euclid m x) / euclid m x) = 1 := by
        rw [div_mul_div_comm, mul_comm (euclid m x)]
        exact div_self (mul_pos (sub_pos.2 hx.2) hx.1).ne'
      rw [h3, one_smul]
    have h2 : Q (κ x, r) = (rf x, L - r) := Prod.ext h1 hbh
    simp only [hN]
    rw [h2, hτhigh (rf x) (by change euclid m (rf x) < 1; rw [hrfe]; exact hx.2) (L - r)
      (by linarith), hrfrf, sub_sub_cancel]
  have hd₂c : cs.disc₂ (ballCenter m) = a₂ (ballCenter m) := by
    rw [hcs₂, comp_apply, ballReflect_center]
  have hd₁c : cs.disc₁ (ballCenter m) = a₁ (ballCenter m) := by rw [hcs₁]
  have hA₁0 : A₁ 0 = a₁ (ballCenter m) := by
    have h := discChart_coords ha₁ (ballCenter m)
    rwa [show (ballCenter m).1 = (0 : EuclideanSpace ℝ (Fin m)) from rfl, map_zero] at h
  have hA₂0 : A₂ 0 = a₂ (ballCenter m) := by
    have h := discChart_coords ha₂ (ballCenter m)
    rwa [show (ballCenter m).1 = (0 : EuclideanSpace ℝ (Fin m)) from rfl, map_zero] at h
  set p₁ := cs.disc₁ (ballCenter m) with hp₁
  set p₂ := cs.disc₂ (ballCenter m) with hp₂
  have hp₁A : p₁ = A₁ 0 := hd₁c.trans hA₁0.symm
  have hp₂A : p₂ = A₂ 0 := hd₂c.trans hA₂0.symm
  have hA₁a : ∀ x (hx : x ∈ ballSet m 1), ∃ hz : discCoords m x ∈ openUnitBall m,
      A₁ x = a₁ ⟨discCoords m x, hz⟩ := fun x hx => by
    have hz : discCoords m x ∈ openUnitBall m := mem_ball_zero_iff.2 hx
    exact ⟨hz, discChart_apply ha₁ hz⟩
  have hA₂a : ∀ x (hx : x ∈ ballSet m 1), ∃ hz : discCoords m x ∈ openUnitBall m,
      A₂ x = a₂ ⟨discCoords m x, hz⟩ := fun x hx => by
    have hz : discCoords m x ∈ openUnitBall m := mem_ball_zero_iff.2 hx
    exact ⟨hz, discChart_apply ha₂ hz⟩
  have hglue : ∀ (y : puncture S₁ p₁) (y' : puncture S₂ p₂), cs.old₁ y = cs.old₂ y' ↔
      ∃ x ∈ Bs, y.1 = A₁ x ∧ y'.1 = A₂ (κ x) := by
    intro y y'
    rw [cs.old_eq_old]
    constructor
    · rintro ⟨s, t, z, w, ht, hz, hw, hy, hy'⟩
      have hs : ‖(s : EuclideanSpace ℝ (Fin m))‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
      set x := (discCoords m).symm (z : EuclideanSpace ℝ (Fin m)) with hx
      have hxe : euclid m x = t := by
        rw [euclid, hx, (discCoords m).apply_symm_apply, hz, norm_smul,
          Real.norm_of_nonneg ht.1.le, hs, mul_one]
      have hxB : x ∈ Bs := ⟨hxe ▸ ht.1, hxe ▸ ht.2⟩
      refine ⟨x, hxB, ?_, ?_⟩
      · rw [← hy, hcs₁, hx]
        exact (discChart_coords ha₁ z).symm
      · have hκx : κ x = (discCoords m).symm
            (ballReflect w : EuclideanSpace ℝ (Fin m)) := by
          apply (discCoords m).injective
          rw [(discCoords m).apply_symm_apply]
          change discCoords m (((1 - euclid m x) / euclid m x) • rf x) = euclideanReflection m w.1
          rw [map_smul, hrf, discCoords_coordinateReflection, ← map_smul, hw, hxe]
          congr 1
          rw [hx, (discCoords m).apply_symm_apply, hz, smul_smul, div_mul_cancel₀ _ ht.1.ne']
        rw [← hy', hcs₂, hκx]
        exact (discChart_coords ha₂ (ballReflect w)).symm
    · rintro ⟨x, hx, hy, hy'⟩
      set t := euclid m x with ht
      have ht0 : 0 < t := hx.1
      have ht1 : t < 1 := hx.2
      have hzn : ‖discCoords m x‖ = t := rfl
      have hsn : ‖t⁻¹ • discCoords m x‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), hzn, inv_mul_cancel₀ ht0.ne']
      set s : HandleSphere m := ⟨t⁻¹ • discCoords m x, mem_sphere_zero_iff_norm.2 hsn⟩ with hs
      have hz : discCoords m x ∈ openUnitBall m := mem_ball_zero_iff.2 (hzn ▸ ht1)
      have hw : (1 - t) • (s : EuclideanSpace ℝ (Fin m)) ∈ openUnitBall m := by
        refine mem_ball_zero_iff.2 ?_
        change ‖(1 - t) • (t⁻¹ • discCoords m x)‖ < 1
        rw [norm_smul, hsn, mul_one, Real.norm_of_nonneg (sub_nonneg.2 ht1.le)]
        linarith
      refine ⟨s, t, ⟨discCoords m x, hz⟩, ⟨(1 - t) • (s : EuclideanSpace ℝ (Fin m)), hw⟩,
        ⟨ht0, ht1⟩, ?_, rfl, ?_, ?_⟩
      · change discCoords m x = t • (t⁻¹ • discCoords m x)
        rw [smul_inv_smul₀ ht0.ne']
      · refine (congrFun hcs₁ _).trans (Eq.trans ?_ hy.symm)
        obtain ⟨_, h⟩ := hA₁a x (hBsb hx)
        exact h.symm
      · refine (congrFun hcs₂ _).trans (Eq.trans ?_ hy'.symm)
        obtain ⟨_, h⟩ := hA₂a (κ x) (hBsb (hκB x hx))
        rw [h, comp_apply]
        refine congrArg a₂ (Subtype.ext ?_)
        change euclideanReflection m ((1 - t) • (t⁻¹ • discCoords m x)) = discCoords m (κ x)
        change _ = discCoords m (((1 - euclid m x) / euclid m x) • rf x)
        rw [map_smul (discCoords m), hrf, discCoords_coordinateReflection, ← ht, smul_smul,
          div_eq_mul_inv, map_smul]
  have hAmem₁ : ∀ x ∈ Bs, A₁ x ∈ puncture S₁ p₁ := fun x hx h => by
    have h' : A₁ x = A₁ 0 := h.trans hp₁A
    exact hBs0 x hx (A₁.injOn (hA₁src ▸ hBsb hx) (hA₁src ▸ hball0) h')
  have hAmem₂ : ∀ x ∈ Bs, A₂ x ∈ puncture S₂ p₂ := fun x hx h => by
    have h' : A₂ x = A₂ 0 := h.trans hp₂A
    exact hBs0 x hx (A₂.injOn (hA₂src ▸ hBsb hx) (hA₂src ▸ hball0) h')
  have hAt₁ : ∀ y ∈ A₁.target, y ∈ puncture S₁ p₁ → A₁.symm y ∈ Bs ∧ A₁ (A₁.symm y) = y := by
    intro y hy hp
    have h1 : A₁.symm y ∈ ballSet m 1 := hA₁src ▸ A₁.map_target hy
    have h2 := A₁.right_inv hy
    refine ⟨⟨heuc0 _ fun h => hp ?_, h1⟩, h2⟩
    rw [h] at h2
    exact h2.symm.trans hp₁A.symm
  have hAt₂ : ∀ y ∈ A₂.target, y ∈ puncture S₂ p₂ → A₂.symm y ∈ Bs ∧ A₂ (A₂.symm y) = y := by
    intro y hy hp
    have h1 : A₂.symm y ∈ ballSet m 1 := hA₂src ▸ A₂.map_target hy
    have h2 := A₂.right_inv hy
    refine ⟨⟨heuc0 _ fun h => hp ?_, h1⟩, h2⟩
    rw [h] at h2
    exact h2.symm.trans hp₂A.symm
  set G₁ : S₁.space → ℝ → P := fun y r => open scoped Classical in
    if y ∈ A₁.target then N (A₁.symm y, r) else E₁.map (y, r - 1) with hG₁
  set G₂ : S₂.space → ℝ → P := fun y r => open scoped Classical in
    if y ∈ A₂.target then N (κ (A₂.symm y), r) else E₂.map (y, r - 1) with hG₂
  have hA₁t : ∀ x ∈ ballSet m 1, A₁ x ∈ A₁.target := fun x hx => A₁.map_source (hA₁src ▸ hx)
  have hA₂t : ∀ x ∈ ballSet m 1, A₂ x ∈ A₂.target := fun x hx => A₂.map_source (hA₂src ▸ hx)
  have hG₁A : ∀ x ∈ ballSet m 1, ∀ r, G₁ (A₁ x) r = N (x, r) := fun x hx r => by
    simp only [hG₁]
    rw [ite_eq_left (hA₁t x hx), A₁.left_inv (hA₁src ▸ hx)]
  have hG₂A : ∀ x ∈ ballSet m 1, ∀ r, G₂ (A₂ x) r = N (κ x, r) := fun x hx r => by
    simp only [hG₂]
    rw [ite_eq_left (hA₂t x hx), A₂.left_inv (hA₂src ▸ hx)]
  have hne₁ : Nonempty (puncture S₁ p₁) :=
    nonempty_puncture cs.disc₁_isSmoothOpenEmbedding.isOpenEmbedding
  have hne₂ : Nonempty (puncture S₂ p₂) :=
    nonempty_puncture cs.disc₂_isSmoothOpenEmbedding.isOpenEmbedding
  have hinv₁ := cs.old₁_isSmoothOpenEmbedding.isOpenEmbedding.injective
  have hinv₂ := cs.old₂_isSmoothOpenEmbedding.isOpenEmbedding.injective
  set J₀ : M.space → ℝ → P := fun q r => open scoped Classical in
    if q ∈ range cs.old₁ then G₁ (invFun cs.old₁ q).1 r else G₂ (invFun cs.old₂ q).1 r with hJ₀
  have hJ₀1 : ∀ (y : puncture S₁ p₁) (r : ℝ), J₀ (cs.old₁ y) r = G₁ y.1 r := fun y r => by
    simp only [hJ₀]
    rw [ite_eq_left (mem_range_self y), leftInverse_invFun hinv₁ y]
  have hJ₀2 : ∀ (y' : puncture S₂ p₂) (r : ℝ), J₀ (cs.old₂ y') r = G₂ y'.1 r := by
    intro y' r
    by_cases h : cs.old₂ y' ∈ range cs.old₁
    · obtain ⟨y, hy⟩ := h
      obtain ⟨x, hx, e1, e2⟩ := (hglue y y').1 hy
      rw [← hy, hJ₀1, e1, e2, hG₁A x (hBsb hx), hG₂A _ (hBsb (hκB x hx)), hκκ x hx]
    · simp only [hJ₀]
      rw [ite_eq_right h, leftInverse_invFun hinv₂ y']
  have hcover : ∀ q : M.space, (∃ x ∈ Bs, ∃ y : puncture S₁ p₁, y.1 = A₁ x ∧ cs.old₁ y = q) ∨
      (∃ y : puncture S₁ p₁, y.1 ∉ A₁.target ∧ cs.old₁ y = q) ∨
      (∃ y : puncture S₂ p₂, y.1 ∉ A₂.target ∧ cs.old₂ y = q) := by
    intro q
    have h : q ∈ range cs.old₁ ∪ range cs.old₂ := cs.covers ▸ mem_univ q
    rcases h with ⟨y, rfl⟩ | ⟨y', rfl⟩
    · by_cases hy : y.1 ∈ A₁.target
      · obtain ⟨h1, h2⟩ := hAt₁ _ hy y.2
        exact Or.inl ⟨_, h1, y, h2.symm, rfl⟩
      · exact Or.inr (Or.inl ⟨y, hy, rfl⟩)
    · by_cases hy : y'.1 ∈ A₂.target
      · obtain ⟨h1, h2⟩ := hAt₂ _ hy y'.2
        have hx := hκB _ h1
        refine Or.inl ⟨_, hx, ⟨_, hAmem₁ _ hx⟩, rfl, ?_⟩
        refine (hglue _ y').2 ⟨_, hx, rfl, ?_⟩
        rw [hκκ _ h1, h2]
      · exact Or.inr (Or.inr ⟨y', hy, rfl⟩)
  have hvalN : ∀ x ∈ Bs, ∀ y : puncture S₁ p₁, y.1 = A₁ x → ∀ r,
      J₀ (cs.old₁ y) r = N (x, r) := fun x hx y hy r => by
    rw [hJ₀1, hy, hG₁A x (hBsb hx)]
  have hvalF₁ : ∀ y : puncture S₁ p₁, y.1 ∉ A₁.target → ∀ r,
      J₀ (cs.old₁ y) r = E₁.map (y.1, r - 1) := fun y hy r => by
    rw [hJ₀1]
    exact ite_eq_right hy
  have hvalF₂ : ∀ y : puncture S₂ p₂, y.1 ∉ A₂.target → ∀ r,
      J₀ (cs.old₂ y) r = E₂.map (y.1, r - 1) := fun y hy r => by
    rw [hJ₀2]
    exact ite_eq_right hy
  have hhull₁ : ∀ (y : S₁.space) (r c : ℝ), ι (E₁.map (y, r)) ∈ E₁.hull c ↔ r ≤ c :=
    fun y r c => E₁.point_mem_hull_iff hι (p := (y, r))
  have hhull₂ : ∀ (y : S₂.space) (r c : ℝ), ι (E₂.map (y, r)) ∈ E₂.hull c ↔ r ≤ c :=
    fun y r c => E₂.point_mem_hull_iff hι (p := (y, r))
  have hτF₁ : ∀ x ∈ ballSet m 1, ∀ u, ∀ y : S₁.space, y ∉ A₁.target → ∀ r ≤ 0,
      τ (x, u) ≠ E₁.map (y, r - 1) := by
    intro x hx u y hy r hr h
    rcases le_or_gt u 0 with hu | hu
    · rw [hτlow x hx u hu] at h
      have h1 : A₁ x = y := congrArg Prod.fst (E₁.embedding.isOpenEmbedding.injective h)
      exact hy (h1 ▸ hA₁t x hx)
    · refine hτout₁ x hx u hu ?_
      rw [h, hhull₁]
      linarith
  have hτF₂ : ∀ x ∈ ballSet m 1, ∀ u, ∀ y : S₂.space, y ∉ A₂.target → ∀ r ≤ 0,
      τ (x, u) ≠ E₂.map (y, r - 1) := by
    intro x hx u y hy r hr h
    rcases le_or_gt L u with hu | hu
    · rw [hτhigh x hx u hu] at h
      have h1 : A₂ (rf x) = y := congrArg Prod.fst (E₂.embedding.isOpenEmbedding.injective h)
      refine hy (h1 ▸ hA₂t _ ?_)
      change euclid m (rf x) < 1
      rw [hrfe]
      exact hx
    · refine hτout₂ x hx u hu ?_
      rw [h, hhull₂]
      linarith
  have hQinj : ∀ x ∈ Bs, ∀ r < 0, ∀ x' ∈ Bs, ∀ r' < 0, Q (x, r) = Q (x', r') →
      x = x' ∧ r = r' := by
    intro x hx r hr x' hx' r' hr' h
    have h1 : bend L (euclid m x, r) = bend L (euclid m x', r') := by
      have h3 : (Q (x, r)).2 = (Q (x', r')).2 := congrArg Prod.snd h
      refine Prod.ext ?_ h3
      change bendWidth (euclid m x) r = bendWidth (euclid m x') r'
      rw [← hQe x hx, ← hQe x' hx', h]
    obtain ⟨e1, e2⟩ := Prod.mk.inj (injOn_bend hL0 hr hr' h1)
    refine ⟨?_, e2⟩
    have h2 := congrArg Prod.fst h
    change (bendWidth (euclid m x) r / euclid m x) • x =
      (bendWidth (euclid m x') r' / euclid m x') • x' at h2
    rw [e1, e2] at h2
    exact smul_right_injective (Fin m → ℝ) (div_pos (bendWidth_pos _ _) hx'.1).ne' h2
  have hJ₀inj : ∀ q q' : M.space, ∀ r < 0, ∀ r' < 0, J₀ q r = J₀ q' r' → q = q' ∧ r = r' := by
    intro q q' r hr r' hr' h
    rcases hcover q with ⟨x, hx, y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases hcover q' with ⟨x', hx', y', hy', rfl⟩ | ⟨y', hy', rfl⟩ | ⟨y', hy', rfl⟩
    · rw [hvalN x hx y hy, hvalN x' hx' y' hy'] at h
      have h1 := @hτinj (Q (x, r)) ⟨hBsb (hQB x hx r hr), mem_univ _⟩ (Q (x', r'))
        ⟨hBsb (hQB x' hx' r' hr'), mem_univ _⟩ h
      obtain ⟨e1, e2⟩ := hQinj x hx r hr x' hx' r' hr' h1
      subst e1
      exact ⟨congrArg cs.old₁ (Subtype.ext (hy.trans hy'.symm)), e2⟩
    · rw [hvalN x hx y hy, hvalF₁ y' hy'] at h
      exact absurd h (hτF₁ _ (hBsb (hQB x hx r hr)) _ _ hy' r' hr'.le)
    · rw [hvalN x hx y hy, hvalF₂ y' hy'] at h
      exact absurd h (hτF₂ _ (hBsb (hQB x hx r hr)) _ _ hy' r' hr'.le)
    · rw [hvalF₁ y hy, hvalN x' hx' y' hy'] at h
      exact absurd h.symm (hτF₁ _ (hBsb (hQB x' hx' r' hr')) _ _ hy r hr.le)
    · rw [hvalF₁ y hy, hvalF₁ y' hy'] at h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (E₁.embedding.isOpenEmbedding.injective h)
      exact ⟨congrArg cs.old₁ (Subtype.ext e1), by linarith⟩
    · rw [hvalF₁ y hy, hvalF₂ y' hy'] at h
      have h1 := hr₁ y.1 (r - 1)
      rw [h] at h1
      exact (disjoint_left.1 hdisj h1 (hr₂ _ _)).elim
    · rw [hvalF₂ y hy, hvalN x' hx' y' hy'] at h
      exact absurd h.symm (hτF₂ _ (hBsb (hQB x' hx' r' hr')) _ _ hy r hr.le)
    · rw [hvalF₂ y hy, hvalF₁ y' hy'] at h
      have h1 := hr₂ y.1 (r - 1)
      rw [h] at h1
      exact (disjoint_left.1 hdisj (hr₁ _ _) h1).elim
    · rw [hvalF₂ y hy, hvalF₂ y' hy'] at h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (E₂.embedding.isOpenEmbedding.injective h)
      exact ⟨congrArg cs.old₂ (Subtype.ext e1), by linarith⟩
  have : Nonempty (Fin m → ℝ) := ⟨0⟩
  have : Nonempty ((Fin m → ℝ) × ℝ) := ⟨(0, 0)⟩
  set ρ : ℝ → ℝ := fun x => -exp (-x) with hρ
  have hρneg : ∀ x, ρ x < 0 := fun x => neg_lt_zero.2 (exp_pos _)
  have hρmono : StrictMono ρ := fun a b h => neg_lt_neg (exp_lt_exp.2 (neg_lt_neg h))
  have hρs : ContDiff ℝ ∞ ρ := (contDiff_id.neg.exp).neg
  have hρlog : ∀ r < 0, ρ (-log (-r)) = r := fun r hr => by
    simp only [hρ, neg_neg]
    rw [exp_log (neg_pos.2 hr), neg_neg]
  have hlogρ : ∀ x, -log (-ρ x) = x := fun x => by
    simp only [hρ, neg_neg, log_exp]
  obtain ⟨ρc, hρcs, hρcsrc, hρcc⟩ := exists_smoothChart_of_inverse (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ))
    (a := ρ) (b := fun r => -log (-r)) isOpen_univ hρs.contMDiff.contMDiffOn (fun x _ => by
      refine ⟨?_, hlogρ x, ?_⟩
      · exact ((contDiffAt_log.2 (neg_ne_zero.2 (hρneg x).ne)).comp _
          contDiffAt_id.neg).neg.contMDiffAt
      · filter_upwards [Iio_mem_nhds (hρneg x)] with y hy using hρlog y hy)
  have hsh : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V],
      ∃ s : OpenPartialHomeomorph (V × ℝ) (V × ℝ), IsSmoothChart 𝓘(ℝ, V × ℝ) 𝓘(ℝ, V × ℝ) s ∧
        s.source = univ ∧ ⇑s = fun p => (p.1, p.2 - 1) := by
    intro V _ _
    refine ⟨((Homeomorph.refl V).prodCongr (Homeomorph.subRight (1 : ℝ))).toOpenPartialHomeomorph,
      ⟨?_, ?_⟩, rfl, rfl⟩
    · exact (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff.contMDiffOn
    · exact (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff.contMDiffOn
  obtain ⟨sh, hshs, hshsrc, hshc⟩ := hsh (Fin m → ℝ)
  set τc := sh.trans e with hτc
  have hτcs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) τc := hshs.trans hes
  have hτcc : ∀ p, τc p = τ p := fun p => by
    change e (sh p) = _
    rw [hshc]
  have hτcsrc : ∀ x ∈ ballSet m 1, ∀ u : ℝ, ((x, u) : (Fin m → ℝ) × ℝ) ∈ τc.source :=
    fun x hx u => by
      refine ⟨by change _ ∈ sh.source; rw [hshsrc]; exact mem_univ _, ?_⟩
      change sh (x, u) ∈ e.source
      rw [hshc]
      exact hτsrc x hx u
  set bc := bendChart hL0 with hbc
  set Qi : (Fin m → ℝ) × ℝ → (Fin m → ℝ) × ℝ := fun p =>
    (((bc.symm (euclid m p.1, p.2)).1 / euclid m p.1) • p.1, (bc.symm (euclid m p.1, p.2)).2)
    with hQi
  set UQ : Set ((Fin m → ℝ) × ℝ) := {p | p.1 ∈ Bs ∧ p.2 < 0} with hUQ
  have hUQo : IsOpen UQ := (hBso.preimage continuous_fst).inter
    (isOpen_lt continuous_snd continuous_const)
  have hQs : ContDiffOn ℝ ∞ Q UQ := by
    intro p hp
    have he : ContDiffAt ℝ ∞ (fun p : (Fin m → ℝ) × ℝ => euclid m p.1) p :=
      (heucs p.1 (hBs0 _ hp.1)).comp p contDiffAt_fst
    have hb : ContDiffAt ℝ ∞ (fun p : (Fin m → ℝ) × ℝ => bend L (euclid m p.1, p.2)) p :=
      (contDiff_bend L).contDiffAt.comp p (he.prodMk contDiffAt_snd)
    exact (((hb.fst.div he hp.1.1.ne').smul contDiffAt_fst).prodMk hb.snd).contDiffWithinAt
  have hQdata : ∀ p ∈ UQ, ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × ℝ) 𝓘(ℝ, (Fin m → ℝ) × ℝ) ∞ Qi (Q p) ∧
      Qi (Q p) = p ∧ ∀ᶠ z in 𝓝 (Q p), Q (Qi z) = z := by
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    have hx' : x ∈ Bs := hx
    have hr' : r < 0 := hr
    set z := Q (x, r) with hz
    have hzB : z.1 ∈ Bs := hQB x hx' r hr'
    have hbz : (euclid m z.1, z.2) = bend L (euclid m x, r) :=
      Prod.ext (hQe x hx' r) rfl
    have hsrc : (euclid m x, r) ∈ bc.source := hr'
    have ht : (euclid m z.1, z.2) ∈ bc.target := hbz ▸ bc.map_source hsrc
    have hinv : bc.symm (euclid m z.1, z.2) = (euclid m x, r) := by
      rw [hbz]
      exact bc.left_inv hsrc
    have hQiz : Qi z = (x, r) := by
      simp only [hQi]
      rw [hinv]
      refine Prod.ext ?_ rfl
      change (euclid m x / euclid m z.1) • z.1 = x
      have h1 : z.1 = (bendWidth (euclid m x) r / euclid m x) • x := rfl
      have h2 : euclid m z.1 = bendWidth (euclid m x) r := hQe x hx' r
      rw [h2, h1, smul_smul, div_mul_div_comm, mul_comm (euclid m x), div_self
        (mul_pos (bendWidth_pos _ _) hx'.1).ne', one_smul]
    have hQis : ContDiffAt ℝ ∞ Qi z := by
      have he : ContDiffAt ℝ ∞ (fun p : (Fin m → ℝ) × ℝ => euclid m p.1) z :=
        (heucs z.1 (hBs0 _ hzB)).comp z contDiffAt_fst
      have hb : ContDiffAt ℝ ∞ (fun p : (Fin m → ℝ) × ℝ => bc.symm (euclid m p.1, p.2)) z :=
        ((contDiffOn_bendChart_symm hL0).contDiffAt (bc.open_target.mem_nhds ht)).comp z
          (he.prodMk contDiffAt_snd)
      exact ((hb.fst.div he hzB.1.ne').smul contDiffAt_fst).prodMk hb.snd
    refine ⟨hQis.contMDiffAt, hQiz, ?_⟩
    have hct : ContinuousAt (fun p : (Fin m → ℝ) × ℝ => (euclid m p.1, p.2)) z :=
      ((continuous_euclid.comp continuous_fst).prodMk continuous_snd).continuousAt
    have h1 : ∀ᶠ w in 𝓝 z, (euclid m w.1, w.2) ∈ bc.target :=
      hct.preimage_mem_nhds (bc.open_target.mem_nhds ht)
    have h2 : ∀ᶠ w in 𝓝 z, w.1 ∈ Bs :=
      continuousAt_fst.preimage_mem_nhds (hBso.mem_nhds hzB)
    have h3 : ∀ᶠ w in 𝓝 z, Qi w ∈ UQ := by
      refine hQis.continuousAt.preimage_mem_nhds (hUQo.mem_nhds ?_)
      rw [hQiz]
      exact ⟨hx', hr'⟩
    filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
    set tr := bc.symm (euclid m w.1, w.2) with htr
    have hb : bend L tr = (euclid m w.1, w.2) := bc.right_inv hw1
    have ht0 : 0 < tr.1 := by
      by_contra hneg
      have h1 : 7 / 8 ≤ 1 - tr.1 := by linarith [not_lt.1 hneg]
      have h2 : 1 - tr.1 ≤ dip tr.1 := by
        rw [dip, tail_of_ge h1]
        linarith [tail_nonneg tr.1]
      have h3 : bendWidth tr.1 tr.2 = euclid m w.1 := congrArg Prod.fst hb
      linarith [h2.trans (dip_le_bendWidth tr.1 tr.2), hw2.2, not_lt.1 hneg]
    have he : euclid m ((tr.1 / euclid m w.1) • w.1) = tr.1 := by
      rw [euclid_smul, abs_of_pos (div_pos ht0 hw2.1), div_mul_cancel₀ _ hw2.1.ne']
    have hQiw : Qi w = ((tr.1 / euclid m w.1) • w.1, tr.2) := rfl
    have h4 : (bendWidth tr.1 tr.2, bendHeight L tr.1 tr.2) = (euclid m w.1, w.2) := hb
    obtain ⟨h5, h6⟩ := Prod.mk.inj h4
    rw [hQiw]
    refine Prod.ext ?_ ?_
    · change (bendWidth (euclid m ((tr.1 / euclid m w.1) • w.1)) tr.2 /
        euclid m ((tr.1 / euclid m w.1) • w.1)) • ((tr.1 / euclid m w.1) • w.1) = w.1
      rw [he, h5, smul_smul, div_mul_div_comm, mul_comm (euclid m w.1),
        div_self (mul_pos ht0 hw2.1).ne', one_smul]
    · change bendHeight L (euclid m ((tr.1 / euclid m w.1) • w.1)) tr.2 = w.2
      rw [he, h6]
  obtain ⟨Qc, hQcs, hQcsrc, hQcc⟩ := exists_smoothChart_of_inverse
    (I := 𝓘(ℝ, (Fin m → ℝ) × ℝ)) (J := 𝓘(ℝ, (Fin m → ℝ) × ℝ)) (a := Q) (b := Qi) hUQo
    hQs.contMDiffOn hQdata
  set Nc := Qc.trans τc with hNc
  have hNcs : IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (closedModel (m + 1)) Nc := hQcs.trans hτcs
  have hNcc : ∀ p, Nc p = N p := fun p => by
    change τc (Qc p) = _
    rw [hτcc, hQcc]
  have hNcsrc : ∀ x ∈ Bs, ∀ r < 0, ((x, r) : (Fin m → ℝ) × ℝ) ∈ Nc.source := by
    intro x hx r hr
    refine ⟨by change _ ∈ Qc.source; rw [hQcsrc]; exact ⟨hx, hr⟩, ?_⟩
    change Qc (x, r) ∈ τc.source
    rw [hQcc]
    exact hτcsrc _ (hBsb (hQB x hx r hr)) _
  have hprod : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (Fin m → ℝ) X]
      (A : OpenPartialHomeomorph (Fin m → ℝ) X),
      IsSmoothChart 𝓘(ℝ, Fin m → ℝ) (closedModel m) A →
      ∃ B : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) (X × ℝ),
        IsSmoothChart 𝓘(ℝ, (Fin m → ℝ) × ℝ) (endModel m) B ∧ B.source = A.source ×ˢ univ ∧
          B.target = A.target ×ˢ univ ∧ ⇑B = (fun p => (A p.1, p.2)) ∧
          ⇑B.symm = fun p => (A.symm p.1, p.2) := by
    intro X _ _ A hA
    refine ⟨A.prod (OpenPartialHomeomorph.refl ℝ), ⟨?_, ?_⟩, rfl, rfl, rfl, rfl⟩
    · rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hA.smooth.prodMap contMDiffOn_id
    · rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hA.smooth_symm.prodMap contMDiffOn_id
  obtain ⟨B₁, hB₁s, hB₁src, hB₁t, hB₁c, hB₁i⟩ := hprod A₁ hA₁s
  obtain ⟨B₂, hB₂s, hB₂src, hB₂t, hB₂c, hB₂i⟩ := hprod A₂ hA₂s
  have hκdata : ∀ p ∈ UQ, ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × ℝ) 𝓘(ℝ, (Fin m → ℝ) × ℝ) ∞
      (fun p : (Fin m → ℝ) × ℝ => (κ p.1, p.2)) (κ p.1, p.2) ∧
      (κ (κ p.1), p.2) = p ∧
      ∀ᶠ z in 𝓝 (κ p.1, p.2), ((κ (κ z.1), z.2) : (Fin m → ℝ) × ℝ) = z := by
    intro p hp
    have hk := hκB _ hp.1
    refine ⟨?_, by rw [hκκ _ hp.1], ?_⟩
    · exact (((hκs.contDiffAt (hBso.mem_nhds hk)).comp (κ p.1, p.2) contDiffAt_fst).prodMk
        contDiffAt_snd).contMDiffAt
    · filter_upwards [continuousAt_fst.preimage_mem_nhds (hBso.mem_nhds hk)] with z hz
      rw [hκκ _ hz]
  obtain ⟨κc, hκcs, hκcsrc, hκcc⟩ := exists_smoothChart_of_inverse
    (I := 𝓘(ℝ, (Fin m → ℝ) × ℝ)) (J := 𝓘(ℝ, (Fin m → ℝ) × ℝ))
    (a := fun p : (Fin m → ℝ) × ℝ => (κ p.1, p.2))
    (b := fun p : (Fin m → ℝ) × ℝ => (κ p.1, p.2)) hUQo
    (((hκs.comp contDiff_fst.contDiffOn fun p hp => hp.1).prodMk
      contDiff_snd.contDiffOn).contMDiffOn) hκdata
  have hJE : ∀ {S : OrientedHomotopySphere.{0} m} (E : End ι S) [Nonempty (S.space × ℝ)],
      ∃ J : OpenPartialHomeomorph (S.space × ℝ) P,
        IsSmoothChart (endModel m) (closedModel (m + 1)) J ∧ J.source = univ ∧
          ⇑J = fun p => E.map (p.1, p.2 - 1) := by
    intro S E _
    obtain ⟨g, hg, hgs⟩ := exists_smooth_inverse E.embedding
    have hmap : ∀ p : S.space × ℝ, (fun p : S.space × ℝ => E.map (p.1, p.2 - 1)) p =
        E.map (p.1, p.2 - 1) := fun _ => rfl
    have hsm : ContMDiff (endModel m) (closedModel (m + 1)) ∞
        (fun p : S.space × ℝ => E.map (p.1, p.2 - 1)) :=
      E.embedding.isLocalDiffeomorph.contMDiff.comp
        (contMDiff_fst.prodMk ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd))
    obtain ⟨J, hJs, hJsrc, hJc⟩ := exists_smoothChart_of_inverse (I := endModel m)
      (J := closedModel (m + 1)) (a := fun p : S.space × ℝ => E.map (p.1, p.2 - 1))
      (b := fun z => ((g z).1, (g z).2 + 1)) isOpen_univ hsm.contMDiffOn (fun p _ => by
        refine ⟨?_, ?_, ?_⟩
        · have h1 := hgs (p.1, p.2 - 1)
          exact (contMDiffAt_fst.comp _ h1).prodMk
            ((contDiff_id.add contDiff_const).contMDiff.contMDiffAt.comp _
              (contMDiffAt_snd.comp _ h1))
        · rw [hg]
          exact Prod.ext rfl (sub_add_cancel _ _)
        · filter_upwards [E.embedding.isOpenEmbedding.isOpen_range.mem_nhds
            (mem_range_self (p.1, p.2 - 1))] with z hz
          obtain ⟨w, rfl⟩ := hz
          rw [hg, add_sub_cancel_right])
    exact ⟨J, hJs, hJsrc, hJc⟩
  have : Nonempty (S₁.space × ℝ) := ⟨(a₁ (ballCenter m), 0)⟩
  have : Nonempty (S₂.space × ℝ) := ⟨(a₂ (ballCenter m), 0)⟩
  obtain ⟨J₁c, hJ₁s, hJ₁src, hJ₁c⟩ := hJE E₁
  obtain ⟨J₂c, hJ₂s, hJ₂src, hJ₂c⟩ := hJE E₂
  set k₇ : Set (Fin m → ℝ) := (discCoords m).symm '' closedBall 0 (7 / 8) with hk₇
  have hk₇c : IsCompact k₇ := (isCompact_closedBall _ _).image (discCoords m).symm.continuous
  have hk₇m : ∀ x, x ∈ k₇ ↔ euclid m x ≤ 7 / 8 := by
    intro x
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [euclid, (discCoords m).apply_symm_apply]
      exact mem_closedBall_zero_iff.1 hv
    · exact fun h => ⟨discCoords m x, mem_closedBall_zero_iff.2 h,
        (discCoords m).symm_apply_apply x⟩
  have hk₇b : k₇ ⊆ ballSet m 1 := fun x hx =>
    lt_of_le_of_lt ((hk₇m x).1 hx) (by norm_num)
  have hc₁ : IsClosed (A₁ '' k₇) :=
    (hk₇c.image_of_continuousOn (A₁.continuousOn.mono (hA₁src ▸ hk₇b))).isClosed
  have hc₂ : IsClosed (A₂ '' k₇) :=
    (hk₇c.image_of_continuousOn (A₂.continuousOn.mono (hA₂src ▸ hk₇b))).isClosed
  have hG₁loc : ∀ y ∈ puncture S₁ p₁, ∀ r < 0,
      ∃ g : OpenPartialHomeomorph (S₁.space × ℝ) P,
        IsSmoothChart (endModel m) (closedModel (m + 1)) g ∧ (y, r) ∈ g.source ∧
          ∀ᶠ z in 𝓝 (y, r), G₁ z.1 z.2 = g z := by
    intro y hy r hr
    have hneg : ∀ᶠ z in 𝓝 (y, r), z.2 < 0 := continuousAt_snd.preimage_mem_nhds (Iio_mem_nhds hr)
    by_cases h7 : y ∈ A₁ '' k₇
    · have hyt : y ∈ A₁.target := by
        obtain ⟨x, hx, rfl⟩ := h7
        exact hA₁t x (hk₇b hx)
      obtain ⟨hx, hAx⟩ := hAt₁ y hyt hy
      refine ⟨B₁.symm.trans Nc, hB₁s.symm.trans hNcs, ⟨?_, ?_⟩, ?_⟩
      · change (y, r) ∈ B₁.target
        rw [hB₁t]
        exact ⟨hyt, mem_univ _⟩
      · change B₁.symm (y, r) ∈ Nc.source
        rw [hB₁i]
        exact hNcsrc _ hx r hr
      · have h1 : ∀ᶠ z in 𝓝 (y, r), z.1 ∈ A₁.target :=
          continuousAt_fst.preimage_mem_nhds (A₁.open_target.mem_nhds hyt)
        filter_upwards [h1] with z hz
        change _ = Nc (B₁.symm z)
        rw [hNcc, hB₁i]
        exact ite_eq_left hz
    · refine ⟨J₁c, hJ₁s, hJ₁src ▸ mem_univ _, ?_⟩
      have h1 : ∀ᶠ z in 𝓝 (y, r), z.1 ∉ A₁ '' k₇ :=
        continuousAt_fst.preimage_mem_nhds (x := (y, r)) (hc₁.isOpen_compl.mem_nhds h7)
      have h2 : ∀ᶠ z in 𝓝 (y, r), z.1 ∈ puncture S₁ p₁ :=
        continuousAt_fst.preimage_mem_nhds ((puncture S₁ p₁).isOpen.mem_nhds hy)
      filter_upwards [h1, h2, hneg] with z hz hzp hzr
      rw [hJ₁c]
      by_cases hzt : z.1 ∈ A₁.target
      · obtain ⟨hx, hAx⟩ := hAt₁ z.1 hzt hzp
        have h7' : 7 / 8 ≤ euclid m (A₁.symm z.1) := by
          by_contra h
          exact hz ⟨_, (hk₇m _).2 (le_of_not_ge h), hAx⟩
        rw [show G₁ z.1 z.2 = N (A₁.symm z.1, z.2) from ite_eq_left hzt, hNfar₁ _ hx h7' _ hzr.le,
          hAx]
      · exact ite_eq_right hzt
  have hG₂loc : ∀ y ∈ puncture S₂ p₂, ∀ r < 0,
      ∃ g : OpenPartialHomeomorph (S₂.space × ℝ) P,
        IsSmoothChart (endModel m) (closedModel (m + 1)) g ∧ (y, r) ∈ g.source ∧
          ∀ᶠ z in 𝓝 (y, r), G₂ z.1 z.2 = g z := by
    intro y hy r hr
    have hneg : ∀ᶠ z in 𝓝 (y, r), z.2 < 0 := continuousAt_snd.preimage_mem_nhds (Iio_mem_nhds hr)
    by_cases h7 : y ∈ A₂ '' k₇
    · have hyt : y ∈ A₂.target := by
        obtain ⟨x, hx, rfl⟩ := h7
        exact hA₂t x (hk₇b hx)
      obtain ⟨hx, hAx⟩ := hAt₂ y hyt hy
      refine ⟨(B₂.symm.trans κc).trans Nc, (hB₂s.symm.trans hκcs).trans hNcs,
        ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · change (y, r) ∈ B₂.target
        rw [hB₂t]
        exact ⟨hyt, mem_univ _⟩
      · change B₂.symm (y, r) ∈ κc.source
        rw [hB₂i, hκcsrc]
        exact ⟨hx, hr⟩
      · change κc (B₂.symm (y, r)) ∈ Nc.source
        rw [hκcc, hB₂i]
        exact hNcsrc _ (hκB _ hx) r hr
      · have h1 : ∀ᶠ z in 𝓝 (y, r), z.1 ∈ A₂.target :=
          continuousAt_fst.preimage_mem_nhds (A₂.open_target.mem_nhds hyt)
        filter_upwards [h1] with z hz
        change _ = Nc (κc (B₂.symm z))
        rw [hNcc, hκcc, hB₂i]
        exact ite_eq_left hz
    · refine ⟨J₂c, hJ₂s, hJ₂src ▸ mem_univ _, ?_⟩
      have h1 : ∀ᶠ z in 𝓝 (y, r), z.1 ∉ A₂ '' k₇ :=
        continuousAt_fst.preimage_mem_nhds (x := (y, r)) (hc₂.isOpen_compl.mem_nhds h7)
      have h2 : ∀ᶠ z in 𝓝 (y, r), z.1 ∈ puncture S₂ p₂ :=
        continuousAt_fst.preimage_mem_nhds ((puncture S₂ p₂).isOpen.mem_nhds hy)
      filter_upwards [h1, h2, hneg] with z hz hzp hzr
      rw [hJ₂c]
      by_cases hzt : z.1 ∈ A₂.target
      · obtain ⟨hx, hAx⟩ := hAt₂ z.1 hzt hzp
        have h7' : 7 / 8 ≤ euclid m (A₂.symm z.1) := by
          by_contra h
          exact hz ⟨_, (hk₇m _).2 (le_of_not_ge h), hAx⟩
        rw [show G₂ z.1 z.2 = N (κ (A₂.symm z.1), z.2) from ite_eq_left hzt,
          hNfar₂ _ hx h7' _ hzr.le, hAx]
      · exact ite_eq_right hzt
  have hOld : ∀ {S : OrientedHomotopySphere.{0} m} {p : S.space} [Nonempty (puncture S p)]
      {old : puncture S p → M.space},
      IsSmoothOpenEmbedding (closedModel m) (closedModel m) old →
      ∃ O : OpenPartialHomeomorph S.space M.space, IsSmoothChart (closedModel m) (closedModel m) O ∧
        O.source = puncture S p ∧ ∀ y : puncture S p, O y.1 = old y := by
    intro S p _ old hold
    obtain ⟨g, hg, hgs⟩ := exists_smooth_inverse hold
    have : Nonempty S.space := ⟨(Classical.arbitrary (puncture S p)).1⟩
    set af : S.space → M.space := fun y => open scoped Classical in
      if h : y ∈ puncture S p then old ⟨y, h⟩ else old (Classical.arbitrary _) with haf
    have hafe : ∀ y : puncture S p, af y.1 = old y := fun y => dite_eq_left y.2
    have hafs : ∀ y : puncture S p, ContMDiffAt (closedModel m) (closedModel m) ∞ af y.1 := by
      intro y
      refine contMDiffAt_subtype_iff.1 ?_
      rw [show (fun z : puncture S p => af z.1) = old from funext hafe]
      exact hold.isLocalDiffeomorph.contMDiff y
    obtain ⟨O, hOs, hOsrc, hOc⟩ := exists_smoothChart_of_inverse (I := closedModel m)
      (J := closedModel m) (a := af) (b := fun q => (g q).1) (puncture S p).isOpen
      (fun y hy => (hafs ⟨y, hy⟩).contMDiffWithinAt) (fun y hy => by
        have e1 : af y = old ⟨y, hy⟩ := hafe ⟨y, hy⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [e1]
          exact contMDiff_subtype_val.contMDiffAt.comp _ (hgs ⟨y, hy⟩)
        · rw [e1, hg]
        · rw [e1]
          filter_upwards [hold.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self (f := old) ⟨y, hy⟩)]
            with q hq
          obtain ⟨w, rfl⟩ := hq
          rw [hg, hafe])
    exact ⟨O, hOs, hOsrc, fun y => by rw [hOc, hafe]⟩
  obtain ⟨O₁, hO₁s, hO₁src, hO₁c⟩ := hOld cs.old₁_isSmoothOpenEmbedding
  obtain ⟨O₂, hO₂s, hO₂src, hO₂c⟩ := hOld cs.old₂_isSmoothOpenEmbedding
  set J : M.space × ℝ → P := fun p => J₀ p.1 (ρ p.2) with hJ
  have hJinj : InjOn J univ := by
    rintro ⟨q, x⟩ - ⟨q', x'⟩ - h
    obtain ⟨e1, e2⟩ := hJ₀inj q q' _ (hρneg x) _ (hρneg x') h
    exact Prod.ext e1 (hρmono.injective e2)
  have hJloc : ∀ p ∈ (univ : Set (M.space × ℝ)),
      ∃ g : OpenPartialHomeomorph (M.space × ℝ) P,
        IsSmoothChart (endModel m) (closedModel (m + 1)) g ∧ p ∈ g.source ∧ J =ᶠ[𝓝 p] g := by
    rintro ⟨q, x⟩ -
    have main : ∀ {S : OrientedHomotopySphere.{0} m} {p : S.space}
        {O : OpenPartialHomeomorph S.space M.space} {old : puncture S p → M.space}
        {G : S.space → ℝ → P},
        IsSmoothChart (closedModel m) (closedModel m) O → O.source = puncture S p →
        (∀ y : puncture S p, O y.1 = old y) → (∀ (y : puncture S p) r, J₀ (old y) r = G y.1 r) →
        (∀ y ∈ puncture S p, ∀ r < 0, ∃ g : OpenPartialHomeomorph (S.space × ℝ) P,
          IsSmoothChart (endModel m) (closedModel (m + 1)) g ∧ (y, r) ∈ g.source ∧
            ∀ᶠ z in 𝓝 (y, r), G z.1 z.2 = g z) →
        ∀ y : puncture S p, old y = q →
        ∃ g : OpenPartialHomeomorph (M.space × ℝ) P,
          IsSmoothChart (endModel m) (closedModel (m + 1)) g ∧ (q, x) ∈ g.source ∧
            J =ᶠ[𝓝 (q, x)] g := by
      intro S p O old G hOs hOsrc hOc hJG hloc y hy
      obtain ⟨g, hg, hmem, hev⟩ := hloc y.1 y.2 (ρ x) (hρneg x)
      set W := O.symm.prod ρc with hW
      have hWs : IsSmoothChart (endModel m) (endModel m) W :=
        ⟨hOs.smooth_symm.prodMap hρcs.smooth, hOs.smooth.prodMap hρcs.smooth_symm⟩
      have hyS : y.1 ∈ O.source := by
        rw [hOsrc]
        exact y.2
      have hqO : q ∈ O.target := by
        rw [← hy, ← hOc]
        exact O.map_source hyS
      have hOq : O.symm q = y.1 := by
        rw [← hy, ← hOc]
        exact O.left_inv hyS
      have hWq : W (q, x) = (y.1, ρ x) := by
        change (O.symm q, ρc x) = _
        rw [hOq, hρcc]
      have hWm : (q, x) ∈ W.source := ⟨hqO, hρcsrc ▸ mem_univ _⟩
      refine ⟨W.trans g, hWs.trans hg, ⟨hWm, ?_⟩, ?_⟩
      · change W (q, x) ∈ g.source
        rw [hWq]
        exact hmem
      have h1 : ∀ᶠ z in 𝓝 (q, x), z.1 ∈ O.target :=
        continuousAt_fst.preimage_mem_nhds (O.open_target.mem_nhds hqO)
      have h2 : ∀ᶠ z in 𝓝 (q, x), G (W z).1 (W z).2 = g (W z) := by
        have hc := (W.continuousAt hWm).tendsto
        rw [hWq] at hc
        exact hc.eventually hev
      filter_upwards [h1, h2] with z hz1 hz2
      have hzs : O.symm z.1 ∈ puncture S p := by
        have := O.map_target hz1
        rwa [hOsrc] at this
      have hzq : old ⟨O.symm z.1, hzs⟩ = z.1 := by
        rw [← hOc]
        exact O.right_inv hz1
      have hWz : W z = (O.symm z.1, ρ z.2) := by
        change (O.symm z.1, ρc z.2) = _
        rw [hρcc]
      change J₀ z.1 (ρ z.2) = g (W z)
      rw [← hz2, hWz, ← hJG ⟨O.symm z.1, hzs⟩, hzq]
    have h : q ∈ range cs.old₁ ∪ range cs.old₂ := cs.covers ▸ mem_univ q
    rcases h with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact main hO₁s hO₁src hO₁c hJ₀1 hG₁loc y hy
    · exact main hO₂s hO₂src hO₂c hJ₀2 hG₂loc y hy
  obtain ⟨y₀⟩ := hne₁
  have : Nonempty (M.space × ℝ) := ⟨(cs.old₁ y₀, 0)⟩
  obtain ⟨Jc, hJcs, hJcsrc, hJcc⟩ := exists_smoothChart_of_locally (I := endModel m)
    (J := closedModel (m + 1)) isOpen_univ hJinj hJloc
  have hJemb : IsSmoothOpenEmbedding (endModel m) (closedModel (m + 1)) J := by
    have hoe : IsOpenEmbedding J := by
      rw [← hJcc]
      exact Jc.isOpenEmbedding hJcsrc
    refine HomotopySphere.isSmoothOpenEmbedding_of_inverse hoe ?_ Jc.symm (fun p => ?_)
      fun p => ?_
    · rw [← hJcc]
      exact fun p => hJcs.contMDiffAt (hJcsrc ▸ mem_univ p)
    · rw [← hJcc]
      exact Jc.left_inv (hJcsrc ▸ mem_univ p)
    · rw [← hJcc]
      exact hJcs.contMDiffAt_symm (Jc.map_source (hJcsrc ▸ mem_univ p))
  set line : ℝ → UnitAddTorus (Fin (m + 1)) := fun u => ι (τ (0, u)) with hline
  set C := E₁.core ∪ E₂.core ∪ range line with hC
  have hτc : Continuous fun p : ballSet m 1 × ℝ => τ (p.1.1, p.2) := by
    have h : Continuous fun p : ballSet m 1 × ℝ => ((p.1.1, p.2 - 1) : (Fin m → ℝ) × ℝ) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_snd.sub continuous_const)
    exact e.continuousOn.comp_continuous h fun p => hτsrc _ p.1.2 _
  have hlinec : Continuous line :=
    hι.continuous.comp (hτc.comp (continuous_const.prodMk continuous_id :
      Continuous fun u : ℝ => ((⟨0, hball0⟩ : ballSet m 1), u)))
  have hτ0 : ∀ x ∈ ballSet m 1, x ≠ 0 → ∀ u u', τ (x, u) ≠ τ (0, u') := by
    intro x hx hx0 u u' h
    exact hx0 (congrArg Prod.fst
      (@hτinj (x, u) ⟨hx, mem_univ _⟩ (0, u') ⟨hball0, mem_univ _⟩ h))
  have hτcore : ∀ x ∈ ballSet m 1, ∀ u, ι (τ (x, u)) ∉ E₁.core ∧ ι (τ (x, u)) ∉ E₂.core := by
    intro x hx u
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · rcases le_or_gt u 0 with hu | hu
      · rw [hτlow x hx u hu] at hc
        exact E₁.not_mem_core _ hc
      · exact hτout₁ x hx u hu (Or.inl hc)
    · rcases le_or_gt L u with hu | hu
      · rw [hτhigh x hx u hu] at hc
        exact E₂.not_mem_core _ hc
      · exact hτout₂ x hx u hu (Or.inl hc)
  have hnotC : ∀ q, ∀ r < 0, ι (J₀ q r) ∉ C := by
    intro q r hr
    rcases hcover q with ⟨x, hx, y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hvalN x hx y hy]
      have hz := hQB x hx r hr
      rintro ((h | h) | ⟨u, h⟩)
      · exact (hτcore _ (hBsb hz) _).1 h
      · exact (hτcore _ (hBsb hz) _).2 h
      · exact hτ0 _ (hBsb hz) (hBs0 _ hz) _ _ (hι.injective h).symm
    · rw [hvalF₁ y hy]
      rintro ((h | h) | ⟨u, h⟩)
      · exact E₁.not_mem_core _ h
      · exact disjoint_left.1 hdisj (hr₁ _ _) (Or.inl h)
      · exact hτF₁ 0 hball0 u _ hy r hr.le (hι.injective h)
    · rw [hvalF₂ y hy]
      rintro ((h | h) | ⟨u, h⟩)
      · exact disjoint_left.1 hdisj (Or.inl h) (hr₂ _ _)
      · exact E₂.not_mem_core _ h
      · exact hτF₂ 0 hball0 u _ hy r hr.le (hι.injective h)
  have hcl : ∀ {S : OrientedHomotopySphere.{0} m} (E : End ι S) (y : S.space)
      (ℓ : Set (UnitAddTorus (Fin (m + 1)))),
      (∀ n : ℕ, E.point (y, -(n : ℝ) - 1) ∈ ℓ) → (closure ℓ ∩ E.core).Nonempty := by
    intro S E y ℓ hℓ
    have h : (⋂ n : ℕ, closure ℓ ∩ E.hull (-(n : ℝ))).Nonempty := by
      refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun n => ?_)
        (fun n => ⟨_, subset_closure (hℓ (n + 0)), ?_⟩) ?_ fun n => ?_
      · refine inter_subset_inter_right _ (union_subset_union_right _
          (image_mono (Set.prod_mono Subset.rfl (Iic_subset_Iic.2 ?_))))
        push_cast
        linarith
      · exact (E.point_mem_hull_iff hι).2 (by
          change -((n + 0 : ℕ) : ℝ) - 1 ≤ -(n : ℝ)
          simp)
      · exact (E.isCompact_hull' _).inter_left isClosed_closure
      · exact isClosed_closure.inter (E.isCompact_hull' _).isClosed
    obtain ⟨z, hz⟩ := h
    refine ⟨z, (mem_iInter.1 hz 0).1, ?_⟩
    rw [E.core_eq_iInter hι]
    refine mem_iInter.2 fun c => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (-c)
    refine union_subset_union_right _ (image_mono (Set.prod_mono Subset.rfl
      (Iic_subset_Iic.2 ?_))) (mem_iInter.1 hz n).2
    linarith
  have hCpre : IsPreconnected C := by
    have hℓ : IsPreconnected (range line) := isPreconnected_range hlinec
    have h₁ : (closure (range line) ∩ E₁.core).Nonempty := by
      refine hcl E₁ (A₁ 0) _ fun n => ⟨-(n : ℝ), ?_⟩
      change ι (τ (0, -(n : ℝ))) = ι (E₁.map (A₁ 0, -(n : ℝ) - 1))
      rw [hτlow 0 hball0 _ (neg_nonpos.2 (Nat.cast_nonneg n))]
    have h₂ : (closure (range line) ∩ E₂.core).Nonempty := by
      refine hcl E₂ (A₂ 0) _ fun n => ⟨L + (n : ℝ), ?_⟩
      change ι (τ (0, L + (n : ℝ))) = ι (E₂.map (A₂ 0, -(n : ℝ) - 1))
      rw [hτhigh 0 hball0 _ (le_add_of_nonneg_right (Nat.cast_nonneg n)), map_zero,
        sub_add_cancel_left]
    obtain ⟨z₁, hz₁, hz₁c⟩ := h₁
    obtain ⟨z₂, hz₂, hz₂c⟩ := h₂
    have s1 : IsPreconnected (insert z₁ (range line)) :=
      hℓ.subset_closure (subset_insert _ _) (insert_subset hz₁ subset_closure)
    have s2 : IsPreconnected (insert z₂ (insert z₁ (range line))) := by
      refine s1.subset_closure (subset_insert _ _)
        (insert_subset (closure_mono (subset_insert _ _) hz₂) subset_closure)
    have s3 := (E₁.isPreconnected_core.union z₁ hz₁c
      (mem_insert_of_mem _ (mem_insert _ _)) s2).union z₂ (Or.inr (mem_insert _ _)) hz₂c
      E₂.isPreconnected_core
    have e : E₁.core ∪ insert z₂ (insert z₁ (range line)) ∪ E₂.core = C := by
      refine Subset.antisymm ?_ ?_
      · rintro w ((h | rfl | rfl | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hz₂c)
        · exact Or.inl (Or.inl hz₁c)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · rintro w ((h | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr (mem_insert_of_mem _ (mem_insert_of_mem _ h)))
    rwa [e] at s3
  have hNval : ∀ (z : Fin m → ℝ) (u t r : ℝ), z ∈ Bs → 0 < t → t < 1 → r < 0 →
      bend L (t, r) = (euclid m z, u) → ∃ q, J₀ q r = τ (z, u) := by
    intro z u t r hz ht0 ht1 _ hb
    set x := (t / euclid m z) • z with hx
    have hxe : euclid m x = t := by
      rw [hx, euclid_smul, abs_of_pos (div_pos ht0 hz.1), div_mul_cancel₀ _ hz.1.ne']
    have hxB : x ∈ Bs := ⟨hxe ▸ ht0, hxe ▸ ht1⟩
    refine ⟨cs.old₁ ⟨A₁ x, hAmem₁ x hxB⟩, ?_⟩
    rw [hvalN x hxB _ rfl]
    obtain ⟨h1, h2⟩ := Prod.mk.inj hb
    have hQx : Q (x, r) = (z, u) := by
      refine Prod.ext ?_ ?_
      · change (bendWidth (euclid m x) r / euclid m x) • x = z
        rw [hxe, h1, hx, smul_smul, div_mul_div_comm, mul_comm (euclid m z),
          div_self (mul_pos ht0 hz.1).ne', one_smul]
      · change bendHeight L (euclid m x) r = u
        rw [hxe, h2]
    change τ (Q (x, r)) = _
    rw [hQx]
  have hule : ∀ t r : ℝ, r < 0 → r ≤ bendHeight L t r ∧ bendHeight L t r ≤ L - r := by
    intro t r hr
    have h1 := rise_le_one t
    have h2 : -1 ≤ rise t := by
      have := smoothTransition.nonneg (2 * t - 1 / 2)
      rw [rise]
      linarith
    have h3 : 0 < L / 2 - r := by linarith
    have h4 := mul_le_mul_of_nonneg_left h1 h3.le
    have h5 := mul_le_mul_of_nonneg_left h2 h3.le
    exact ⟨by rw [bendHeight]; linarith, by rw [bendHeight]; linarith⟩
  have hlowmem : ∀ x ∈ ballSet m 1, ∀ u < 0, ∀ c : ℝ, (u < c ∨ c < 0 ∧ u ≤ c) →
      ι (τ (x, u)) ∈ C ∪ (fun p : M.space × ℝ => ι (J₀ p.1 p.2)) ''
        (univ ×ˢ {r | r < 0 ∧ r ≤ u}) := by
    intro x hx u hu c _
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl (Or.inr ⟨u, rfl⟩)
    have hz : x ∈ Bs := ⟨heuc0 x hx0, hx⟩
    obtain ⟨t, r, ht0, ht1, hr, hb⟩ := exists_bend_eq hL0 (c := 0) (w := euclid m x) (u := u)
      le_rfl hz.1 hz.2 (Or.inl hu)
    obtain ⟨q, hq⟩ := hNval x u t r hz ht0 ht1 hr hb
    refine Or.inr ⟨(q, r), ⟨mem_univ _, hr, ?_⟩, congrArg ι hq⟩
    have h2 : bendHeight L t r = u := congrArg Prod.snd hb
    exact h2 ▸ (hule t r hr).1
  have hhighmem : ∀ x ∈ ballSet m 1, ∀ u, L < u →
      ι (τ (x, u)) ∈ C ∪ (fun p : M.space × ℝ => ι (J₀ p.1 p.2)) ''
        (univ ×ˢ {r | r < 0 ∧ r ≤ L - u}) := by
    intro x hx u hu
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl (Or.inr ⟨u, rfl⟩)
    have hz : x ∈ Bs := ⟨heuc0 x hx0, hx⟩
    obtain ⟨t, r, ht0, ht1, hr, hb⟩ := exists_bend_eq hL0 (c := 0) (w := euclid m x) (u := u)
      le_rfl hz.1 hz.2 (Or.inr (Or.inl (by linarith)))
    obtain ⟨q, hq⟩ := hNval x u t r hz ht0 ht1 hr hb
    refine Or.inr ⟨(q, r), ⟨mem_univ _, hr, ?_⟩, congrArg ι hq⟩
    have h2 : bendHeight L t r = u := congrArg Prod.snd hb
    have h3 := (hule t r hr).2
    rw [h2] at h3
    linarith
  have hdeepmem₁ : ∀ d ≤ 0, ∀ (y : S₁.space) (r : ℝ), r < d →
      ι (E₁.map (y, r - 1)) ∈ C ∪ (fun p : M.space × ℝ => ι (J₀ p.1 p.2)) '' (univ ×ˢ Iio d) := by
    intro d hd y r hr
    have hr0 : r < 0 := lt_of_lt_of_le hr hd
    by_cases hy : y ∈ A₁.target
    · have hx : A₁.symm y ∈ ballSet m 1 := hA₁src ▸ A₁.map_target hy
      have h := hlowmem _ hx r hr0 d (Or.inl hr)
      rw [hτlow _ hx r hr0.le, A₁.right_inv hy] at h
      exact h.imp_right fun h' => image_mono (Set.prod_mono Subset.rfl
        fun w hw => lt_of_le_of_lt hw.2 hr) h'
    · have hp : y ∈ puncture S₁ p₁ := fun h => hy (by
        rw [show y = p₁ from h, hp₁A]
        exact hA₁t 0 hball0)
      exact Or.inr ⟨(cs.old₁ ⟨y, hp⟩, r), ⟨mem_univ _, hr⟩, congrArg ι (hvalF₁ ⟨y, hp⟩ hy r)⟩
  have hdeepmem₂ : ∀ d ≤ 0, ∀ (y : S₂.space) (r : ℝ), r < d →
      ι (E₂.map (y, r - 1)) ∈ C ∪ (fun p : M.space × ℝ => ι (J₀ p.1 p.2)) '' (univ ×ˢ Iio d) := by
    intro d hd y r hr
    have hr0 : r < 0 := lt_of_lt_of_le hr hd
    by_cases hy : y ∈ A₂.target
    · have hx : A₂.symm y ∈ ballSet m 1 := hA₂src ▸ A₂.map_target hy
      have hx' : rf (A₂.symm y) ∈ ballSet m 1 := by
        change euclid m (rf (A₂.symm y)) < 1
        rw [hrfe]
        exact hx
      have h := hhighmem _ hx' (L - r) (by linarith)
      rw [hτhigh _ hx' (L - r) (by linarith), hrfrf, sub_sub_cancel, A₂.right_inv hy] at h
      exact h.imp_right fun h' => image_mono (Set.prod_mono Subset.rfl
        fun w hw => lt_of_le_of_lt hw.2 hr) h'
    · have hp : y ∈ puncture S₂ p₂ := fun h => hy (by
        rw [show y = p₂ from h, hp₂A]
        exact hA₂t 0 hball0)
      exact Or.inr ⟨(cs.old₂ ⟨y, hp⟩, r), ⟨mem_univ _, hr⟩, congrArg ι (hvalF₂ ⟨y, hp⟩ hy r)⟩
  have hsplit₁ : ∀ (y : S₁.space × ℝ) (c : ℝ), y.2 ≤ c - 1 → ∃ r ≤ c, y = (y.1, r - 1) :=
    fun y c h => ⟨y.2 + 1, by linarith, Prod.ext rfl (by simp)⟩
  have hdeep : ∀ d ≤ 0, C ∪ (fun p : M.space × ℝ => ι (J₀ p.1 p.2)) '' (univ ×ˢ Iio d) =
      E₁.deep (d - 1) ∪ E₂.deep (d - 1) ∪ (fun p => ι (τ p)) ''
        (ballSet m (bendScale * exp d) ×ˢ univ) ∪
        (fun p : M.space × ℝ => ι (J₀ p.1 p.2)) '' (univ ×ˢ Iio d) := by
    intro d hd
    have hsc : bendScale * exp d < 1 := by
      linarith [bendScale_mul_exp_lt hd]
    refine Subset.antisymm (union_subset ?_ subset_union_right)
      (union_subset (union_subset (union_subset ?_ ?_) ?_) subset_union_right)
    · rintro w ((h | h) | ⟨u, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl (E₁.core_subset_deep _ h)))
      · exact Or.inl (Or.inl (Or.inr (E₂.core_subset_deep _ h)))
      · exact Or.inl (Or.inr ⟨(0, u), ⟨zero_mem_ballSet
          (mul_pos bendScale_pos (exp_pos _)), mem_univ _⟩, rfl⟩)
    · rintro w (h | ⟨⟨y, r⟩, ⟨-, hr⟩, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · have hr' : r + 1 < d := by
          have h : r < d - 1 := hr
          linarith
        have h := hdeepmem₁ d hd y (r + 1) hr'
        rwa [add_sub_cancel_right] at h
    · rintro w (h | ⟨⟨y, r⟩, ⟨-, hr⟩, rfl⟩)
      · exact Or.inl (Or.inl (Or.inr h))
      · have hr' : r + 1 < d := by
          have h : r < d - 1 := hr
          linarith
        have h := hdeepmem₂ d hd y (r + 1) hr'
        rwa [add_sub_cancel_right] at h
    · rintro _ ⟨⟨z, u⟩, ⟨hz, -⟩, rfl⟩
      rcases eq_or_ne z 0 with rfl | hz0
      · exact Or.inl (Or.inr ⟨u, rfl⟩)
      have hzB : z ∈ Bs := ⟨heuc0 z hz0, lt_trans hz hsc⟩
      obtain ⟨t, r, ht0, ht1, hr, hb⟩ := exists_bend_eq hL0 (c := d) (w := euclid m z) (u := u)
        hd hzB.1 hzB.2 (Or.inr (Or.inr hz))
      obtain ⟨q, hq⟩ := hNval z u t r hzB ht0 ht1 (lt_of_lt_of_le hr hd) hb
      exact Or.inr ⟨(q, r), ⟨mem_univ _, hr⟩, congrArg ι hq⟩
  have hJ₀open : ∀ d ≤ 0, IsOpen ((fun p : M.space × ℝ => ι (J₀ p.1 p.2)) '' (univ ×ˢ Iio d)) := by
    intro d hd
    have e : (fun p : M.space × ℝ => ι (J₀ p.1 p.2)) '' (univ ×ˢ Iio d) =
        (fun p => ι (J p)) '' (univ ×ˢ (ρ ⁻¹' Iio d)) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨q, r⟩, ⟨-, hr⟩, rfl⟩
        have hr0 : r < 0 := lt_of_lt_of_le hr hd
        refine ⟨(q, -log (-r)), ⟨mem_univ _, ?_⟩, ?_⟩
        · change ρ (-log (-r)) < d
          rw [hρlog r hr0]
          exact hr
        · change ι (J₀ q (ρ (-log (-r)))) = _
          rw [hρlog r hr0]
      · rintro _ ⟨⟨q, x⟩, ⟨-, hx⟩, rfl⟩
        exact ⟨(q, ρ x), ⟨mem_univ _, hx⟩, rfl⟩
    rw [e]
    exact (hι.isOpenMap.comp hJemb.isOpenEmbedding.isOpenMap) _
      (isOpen_univ.prod (isOpen_Iio.preimage hρs.continuous))
  have hτopen : ∀ s ≤ (1 : ℝ), IsOpen ((fun p => ι (τ p)) '' (ballSet m s ×ˢ univ)) := by
    intro s hs
    have e1 : (fun p => ι (τ p)) '' (ballSet m s ×ˢ univ) =
        ι '' (e '' ((fun p : (Fin m → ℝ) × ℝ => (p.1, p.2 + 1)) ⁻¹'
          (ballSet m s ×ˢ univ))) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨z, u⟩, ⟨hz, -⟩, rfl⟩
        exact ⟨_, ⟨(z, u - 1), ⟨hz, mem_univ _⟩, rfl⟩, rfl⟩
      · rintro _ ⟨_, ⟨⟨z, u⟩, ⟨hz, -⟩, rfl⟩, rfl⟩
        refine ⟨(z, u + 1), ⟨hz, mem_univ _⟩, ?_⟩
        change ι (e (z, u + 1 - 1)) = _
        rw [add_sub_cancel_right]
    rw [e1]
    refine hι.isOpenMap _ (e.isOpen_image_of_subset_source
      (((isOpen_ballSet s).prod isOpen_univ).preimage
        (continuous_fst.prodMk (continuous_snd.add continuous_const))) fun p hp => ?_)
    rw [hesrc]
    exact ⟨lt_of_lt_of_le hp.1 hs, mem_univ _⟩
  have hJimg : ∀ (I : Set ℝ) (I' : Set ℝ), ρ '' I = I' →
      (fun p => ι (J p)) '' (univ ×ˢ I) =
        (fun p : M.space × ℝ => ι (J₀ p.1 p.2)) '' (univ ×ˢ I') := by
    intro I I' h
    rw [← h]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨q, x⟩, ⟨-, hx⟩, rfl⟩
      exact ⟨(q, ρ x), ⟨mem_univ _, mem_image_of_mem _ hx⟩, rfl⟩
    · rintro _ ⟨⟨q, _⟩, ⟨-, x, hx, rfl⟩, rfl⟩
      exact ⟨(q, x), ⟨mem_univ _, hx⟩, rfl⟩
  have hρIio : ∀ c, ρ '' Iio c = Iio (ρ c) := by
    refine fun c => Subset.antisymm (image_subset_iff.2 fun x hx => hρmono hx) fun y hy => ?_
    have hy0 : y < 0 := lt_trans hy (hρneg c)
    exact ⟨-log (-y), hρmono.lt_iff_lt.1 (by rwa [hρlog y hy0]), hρlog y hy0⟩
  have hρIic : ∀ c, ρ '' Iic c = Iic (ρ c) := by
    refine fun c => Subset.antisymm (image_subset_iff.2 fun x hx => hρmono.monotone hx)
      fun y hy => ?_
    have hy0 : y < 0 := lt_of_le_of_lt hy (hρneg c)
    exact ⟨-log (-y), hρmono.le_iff_le.1 (by rwa [hρlog y hy0]), hρlog y hy0⟩
  have hopen : ∀ c : ℝ, IsOpen (C ∪ (fun p => ι (J p)) '' (univ ×ˢ Iio c)) := by
    intro c
    rw [hJimg _ _ (hρIio c), hdeep _ (hρneg c).le]
    refine (((E₁.isOpen_deep' _).union (E₂.isOpen_deep' _)).union (hτopen _ ?_)).union
      (hJ₀open _ (hρneg c).le)
    linarith [bendScale_mul_exp_lt (hρneg c).le]
  set Qd : ℝ → Set (ℝ × ℝ) := fun d =>
    (fun p : ℝ × ℝ => bend L p) '' (Icc (1 / 4) (3 / 4) ×ˢ Iic d) ∩ (univ ×ˢ Icc d (L - d)) ∪
      {0} ×ˢ Icc d (L - d) with hQd
  have hQdc : ∀ d < 0, IsCompact (Qd d) := by
    intro d hd
    set hh : ℝ → ℝ := fun k => open scoped Classical in
      if k ≤ 0 then 0 else (L / 2 - log k)⁻¹ with hhh
    have hhc : ContinuousOn hh (Icc 0 (exp d)) := by
      intro k hk
      rcases hk.1.eq_or_lt with h0 | h0
      · subst h0
        have h1 : ContinuousWithinAt hh (Ici 0) 0 := by
          rw [← continuousWithinAt_Ioi_iff_Ici]
          have h2 : Tendsto (fun k => (L / 2 - log k)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            refine tendsto_inv_atTop_zero.comp ?_
            exact tendsto_atTop_add_const_left _ (L / 2)
              (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
          have h3 : hh 0 = 0 := ite_eq_left le_rfl
          rw [ContinuousWithinAt, h3]
          refine h2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with k hk
          exact (ite_eq_right (not_le.2 hk)).symm
        exact h1.mono fun x hx => hx.1
      · have h1 : hh =ᶠ[𝓝 k] fun k => (L / 2 - log k)⁻¹ := by
          filter_upwards [Ioi_mem_nhds h0] with x hx
          exact ite_eq_right (not_le.2 hx)
        have h2 : log k < 0 := by
          have := (log_le_log h0 hk.2).trans_eq (log_exp d)
          linarith
        have h3 : ContinuousAt (fun k => (L / 2 - log k)⁻¹) k :=
          (continuousAt_const.sub (continuousAt_log h0.ne')).inv₀
            (ne_of_gt (by linarith : (0 : ℝ) < L / 2 - log k))
        exact (h3.congr h1.symm).continuousWithinAt
    set Bx : Set (ℝ × ℝ × ℝ) := Icc (1 / 4) (3 / 4) ×ˢ (Icc 0 (exp d) ×ˢ Icc d (L - d)) with hBx
    set K₀ : Set (ℝ × ℝ × ℝ) := Bx ∩ {p | rise p.1 = (L / 2 - p.2.2) * hh p.2.1} with hK₀
    have hBxc : IsCompact Bx := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hK₀c : IsCompact K₀ := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => hh p.2.1) Bx :=
        hhc.comp (continuous_fst.comp continuous_snd).continuousOn fun p hp => hp.2.1
      have h2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => rise p.1 - (L / 2 - p.2.2) * hh p.2.1) Bx :=
        (contDiff_rise.continuous.comp continuous_fst).continuousOn.sub
          ((continuous_const.sub (continuous_snd.comp continuous_snd)).continuousOn.mul h1)
      have h3 := h2.preimage_isClosed_of_isClosed hBxc.isClosed (isClosed_singleton (x := (0 : ℝ)))
      refine hBxc.of_isClosed_subset ?_ inter_subset_left
      have e : K₀ = Bx ∩ (fun p : ℝ × ℝ × ℝ => rise p.1 - (L / 2 - p.2.2) * hh p.2.1) ⁻¹' {0} := by
        ext p
        simp only [hK₀, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, sub_eq_zero]
      rw [e]
      exact h3
    set Fm : ℝ × ℝ × ℝ → ℝ × ℝ := fun p =>
      (dip p.1 + bendScale * p.2.1 * (1 - gate (dip p.1)), p.2.2) with hFm
    have hFmc : Continuous Fm :=
      ((contDiff_dip.continuous.comp continuous_fst).add
        ((continuous_const.mul (continuous_fst.comp continuous_snd)).mul
          (continuous_const.sub (contDiff_gate.continuous.comp
            (contDiff_dip.continuous.comp continuous_fst))))).prodMk
        (continuous_snd.comp continuous_snd)
    have e : Qd d = Fm '' K₀ := by
      have hpos : ∀ r ≤ d, 0 < L / 2 - r := fun r hr => by linarith
      have hhexp : ∀ r : ℝ, hh (exp r) = (L / 2 - r)⁻¹ := fun r => by
        simp only [hhh]
        rw [ite_eq_right (not_le.2 (exp_pos r)), log_exp]
      refine Subset.antisymm ?_ ?_
      · rintro ⟨w, u⟩ (⟨⟨⟨t, r⟩, ⟨ht, hr⟩, hb⟩, -, hu⟩ | ⟨h0, hu⟩)
        · have hr' : r ≤ d := hr
          obtain ⟨hb1, hb2⟩ := Prod.mk.inj hb
          refine ⟨(t, exp r, u), ⟨⟨ht, ⟨(exp_pos r).le, exp_le_exp.2 hr'⟩, hu⟩, ?_⟩,
            Prod.ext hb1 rfl⟩
          change rise t = (L / 2 - u) * hh (exp r)
          rw [hhexp, eq_mul_inv_iff_mul_eq₀ (hpos r hr').ne', ← hb2, bendHeight]
          ring
        · have hw : w = 0 := h0
          refine ⟨(1 / 2, 0, u), ⟨⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, (exp_pos d).le⟩, hu⟩,
            ?_⟩, Prod.ext ?_ rfl⟩
          · change rise (1 / 2) = (L / 2 - u) * hh 0
            rw [rise_half, show hh 0 = 0 from ite_eq_left le_rfl, mul_zero]
          · change dip (1 / 2) + bendScale * 0 * (1 - gate (dip (1 / 2))) = w
            rw [dip_half, hw, mul_zero, zero_mul, add_zero]
      · rintro _ ⟨⟨t, k, u⟩, ⟨⟨ht, hk, hu⟩, heq⟩, rfl⟩
        change rise t = (L / 2 - u) * hh k at heq
        rcases hk.1.eq_or_lt with h0 | h0
        · change (0 : ℝ) = k at h0
          have h1 : rise t = 0 := by
            rw [heq, ← h0, show hh 0 = 0 from ite_eq_left le_rfl, mul_zero]
          have h2 : t = 1 / 2 :=
            strictMonoOn_rise.injOn ht (by norm_num) (h1.trans rise_half.symm)
          refine Or.inr ⟨?_, hu⟩
          change dip t + bendScale * k * (1 - gate (dip t)) = 0
          rw [← h0, h2, dip_half, mul_zero, zero_mul, add_zero]
        · set r := log k with hr
          have hk' : exp r = k := exp_log h0
          have hr' : r ≤ d := (log_le_log h0 hk.2).trans_eq (log_exp d)
          rw [← hk', hhexp, eq_mul_inv_iff_mul_eq₀ (hpos r hr').ne'] at heq
          refine Or.inl ⟨⟨(t, r), ⟨ht, hr'⟩, Prod.ext ?_ ?_⟩, mem_univ _, hu⟩
          · change dip t + bendScale * exp r * (1 - gate (dip t)) = _
            rw [hk']
          · change L / 2 - (L / 2 - r) * rise t = u
            rw [mul_comm, heq]
            ring
    rw [e]
    exact hK₀c.image hFmc
  set Qh : ℝ → Set ((Fin m → ℝ) × ℝ) := fun d =>
    {p | euclid m p.1 ≤ 7 / 8 ∧ (euclid m p.1, p.2) ∈ Qd d} with hQh
  have hQhc : ∀ d < 0, IsCompact (Qh d) := by
    intro d hd
    have h1 : Qh d ⊆ k₇ ×ˢ Icc d (L - d) := by
      rintro p ⟨hp, hq⟩
      refine ⟨(hk₇m _).2 hp, ?_⟩
      rcases hq with h | h
      · exact h.2.2
      · exact h.2
    refine (hk₇c.prod isCompact_Icc).of_isClosed_subset ?_ h1
    exact (isClosed_le (continuous_euclid.comp continuous_fst) continuous_const).inter
      ((hQdc d hd).isClosed.preimage
        ((continuous_euclid.comp continuous_fst).prodMk continuous_snd))
  have hbw78 : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), ∀ r < 0, bendWidth t r ≤ 7 / 8 := by
    intro t ht r hr
    have h1 := dip_le_of_mem ht.1 ht.2
    rw [bendWidth, gate_of_le (by linarith), sub_zero, mul_one]
    linarith [bendScale_mul_exp_lt hr.le]
  have hhullmem₁ : ∀ d < 0, ∀ x ∈ ballSet m 1, ∀ u ≤ d, ι (τ (x, u)) ∈ E₁.hull (d - 1) := by
    intro d hd x hx u hu
    rw [hτlow x hx u (by linarith), hhull₁]
    linarith
  have hhullmem₂ : ∀ d < 0, ∀ x ∈ ballSet m 1, ∀ u, L - d ≤ u →
      ι (τ (x, u)) ∈ E₂.hull (d - 1) := by
    intro d hd x hx u hu
    rw [hτhigh x hx u (by linarith), hhull₂]
    linarith
  have hτQh : ∀ d < 0, IsCompact ((fun p => ι (τ p)) '' Qh d) := by
    intro d hd
    have hsrc : ∀ p ∈ Qh d, ((p.1, p.2 - 1) : (Fin m → ℝ) × ℝ) ∈ e.source := fun p hp =>
      hτsrc _ (lt_of_le_of_lt hp.1 (by norm_num)) _
    refine (hQhc d hd).image_of_continuousOn (hι.continuous.comp_continuousOn ?_)
    exact e.continuousOn.comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn hsrc
  have hhull : ∀ d < 0, C ∪ (fun p : M.space × ℝ => ι (J₀ p.1 p.2)) '' (univ ×ˢ Iic d) =
      E₁.hull (d - 1) ∪ E₂.hull (d - 1) ∪ (fun p => ι (τ p)) '' Qh d := by
    intro d hd
    refine Subset.antisymm ?_ ?_
    · rintro w (((h | h) | ⟨u, rfl⟩) | ⟨⟨q, r⟩, ⟨-, hr⟩, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr (Or.inl h))
      · rcases le_or_gt u d with h1 | h1
        · exact Or.inl (Or.inl (hhullmem₁ d hd 0 hball0 u h1))
        rcases le_or_gt (L - d) u with h2 | h2
        · exact Or.inl (Or.inr (hhullmem₂ d hd 0 hball0 u h2))
        refine Or.inr ⟨(0, u), ⟨?_, ?_⟩, rfl⟩
        · change euclid m 0 ≤ 7 / 8
          rw [euclid_zero]
          norm_num
        · change (euclid m 0, u) ∈ Qd d
          rw [euclid_zero]
          exact Or.inr ⟨rfl, h1.le, h2.le⟩
      have hr' : r ≤ d := hr
      have hr0 : r < 0 := lt_of_le_of_lt hr' hd
      rcases hcover q with ⟨x, hx, y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · change ι (J₀ (cs.old₁ y) r) ∈ _
        rw [hvalN x hx y hy]
        have hz := hQB x hx r hr0
        set z := (Q (x, r)).1 with hzd
        set u := bendHeight L (euclid m x) r with hud
        have hQx : Q (x, r) = (z, u) := rfl
        change ι (τ (Q (x, r))) ∈ _
        rw [hQx]
        rcases le_or_gt u d with h1 | h1
        · exact Or.inl (Or.inl (hhullmem₁ d hd z (hBsb hz) u h1))
        rcases le_or_gt (L - d) u with h2 | h2
        · exact Or.inl (Or.inr (hhullmem₂ d hd z (hBsb hz) u h2))
        have hze : euclid m z = bendWidth (euclid m x) r := hQe x hx r
        have ht : euclid m x ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
          constructor
          · by_contra h
            have h3 : rise (euclid m x) = -1 := by
              have h4 := rise_of_ge (t := 1 - euclid m x) (by linarith [not_le.1 h])
              rw [rise_one_sub] at h4
              linarith
            have h5 : u = L - r := by
              rw [hud, bendHeight, h3]
              ring
            linarith
          · by_contra h
            have h3 := rise_of_ge (le_of_not_ge h)
            have h5 : u = r := by
              rw [hud, bendHeight, h3]
              ring
            linarith
        refine Or.inr ⟨(z, u), ⟨?_, ?_⟩, rfl⟩
        · change euclid m z ≤ 7 / 8
          rw [hze]
          exact hbw78 _ ht r hr0
        · change (euclid m z, u) ∈ Qd d
          refine Or.inl ⟨⟨(euclid m x, r), ⟨ht, hr'⟩, ?_⟩, mem_univ _, h1.le, h2.le⟩
          rw [hze]
          rfl
      · change ι (J₀ (cs.old₁ y) r) ∈ _
        rw [hvalF₁ y hy]
        refine Or.inl (Or.inl ?_)
        rw [hhull₁]
        linarith
      · change ι (J₀ (cs.old₂ y) r) ∈ _
        rw [hvalF₂ y hy]
        refine Or.inl (Or.inr ?_)
        rw [hhull₂]
        linarith
    · have hsubI : (fun p : M.space × ℝ => ι (J₀ p.1 p.2)) '' (univ ×ˢ {r | r < 0 ∧ r ≤ d}) ⊆
          (fun p : M.space × ℝ => ι (J₀ p.1 p.2)) '' (univ ×ˢ Iic d) :=
        image_mono (Set.prod_mono Subset.rfl fun r hr => hr.2)
      rintro w ((h | h) | ⟨⟨z, u⟩, ⟨hz, hq⟩, rfl⟩)
      · rcases h with h | ⟨⟨y, r⟩, ⟨-, hr⟩, rfl⟩
        · exact Or.inl (Or.inl (Or.inl h))
        have hr' : r + 1 ≤ d := by
          have h : r ≤ d - 1 := hr
          linarith
        have hr0 : r + 1 < 0 := lt_of_le_of_lt hr' hd
        by_cases hy : y ∈ A₁.target
        · have hx : A₁.symm y ∈ ballSet m 1 := hA₁src ▸ A₁.map_target hy
          have h := hlowmem _ hx (r + 1) hr0 0 (Or.inl hr0)
          rw [hτlow _ hx _ hr0.le, A₁.right_inv hy, add_sub_cancel_right] at h
          exact h.imp_right fun h => hsubI (image_mono (Set.prod_mono Subset.rfl
            (show {v : ℝ | v < 0 ∧ v ≤ r + 1} ⊆ {v | v < 0 ∧ v ≤ d} from
              fun v hv => ⟨hv.1, hv.2.trans hr'⟩)) h)
        · have hp : y ∈ puncture S₁ p₁ := fun h => hy (by
            rw [show y = p₁ from h, hp₁A]
            exact hA₁t 0 hball0)
          refine Or.inr ⟨(cs.old₁ ⟨y, hp⟩, r + 1), ⟨mem_univ _, hr'⟩, ?_⟩
          change ι (J₀ _ _) = ι (E₁.map (y, r))
          rw [hvalF₁ ⟨y, hp⟩ hy, add_sub_cancel_right]
      · rcases h with h | ⟨⟨y, r⟩, ⟨-, hr⟩, rfl⟩
        · exact Or.inl (Or.inl (Or.inr h))
        have hr' : r + 1 ≤ d := by
          have h : r ≤ d - 1 := hr
          linarith
        have hr0 : r + 1 < 0 := lt_of_le_of_lt hr' hd
        by_cases hy : y ∈ A₂.target
        · have hx : A₂.symm y ∈ ballSet m 1 := hA₂src ▸ A₂.map_target hy
          have hx' : rf (A₂.symm y) ∈ ballSet m 1 := by
            change euclid m (rf (A₂.symm y)) < 1
            rw [hrfe]
            exact hx
          have h := hhighmem _ hx' (L - (r + 1)) (by linarith)
          rw [hτhigh _ hx' _ (by linarith), hrfrf, sub_sub_cancel, A₂.right_inv hy,
            add_sub_cancel_right] at h
          exact h.imp_right fun h => hsubI (image_mono (Set.prod_mono Subset.rfl
            (show {v : ℝ | v < 0 ∧ v ≤ r + 1} ⊆ {v | v < 0 ∧ v ≤ d} from
              fun v hv => ⟨hv.1, hv.2.trans hr'⟩)) h)
        · have hp : y ∈ puncture S₂ p₂ := fun h => hy (by
            rw [show y = p₂ from h, hp₂A]
            exact hA₂t 0 hball0)
          refine Or.inr ⟨(cs.old₂ ⟨y, hp⟩, r + 1), ⟨mem_univ _, hr'⟩, ?_⟩
          change ι (J₀ _ _) = ι (E₂.map (y, r))
          rw [hvalF₂ ⟨y, hp⟩ hy, add_sub_cancel_right]
      · rcases eq_or_ne z 0 with rfl | hz0
        · exact Or.inl (Or.inr ⟨u, rfl⟩)
        have hzB : z ∈ Bs := ⟨heuc0 z hz0, lt_of_le_of_lt hz (by norm_num)⟩
        rcases hq with ⟨⟨⟨t, r⟩, ⟨ht, hr⟩, hb⟩, -⟩ | ⟨h0, -⟩
        · have hr' : r ≤ d := hr
          obtain ⟨q, hq⟩ := hNval z u t r hzB (lt_of_lt_of_le (by norm_num) ht.1)
            (lt_of_le_of_lt ht.2 (by norm_num)) (lt_of_le_of_lt hr' hd) hb
          exact Or.inr ⟨(q, r), ⟨mem_univ _, hr'⟩, congrArg ι hq⟩
        · exact absurd (heuc z h0) hz0
  have hcompact : ∀ c : ℝ, IsCompact (C ∪ (fun p => ι (J p)) '' (univ ×ˢ Iic c)) := by
    intro c
    rw [hJimg _ _ (hρIic c), hhull _ (hρneg c)]
    exact ((E₁.isCompact_hull' _).union (E₂.isCompact_hull' _)).union (hτQh _ (hρneg c))
  have hsection : ∃ s : UnitAddTorus (Fin (m + 1)) → Fin (m + 1) → ℝ,
      ContinuousOn s C ∧ ∀ x ∈ C, torusProjection (m + 1) (s x) = x := by
    obtain ⟨σ₁, hσ₁, hσ₁q⟩ := E₁.exists_section_region (by omega) hι
    obtain ⟨σ₂, hσ₂, hσ₂q⟩ := E₂.exists_section_region (by omega) hι
    have : ContractibleSpace (ballSet m 1) := by
      have h : ballSet m 1 = (discCoords m).symm '' ball 0 1 := by
        rw [ballSet_eq]
        exact (congrFun (discCoords m).toHomeomorph.image_symm _).symm
      have hc : Convex ℝ (ballSet m 1) := by
        rw [h]
        exact (convex_ball _ _).linear_image (discCoords m).symm.toLinearEquiv.toLinearMap
      exact hc.contractibleSpace ⟨0, hball0⟩
    have : SimplyConnectedSpace (ballSet m 1 × ℝ) := simplyConnectedSpace_prod_real _
    have : LocallyPathConnectedSpace (ballSet m 1) := (isOpen_ballSet 1).locallyPathConnectedSpace
    set gτ : C(ballSet m 1 × ℝ, UnitAddTorus (Fin (m + 1))) :=
      ⟨fun p => ι (τ (p.1.1, p.2)), hι.continuous.comp hτc⟩ with hgτ
    set p₀ : ballSet m 1 × ℝ := (⟨0, hball0⟩, -1) with hp₀
    have hp₀r : gτ p₀ ∈ E₁.region := by
      change ι (τ (0, -1)) ∈ E₁.region
      rw [hτlow 0 hball0 (-1) (by norm_num)]
      exact hr₁ _ _
    obtain ⟨G, hG0, hGq⟩ := exists_torus_lift gτ p₀ (σ₁ (gτ p₀)) (hσ₁q _ hp₀r)
    have hlow' : EqOn G (fun p => σ₁ (gτ p)) (univ ×ˢ Iic 0) := by
      have hmem : ∀ p ∈ (univ ×ˢ Iic 0 : Set (ballSet m 1 × ℝ)), gτ p ∈ E₁.region := by
        intro p hp
        change ι (τ (p.1.1, p.2)) ∈ E₁.region
        rw [hτlow _ p.1.2 _ hp.2]
        exact hr₁ _ _
      refine eq_of_torus_lifts (isPreconnected_univ.prod isPreconnected_Iic)
        G.continuous.continuousOn (hσ₁.comp gτ.continuous.continuousOn hmem)
        (fun p hp => ?_) (a := p₀) ⟨mem_univ _, by norm_num [hp₀]⟩ hG0
      rw [hGq, hσ₁q _ (hmem p hp)]
    set p₃ : ballSet m 1 × ℝ := (⟨0, hball0⟩, L) with hp₃
    have hmem₂ : ∀ p ∈ (univ ×ˢ Ici L : Set (ballSet m 1 × ℝ)), gτ p ∈ E₂.region := by
      intro p hp
      change ι (τ (p.1.1, p.2)) ∈ E₂.region
      rw [hτhigh _ p.1.2 _ hp.2]
      exact hr₂ _ _
    have hp₃r : gτ p₃ ∈ E₂.region := hmem₂ _ ⟨mem_univ _, le_rfl⟩
    set δv := G p₃ - σ₂ (gτ p₃) with hδv
    set σ₂' : UnitAddTorus (Fin (m + 1)) → Fin (m + 1) → ℝ := fun x => σ₂ x + δv with hσ₂'
    have hδ : ∀ v : Fin (m + 1) → ℝ, torusProjection (m + 1) (v + δv) =
        torusProjection (m + 1) v := by
      intro v
      have h1 : torusProjection (m + 1) δv = 0 := by
        have h2 : torusProjection (m + 1) (G p₃) = torusProjection (m + 1) (σ₂ (gτ p₃)) := by
          rw [hGq, hσ₂q _ hp₃r]
        funext i
        have h3 := congrFun h2 i
        change ((G p₃ i - σ₂ (gτ p₃) i : ℝ) : UnitAddCircle) = 0
        rw [AddCircle.coe_sub]
        exact sub_eq_zero.2 h3
      funext i
      have h3 := congrFun h1 i
      change ((v i + δv i : ℝ) : UnitAddCircle) = (v i : UnitAddCircle)
      rw [AddCircle.coe_add, show (δv i : UnitAddCircle) = 0 from h3, add_zero]
    have hσ₂'c : ContinuousOn σ₂' E₂.region := hσ₂.add continuousOn_const
    have hσ₂'q : ∀ x ∈ E₂.region, torusProjection (m + 1) (σ₂' x) = x := fun x hx =>
      (hδ _).trans (hσ₂q x hx)
    have hhigh' : EqOn G (fun p => σ₂' (gτ p)) (univ ×ˢ Ici L) := by
      refine eq_of_torus_lifts (isPreconnected_univ.prod isPreconnected_Ici)
        G.continuous.continuousOn (hσ₂'c.comp gτ.continuous.continuousOn hmem₂)
        (fun p hp => ?_) (a := p₃) ⟨mem_univ _, le_refl L⟩ ?_
      · rw [hGq, hσ₂'q _ (hmem₂ p hp)]
      · change G p₃ = σ₂ (gτ p₃) + δv
        rw [hδv, add_sub_cancel]
    set Wτ : Set (UnitAddTorus (Fin (m + 1))) := range gτ with hWτ
    have hgτoe : IsOpenEmbedding gτ := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap gτ.continuous ?_ ?_
      · intro a b hab
        have h := @hτinj (a.1.1, a.2) ⟨a.1.2, mem_univ _⟩ (b.1.1, b.2) ⟨b.1.2, mem_univ _⟩
          (hι.injective hab)
        obtain ⟨e1, e2⟩ := Prod.mk.inj h
        exact Prod.ext (Subtype.ext e1) e2
      · intro U hU
        have e1 : gτ '' U = ι '' (e '' ((fun p : (Fin m → ℝ) × ℝ => (p.1, p.2 + 1)) ⁻¹'
            ((fun p : ballSet m 1 × ℝ => (p.1.1, p.2)) '' U))) := by
          refine Subset.antisymm ?_ ?_
          · rintro _ ⟨p, hp, rfl⟩
            refine ⟨_, ⟨(p.1.1, p.2 - 1), ⟨p, hp, ?_⟩, rfl⟩, rfl⟩
            exact Prod.ext rfl (sub_add_cancel _ _).symm
          · rintro _ ⟨_, ⟨⟨z, u⟩, ⟨p, hp, hpe⟩, rfl⟩, rfl⟩
            obtain ⟨e1, e2⟩ := Prod.mk.inj hpe
            refine ⟨p, hp, ?_⟩
            change ι (e (p.1.1, p.2 - 1)) = ι (e (z, u))
            rw [e1, e2, add_sub_cancel_right]
        rw [e1]
        have hUo : IsOpen ((fun p : ballSet m 1 × ℝ => (p.1.1, p.2)) '' U) :=
          (((isOpen_ballSet 1).isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id).isOpenMap
            U hU
        refine hι.isOpenMap _ (e.isOpen_image_of_subset_source
          (hUo.preimage (continuous_fst.prodMk (continuous_snd.add continuous_const))) ?_)
        rintro ⟨z, u⟩ ⟨p, -, hpe⟩
        rw [hesrc]
        have h1 := congrArg Prod.fst hpe
        change p.1.1 = z at h1
        exact ⟨h1 ▸ p.1.2, mem_univ _⟩
    have : Nonempty (ballSet m 1 × ℝ) := ⟨p₀⟩
    set eg := hgτoe.toOpenPartialHomeomorph gτ with heg
    set σ : UnitAddTorus (Fin (m + 1)) → Fin (m + 1) → ℝ := fun x => open scoped Classical in
      if x ∈ E₁.deep (-1) then σ₁ x else if x ∈ E₂.deep (-1) then σ₂' x else G (eg.symm x)
      with hσ
    have hdeepτ₁ : ∀ p, gτ p ∈ E₁.deep (-1) → p.2 ≤ 0 := by
      intro p hp
      by_contra h
      exact hτout₁ _ p.1.2 _ (not_le.1 h) (E₁.deep_subset_hull _ hp)
    have hdeepτ₂ : ∀ p, gτ p ∈ E₂.deep (-1) → L ≤ p.2 := by
      intro p hp
      by_contra h
      exact hτout₂ _ p.1.2 _ (not_le.1 h) (E₂.deep_subset_hull _ hp)
    have hdd : ∀ x ∈ E₂.deep (-1), x ∉ E₁.deep (-1) := fun x hx hx' =>
      disjoint_left.1 hdisj (E₁.deep_subset_region _ hx') (E₂.deep_subset_region _ hx)
    have hσ1 : EqOn σ σ₁ (E₁.deep (-1)) := fun x hx => ite_eq_left hx
    have hσ2 : EqOn σ σ₂' (E₂.deep (-1)) := fun x hx => by
      simp only [hσ]
      rw [ite_eq_right (hdd x hx), ite_eq_left hx]
    have hσ3 : ∀ p, σ (gτ p) = G p := by
      intro p
      have hinv : eg.symm (gτ p) = p := hgτoe.toOpenPartialHomeomorph_left_inv gτ
      simp only [hσ]
      split_ifs with h1 h2
      · exact (hlow' ⟨mem_univ _, hdeepτ₁ p h1⟩).symm
      · exact (hhigh' ⟨mem_univ _, hdeepτ₂ p h2⟩).symm
      · rw [hinv]
    have hcont3 : ContinuousOn σ (range gτ) := by
      have h : ContinuousOn (fun x => G (eg.symm x)) (range gτ) := by
        have h := eg.continuousOn_symm
        have et : eg.target = range gτ := by simp [heg]
        rw [et] at h
        exact G.continuous.comp_continuousOn h
      refine h.congr ?_
      rintro _ ⟨p, rfl⟩
      change σ (gτ p) = G (eg.symm (gτ p))
      rw [hσ3, hgτoe.toOpenPartialHomeomorph_left_inv gτ]
    have h12 : ContinuousOn σ (E₁.deep (-1) ∪ E₂.deep (-1)) :=
      ((hσ₁.mono (E₁.deep_subset_region _)).congr hσ1).union_of_isOpen
        ((hσ₂'c.mono (E₂.deep_subset_region _)).congr hσ2) (E₁.isOpen_deep' _)
        (E₂.isOpen_deep' _)
    have hall : ContinuousOn σ (E₁.deep (-1) ∪ E₂.deep (-1) ∪ range gτ) :=
      h12.union_of_isOpen hcont3 ((E₁.isOpen_deep' _).union (E₂.isOpen_deep' _))
        hgτoe.isOpen_range
    have hsub : C ⊆ E₁.deep (-1) ∪ E₂.deep (-1) ∪ range gτ := by
      rintro x ((h | h) | ⟨u, rfl⟩)
      · exact Or.inl (Or.inl (E₁.core_subset_deep _ h))
      · exact Or.inl (Or.inr (E₂.core_subset_deep _ h))
      · exact Or.inr ⟨(⟨0, hball0⟩, u), rfl⟩
    refine ⟨σ, hall.mono hsub, fun x hx => ?_⟩
    rcases hsub hx with (h | h) | ⟨p, rfl⟩
    · rw [hσ1 h]
      exact hσ₁q _ (E₁.deep_subset_region _ h)
    · rw [hσ2 h]
      exact hσ₂'q _ (E₂.deep_subset_region _ h)
    · rw [hσ3]
      exact hGq p
  set E : End ι M :=
    { core := C
      map := J
      embedding := hJemb
      not_mem_core := fun p => hnotC _ _ (hρneg _)
      isPreconnected_core := hCpre
      isCompact_hull := hcompact
      isOpen_deep := hopen
      exists_section := hsection } with hE
  obtain ⟨sd, hsd⟩ := exists_compositeDisc (N := S₁) (M := M) (p := p₁)
    cs.old₁_isSmoothOpenEmbedding cs.old₁_preservesOrientation hb (fun z h => by
      have h' : b z = a₁ (ballCenter m) := h.trans hd₁c
      exact disjoint_left.1 hab (mem_range_self (ballCenter m)) (h' ▸ mem_range_self z))
  refine ⟨M, E, ⟨cs⟩, fun x hx => Or.inl hx, ?_, _, sd, hsd pb, ?_⟩
  · refine disjoint_left.2 fun x hxF hx => ?_
    rcases hx with ((h | h) | ⟨u, rfl⟩) | ⟨⟨q, t⟩, rfl⟩
    · exact disjoint_left.1 hF₁ hxF (Or.inl h)
    · exact disjoint_left.1 hF₂ hxF (Or.inl h)
    · exact hτF 0 hball0 u hxF
    change ι (J₀ q (ρ t)) ∈ F at hxF
    have hr := hρneg t
    rcases hcover q with ⟨x, hx, y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hvalN x hx y hy] at hxF
      exact hτF _ (hBsb (hQB x hx _ hr)) _ hxF
    · rw [hvalF₁ y hy] at hxF
      exact disjoint_left.1 hF₁ hxF (hr₁ _ _)
    · rw [hvalF₂ y hy] at hxF
      exact disjoint_left.1 hF₂ hxF (hr₂ _ _)
  · have hbdisj : ∀ x ∈ ballSet m 1, discChart hb x ∉ A₁.target := by
      intro x hx h
      have hz : discCoords m x ∈ openUnitBall m := mem_ball_zero_iff.2 hx
      rw [discChart_apply hb hz] at h
      rw [hA₁, discChart_target] at h
      exact disjoint_left.1 hab h (mem_range_self _)
    have hb0 : (0 : Fin m → ℝ) ∈ (discChart hb).source := by
      rw [discChart_source_eq]
      exact hball0
    have heq : E.jet f (discChart sd) =ᶠ[𝓝 (0, 0)]
        fun p => E₁.jet f (discChart hb) (p.1, ρ p.2 - 1) := by
      have h : ∀ᶠ p in 𝓝 ((0 : Fin m → ℝ), (0 : ℝ)), p.1 ∈ ballSet m 1 :=
        continuousAt_fst.preimage_mem_nhds ((isOpen_ballSet 1).mem_nhds hball0)
      filter_upwards [h] with p hp
      have hz : discCoords m p.1 ∈ openUnitBall m := mem_ball_zero_iff.2 hp
      have h1 : discChart sd p.1 = cs.old₁ ⟨b ⟨_, hz⟩, fun h => by
          have h' : b ⟨_, hz⟩ = a₁ (ballCenter m) := h.trans hd₁c
          exact disjoint_left.1 hab (mem_range_self (ballCenter m))
            (h' ▸ mem_range_self _)⟩ := discChart_apply sd hz
      have h2 : discChart hb p.1 = b ⟨_, hz⟩ := discChart_apply hb hz
      have h3 : b ⟨_, hz⟩ ∉ A₁.target := h2 ▸ hbdisj p.1 hp
      change f (J₀ (discChart sd p.1) (ρ p.2)) = f (E₁.map (discChart hb p.1, ρ p.2 - 1))
      rw [h1, h2, hvalF₁ _ h3]
    set g : (Fin m → ℝ) × ℝ → (Fin m → ℝ) × ℝ := fun p => (p.1, ρ p.2 - 1) with hg
    have hρ0 : ρ 0 = -1 := by simp [hρ]
    have hgd : HasFDerivAt g (ContinuousLinearMap.id ℝ ((Fin m → ℝ) × ℝ)) (0, 0) := by
      have h1 : HasDerivAt ρ 1 0 := by
        have h := ((hasDerivAt_neg (0 : ℝ)).exp).neg
        simp only [neg_zero, exp_zero, one_mul, neg_neg] at h
        exact h
      have h2 : HasFDerivAt (fun p : (Fin m → ℝ) × ℝ => ρ p.2 - 1)
          (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ) (0, 0) := by
        have h3 := h1.hasFDerivAt.comp ((0 : Fin m → ℝ), (0 : ℝ))
          (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : Fin m → ℝ), (0 : ℝ))))
        have e : (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ) =
            ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ := by
          ext <;> simp
        rw [e] at h3
        exact h3.sub_const 1
      exact hasFDerivAt_fst.prodMk h2
    have hg0 : g (0, 0) = (0, -2) := by
      refine Prod.ext rfl ?_
      change ρ 0 - 1 = -2
      rw [hρ0]
      norm_num
    have hjb : DifferentiableAt ℝ (E₁.jet f (discChart hb)) (g (0, 0)) := by
      have h := E₁.contMDiffOn_family hf (positiveChart hb pb) (fun _ x => x) contMDiff_snd
      have h' := h.contDiffAt (x := ((0 : ℝ), g (0, 0))) ((isOpen_univ.prod
        ((discChart hb).open_source.prod isOpen_univ)).mem_nhds
          ⟨mem_univ _, hb0, mem_univ _⟩)
      exact (h'.comp (g (0, 0)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)
    have hfd : fderiv ℝ (E.jet f (discChart sd)) (0, 0) =
        fderiv ℝ (E₁.jet f (discChart hb)) (0, -2) := by
      rw [heq.fderiv_eq]
      have h := hjb.hasFDerivAt.comp (0, 0) hgd
      rw [ContinuousLinearMap.comp_id, hg0] at h
      exact h.fderiv
    have h1 : E.jetDet f (discChart sd) 0 = E₁.jetDet f (discChart hb) (-2) := by
      rw [End.jetDet, End.jetDet, hfd]
    rw [h1]
    exact E₁.jetDet_mul_jetDet_pos hf (by omega) (positiveChart hb pb) (positiveChart ha₁ pa₁)
      (-2) 0

end Novikov.Cap
