module

public import Novikov.WallSurgery.Tori.CornerCobordismEmbed

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Complex
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (closedModel cobordismModel CompactManifold
  BoundaryParametrization RelativeCobordism IsCorner IsSmoothOpenEmbedding)
open _root_.Novikov.Cap (standardCorner halfPoint timeVec)

theorem contMDiff_tailOfHalfSpace (p : ℕ) :
    ContMDiff (manifoldModel (p + 1)) 𝓘(ℝ, Fin p → ℝ) ∞
      fun w : ManifoldHalfSpace (p + 1) => Fin.tail w.1 :=
  (tailCLM p).contMDiff.comp (manifoldModel (p + 1)).contMDiff

theorem contMDiff_firstOfHalfSpace (p : ℕ) :
    ContMDiff (manifoldModel (p + 1)) 𝓘(ℝ, ℝ) ∞ fun w : ManifoldHalfSpace (p + 1) => w.1 0 :=
  (contDiff_pi.1 contDiff_id (0 : Fin (p + 1))).contMDiff.comp (manifoldModel (p + 1)).contMDiff

theorem isLocalDiffeomorphAt_cornerProd {p : ℕ} {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {f : ManifoldHalfSpace (p + 1) → M} {x : ManifoldHalfSpace (p + 1)}
    (hf : IsLocalDiffeomorphAt (manifoldModel (p + 1)) I ∞ f x) (y : EuclideanHalfSpace 1) :
    IsLocalDiffeomorphAt (cobordismModel (p + 1)) (I.prod (𝓡∂ 1)) ∞
      (fun h : CornerModel p => (f h.1, h.2)) (cornerPt x y) := by
  have h := Normal.isLocalDiffeomorphAt_prodMap hf
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph y)
  rw [chartedSpaceSelf_prod] at h
  exact h

def cornerSwap {p : ℕ} (g : CornerModel p) : CornerModel p :=
  cornerPt (halfPointCons (halfValue g.2) (halfValue_nonneg _) (Fin.tail g.1.1))
    (HomotopySphere.halfLine (g.1.1 0) (halfSpace_nonneg _))

theorem cornerSwap_cornerSwap {p : ℕ} (g : CornerModel p) : cornerSwap (cornerSwap g) = g := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (PiLp.ext fun i => ?_))
  · change Fin.cons (g.1.1 0) (Fin.tail (Fin.cons (α := fun _ => ℝ) (halfValue g.2)
      (Fin.tail g.1.1))) = g.1.1
    rw [Fin.tail_cons]
    exact Fin.cons_self_tail g.1.1
  · rw [Subsingleton.elim i 0]
    rfl

theorem contMDiff_cornerSwap {p : ℕ} :
    ContMDiff (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞ (cornerSwap (p := p)) := by
  intro g
  have d : ContMDiffAt (cobordismModel (p + 1)) 𝓘(ℝ, ℝ) ∞
      (fun u : CornerModel p => halfValue u.2) g := contMDiffAt_cornerDepth g
  exact contMDiffAt_cornerMk
    (contMDiffAt_halfPointCons (fun u : CornerModel p => halfValue_nonneg u.2) d
      (contMDiffAt_cornerTail g))
    (contMDiffAt_halfLine_comp (fun u : CornerModel p => halfSpace_nonneg u.1)
      (contMDiffAt_cornerFirst g))

theorem isLocalDiffeomorphAt_cornerSwap {p : ℕ} (g : CornerModel p) :
    IsLocalDiffeomorphAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞
      (cornerSwap (p := p)) g :=
  isLocalDiffeomorphAt_of_germ (g := cornerSwap) (Eventually.of_forall fun h => contMDiff_cornerSwap h)
    (Eventually.of_forall fun h => contMDiff_cornerSwap h)
    (Eventually.of_forall cornerSwap_cornerSwap) (Eventually.of_forall cornerSwap_cornerSwap)

def tripleEquivA (p : ℕ) (c : ℝ) (hc : c ≠ 0) :
    (((Fin p → ℝ) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      (Fin (p + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (Fin.cons (c * x.1.2 0) x.1.1, x.2)
      invFun := fun y => ((Fin.tail y.1, timeVec (y.1 0 / c)), y.2)
      map_add' := fun x y => by
        refine Prod.ext (funext fun i => ?_) rfl
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [mul_add]
        · simp
      map_smul' := fun r x => by
        refine Prod.ext (funext fun i => ?_) rfl
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [mul_left_comm]
        · simp
      left_inv := fun x => by
        refine Prod.ext (Prod.ext (Fin.tail_cons (α := fun _ => ℝ) (c * x.1.2 0) x.1.1)
          (PiLp.ext fun i => ?_)) rfl
        rw [Subsingleton.elim i 0]
        change c * x.1.2 0 / c = x.1.2 0
        field_simp
      right_inv := fun y => by
        refine Prod.ext ?_ rfl
        change Fin.cons (c * (y.1 0 / c)) (Fin.tail y.1) = y.1
        rw [mul_div_cancel₀ _ hc]
        exact Fin.cons_self_tail y.1 }

def tripleEquivB (p : ℕ) (c : ℝ) (hc : c ≠ 0) :
    (((Fin p → ℝ) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      (Fin (p + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (Fin.cons (x.2 0) x.1.1, c • x.1.2)
      invFun := fun y => ((Fin.tail y.1, c⁻¹ • y.2), timeVec (y.1 0))
      map_add' := fun x y => by
        refine Prod.ext (funext fun i => ?_) (smul_add _ _ _)
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp
      map_smul' := fun r x => by
        refine Prod.ext (funext fun i => ?_) (smul_comm _ _ _)
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp
      left_inv := fun x => by
        refine Prod.ext (Prod.ext (Fin.tail_cons (α := fun _ => ℝ) (x.2 0) x.1.1)
          (inv_smul_smul₀ hc x.1.2)) (PiLp.ext fun i => ?_)
        rw [Subsingleton.elim i 0]
        rfl
      right_inv := fun y => by
        refine Prod.ext ?_ (smul_inv_smul₀ hc _)
        change Fin.cons (y.1 0) (Fin.tail y.1) = y.1
        exact Fin.cons_self_tail y.1 }

namespace CornerData

variable {p : ℕ} (D : CornerData p)

section Total

variable [cs : ChartedSpace (CornerModel p) D.Q.carrier]
  [sm : IsManifold (cobordismModel (p + 1)) ∞ D.Q.carrier]
  (hj : ∀ i, IsLocalDiffeomorph (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞
    (D.pieceMap i))

omit sm in
include hj in
theorem isLocalDiffeomorphAt_old_new {q : D.Q} (off : q ∉ D.cornerSet) :
    IsLocalDiffeomorphAt (manifoldModel (p + 2)) (cobordismModel (p + 1)) ∞
      (fun x : D.Q => (x : D.Q.carrier)) q := by
  set i : D.Index := .inl ⟨q, off⟩ with hi
  set a := D.regularChart q with ha
  have qa : q ∈ a.source := D.mem_regularChart_source q
  have mem : ∀ y ∈ a.source, y ∉ D.cornerSet → a y ∈ D.pieceOpens i := fun y hy hn => by
    refine ⟨a.map_source hy, ?_⟩
    change a.symm (a y) ∈ D.cornerSetᶜ
    rw [a.left_inv hy]
    exact hn
  set x₀ : D.pieceOpens i := ⟨a q, mem q qa off⟩ with hx₀
  have val : D.pieceMap i x₀ = q := a.left_inv qa
  have near : ∀ᶠ y in 𝓝 q, y ∈ a.source ∧ y ∉ D.cornerSet := by
    filter_upwards [a.open_source.mem_nhds qa, D.isClosed_cornerSet.isOpen_compl.mem_nhds off]
      with y h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨Φ, hΦ, he⟩ := Normal.exists_partialDiffeomorph (hj i x₀)
  have qt : q ∈ Φ.target := by
    rw [← val, he hΦ]
    exact Φ.toPartialEquiv.map_source hΦ
  refine isLocalDiffeomorphAt_of_germ (g := fun x : D.Q.carrier => (x : D.Q)) ?_ ?_
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  · refine near.eventually_nhds.mono fun y hy => ?_
    have h₀ := hy.self_of_nhds
    classical
    set lift : D.Q → D.pieceOpens i := fun z =>
      if h : a z ∈ D.pieceOpens i then ⟨a z, h⟩ else x₀ with hl
    have lv : ∀ᶠ z in 𝓝 y, (lift z).1 = a z := hy.mono fun z hz =>
      congrArg Subtype.val (dite_eq_left (mem z hz.1 hz.2))
    have ls : ContMDiffAt (manifoldModel (p + 2)) (cobordismModel (p + 1)) ∞ lift y :=
      contMDiffAt_intoOpens _ ((D.isLocalDiffeomorphAt_regularChart q y h₀.1).contMDiffAt
        |>.congr_of_eventuallyEq lv)
    refine ((hj i (lift y)).contMDiffAt.comp y ls).congr_of_eventuallyEq ?_
    filter_upwards [hy, lv] with z hz hz'
    change z = a.symm (lift z).1
    rw [hz', a.left_inv hz.1]
  · have o : ∀ᶠ z : D.Q.carrier in @nhds D.Q.carrier _ q, z ∈ Φ.target :=
      Φ.open_target.mem_nhds qt
    refine o.eventually_nhds.mono fun y hy => ?_
    have h₀ : y ∈ Φ.target := hy.self_of_nhds
    have back : ContMDiffAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞ Φ.invFun y :=
      Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h₀)
    have xm : Φ.invFun y ∈ Φ.source := Φ.toPartialEquiv.map_target h₀
    have outer : ContMDiffAt (cobordismModel (p + 1)) (manifoldModel (p + 2)) ∞ (D.pieceMap i)
        (Φ.invFun y) :=
      (D.contMDiffAt_pieceFun i (Φ.invFun y).2).comp _ contMDiff_subtype_val.contMDiffAt
    refine (outer.comp y back).congr_of_eventuallyEq ?_
    filter_upwards [hy] with z hz
    exact ((he (Φ.toPartialEquiv.map_target hz)).trans (Φ.toPartialEquiv.right_inv hz)).symm

omit sm in
include hj in
theorem isLocalDiffeomorphAt_cornerMap_new {b₀ : D.B} {s : Bool} {h : CornerModel p}
    (hh : h ∈ D.cornerDomain b₀) :
    IsLocalDiffeomorphAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞
      (fun u : CornerModel p => (D.cornerMap b₀ s u : D.Q.carrier)) h := by
  set i : D.Index := .inr (b₀, s) with hi
  set x₀ : D.pieceOpens i := ⟨h, hh⟩ with hx₀
  classical
  set lift : CornerModel p → D.pieceOpens i := fun u =>
    if m : u ∈ D.pieceOpens i then ⟨u, m⟩ else x₀ with hl
  have near : ∀ᶠ u in 𝓝 h, u ∈ D.pieceOpens i := (D.pieceOpens i).isOpen.mem_nhds hh
  have lv : ∀ᶠ u in 𝓝 h, (lift u).1 = u := near.mono fun u hu =>
    congrArg Subtype.val (dite_eq_left hu)
  have l0 : lift h = x₀ := dite_eq_left hh
  have diff : IsLocalDiffeomorphAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞ lift h := by
    refine isLocalDiffeomorphAt_of_germ (g := Subtype.val) ?_
      (Eventually.of_forall fun _ => contMDiff_subtype_val.contMDiffAt) ?_ ?_
    · refine lv.eventually_nhds.mono fun u hu => ?_
      exact contMDiffAt_intoOpens _ (contMDiffAt_id.congr_of_eventuallyEq hu)
    · exact lv
    · rw [l0]
      exact Eventually.of_forall fun z => dite_eq_left z.2
  have comp := IsLocalDiffeomorphAt.comp (K := cobordismModel (p + 1)) (P := D.Q.carrier) diff
    (hj i (lift h))
  refine isLocalDiffeomorphAt_of_germ (g := comp.localInverse) ?_ ?_ ?_ ?_
  · refine (D.isOpen_cornerDomain b₀).eventually_mem hh |>.mono fun u hu => ?_
    have c : ContMDiffAt (cobordismModel (p + 1)) (manifoldModel (p + 2)) ∞ (D.cornerMap b₀ s) u :=
      D.contMDiffAt_cornerMap s hu
    have l : ContMDiffAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞ lift u := by
      have m : ∀ᶠ z in 𝓝 u, (lift z).1 = z :=
        ((D.pieceOpens i).isOpen.eventually_mem hu).mono fun z hz =>
          congrArg Subtype.val (dite_eq_left hz)
      exact contMDiffAt_intoOpens _ (contMDiffAt_id.congr_of_eventuallyEq m)
    refine ((hj i (lift u)).contMDiffAt.comp u l).congr_of_eventuallyEq ?_
    filter_upwards [(D.pieceOpens i).isOpen.eventually_mem hu] with z hz
    change D.cornerMap b₀ s z = D.cornerMap b₀ s (lift z).1
    have l : lift z = ⟨z, hz⟩ := dite_eq_left hz
    exact congrArg _ (congrArg Subtype.val l).symm
  · have e : D.cornerMap b₀ s h = (D.pieceMap i ∘ lift) h := by
      change _ = D.cornerMap b₀ s (lift h).1
      rw [l0]
    rw [e]
    filter_upwards [comp.localInverse.open_source.mem_nhds comp.localInverse_mem_source] with z hz
    exact comp.localInverse.contMDiffOn_toFun.contMDiffAt
      (comp.localInverse.open_source.mem_nhds hz)
  · have l := comp.localInverse_eventuallyEq_left
    filter_upwards [l, near] with u hu hm
    have l : lift u = ⟨u, hm⟩ := dite_eq_left hm
    have e : D.cornerMap b₀ s u = (D.pieceMap i ∘ lift) u :=
      congrArg (D.cornerMap b₀ s) (congrArg Subtype.val l).symm
    rw [e]
    exact hu
  · have e : D.cornerMap b₀ s h = (D.pieceMap i ∘ lift) h := by
      change _ = D.cornerMap b₀ s (lift h).1
      rw [l0]
    have r := comp.localInverse_eventuallyEq_right
    have c : Tendsto comp.localInverse (𝓝 ((D.pieceMap i ∘ lift) h)) (𝓝 h) := by
      have t := comp.contMDiffAt_localInverse.continuousAt.tendsto
      have v : comp.localInverse ((D.pieceMap i ∘ lift) h) = h :=
        comp.localInverse_eventuallyEq_left.self_of_nhds
      rwa [v] at t
    rw [e]
    filter_upwards [r, c.eventually near] with z hz hm
    have l : lift (comp.localInverse z) = ⟨comp.localInverse z, hm⟩ := dite_eq_left hm
    refine Eq.trans ?_ hz
    exact congrArg (D.cornerMap b₀ s) (congrArg Subtype.val l).symm

omit sm in
include hj in
theorem isInteriorPoint_iff_new (q : D.Q) :
    (cobordismModel (p + 1)).IsInteriorPoint (M := D.Q.carrier) q ↔
      q ∉ (manifoldModel (p + 2)).boundary D.Q := by
  obtain ⟨i, y, rfl⟩ := D.cover_pieceMap q
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h₁ := (hj i y).isInteriorPoint_iff n
  have h₂ := (isLocalDiffeomorphAt_opensVal (I := cobordismModel (p + 1))
    (D.pieceOpens i) y).isInteriorPoint_iff n
  rw [← h₁, h₂, isInteriorPoint_cornerModel]
  rcases i with x | c
  · set a := D.regularChart x.1 with ha
    have yt : y.1 ∈ a.target := y.2.1
    set q := a.symm y.1 with hq
    have qs : q ∈ a.source := a.map_target yt
    have qc : q ∈ (chartAt (ManifoldHalfSpace (p + 2)) x.1).source := qs.1
    have e : standardCorner p (chartAt (ManifoldHalfSpace (p + 2)) x.1 q) = y.1 := a.right_inv yt
    have first : 0 < y.1.1.1 0 := by
      rw [← e]
      exact Cap.unroll_pos p _
    have second : halfValue y.1.2 = (chartAt (ManifoldHalfSpace (p + 2)) x.1 q).1 0 := by
      rw [← e]
      rfl
    change _ ↔ q ∉ (manifoldModel (p + 2)).boundary D.Q
    rw [Normal.mem_boundary_iff_chart qc, ← second]
    exact ⟨fun h => h.2.ne', fun h => ⟨first, (halfValue_nonneg _).lt_of_ne' h⟩⟩
  · change _ ↔ D.cornerMap c.1 c.2 y.1 ∉ (manifoldModel (p + 2)).boundary D.Q
    rw [cornerMap, D.collar_mem_boundary]
    change _ ↔ ¬2 * y.1.1.1 0 * halfValue y.1.2 = 0
    have a := halfSpace_nonneg y.1.1
    have b := halfValue_nonneg y.1.2
    refine ⟨fun h => (mul_pos (mul_pos two_pos h.1) h.2).ne', fun h => ?_⟩
    refine ⟨a.lt_of_ne fun e => h ?_, b.lt_of_ne fun e => h ?_⟩
    · rw [← e, mul_zero, zero_mul]
    · rw [← e, mul_zero]

omit sm in
include hj in
theorem boundary_new : (cobordismModel (p + 1)).boundary D.Q.carrier = range D.β := by
  have h : (cobordismModel (p + 1)).boundary D.Q.carrier =
      (manifoldModel (p + 2)).boundary D.Q := by
    ext q
    have h₁ := (cobordismModel (p + 1)).isInteriorPoint_iff_not_isBoundaryPoint (M := D.Q.carrier) q
    have h₂ := D.isInteriorPoint_iff_new hj q
    exact not_iff_not.1 (h₁.symm.trans h₂)
  rw [h, D.β.range_eq]

end Total

def lowerShrink : D.V → D.V :=
  shrinkMap D.κ shrinkProfile isShrinkProfile_shrinkProfile

def upperShrink : D.V' → D.V' :=
  shrinkMap D.κ' shrinkProfile isShrinkProfile_shrinkProfile

theorem contMDiff_lowerShrink :
    ContMDiff (manifoldModel (p + 1)) (manifoldModel (p + 1)) ∞ D.lowerShrink :=
  contMDiff_shrinkMap D.κ_local D.κ_inj _ contDiff_shrinkProfile

theorem contMDiff_upperShrink :
    ContMDiff (manifoldModel (p + 1)) (manifoldModel (p + 1)) ∞ D.upperShrink :=
  contMDiff_shrinkMap D.κ'_local D.κ'_inj _ contDiff_shrinkProfile

theorem notMem_boundary_lowerShrink (v : D.V) :
    D.lowerShrink v ∉ (manifoldModel (p + 1)).boundary D.V := by
  rw [← D.κ_boundary]
  rintro ⟨b, hb⟩
  exact shrinkMap_notMem D.κ_inj v (x := (b, HomotopySphere.halfLine 0 le_rfl))
    (by
      change (0 : ℝ) < 1 / 32
      norm_num) hb.symm

theorem notMem_boundary_upperShrink (v : D.V') :
    D.upperShrink v ∉ (manifoldModel (p + 1)).boundary D.V' := by
  rw [← D.κ'_boundary]
  rintro ⟨b, hb⟩
  exact shrinkMap_notMem D.κ'_inj v (x := (b, HomotopySphere.halfLine 0 le_rfl))
    (by
      change (0 : ℝ) < 1 / 32
      norm_num) hb.symm

theorem lowerShrink_zero (b : D.B) :
    D.lowerShrink (D.κ (b, HomotopySphere.halfLine 0 le_rfl)) =
      D.κ (b, HomotopySphere.halfLine (1 / 32) (by norm_num)) := by
  rw [lowerShrink, shrinkMap_collar D.κ_inj _ (by
    change (0 : ℝ) < 1 / 2
    norm_num)]
  refine congrArg D.κ (Prod.ext rfl ?_)
  change HomotopySphere.halfLine (shrinkProfile 0) _ = _
  congr 1
  exact shrinkProfile_zero

theorem upperShrink_zero (b : D.B) :
    D.upperShrink (D.κ' (b, HomotopySphere.halfLine 0 le_rfl)) =
      D.κ' (b, HomotopySphere.halfLine (1 / 32) (by norm_num)) := by
  rw [upperShrink, shrinkMap_collar D.κ'_inj _ (by
    change (0 : ℝ) < 1 / 2
    norm_num)]
  refine congrArg D.κ' (Prod.ext rfl ?_)
  change HomotopySphere.halfLine (shrinkProfile 0) _ = _
  congr 1
  exact shrinkProfile_zero

theorem jl_collar_small (b : D.B) :
    D.jl (D.κ (b, HomotopySphere.halfLine (1 / 32) (by norm_num))) = D.Φ (b, -(1 / 32)) :=
  D.jl_κ b _ (by
    change (1 / 32 : ℝ) < 1 / 4
    norm_num)

theorem ju_collar_small (b : D.B) :
    D.ju (D.κ' (b, HomotopySphere.halfLine (1 / 32) (by norm_num))) = D.Φ (b, 1 / 32) :=
  D.ju_κ b _ (by
    change (1 / 32 : ℝ) < 1 / 4
    norm_num)

theorem lower_notMem_cornerSet {v : D.V} (hv : v ∉ (manifoldModel (p + 1)).boundary D.V) :
    D.β (D.jl (D.lowerShrink v)) ∉ D.cornerSet := by
  rintro ⟨u, ⟨⟨b, σ⟩, hx, rfl⟩, e⟩
  have e' := D.β.isSmoothEmbedding.isEmbedding.injective e
  rcases hx.2 with g | g
  · change σ = -(1 / 32) at g
    rw [g, ← D.jl_collar_small] at e'
    have h := D.jl_inj e'
    rw [← D.lowerShrink_zero] at h
    have h' := injective_shrinkMap D.κ_inj h
    exact hv (h' ▸ D.κ_boundary ▸ mem_range_self b)
  · rw [mem_singleton_iff] at g
    change σ = 1 / 32 at g
    rw [g, ← D.ju_collar_small] at e'
    obtain ⟨b', h, -⟩ := D.meet _ _ e'.symm
    exact D.notMem_boundary_lowerShrink v (h ▸ D.κ_boundary ▸ mem_range_self b')

theorem upper_notMem_cornerSet {v : D.V'} (hv : v ∉ (manifoldModel (p + 1)).boundary D.V') :
    D.β (D.ju (D.upperShrink v)) ∉ D.cornerSet := by
  rintro ⟨u, ⟨⟨b, σ⟩, hx, rfl⟩, e⟩
  have e' := D.β.isSmoothEmbedding.isEmbedding.injective e
  rcases hx.2 with g | g
  · change σ = -(1 / 32) at g
    rw [g, ← D.jl_collar_small] at e'
    obtain ⟨b', -, h⟩ := D.meet _ _ e'
    exact D.notMem_boundary_upperShrink v (h ▸ D.κ'_boundary ▸ mem_range_self b')
  · rw [mem_singleton_iff] at g
    change σ = 1 / 32 at g
    rw [g, ← D.ju_collar_small] at e'
    have h := D.ju_inj e'
    rw [← D.upperShrink_zero] at h
    have h' := injective_shrinkMap D.κ'_inj h
    exact hv (h' ▸ D.κ'_boundary ▸ mem_range_self b)

theorem isLocalDiffeomorphAt_boundaryChart (b₀ : D.B) {h₀ : ManifoldHalfSpace (p + 1)}
    (hh : (Fin.tail h₀.1 : Fin p → ℝ) ∈ (chartAt (Fin p → ℝ) b₀).target) :
    IsLocalDiffeomorphAt (manifoldModel (p + 1)) ((closedModel p).prod (𝓡∂ 1)) ∞
      (fun z : ManifoldHalfSpace (p + 1) => ((chartAt (Fin p → ℝ) b₀).symm (Fin.tail z.1),
        HomotopySphere.halfLine (z.1 0) (halfSpace_nonneg z))) h₀ := by
  set τ := chartAt (Fin p → ℝ) b₀ with hτ
  set f : ManifoldHalfSpace (p + 1) → D.B × EuclideanHalfSpace 1 := fun z =>
    (τ.symm (Fin.tail z.1), HomotopySphere.halfLine (z.1 0) (halfSpace_nonneg z)) with hf
  set g : D.B × EuclideanHalfSpace 1 → ManifoldHalfSpace (p + 1) := fun x =>
    halfPointCons (halfValue x.2) (halfValue_nonneg _) (τ x.1) with hg
  have gf : ∀ z, (Fin.tail z.1 : Fin p → ℝ) ∈ τ.target → g (f z) = z := fun z hz => by
    refine Subtype.ext ?_
    change Fin.cons (z.1 0) (τ (τ.symm (Fin.tail z.1))) = z.1
    rw [τ.right_inv hz]
    exact Fin.cons_self_tail z.1
  have fg : ∀ x : D.B × EuclideanHalfSpace 1, x.1 ∈ τ.source → f (g x) = x := fun x hx => by
    refine Prod.ext ?_ ?_
    · change τ.symm (Fin.tail (Fin.cons (α := fun _ => ℝ) (halfValue x.2) (τ x.1))) = x.1
      rw [Fin.tail_cons]
      exact τ.left_inv hx
    · exact halfLine_halfValue x.2
  have o : IsOpen {z : ManifoldHalfSpace (p + 1) | (Fin.tail z.1 : Fin p → ℝ) ∈ τ.target} :=
    τ.open_target.preimage (contMDiff_tailOfHalfSpace p).continuous
  have fs : ∀ z, (Fin.tail z.1 : Fin p → ℝ) ∈ τ.target →
      ContMDiffAt (manifoldModel (p + 1)) ((closedModel p).prod (𝓡∂ 1)) ∞ f z := fun z hz => by
    have c : ContMDiffAt (closedModel p) (closedModel p) ∞ τ.symm (Fin.tail z.1) :=
      contMDiffOn_chart_symm.contMDiffAt (τ.open_target.mem_nhds hz)
    refine ContMDiffAt.prodMk ?_ (contMDiffAt_halfLine_comp (fun u => halfSpace_nonneg u)
      (contMDiff_firstOfHalfSpace p).contMDiffAt)
    exact ContMDiffAt.comp (I' := closedModel p) (M' := Fin p → ℝ) z c
      (contMDiff_tailOfHalfSpace p).contMDiffAt
  have gs : ∀ x : D.B × EuclideanHalfSpace 1, x.1 ∈ τ.source →
      ContMDiffAt ((closedModel p).prod (𝓡∂ 1)) (manifoldModel (p + 1)) ∞ g x := fun x hx => by
    have c : ContMDiffAt (closedModel p) (closedModel p) ∞ τ x.1 :=
      contMDiffOn_chart.contMDiffAt (τ.open_source.mem_nhds hx)
    exact contMDiffAt_halfPointCons (fun y : D.B × EuclideanHalfSpace 1 => halfValue_nonneg y.2)
      (contMDiff_halfValue.contMDiffAt.comp x contMDiffAt_snd)
      (ContMDiffAt.comp (I' := closedModel p) (M' := D.B) x c contMDiffAt_fst)
  have m : (f h₀).1 ∈ τ.source := τ.map_target hh
  refine isLocalDiffeomorphAt_of_germ (g := g) ?_ ?_ ?_ ?_
  · filter_upwards [o.mem_nhds hh] with z hz
    exact fs z hz
  · filter_upwards [(τ.open_source.preimage continuous_fst).mem_nhds m] with x hx
    exact gs x hx
  · filter_upwards [o.mem_nhds hh] with z hz
    exact gf z hz
  · filter_upwards [(τ.open_source.preimage continuous_fst).mem_nhds m] with x hx
    exact fg x hx

theorem isLocalDiffeomorphAt_sideChart (b₀ : D.B) {w₀ : ManifoldHalfSpace (p + 1)}
    (hw : (Fin.tail w₀.1 : Fin p → ℝ) ∈ (chartAt (Fin p → ℝ) b₀).target) (h₀ : 0 < w₀.1 0) (h₁ : w₀.1 0 < 1) :
    IsLocalDiffeomorphAt (manifoldModel (p + 1)) ((closedModel p).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ManifoldHalfSpace (p + 1) => ((chartAt (Fin p → ℝ) b₀).symm (Fin.tail z.1),
        sideProfile (z.1 0))) w₀ := by
  set τ := chartAt (Fin p → ℝ) b₀ with hτ
  obtain ⟨q, qx, ql, qr⟩ := exists_smooth_local_inverse contDiff_sideProfile
    (deriv_sideProfile_pos h₀ h₁).ne'
  set f : ManifoldHalfSpace (p + 1) → D.B × ℝ := fun z =>
    (τ.symm (Fin.tail z.1), sideProfile (z.1 0)) with hf
  set g : D.B × ℝ → ManifoldHalfSpace (p + 1) := fun x =>
    halfPointCons (max (q x.2) 0) (le_max_right _ _) (τ x.1) with hg
  have o : IsOpen {z : ManifoldHalfSpace (p + 1) | (Fin.tail z.1 : Fin p → ℝ) ∈ τ.target} :=
    τ.open_target.preimage (contMDiff_tailOfHalfSpace p).continuous
  have fs : ∀ z, (Fin.tail z.1 : Fin p → ℝ) ∈ τ.target →
      ContMDiffAt (manifoldModel (p + 1)) ((closedModel p).prod 𝓘(ℝ, ℝ)) ∞ f z := fun z hz => by
    have c : ContMDiffAt (closedModel p) (closedModel p) ∞ τ.symm (Fin.tail z.1) :=
      contMDiffOn_chart_symm.contMDiffAt (τ.open_target.mem_nhds hz)
    refine ContMDiffAt.prodMk ?_ (contDiff_sideProfile.contMDiff.contMDiffAt.comp z
      (contMDiff_firstOfHalfSpace p).contMDiffAt)
    exact ContMDiffAt.comp (I' := closedModel p) (M' := Fin p → ℝ) z c
      (contMDiff_tailOfHalfSpace p).contMDiffAt
  have first : Tendsto (fun z : ManifoldHalfSpace (p + 1) => z.1 0) (𝓝 w₀) (𝓝 (w₀.1 0)) :=
    (contMDiff_firstOfHalfSpace p).continuous.continuousAt
  have m : (f w₀).1 ∈ τ.source := τ.map_target hw
  have second : Tendsto (Prod.snd : D.B × ℝ → ℝ) (𝓝 (f w₀)) (𝓝 (sideProfile (w₀.1 0))) :=
    continuous_snd.continuousAt
  have good : ∀ᶠ t in 𝓝 (sideProfile (w₀.1 0)),
      ContDiffAt ℝ ∞ q t ∧ sideProfile (q t) = t ∧ 0 < q t := by
    have c : ContinuousAt q (sideProfile (w₀.1 0)) := qr.self_of_nhds.1.continuousAt
    filter_upwards [qr, c.eventually_mem (Ioi_mem_nhds (by rwa [qx]))] with t a b
    exact ⟨a.1, a.2, b⟩
  refine isLocalDiffeomorphAt_of_germ (g := g) ?_ ?_ ?_ ?_
  · filter_upwards [o.mem_nhds hw] with z hz
    exact fs z hz
  · have ev : ∀ᶠ x in 𝓝 (f w₀), x.1 ∈ τ.source ∧
        ∀ᶠ t in 𝓝 x.2, ContDiffAt ℝ ∞ q t ∧ sideProfile (q t) = t ∧ 0 < q t := by
      refine Filter.Eventually.and ?_ (second.eventually good.eventually_nhds)
      exact (τ.open_source.preimage continuous_fst).mem_nhds m
    filter_upwards [ev] with x hx
    have a := hx.2.self_of_nhds
    have c : ContMDiffAt (closedModel p) (closedModel p) ∞ τ x.1 :=
      contMDiffOn_chart.contMDiffAt (τ.open_source.mem_nhds hx.1)
    have qs : ContMDiffAt ((closedModel p).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun y : D.B × ℝ => max (q y.2) 0) x := by
      have s : ContMDiffAt ((closedModel p).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun y : D.B × ℝ => q y.2) x := a.1.contMDiffAt.comp x contMDiffAt_snd
      refine s.congr_of_eventuallyEq ?_
      have t : Tendsto (Prod.snd : D.B × ℝ → ℝ) (𝓝 x) (𝓝 x.2) := continuous_snd.continuousAt
      filter_upwards [t.eventually hx.2] with y hy
      exact max_eq_left hy.2.2.le
    exact contMDiffAt_halfPointCons (fun y : D.B × ℝ => le_max_right (q y.2) 0) qs
      (ContMDiffAt.comp (I' := closedModel p) (M' := D.B) x c contMDiffAt_fst)
  · filter_upwards [o.mem_nhds hw, first.eventually ql, first.eventually (Ioi_mem_nhds h₀)]
      with z hz a b
    refine Subtype.ext ?_
    change Fin.cons (max (q (sideProfile (z.1 0))) 0) (τ (τ.symm (Fin.tail z.1))) = z.1
    rw [a, max_eq_left (le_of_lt b), τ.right_inv hz]
    exact Fin.cons_self_tail z.1
  · have ev : ∀ᶠ x in 𝓝 (f w₀), x.1 ∈ τ.source ∧
        (ContDiffAt ℝ ∞ q x.2 ∧ sideProfile (q x.2) = x.2 ∧ 0 < q x.2) := by
      refine Filter.Eventually.and ?_ (second.eventually good)
      exact (τ.open_source.preimage continuous_fst).mem_nhds m
    filter_upwards [ev] with x hx
    refine Prod.ext ?_ ?_
    · change τ.symm (Fin.tail (Fin.cons (α := fun _ => ℝ) (max (q x.2) 0) (τ x.1))) = x.1
      rw [Fin.tail_cons]
      exact τ.left_inv hx.1
    · change sideProfile (max (q x.2) 0) = x.2
      rw [max_eq_left hx.2.2.2.le]
      exact hx.2.2.1

theorem isLocalDiffeomorphAt_chartSymm {V : CompactManifold.{0} (manifoldModel (p + 1))} (v : V) :
    IsLocalDiffeomorphAt (manifoldModel (p + 1)) (manifoldModel (p + 1)) ∞
      (chartAt (ManifoldHalfSpace (p + 1)) v).symm (chartAt (ManifoldHalfSpace (p + 1)) v v) := by
  set e := chartAt (ManifoldHalfSpace (p + 1)) v with he
  have a : ContMDiffOn (manifoldModel (p + 1)) (manifoldModel (p + 1)) ∞ e e.source :=
    contMDiffOn_chart
  have b : ContMDiffOn (manifoldModel (p + 1)) (manifoldModel (p + 1)) ∞ e.symm e.target :=
    contMDiffOn_chart_symm
  have m : e v ∈ e.target := e.map_source (mem_chart_source _ v)
  refine isLocalDiffeomorphAt_of_germ (g := e) ?_ ?_ ?_ ?_
  · filter_upwards [e.open_target.mem_nhds m] with y hy
    exact b.contMDiffAt (e.open_target.mem_nhds hy)
  · filter_upwards [e.open_source.mem_nhds (e.map_target m)] with y hy
    exact a.contMDiffAt (e.open_source.mem_nhds hy)
  · filter_upwards [e.open_target.mem_nhds m] with y hy
    exact e.right_inv hy
  · filter_upwards [e.open_source.mem_nhds (e.map_target m)] with y hy
    exact e.left_inv hy

section Immersion

variable [cs : ChartedSpace (CornerModel p) D.Q.carrier]
  [sm : IsManifold (cobordismModel (p + 1)) ∞ D.Q.carrier]
  (hj : ∀ i, IsLocalDiffeomorph (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞
    (D.pieceMap i))

include hj in
theorem isImmersionAt_interior (V : CompactManifold.{0} (manifoldModel (p + 1))) (f : V → D.B₁)
    {v : V} (hf : IsLocalDiffeomorphAt (manifoldModel (p + 1)) (closedModel (p + 1)) ∞ f v)
    (hc : Continuous f) (off : D.β (f v) ∉ D.cornerSet) :
    Manifold.IsImmersionAtOfComplement (EuclideanSpace ℝ (Fin 1)) (manifoldModel (p + 1))
      (cobordismModel (p + 1)) ∞ (fun w => (D.β (f w) : D.Q.carrier)) v := by
  set e := chartAt (ManifoldHalfSpace (p + 1)) v with he
  set h₀ := e v with hh
  have μv : e.symm h₀ = v := e.left_inv (mem_chart_source _ v)
  have μd := isLocalDiffeomorphAt_chartSymm v
  have k : IsLocalDiffeomorphAt (manifoldModel (p + 1)) (closedModel (p + 1)) ∞
      (fun z => f (e.symm z)) h₀ := by
    refine IsLocalDiffeomorphAt.comp (K := closedModel (p + 1)) (P := D.B₁) μd ?_
    change IsLocalDiffeomorphAt _ _ ∞ f (e.symm h₀)
    rw [μv]
    exact hf
  have a := isLocalDiffeomorphAt_cornerProd k (HomotopySphere.halfLine 0 le_rfl)
  have b := IsLocalDiffeomorphAt.comp (K := manifoldModel (p + 2)) (P := D.Q) a
    (D.isLocalDiffeomorph_collar _)
  have at0 : D.collar (f (e.symm h₀), HomotopySphere.halfLine 0 le_rfl) = D.β (f v) := by
    rw [D.collar_zero, μv]
  have Λd := IsLocalDiffeomorphAt.comp (K := cobordismModel (p + 1)) (P := D.Q.carrier) b
    (D.isLocalDiffeomorphAt_old_new hj (by
      change D.collar (f (e.symm h₀), HomotopySphere.halfLine 0 le_rfl) ∉ D.cornerSet
      rw [at0]
      exact off))
  have cont : Continuous fun w => (D.β (f w) : D.Q.carrier) :=
    D.β.isSmoothEmbedding.isEmbedding.continuous.comp hc
  have res := isImmersionAt_of_parametrization (F := EuclideanSpace ℝ (Fin 1))
    (I := manifoldModel (p + 1)) (J := cobordismModel (p + 1))
    (f := fun w => (D.β (f w) : D.Q.carrier)) (μ := e.symm) (h₀ := h₀)
    (Λ := fun h : CornerModel p => (D.collar (f (e.symm h.1), h.2) : D.Q.carrier))
    (g := fun h => cornerPt h (HomotopySphere.halfLine 0 le_rfl))
    (ContinuousLinearEquiv.refl ℝ _) cont.continuousAt μd Λd
    (continuous_id.prodMk continuous_const)
    (Eventually.of_forall fun h => ⟨rfl, (D.collar_zero _).symm⟩)
  rwa [μv] at res

include hj in
theorem isImmersionAt_lower (v : D.V) :
    Manifold.IsImmersionAtOfComplement (EuclideanSpace ℝ (Fin 1)) (manifoldModel (p + 1))
      (cobordismModel (p + 1)) ∞
      (fun w => (D.β (D.jl (D.lowerShrink w)) : D.Q.carrier)) v := by
  have cont : Continuous fun w => (D.β (D.jl (D.lowerShrink w)) : D.Q.carrier) :=
    D.β.isSmoothEmbedding.isEmbedding.continuous.comp
      (D.jl_continuous.comp D.contMDiff_lowerShrink.continuous)
  by_cases hv : v ∈ (manifoldModel (p + 1)).boundary D.V
  swap
  · refine D.isImmersionAt_interior hj D.V (fun w => D.jl (D.lowerShrink w)) ?_
      (D.jl_continuous.comp D.contMDiff_lowerShrink.continuous) (D.lower_notMem_cornerSet hv)
    refine IsLocalDiffeomorphAt.comp (K := closedModel (p + 1)) (P := D.B₁)
      (isLocalDiffeomorphAt_shrinkMap D.κ_local D.κ_inj (fun x hx e => hv ?_))
      (D.jl_local _ (D.notMem_boundary_lowerShrink v))
    rw [← D.κ_boundary, ← e]
    refine ⟨x.1, congrArg D.κ (Prod.ext rfl ?_)⟩
    change HomotopySphere.halfLine 0 le_rfl = x.2
    refine Eq.trans ?_ (halfLine_halfValue x.2)
    congr 1
    exact hx.symm
  rw [← D.κ_boundary] at hv
  obtain ⟨b₀, rfl⟩ := hv
  set τ := chartAt (Fin p → ℝ) b₀ with hτ
  set h₀ : ManifoldHalfSpace (p + 1) := halfPointCons 0 le_rfl (τ b₀) with hh
  set k : ManifoldHalfSpace (p + 1) → D.B × EuclideanHalfSpace 1 := fun z =>
    (τ.symm (Fin.tail z.1), HomotopySphere.halfLine (z.1 0) (halfSpace_nonneg z)) with hk
  have t0 : Fin.tail h₀.1 = τ b₀ := Fin.tail_cons (α := fun _ => ℝ) _ _
  have k0 : k h₀ = (b₀, HomotopySphere.halfLine 0 le_rfl) := by
    refine Prod.ext ?_ rfl
    change τ.symm (Fin.tail h₀.1) = b₀
    rw [t0]
    exact τ.left_inv (mem_chart_source _ b₀)
  have kd := D.isLocalDiffeomorphAt_boundaryChart b₀ (h₀ := h₀)
    (t0.symm ▸ mem_chart_target _ b₀)
  have μd : IsLocalDiffeomorphAt (manifoldModel (p + 1)) (manifoldModel (p + 1)) ∞
      (fun z => D.κ (k z)) h₀ := by
    refine IsLocalDiffeomorphAt.comp (K := manifoldModel (p + 1)) (P := D.V) kd ?_
    change IsLocalDiffeomorphAt _ _ ∞ D.κ (k h₀)
    rw [k0]
    exact D.κ_local _ (by
      change (0 : ℝ) < 1 / 2
      norm_num)
  have μv : D.κ (k h₀) = D.κ (b₀, HomotopySphere.halfLine 0 le_rfl) := by rw [k0]
  have sw : cornerSwap (cornerPt h₀ (HomotopySphere.halfLine 0 le_rfl)) = D.cornerZero b₀ := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change Fin.cons 0 (Fin.tail h₀.1) = Fin.cons 0 (τ b₀)
    rw [t0]
  have Λd : IsLocalDiffeomorphAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞
      (fun h : CornerModel p => (D.cornerMap b₀ false (cornerSwap h) : D.Q.carrier))
      (cornerPt h₀ (HomotopySphere.halfLine 0 le_rfl)) := by
    have outer : IsLocalDiffeomorphAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞
        (fun u : CornerModel p => (D.cornerMap b₀ false u : D.Q.carrier))
        (cornerSwap (cornerPt h₀ (HomotopySphere.halfLine 0 le_rfl))) := by
      rw [sw]
      exact D.isLocalDiffeomorphAt_cornerMap_new hj (D.cornerZero_mem b₀)
    exact IsLocalDiffeomorphAt.comp (K := cobordismModel (p + 1)) (P := D.Q.carrier)
      (isLocalDiffeomorphAt_cornerSwap _) outer
  have res := isImmersionAt_of_parametrization (F := EuclideanSpace ℝ (Fin 1))
    (I := manifoldModel (p + 1)) (J := cobordismModel (p + 1))
    (f := fun w => (D.β (D.jl (D.lowerShrink w)) : D.Q.carrier)) (μ := fun z => D.κ (k z))
    (h₀ := h₀) (Λ := fun h : CornerModel p =>
      (D.cornerMap b₀ false (cornerSwap h) : D.Q.carrier))
    (g := fun h => cornerPt h (HomotopySphere.halfLine 0 le_rfl))
    (ContinuousLinearEquiv.refl ℝ _) cont.continuousAt μd Λd
    (continuous_id.prodMk continuous_const) (by
      have near : ∀ᶠ z in 𝓝 h₀, z.1 0 < 1 / 8 := by
        have c : Tendsto (fun z : ManifoldHalfSpace (p + 1) => z.1 0) (𝓝 h₀) (𝓝 0) :=
          (contMDiff_firstOfHalfSpace p).continuous.continuousAt
        exact c.eventually (Iio_mem_nhds (by norm_num))
      filter_upwards [near] with z hz
      refine ⟨rfl, ?_⟩
      have small : z.1 0 < 1 / 2 := hz.trans (by norm_num)
      have s4 : shrinkProfile (z.1 0) < 1 / 4 :=
        shrinkProfile_lt (halfSpace_nonneg z) (hz.trans (by norm_num : (1 / 8 : ℝ) < 1 / 4))
          (by norm_num)
      have E : D.lowerShrink (D.κ (k z)) = D.κ ((k z).1, HomotopySphere.halfLine
          (shrinkProfile (z.1 0))
          (isShrinkProfile_shrinkProfile.nonneg _ (halfSpace_nonneg z))) :=
        shrinkMap_collar D.κ_inj _ small
      have L : D.jl (D.lowerShrink (D.κ (k z))) =
          D.Φ ((k z).1, -(shrinkProfile (z.1 0))) := by
        rw [E]
        exact D.jl_κ _ _ s4
      change D.β (D.jl (D.lowerShrink (D.κ (k z)))) = D.cornerMap b₀ false
        (cornerSwap (cornerPt z (HomotopySphere.halfLine 0 le_rfl)))
      have d : halfValue (HomotopySphere.halfLine
          (2 * (cornerSwap (cornerPt z (HomotopySphere.halfLine 0 le_rfl))).1.1 0 *
            halfValue (cornerSwap (cornerPt z (HomotopySphere.halfLine 0 le_rfl))).2)
          (cornerDepth_nonneg _)) = 0 := by
        change 2 * (0 : ℝ) * z.1 0 = 0
        ring
      rw [L, cornerMap, D.collar_of_halfValue d]
      refine congrArg (fun x => D.β (D.Φ x)) (Prod.ext ?_ ?_)
      · change τ.symm (Fin.tail z.1) = τ.symm (Fin.tail (Fin.cons (α := fun _ => ℝ) 0
          (Fin.tail z.1)))
        rw [Fin.tail_cons]
      · change -(shrinkProfile (z.1 0)) = -(1 / 32) + (0 : ℝ) ^ 2 - (z.1 0) ^ 2
        rw [shrinkProfile_of_le hz.le]
        ring)
  rwa [μv] at res

include hj in
theorem isImmersionAt_upper (v : D.V') :
    Manifold.IsImmersionAtOfComplement (EuclideanSpace ℝ (Fin 1)) (manifoldModel (p + 1))
      (cobordismModel (p + 1)) ∞
      (fun w => (D.β (D.ju (D.upperShrink w)) : D.Q.carrier)) v := by
  have cont : Continuous fun w => (D.β (D.ju (D.upperShrink w)) : D.Q.carrier) :=
    D.β.isSmoothEmbedding.isEmbedding.continuous.comp
      (D.ju_continuous.comp D.contMDiff_upperShrink.continuous)
  by_cases hv : v ∈ (manifoldModel (p + 1)).boundary D.V'
  swap
  · refine D.isImmersionAt_interior hj D.V' (fun w => D.ju (D.upperShrink w)) ?_
      (D.ju_continuous.comp D.contMDiff_upperShrink.continuous) (D.upper_notMem_cornerSet hv)
    refine IsLocalDiffeomorphAt.comp (K := closedModel (p + 1)) (P := D.B₁)
      (isLocalDiffeomorphAt_shrinkMap D.κ'_local D.κ'_inj (fun x hx e => hv ?_))
      (D.ju_local _ (D.notMem_boundary_upperShrink v))
    rw [← D.κ'_boundary, ← e]
    refine ⟨x.1, congrArg D.κ' (Prod.ext rfl ?_)⟩
    change HomotopySphere.halfLine 0 le_rfl = x.2
    refine Eq.trans ?_ (halfLine_halfValue x.2)
    congr 1
    exact hx.symm
  rw [← D.κ'_boundary] at hv
  obtain ⟨b₀, rfl⟩ := hv
  set τ := chartAt (Fin p → ℝ) b₀ with hτ
  set h₀ : ManifoldHalfSpace (p + 1) := halfPointCons 0 le_rfl (τ b₀) with hh
  set k : ManifoldHalfSpace (p + 1) → D.B × EuclideanHalfSpace 1 := fun z =>
    (τ.symm (Fin.tail z.1), HomotopySphere.halfLine (z.1 0) (halfSpace_nonneg z)) with hk
  have t0 : Fin.tail h₀.1 = τ b₀ := Fin.tail_cons (α := fun _ => ℝ) _ _
  have k0 : k h₀ = (b₀, HomotopySphere.halfLine 0 le_rfl) := by
    refine Prod.ext ?_ rfl
    change τ.symm (Fin.tail h₀.1) = b₀
    rw [t0]
    exact τ.left_inv (mem_chart_source _ b₀)
  have kd := D.isLocalDiffeomorphAt_boundaryChart b₀ (h₀ := h₀)
    (t0.symm ▸ mem_chart_target _ b₀)
  have μd : IsLocalDiffeomorphAt (manifoldModel (p + 1)) (manifoldModel (p + 1)) ∞
      (fun z => D.κ' (k z)) h₀ := by
    refine IsLocalDiffeomorphAt.comp (K := manifoldModel (p + 1)) (P := D.V') kd ?_
    change IsLocalDiffeomorphAt _ _ ∞ D.κ' (k h₀)
    rw [k0]
    exact D.κ'_local _ (by
      change (0 : ℝ) < 1 / 2
      norm_num)
  have μv : D.κ' (k h₀) = D.κ' (b₀, HomotopySphere.halfLine 0 le_rfl) := by rw [k0]
  have sw : cornerPt h₀ (HomotopySphere.halfLine 0 le_rfl) = D.cornerZero b₀ := rfl
  have Λd : IsLocalDiffeomorphAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞
      (fun h : CornerModel p => (D.cornerMap b₀ true h : D.Q.carrier))
      (cornerPt h₀ (HomotopySphere.halfLine 0 le_rfl)) := by
    rw [sw]
    exact D.isLocalDiffeomorphAt_cornerMap_new hj (D.cornerZero_mem b₀)
  have res := isImmersionAt_of_parametrization (F := EuclideanSpace ℝ (Fin 1))
    (I := manifoldModel (p + 1)) (J := cobordismModel (p + 1))
    (f := fun w => (D.β (D.ju (D.upperShrink w)) : D.Q.carrier)) (μ := fun z => D.κ' (k z))
    (h₀ := h₀) (Λ := fun h : CornerModel p => (D.cornerMap b₀ true h : D.Q.carrier))
    (g := fun h => cornerPt h (HomotopySphere.halfLine 0 le_rfl))
    (ContinuousLinearEquiv.refl ℝ _) cont.continuousAt μd Λd
    (continuous_id.prodMk continuous_const) (by
      have near : ∀ᶠ z in 𝓝 h₀, z.1 0 < 1 / 8 := by
        have c : Tendsto (fun z : ManifoldHalfSpace (p + 1) => z.1 0) (𝓝 h₀) (𝓝 0) :=
          (contMDiff_firstOfHalfSpace p).continuous.continuousAt
        exact c.eventually (Iio_mem_nhds (by norm_num))
      filter_upwards [near] with z hz
      refine ⟨rfl, ?_⟩
      have small : z.1 0 < 1 / 2 := hz.trans (by norm_num)
      have s4 : shrinkProfile (z.1 0) < 1 / 4 :=
        shrinkProfile_lt (halfSpace_nonneg z) (hz.trans (by norm_num : (1 / 8 : ℝ) < 1 / 4))
          (by norm_num)
      have E : D.upperShrink (D.κ' (k z)) = D.κ' ((k z).1, HomotopySphere.halfLine
          (shrinkProfile (z.1 0))
          (isShrinkProfile_shrinkProfile.nonneg _ (halfSpace_nonneg z))) :=
        shrinkMap_collar D.κ'_inj _ small
      have L : D.ju (D.upperShrink (D.κ' (k z))) =
          D.Φ ((k z).1, shrinkProfile (z.1 0)) := by
        rw [E]
        exact D.ju_κ _ _ s4
      change D.β (D.ju (D.upperShrink (D.κ' (k z)))) =
        D.cornerMap b₀ true (cornerPt z (HomotopySphere.halfLine 0 le_rfl))
      have d : halfValue (HomotopySphere.halfLine
          (2 * (cornerPt z (HomotopySphere.halfLine 0 le_rfl)).1.1 0 *
            halfValue (cornerPt z (HomotopySphere.halfLine 0 le_rfl)).2)
          (cornerDepth_nonneg _)) = 0 := by
        change 2 * z.1 0 * (0 : ℝ) = 0
        ring
      rw [L, cornerMap, D.collar_of_halfValue d]
      refine congrArg (fun x => D.β (D.Φ x)) (Prod.ext rfl ?_)
      change shrinkProfile (z.1 0) = 1 / 32 + (z.1 0) ^ 2 - (0 : ℝ) ^ 2
      rw [shrinkProfile_of_le hz.le]
      ring)
  rwa [μv] at res

include hj in
theorem isImmersionAt_side (x : D.B × unitInterval) :
    Manifold.IsImmersionAtOfComplement (EuclideanSpace ℝ (Fin 1)) ((closedModel p).prod (𝓡∂ 1))
      (cobordismModel (p + 1)) ∞
      (fun y => (D.β (D.Φ (y.1, sideProfile y.2)) : D.Q.carrier)) x := by
  obtain ⟨b₀, t₀⟩ := x
  have band : ∀ t : unitInterval, |sideProfile t| < 1 / 2 := fun t => by
    have h := sideProfile_mem t.2
    rw [abs_lt]
    constructor <;> linarith [h.1, h.2]
  have cont : Continuous fun y : D.B × unitInterval =>
      (D.β (D.Φ (y.1, sideProfile y.2)) : D.Q.carrier) :=
    D.β.isSmoothEmbedding.isEmbedding.continuous.comp (D.continuousOn_Φ.comp_continuous
      (continuous_fst.prodMk (contDiff_sideProfile.continuous.comp
        (continuous_subtype_val.comp continuous_snd))) fun y => band y.2)
  set τ := chartAt (Fin p → ℝ) b₀ with hτ
  set v₀ := τ b₀ with hv
  have τv : τ.symm v₀ = b₀ := τ.left_inv (mem_chart_source _ b₀)
  have μ₁ : IsLocalDiffeomorphAt (closedModel p) (closedModel p) ∞ τ.symm v₀ := by
    have a : ContMDiffOn (closedModel p) (closedModel p) ∞ τ τ.source := contMDiffOn_chart
    have b : ContMDiffOn (closedModel p) (closedModel p) ∞ τ.symm τ.target :=
      contMDiffOn_chart_symm
    have m : v₀ ∈ τ.target := mem_chart_target _ b₀
    refine isLocalDiffeomorphAt_of_germ (g := τ) ?_ ?_ ?_ ?_
    · filter_upwards [τ.open_target.mem_nhds m] with y hy
      exact b.contMDiffAt (τ.open_target.mem_nhds hy)
    · filter_upwards [τ.open_source.mem_nhds (τ.map_target m)] with y hy
      exact a.contMDiffAt (τ.open_source.mem_nhds hy)
    · filter_upwards [τ.open_target.mem_nhds m] with y hy
      exact τ.right_inv hy
    · filter_upwards [τ.open_source.mem_nhds (τ.map_target m)] with y hy
      exact τ.left_inv hy
  have param : ∀ (ι : EuclideanHalfSpace 1 → unitInterval) (a₀ : EuclideanHalfSpace 1),
      IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ ι a₀ →
      IsLocalDiffeomorphAt ((closedModel p).prod (𝓡∂ 1)) ((closedModel p).prod (𝓡∂ 1)) ∞
        (fun h : ModelProd (Fin p → ℝ) (EuclideanHalfSpace 1) => (τ.symm h.1, ι h.2))
        (v₀, a₀) := fun ι a₀ hι => by
    have h := Normal.isLocalDiffeomorphAt_prodMap μ₁ hι
    rw [chartedSpaceSelf_prod] at h
    exact h
  have gcont : ∀ (a b : ModelProd (Fin p → ℝ) (EuclideanHalfSpace 1) → ℝ) (ha : ∀ h, 0 ≤ a h)
      (hb : ∀ h, 0 ≤ b h), Continuous a → Continuous b →
      Continuous fun h : ModelProd (Fin p → ℝ) (EuclideanHalfSpace 1) =>
        cornerPt (halfPointCons (a h) (ha h) h.1) (HomotopySphere.halfLine (b h) (hb h)) := by
    intro a b ha hb ca cb
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact Continuous.finCons (A := fun _ => ℝ) ca continuous_fst
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ => cb)
  have hc : Continuous fun h : ModelProd (Fin p → ℝ) (EuclideanHalfSpace 1) => halfValue h.2 :=
    continuous_halfValue.comp continuous_snd
  set c : ℝ := (Real.sqrt 32)⁻¹ with hcdef
  have c0 : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num))
  have cnn : 0 ≤ c := inv_nonneg.2 (Real.sqrt_nonneg _)
  have c2 : ∀ t : ℝ, (c * t) ^ 2 = t ^ 2 / 32 := fun t => by
    rw [mul_pow, hcdef, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  have half : ∀ t : unitInterval, (t : ℝ) < 1 →
      IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞
        (fun h => projIcc (0 : ℝ) 1 zero_le_one (halfValue h))
        (HomotopySphere.halfLine t t.2.1) := fun t ht => isLocalDiffeomorphAt_halfInterval ht
  have val : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = s :=
    fun s hs => congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
  rcases eq_or_lt_of_le t₀.2.1 with z | z
  · have t0 : t₀ = 0 := Subtype.ext z.symm
    subst t0
    set a₀ : EuclideanHalfSpace 1 := HomotopySphere.halfLine 0 le_rfl with ha₀
    have ι := half 0 (by
      change (0 : ℝ) < 1
      exact one_pos)
    have μd := param _ a₀ ι
    have μv : (τ.symm v₀, projIcc (0 : ℝ) 1 zero_le_one (halfValue a₀)) = (b₀, (0 : unitInterval)) :=
      Prod.ext τv (projIcc_left zero_le_one)
    set g : ModelProd (Fin p → ℝ) (EuclideanHalfSpace 1) → CornerModel p := fun h =>
      cornerPt (halfPointCons (c * halfValue h.2) (mul_nonneg cnn (halfValue_nonneg _)) h.1)
        (HomotopySphere.halfLine 0 le_rfl) with hg
    have g0 : g (v₀, a₀) = D.cornerZero b₀ := by
      refine Prod.ext (Subtype.ext ?_) rfl
      change Fin.cons (α := fun _ => ℝ) (c * 0) v₀ = Fin.cons (α := fun _ => ℝ) 0 v₀
      rw [mul_zero]
    have Λd : IsLocalDiffeomorphAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞
        (fun u : CornerModel p => (D.cornerMap b₀ false u : D.Q.carrier)) (g (v₀, a₀)) := by
      rw [g0]
      exact D.isLocalDiffeomorphAt_cornerMap_new hj (D.cornerZero_mem b₀)
    have res := isImmersionAt_of_parametrization (F := EuclideanSpace ℝ (Fin 1))
      (I := (closedModel p).prod (𝓡∂ 1)) (J := cobordismModel (p + 1))
      (f := fun y : D.B × unitInterval =>
        (D.β (D.Φ (y.1, sideProfile y.2)) : D.Q.carrier))
      (μ := fun h : ModelProd (Fin p → ℝ) (EuclideanHalfSpace 1) =>
        (τ.symm h.1, projIcc (0 : ℝ) 1 zero_le_one (halfValue h.2)))
      (h₀ := (v₀, a₀)) (Λ := fun u : CornerModel p => (D.cornerMap b₀ false u : D.Q.carrier))
      (g := g) (tripleEquivA p c c0) cont.continuousAt μd Λd
      (gcont _ (fun _ => 0) _ (fun _ => le_rfl) (continuous_const.mul hc) continuous_const) (by
        have near : ∀ᶠ h : ModelProd (Fin p → ℝ) (EuclideanHalfSpace 1) in 𝓝 (v₀, a₀),
            halfValue h.2 < 3 / 8 :=
          hc.continuousAt.eventually (Iio_mem_nhds (by
            change (0 : ℝ) < 3 / 8
            norm_num))
        filter_upwards [near] with h hh
        refine ⟨rfl, ?_⟩
        have d : halfValue (HomotopySphere.halfLine
            (2 * (g h).1.1 0 * halfValue (g h).2) (cornerDepth_nonneg _)) = 0 := by
          change 2 * (c * halfValue h.2) * (0 : ℝ) = 0
          ring
        rw [cornerMap, D.collar_of_halfValue d]
        refine congrArg (fun x => D.β (D.Φ x)) (Prod.ext ?_ ?_)
        · change τ.symm h.1 = τ.symm (Fin.tail (Fin.cons (α := fun _ => ℝ)
            (c * halfValue h.2) h.1))
          rw [Fin.tail_cons]
        · change sideProfile (projIcc (0 : ℝ) 1 zero_le_one (halfValue h.2)) =
            -(1 / 32) + (c * halfValue h.2) ^ 2 - (0 : ℝ) ^ 2
          rw [val _ ⟨halfValue_nonneg _, hh.le.trans (by norm_num)⟩, sideProfile_of_le hh.le, c2]
          ring)
    change Manifold.IsImmersionAtOfComplement _ _ _ _ _
      (τ.symm v₀, projIcc (0 : ℝ) 1 zero_le_one (halfValue a₀)) at res
    rwa [μv] at res
  rcases eq_or_lt_of_le t₀.2.2 with o | o
  · have t1 : t₀ = 1 := Subtype.ext o
    subst t1
    set a₀ : EuclideanHalfSpace 1 := HomotopySphere.halfLine 0 le_rfl with ha₀
    set ι : EuclideanHalfSpace 1 → unitInterval := fun h =>
      projIcc (0 : ℝ) 1 zero_le_one (1 - halfValue h) with hι
    have ιd : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ ι a₀ := by
      have o₁ : IsOpen {h : EuclideanHalfSpace 1 | halfValue h < 1} :=
        isOpen_lt continuous_halfValue continuous_const
      have o₂ : IsOpen {s : unitInterval | 0 < (s : ℝ)} :=
        isOpen_lt continuous_const continuous_subtype_val
      have i1 : ι a₀ = 1 := by
        change projIcc (0 : ℝ) 1 zero_le_one (1 - 0) = 1
        rw [sub_zero]
        exact projIcc_right zero_le_one
      have fs : ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞ ι {h | halfValue h < 1} := by
        refine contMDiffOn_projIcc.comp
          ((contMDiff_const.sub contMDiff_halfValue).contMDiffOn) fun h hh => ?_
        exact ⟨sub_nonneg.2 (le_of_lt hh), sub_le_self _ (halfValue_nonneg h)⟩
      have gs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ fun s : unitInterval =>
          HomotopySphere.halfLine (1 - (s : ℝ)) (sub_nonneg.2 s.2.2) := fun s =>
        contMDiffAt_halfLine_comp (fun s : unitInterval => sub_nonneg.2 s.2.2)
          (contMDiffAt_const.sub contMDiff_subtypeVal_Icc.contMDiffAt)
      have a0m : a₀ ∈ {h : EuclideanHalfSpace 1 | halfValue h < 1} := by
        change (0 : ℝ) < 1
        exact one_pos
      have i1m : ι a₀ ∈ {s : unitInterval | 0 < (s : ℝ)} := by
        rw [i1]
        change (0 : ℝ) < 1
        exact one_pos
      refine isLocalDiffeomorphAt_of_germ
        (g := fun s : unitInterval => HomotopySphere.halfLine (1 - (s : ℝ)) (sub_nonneg.2 s.2.2))
        ?_ (Eventually.of_forall fun s => gs s) ?_ ?_
      · filter_upwards [o₁.mem_nhds a0m] with h hh
        exact fs.contMDiffAt (o₁.mem_nhds hh)
      · filter_upwards [o₁.mem_nhds a0m] with h hh
        have e : (ι h : ℝ) = 1 - halfValue h :=
          val _ ⟨sub_nonneg.2 (le_of_lt hh), sub_le_self _ (halfValue_nonneg h)⟩
        refine Eq.trans ?_ (halfLine_halfValue h)
        congr 1
        rw [e, sub_sub_cancel]
      · filter_upwards [o₂.mem_nhds i1m] with s _
        refine Subtype.ext ?_
        have m : (1 - (1 - (s : ℝ))) ∈ Icc (0 : ℝ) 1 := by
          rw [sub_sub_cancel]
          exact s.2
        exact (val _ m).trans (sub_sub_cancel _ _)
    have μd := param ι a₀ ιd
    have μv : (τ.symm v₀, ι a₀) = (b₀, (1 : unitInterval)) := by
      refine Prod.ext τv ?_
      change projIcc (0 : ℝ) 1 zero_le_one (1 - 0) = 1
      rw [sub_zero]
      exact projIcc_right zero_le_one
    set g : ModelProd (Fin p → ℝ) (EuclideanHalfSpace 1) → CornerModel p := fun h =>
      cornerPt (halfPointCons 0 le_rfl h.1)
        (HomotopySphere.halfLine (c * halfValue h.2) (mul_nonneg cnn (halfValue_nonneg _)))
      with hg
    have g0 : g (v₀, a₀) = D.cornerZero b₀ := by
      refine Prod.ext rfl (Subtype.ext (PiLp.ext fun i => ?_))
      change c * 0 = 0
      rw [mul_zero]
    have Λd : IsLocalDiffeomorphAt (cobordismModel (p + 1)) (cobordismModel (p + 1)) ∞
        (fun u : CornerModel p => (D.cornerMap b₀ true u : D.Q.carrier)) (g (v₀, a₀)) := by
      rw [g0]
      exact D.isLocalDiffeomorphAt_cornerMap_new hj (D.cornerZero_mem b₀)
    have res := isImmersionAt_of_parametrization (F := EuclideanSpace ℝ (Fin 1))
      (I := (closedModel p).prod (𝓡∂ 1)) (J := cobordismModel (p + 1))
      (f := fun y : D.B × unitInterval =>
        (D.β (D.Φ (y.1, sideProfile y.2)) : D.Q.carrier))
      (μ := fun h : ModelProd (Fin p → ℝ) (EuclideanHalfSpace 1) => (τ.symm h.1, ι h.2))
      (h₀ := (v₀, a₀)) (Λ := fun u : CornerModel p => (D.cornerMap b₀ true u : D.Q.carrier))
      (g := g) (tripleEquivB p c c0) cont.continuousAt μd Λd
      (gcont (fun _ => 0) _ (fun _ => le_rfl) _ continuous_const (continuous_const.mul hc)) (by
        have near : ∀ᶠ h : ModelProd (Fin p → ℝ) (EuclideanHalfSpace 1) in 𝓝 (v₀, a₀),
            halfValue h.2 < 3 / 8 :=
          hc.continuousAt.eventually (Iio_mem_nhds (by
            change (0 : ℝ) < 3 / 8
            norm_num))
        filter_upwards [near] with h hh
        refine ⟨?_, ?_⟩
        · refine Prod.ext rfl (PiLp.ext fun i => ?_)
          rw [Subsingleton.elim i 0]
          rfl
        have d : halfValue (HomotopySphere.halfLine
            (2 * (g h).1.1 0 * halfValue (g h).2) (cornerDepth_nonneg _)) = 0 := by
          change 2 * (0 : ℝ) * (c * halfValue h.2) = 0
          ring
        rw [cornerMap, D.collar_of_halfValue d]
        refine congrArg (fun x => D.β (D.Φ x)) (Prod.ext ?_ ?_)
        · change τ.symm h.1 = τ.symm (Fin.tail (Fin.cons (α := fun _ => ℝ) 0 h.1))
          rw [Fin.tail_cons]
        · have e : (ι h.2 : ℝ) = 1 - halfValue h.2 :=
            val _ ⟨sub_nonneg.2 (hh.le.trans (by norm_num)),
              sub_le_self _ (halfValue_nonneg _)⟩
          change sideProfile (ι h.2) = 1 / 32 + (0 : ℝ) ^ 2 - (c * halfValue h.2) ^ 2
          rw [e, sideProfile_of_ge (by linarith), sub_sub_cancel, c2]
          ring)
    change Manifold.IsImmersionAtOfComplement _ _ _ _ _ (τ.symm v₀, ι a₀) at res
    rwa [μv] at res
  set a₀ : EuclideanHalfSpace 1 := HomotopySphere.halfLine t₀ t₀.2.1 with ha₀
  have ι := half t₀ o
  have μd := param _ a₀ ι
  have μv : (τ.symm v₀, projIcc (0 : ℝ) 1 zero_le_one (halfValue a₀)) = (b₀, t₀) :=
    Prod.ext τv (projIcc_val zero_le_one t₀)
  set w₀ : ManifoldHalfSpace (p + 1) := halfPointCons t₀ t₀.2.1 v₀ with hw
  have tw : (Fin.tail w₀.1 : Fin p → ℝ) = v₀ := Fin.tail_cons (α := fun _ => ℝ) _ _
  set k : ManifoldHalfSpace (p + 1) → D.B × ℝ := fun w =>
    (τ.symm (Fin.tail w.1), sideProfile (w.1 0)) with hk
  have k0 : k w₀ = (b₀, sideProfile t₀) := by
    refine Prod.ext ?_ rfl
    change τ.symm (Fin.tail w₀.1) = b₀
    rw [tw]
    exact τv
  have kd := D.isLocalDiffeomorphAt_sideChart b₀ (w₀ := w₀) (tw.symm ▸ mem_chart_target _ b₀) z o
  have Φd : IsLocalDiffeomorphAt (manifoldModel (p + 1)) (closedModel (p + 1)) ∞
      (fun w => D.Φ (k w)) w₀ := by
    refine IsLocalDiffeomorphAt.comp (K := closedModel (p + 1)) (P := D.B₁) kd ?_
    change IsLocalDiffeomorphAt _ _ ∞ D.Φ (k w₀)
    rw [k0]
    exact D.Φ_local _ (band t₀)
  have a := isLocalDiffeomorphAt_cornerProd Φd (HomotopySphere.halfLine 0 le_rfl)
  have b := IsLocalDiffeomorphAt.comp (K := manifoldModel (p + 2)) (P := D.Q) a
    (D.isLocalDiffeomorph_collar _)
  have off : D.β (D.Φ (b₀, sideProfile t₀)) ∉ D.cornerSet := by
    rintro ⟨u, ⟨⟨b', σ⟩, hx, rfl⟩, e⟩
    have e' := D.β.isSmoothEmbedding.isEmbedding.injective e
    have hσ : |σ| < 1 / 2 := by
      rcases hx.2 with g | g
      · change σ = -(1 / 32) at g
        rw [g, abs_neg, abs_of_pos] <;> norm_num
      · rw [mem_singleton_iff] at g
        change σ = 1 / 32 at g
        rw [g, abs_of_pos] <;> norm_num
    have s : σ = sideProfile t₀ := congrArg Prod.snd (D.Φ_inj hσ (band t₀) e')
    have lo : sideProfile 0 < sideProfile t₀ :=
      strictMonoOn_sideProfile ⟨le_rfl, zero_le_one⟩ t₀.2 z
    have hi : sideProfile t₀ < sideProfile 1 :=
      strictMonoOn_sideProfile t₀.2 ⟨zero_le_one, le_rfl⟩ o
    rw [sideProfile_zero] at lo
    rw [sideProfile_one] at hi
    rcases hx.2 with g | g
    · change σ = -(1 / 32) at g
      linarith
    · rw [mem_singleton_iff] at g
      change σ = 1 / 32 at g
      linarith
  have at0 : D.collar (D.Φ (k w₀), HomotopySphere.halfLine 0 le_rfl) =
      D.β (D.Φ (b₀, sideProfile t₀)) := by rw [D.collar_zero, k0]
  have Λd := IsLocalDiffeomorphAt.comp (K := cobordismModel (p + 1)) (P := D.Q.carrier) b
    (D.isLocalDiffeomorphAt_old_new hj (by
      change D.collar (D.Φ (k w₀), HomotopySphere.halfLine 0 le_rfl) ∉ D.cornerSet
      rw [at0]
      exact off))
  set g : ModelProd (Fin p → ℝ) (EuclideanHalfSpace 1) → CornerModel p := fun h =>
    cornerPt (halfPointCons (halfValue h.2) (halfValue_nonneg _) h.1)
      (HomotopySphere.halfLine 0 le_rfl) with hg
  have res := isImmersionAt_of_parametrization (F := EuclideanSpace ℝ (Fin 1))
    (I := (closedModel p).prod (𝓡∂ 1)) (J := cobordismModel (p + 1))
    (f := fun y : D.B × unitInterval => (D.β (D.Φ (y.1, sideProfile y.2)) : D.Q.carrier))
    (μ := fun h : ModelProd (Fin p → ℝ) (EuclideanHalfSpace 1) =>
      (τ.symm h.1, projIcc (0 : ℝ) 1 zero_le_one (halfValue h.2)))
    (h₀ := (v₀, a₀))
    (Λ := fun u : CornerModel p => (D.collar (D.Φ (k u.1), u.2) : D.Q.carrier))
    (g := g) (tripleEquivA p 1 one_ne_zero) cont.continuousAt μd Λd
    (gcont _ (fun _ => 0) _ (fun _ => le_rfl) hc continuous_const) (by
      have near : ∀ᶠ h : ModelProd (Fin p → ℝ) (EuclideanHalfSpace 1) in 𝓝 (v₀, a₀),
          halfValue h.2 < 1 :=
        hc.continuousAt.eventually (Iio_mem_nhds o)
      filter_upwards [near] with h hh
      refine ⟨?_, ?_⟩
      · refine Prod.ext ?_ rfl
        change Fin.cons (α := fun _ => ℝ) (halfValue h.2) h.1 = Fin.cons (α := fun _ => ℝ) (1 * halfValue h.2) h.1
        rw [one_mul]
      change D.β (D.Φ (τ.symm h.1, sideProfile (projIcc (0 : ℝ) 1 zero_le_one (halfValue h.2)))) =
        D.collar (D.Φ (τ.symm (Fin.tail (Fin.cons (α := fun _ => ℝ) (halfValue h.2) h.1)),
          sideProfile (halfValue h.2)), HomotopySphere.halfLine 0 le_rfl)
      rw [D.collar_zero, Fin.tail_cons, val _ ⟨halfValue_nonneg _, hh.le⟩])
  change Manifold.IsImmersionAtOfComplement _ _ _ _ _
    (τ.symm v₀, projIcc (0 : ℝ) 1 zero_le_one (halfValue a₀)) at res
  rwa [μv] at res

end Immersion

theorem exists_relativeCobordism :
    ∃ (rc : RelativeCobordism D.V D.V' D.B) (ψ : D.Q ≃ₜ rc.total) (E : C(D.V, D.V))
      (E' : C(D.V', D.V')),
      (ContinuousMap.id D.V).Homotopic E ∧ (ContinuousMap.id D.V').Homotopic E' ∧
      (∀ v, rc.lower v = ψ (D.β (D.jl (E v)))) ∧
      (∀ v, rc.upper v = ψ (D.β (D.ju (E' v)))) ∧
      (∀ b t, rc.side (b, t) = ψ (D.β (D.Φ (b, sideProfile t)))) ∧
      (∀ b, rc.boundary₀ b = D.κ (b, HomotopySphere.halfLine 0 le_rfl)) ∧
      (∀ b, rc.boundary₁ b = D.κ' (b, HomotopySphere.halfLine 0 le_rfl)) ∧
      E = shrinkMap D.κ shrinkProfile isShrinkProfile_shrinkProfile ∘ id ∧
      E' = shrinkMap D.κ' shrinkProfile isShrinkProfile_shrinkProfile ∘ id := by
  obtain ⟨cs, sm, hj⟩ := D.exists_cornerManifold
  let Tot : CompactManifold.{0} (cobordismModel (p + 1)) := { carrier := D.Q.carrier }
  let lower : D.V → Tot := fun v => D.β (D.jl (D.lowerShrink v))
  let upper : D.V' → Tot := fun v => D.β (D.ju (D.upperShrink v))
  let side : D.B × unitInterval → Tot := fun x => D.β (D.Φ (x.1, sideProfile x.2))
  have βc : Continuous D.β := D.β.isSmoothEmbedding.isEmbedding.continuous
  have βi : Injective D.β := D.β.isSmoothEmbedding.isEmbedding.injective
  have band : ∀ t : unitInterval, |sideProfile t| < 1 / 2 := fun t => by
    have h := sideProfile_mem t.2
    rw [abs_lt]
    constructor <;> linarith [h.1, h.2]
  have lc : Continuous lower :=
    βc.comp (D.jl_continuous.comp D.contMDiff_lowerShrink.continuous)
  have uc : Continuous upper :=
    βc.comp (D.ju_continuous.comp D.contMDiff_upperShrink.continuous)
  have sc : Continuous side := by
    refine βc.comp (D.continuousOn_Φ.comp_continuous (continuous_fst.prodMk
      (contDiff_sideProfile.continuous.comp (continuous_subtype_val.comp continuous_snd)))
      fun x => band x.2)
  have li : Injective lower := fun a b h =>
    injective_shrinkMap D.κ_inj (D.jl_inj (βi h))
  have ui : Injective upper := fun a b h =>
    injective_shrinkMap D.κ'_inj (D.ju_inj (βi h))
  have si : Injective side := fun x y h => by
    have e := D.Φ_inj (band x.2) (band y.2) (βi h)
    refine Prod.ext (congrArg Prod.fst e :) (Subtype.ext ?_)
    exact strictMonoOn_sideProfile.injOn x.2.2 y.2.2 (congrArg Prod.snd e)
  have zero_small : ((0 : unitInterval) : ℝ) = 0 := rfl
  have one_small : ((1 : unitInterval) : ℝ) = 1 := rfl
  have side_zero : ∀ b, side (b, 0) = lower (D.κ (b, HomotopySphere.halfLine 0 le_rfl)) := by
    intro b
    change D.β (D.Φ (b, sideProfile 0)) = D.β (D.jl (D.lowerShrink _))
    rw [D.lowerShrink_zero, D.jl_collar_small, sideProfile_zero]
  have side_one : ∀ b, side (b, 1) = upper (D.κ' (b, HomotopySphere.halfLine 0 le_rfl)) := by
    intro b
    change D.β (D.Φ (b, sideProfile 1)) = D.β (D.ju (D.upperShrink _))
    rw [D.upperShrink_zero, D.ju_collar_small, sideProfile_one]
  have neg_case : ∀ (b : D.B) (s : ℝ), s ≤ 0 → -(1 / 32) ≤ s → ∀ h : 0 ≤ -s,
      D.Φ (b, s) = D.jl (D.κ (b, HomotopySphere.halfLine (-s) h)) := by
    intro b s h₁ h₂ h
    rw [D.jl_κ b _ (show -s < 1 / 4 by linarith)]
    change D.Φ (b, s) = D.Φ (b, - -s)
    rw [neg_neg]
  have pos_case : ∀ (b : D.B) (s : ℝ) (h : 0 ≤ s), s ≤ 1 / 32 →
      D.Φ (b, s) = D.ju (D.κ' (b, HomotopySphere.halfLine s h)) := by
    intro b s h h₂
    rw [D.ju_κ b _ (show s < 1 / 4 by linarith)]
    rfl
  have mem_lower : ∀ x : D.B × unitInterval, side x ∈ range lower → x.2 = 0 := by
    rintro ⟨b, t⟩ ⟨v, hv⟩
    have e : D.jl (D.lowerShrink v) = D.Φ (b, sideProfile t) := βi hv
    have m := sideProfile_mem t.2
    rcases le_or_gt (sideProfile t) 0 with h | h
    · rw [neg_case b _ h m.1 (neg_nonneg.2 h)] at e
      have e' := D.jl_inj e
      have big : ¬-(sideProfile t) < 1 / 32 := fun c =>
        shrinkMap_notMem D.κ_inj v
          (x := (b, HomotopySphere.halfLine (-(sideProfile t)) (neg_nonneg.2 h))) c e'
      have z : sideProfile t = sideProfile 0 := by
        rw [sideProfile_zero]
        exact le_antisymm (by linarith [not_lt.1 big]) m.1
      exact Subtype.ext (strictMonoOn_sideProfile.injOn t.2 ⟨le_rfl, zero_le_one⟩ z)
    · rw [pos_case b _ h.le m.2] at e
      obtain ⟨b', h', -⟩ := D.meet _ _ e
      exact (D.notMem_boundary_lowerShrink v (h' ▸ D.κ_boundary ▸ mem_range_self b')).elim
  have mem_upper : ∀ x : D.B × unitInterval, side x ∈ range upper → x.2 = 1 := by
    rintro ⟨b, t⟩ ⟨v, hv⟩
    have e : D.ju (D.upperShrink v) = D.Φ (b, sideProfile t) := βi hv
    have m := sideProfile_mem t.2
    rcases le_or_gt 0 (sideProfile t) with h | h
    · rw [pos_case b _ h m.2] at e
      have e' := D.ju_inj e
      have big : ¬sideProfile t < 1 / 32 := fun c =>
        shrinkMap_notMem D.κ'_inj v
          (x := (b, HomotopySphere.halfLine (sideProfile t) h)) c e'
      have z : sideProfile t = sideProfile 1 := by
        rw [sideProfile_one]
        exact le_antisymm m.2 (not_lt.1 big)
      exact Subtype.ext (strictMonoOn_sideProfile.injOn t.2 ⟨zero_le_one, le_rfl⟩ z)
    · rw [neg_case b _ h.le m.1 (neg_nonneg.2 h.le)] at e
      obtain ⟨b', -, h'⟩ := D.meet _ _ e.symm
      exact (D.notMem_boundary_upperShrink v (h' ▸ D.κ'_boundary ▸ mem_range_self b')).elim
  have disj : Disjoint (range lower) (range upper) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩ ⟨v', hv⟩
    have e : D.ju (D.upperShrink v') = D.jl (D.lowerShrink v) := βi hv
    obtain ⟨b', h', -⟩ := D.meet _ _ e.symm
    exact D.notMem_boundary_lowerShrink v (h' ▸ D.κ_boundary ▸ mem_range_self b')
  have bdry : (cobordismModel (p + 1)).boundary Tot = range lower ∪ range side ∪ range upper := by
    have h : (cobordismModel (p + 1)).boundary Tot = range D.β := D.boundary_new hj
    rw [h]
    apply Subset.antisymm
    swap
    · rintro _ ((⟨v, rfl⟩ | ⟨x, rfl⟩) | ⟨v, rfl⟩) <;> exact mem_range_self _
    rintro _ ⟨z, rfl⟩
    have ivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      contDiff_sideProfile.continuous.continuousOn
    rw [sideProfile_zero, sideProfile_one] at ivt
    have onSide : ∀ (b : D.B) (s : ℝ), s ∈ Icc (-(1 / 32) : ℝ) (1 / 32) →
        D.β (D.Φ (b, s)) ∈ range side := fun b s hs => by
      obtain ⟨t, ht, et⟩ := ivt hs
      exact ⟨(b, ⟨t, ht⟩), congrArg (fun u => D.β (D.Φ (b, u))) et⟩
    rcases D.cover z with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · by_cases hv : ∀ x : D.B × EuclideanHalfSpace 1, halfValue x.2 < 1 / 32 → D.κ x ≠ v
      · obtain ⟨u, hu⟩ := exists_shrinkMap_eq D.κ_inj hv
        exact Or.inl (Or.inl ⟨u, congrArg (fun v => D.β (D.jl v)) hu⟩)
      push Not at hv
      obtain ⟨x, hx, rfl⟩ := hv
      refine Or.inl (Or.inr ?_)
      have e : D.jl (D.κ x) = D.Φ (x.1, -(halfValue x.2)) :=
        D.jl_κ x.1 x.2 (show halfValue x.2 < 1 / 4 by linarith)
      rw [e]
      exact onSide _ _ ⟨by linarith, by linarith [halfValue_nonneg x.2]⟩
    · by_cases hv : ∀ x : D.B × EuclideanHalfSpace 1, halfValue x.2 < 1 / 32 → D.κ' x ≠ v
      · obtain ⟨u, hu⟩ := exists_shrinkMap_eq D.κ'_inj hv
        exact Or.inr ⟨u, congrArg (fun v => D.β (D.ju v)) hu⟩
      push Not at hv
      obtain ⟨x, hx, rfl⟩ := hv
      refine Or.inl (Or.inr ?_)
      have e : D.ju (D.κ' x) = D.Φ (x.1, halfValue x.2) :=
        D.ju_κ x.1 x.2 (show halfValue x.2 < 1 / 4 by linarith)
      rw [e]
      exact onSide _ _ ⟨by linarith [halfValue_nonneg x.2], hx.le⟩
  have corner : ∀ (b : D.B) (s : Bool), IsCorner (n := p + 1) (W := Tot)
      (D.β (D.Φ (b, offset s))) := by
    intro b s
    have h := Realization.isCorner_of_isLocalDiffeomorphAt (k := p) (W := CornerModel p) (W' := Tot)
      (D.isLocalDiffeomorphAt_cornerMap_new hj (D.cornerZero_mem b (p := p)) (s := s))
      (isCorner_cornerModel _ (D.cornerZero_first b) (D.cornerZero_second b))
    change IsCorner (n := p + 1) (W := Tot) (D.cornerMap b s (D.cornerZero b)) at h
    rwa [D.cornerMap_cornerZero] at h
  have le : Manifold.IsSmoothEmbedding (manifoldModel (p + 1)) (cobordismModel (p + 1)) ∞
      lower :=
    ⟨Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1))
      fun v => D.isImmersionAt_lower hj v, (lc.isClosedEmbedding li).isEmbedding⟩
  have ue : Manifold.IsSmoothEmbedding (manifoldModel (p + 1)) (cobordismModel (p + 1)) ∞
      upper :=
    ⟨Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1))
      fun v => D.isImmersionAt_upper hj v, (uc.isClosedEmbedding ui).isEmbedding⟩
  have se : Manifold.IsSmoothEmbedding ((closedModel p).prod (𝓡∂ 1)) (cobordismModel (p + 1)) ∞
      side :=
    ⟨Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1))
      fun x => D.isImmersionAt_side hj x, (sc.isClosedEmbedding si).isEmbedding⟩
  let rc : RelativeCobordism D.V D.V' D.B :=
    { boundary₀ := ⟨fun b => D.κ (b, HomotopySphere.halfLine 0 le_rfl), D.κ_embedding,
        D.κ_boundary⟩
      boundary₁ := ⟨fun b => D.κ' (b, HomotopySphere.halfLine 0 le_rfl), D.κ'_embedding,
        D.κ'_boundary⟩
      total := Tot
      lower := lower
      upper := upper
      side := side
      lower_isSmoothEmbedding := le
      upper_isSmoothEmbedding := ue
      side_isSmoothEmbedding := se
      disjoint_lower_upper := disj
      side_zero := side_zero
      side_one := side_one
      eq_zero_of_side_mem_lower := mem_lower
      eq_one_of_side_mem_upper := mem_upper
      boundary_total := bdry
      isCorner_side_zero := fun b => by
        have h := corner b false
        change IsCorner (n := p + 1) (W := Tot) (D.β (D.Φ (b, sideProfile 0)))
        rwa [sideProfile_zero]
      isCorner_side_one := fun b => by
        have h := corner b true
        change IsCorner (n := p + 1) (W := Tot) (D.β (D.Φ (b, sideProfile 1)))
        rwa [sideProfile_one] }
  refine ⟨rc, Homeomorph.refl D.Q.carrier, ⟨D.lowerShrink, D.contMDiff_lowerShrink.continuous⟩,
    ⟨D.upperShrink, D.contMDiff_upperShrink.continuous⟩,
    homotopic_shrinkMap D.κ_local D.κ_inj, homotopic_shrinkMap D.κ'_local D.κ'_inj,
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

end CornerData

end Novikov.WallSurgery.Tori
