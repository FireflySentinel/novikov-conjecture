module

public import Novikov.SmoothCobordism.LevelGroup.Basic
public import Novikov.SmoothCobordism.SphereSum.Main

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric unitInterval
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Slide Level LevelGroup

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  (ξ : f.GradientLikeField)

def flowPath (t : ℝ) (x : c.total) : Path x (flow ξ t x) where
  toFun s := flow ξ ((s : ℝ) * t) x
  continuous_toFun := (continuous_flow ξ).comp
    ((continuous_subtype_val.mul continuous_const).prodMk continuous_const)
  source' := by rw [Set.Icc.coe_zero, zero_mul, flow_zero]
  target' := by rw [Set.Icc.coe_one, one_mul]

theorem flowPath_trans_homotopic {x y : c.total} (Q : Path x y) (T : I → ℝ) (hT : Continuous T)
    {x' y' : c.total} (Q' : Path x' y') (hQ' : ∀ u, Q' u = flow ξ (T u) (Q u))
    (κ : Path x x') (hκ : ∀ s : I, κ s = flow ξ ((s : ℝ) * T 0) x)
    (μ : Path y y') (hμ : ∀ s : I, μ s = flow ξ ((s : ℝ) * T 1) y) :
    (κ.trans Q').Homotopic (Q.trans μ) := by
  refine SphereSum.homotopic_of_square (H := fun p => flow ξ ((p.1 : ℝ) * T p.2) (Q p.2))
    ((continuous_flow ξ).comp (((continuous_subtype_val.comp continuous_fst).mul
      (hT.comp continuous_snd)).prodMk (Q.continuous.comp continuous_snd))) κ Q' Q μ
    (fun s => ?_) (fun s => ?_) (fun s => ?_) fun s => ?_
  · change κ s = flow ξ ((s : ℝ) * T 0) (Q 0)
    rw [hκ, Q.source]
  · change Q' s = flow ξ (((1 : I) : ℝ) * T s) (Q s)
    rw [hQ', Set.Icc.coe_one, one_mul]
  · change Q s = flow ξ (((0 : I) : ℝ) * T s) (Q s)
    rw [Set.Icc.coe_zero, zero_mul, flow_zero]
  · change μ s = flow ξ ((s : ℝ) * T 1) (Q 1)
    rw [hμ, Q.target]

theorem levelPush_of_flow {a : ℝ} (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) {x : c.total} (hx : f x = a) (t : ℝ) :
    flow ξ t x ∈ levelDomain ξ a → levelPush ξ a (flow ξ t x) = x := by
  intro h
  have h' : f (flow ξ (-t) (flow ξ t x)) = a := by
    rw [flow_flow, neg_add_cancel, flow_zero, hx]
  have e : levelTime ξ a (flow ξ t x) = -t := levelTime_eq hreg h.1 h'
  change flow ξ (levelTime ξ a (flow ξ t x)) (flow ξ t x) = x
  rw [e, flow_flow, neg_add_cancel, flow_zero]

theorem levelTime_of_flow {a : ℝ} (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a)
    {x : c.total} (hx : f x = a) (t : ℝ) (h : flow ξ t x ∈ levelDomain ξ a) :
    levelTime ξ a (flow ξ t x) = -t := by
  have h' : f (flow ξ (-t) (flow ξ t x)) = a := by
    rw [flow_flow, neg_add_cancel, flow_zero, hx]
  exact levelTime_eq hreg h.1 h'

theorem continuous_levelTime_comp {a : ℝ} (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) {X : Type*}
    [TopologicalSpace X] {g : X → c.total} (hg : Continuous g) (h : ∀ u, g u ∈ levelDomain ξ a) :
    Continuous fun u => levelTime ξ a (g u) :=
  (continuousOn_levelTime hreg).comp_continuous hg h

theorem continuous_levelPush_comp {a : ℝ} (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) {X : Type*}
    [TopologicalSpace X] {g : X → c.total} (hg : Continuous g) (h : ∀ u, g u ∈ levelDomain ξ a) :
    Continuous fun u => levelPush ξ a (g u) :=
  (continuousOn_levelPush hreg).comp_continuous hg h

theorem levelPush_mem_levelSet {a : ℝ} {x : c.total} (h : x ∈ levelDomain ξ a)
    (hs : x ∉ range c.side) : levelPush ξ a x ∈ levelSet f a :=
  ⟨apply_levelPush h, fun h' => hs ((flow_mem_side_iff ξ _ x).1 h')⟩

theorem exists_path_push {a b : ℝ} (hbreg : ∀ p ∈ f.criticalPoints, f p ≠ b)
    (ha : a ∈ Ioo (0 : ℝ) 1) {z₀ z₁ : c.total} (h₀ : z₀ ∈ levelSet f b)
    (h₁ : z₁ ∈ levelSet f b) (P : Path z₀ z₁)
    (A : Set c.total) (hA : ∀ t x, flow ξ t x ∈ A ↔ x ∈ A)
    (main : ∀ P' : Path (levelPush ξ a z₀) (levelPush ξ a z₁),
      ∃ Q : Path (levelPush ξ a z₀) (levelPush ξ a z₁),
        (∀ u, Q u ∈ levelSet f a ∧ Q u ∈ levelDomain ξ b ∧ Q u ∈ A) ∧ Q.Homotopic P') :
    ∃ R : Path z₀ z₁, (∀ u, R u ∈ levelSet f b ∧ R u ∈ levelDomain ξ a ∧ R u ∈ A) ∧
      R.Homotopic P := by
  set x := levelPush ξ a z₀ with hx
  set y := levelPush ξ a z₁ with hy
  let κ : Path z₀ x := flowPath ξ (levelTime ξ a z₀) z₀
  let μ : Path z₁ y := flowPath ξ (levelTime ξ a z₁) z₁
  obtain ⟨Q, hQ, hQP⟩ := main (κ.symm.trans (P.trans μ))
  have hdom : ∀ u, Q u ∈ levelDomain ξ b := fun u => (hQ u).2.1
  have m₀ : flow ξ (levelTime ξ a z₀) z₀ ∈ levelDomain ξ b := by
    have h := hdom 0
    rwa [Q.source] at h
  have m₁ : flow ξ (levelTime ξ a z₁) z₁ ∈ levelDomain ξ b := by
    have h := hdom 1
    rwa [Q.target] at h
  have e₀ : levelPush ξ b x = z₀ := levelPush_of_flow ξ hbreg h₀.1 _ m₀
  have e₁ : levelPush ξ b y = z₁ := levelPush_of_flow ξ hbreg h₁.1 _ m₁
  let R : Path z₀ z₁ :=
    { toFun := fun u => levelPush ξ b (Q u)
      continuous_toFun := continuous_levelPush_comp ξ hbreg Q.continuous hdom
      source' := by rw [Q.source, e₀]
      target' := by rw [Q.target, e₁] }
  refine ⟨R, fun u => ⟨levelPush_mem_levelSet ξ (hdom u) (hQ u).1.2, ?_, (hA _ _).2 (hQ u).2.2⟩,
    ?_⟩
  · refine (flow_mem_levelDomain_iff ξ a _ (Q u)).2 ?_
    exact mem_levelDomain_of_mem_levelSet ξ ha (hQ u).1
  have t₀ : levelTime ξ b (Q 0) = -levelTime ξ a z₀ := by
    rw [Q.source]
    exact levelTime_of_flow ξ hbreg h₀.1 _ m₀
  have t₁ : levelTime ξ b (Q 1) = -levelTime ξ a z₁ := by
    rw [Q.target]
    exact levelTime_of_flow ξ hbreg h₁.1 _ m₁
  have back : ∀ (z : c.total) (s : I),
      flow ξ (((σ s : I) : ℝ) * levelTime ξ a z) z =
        flow ξ ((s : ℝ) * -levelTime ξ a z) (levelPush ξ a z) := by
    intro z s
    change _ = flow ξ _ (flow ξ (levelTime ξ a z) z)
    rw [flow_flow, unitInterval.coe_symm_eq]
    congr 1
    ring
  have key := flowPath_trans_homotopic ξ Q (fun u => levelTime ξ b (Q u))
    (continuous_levelTime_comp ξ hbreg Q.continuous hdom) R (fun _ => rfl) κ.symm
    (fun s => by rw [t₀]; exact back z₀ s) μ.symm (fun s => by rw [t₁]; exact back z₁ s)
  have k₁ := Path.Homotopic.Quotient.eq.mpr key
  have k₂ := Path.Homotopic.Quotient.eq.mpr hQP
  refine Path.Homotopic.Quotient.eq.mp ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at k₁ k₂
  rw [k₂] at k₁
  have k₃ := congrArg (fun p => (Path.Homotopic.Quotient.mk κ).trans p) k₁
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans] at k₃
  rw [k₃, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

theorem exists_path_slice {b : ℝ} {X : Set c.total}
    (hopen : ∀ p ∈ f.criticalPoints, f p ≠ b)
    {S : Set X} (hS : S = {z : X | (z : c.total) ∉ levelDomain ξ b})
    (hslice : ∀ z ∈ S, IsSliceAt S z) {x y : c.total} (hx : x ∈ X) (hy : y ∈ X)
    (dx : x ∈ levelDomain ξ b) (dy : y ∈ levelDomain ξ b) (p : Path (⟨x, hx⟩ : X) ⟨y, hy⟩) :
    ∃ q : Path (⟨x, hx⟩ : X) ⟨y, hy⟩, (∀ u, (q u : c.total) ∈ levelDomain ξ b) ∧
      q.Homotopic p := by
  have hclosed : IsClosed S := by
    rw [hS]
    exact ((isOpen_levelDomain hopen).preimage continuous_subtype_val).isClosed_compl
  obtain ⟨q, hq, hqp⟩ := exists_path_disjoint hclosed hslice p (by rw [hS]; exact not_not.2 dx)
    (by rw [hS]; exact not_not.2 dy)
  refine ⟨q, fun u => ?_, hqp⟩
  have h := hq u
  rw [hS] at h
  exact not_not.1 h

theorem exists_path_level {q s : ℕ} (hk : q + s + 4 = k) [PathConnectedSpace V]
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v)) {b l v h w : ℝ} (hb0 : 0 < b) (hbl : b < l) (hlv : l < v)
    (hvh : v < h) (hhw : h < w) (hw1 : w < 1)
    (hcrit : ∀ p ∈ f.criticalPoints, f p = l ∨ f p = h ∨ w < f p)
    (hlow : ∀ p ∈ f.criticalPoints, f p = l → p ∈ ξ.criticalOfIndex (q + 2))
    (hhigh : ∀ p ∈ f.criticalPoints, f p = h → p ∈ ξ.criticalOfIndex (q + 3))
    {x y : c.total} (hx : x ∈ levelSet f v) (hy : y ∈ levelSet f v)
    (bx : x ∈ levelDomain ξ b) (by' : y ∈ levelDomain ξ b)
    (wx : x ∈ levelDomain ξ w) (wy : y ∈ levelDomain ξ w) (P : Path x y) :
    ∃ Q : Path x y, (∀ u, Q u ∈ levelSet f v ∧ Q u ∈ levelDomain ξ b ∧ Q u ∈ levelDomain ξ w) ∧
      Q.Homotopic P := by
  have hbI : b ∈ Ioo (0 : ℝ) 1 := ⟨hb0, by linarith⟩
  have hvI : v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hbelow : ∀ p ∈ f.criticalPoints, b < f p := by
    intro p hp
    rcases hcrit p hp with e | e | e <;> linarith
  have hbreg : ∀ p ∈ f.criticalPoints, f p ≠ b := fun p hp => (hbelow p hp).ne'
  have hvreg : ∀ p ∈ f.criticalPoints, f p ≠ v := by
    intro p hp e
    rcases hcrit p hp with e' | e' | e' <;> linarith
  have hwreg : ∀ p ∈ f.criticalPoints, f p ≠ w := by
    intro p hp e
    rcases hcrit p hp with e' | e' | e' <;> linarith
  obtain ⟨-, -, hlift⟩ := base_level_of_fundamentalGroup ξ hlr hls hb0 hbI.2 hbelow
  have xb : levelPush ξ b x ∈ levelSet f b := levelPush_mem_levelSet ξ bx hx.2
  have yb : levelPush ξ b y ∈ levelSet f b := levelPush_mem_levelSet ξ by' hy.2
  let κ : Path x (levelPush ξ b x) := flowPath ξ (levelTime ξ b x) x
  let μ : Path y (levelPush ξ b y) := flowPath ξ (levelTime ξ b y) y
  obtain ⟨p₀, hp₀⟩ := hlift ⟨_, xb⟩ ⟨_, yb⟩ (κ.symm.trans (P.trans μ))
  have dxb : levelPush ξ b x ∈ levelDomain ξ v :=
    (flow_mem_levelDomain_iff ξ v _ x).2 (mem_levelDomain_of_mem_levelSet ξ hvI hx)
  have dyb : levelPush ξ b y ∈ levelDomain ξ v :=
    (flow_mem_levelDomain_iff ξ v _ y).2 (mem_levelDomain_of_mem_levelSet ξ hvI hy)
  obtain ⟨q₁, hq₁, hq₁q⟩ := exists_path_slice ξ (b := v) (X := levelSet f b) hvreg rfl
    (fun z hz => (thin_slice_level (ξ := ξ) (t := b) (v := l) (s := v) (d := q + 1) (m := s + 4)
      (by omega) hb0 hbl hlv (by linarith)
      (fun p hp hpi => by
        rcases hcrit p hp with e | e | e
        · exact e
        · exact absurd hpi.2 (by linarith)
        · exact absurd hpi.2 (by linarith))
      (fun p hp e => hlow p hp e) z hz).2 (by omega)) xb yb dxb dyb p₀
  have push : ∀ u, levelPush ξ v (q₁ u : c.total) ∈ levelSet f v :=
    fun u => levelPush_mem_levelSet ξ (hq₁ u) (q₁ u).2.2
  have pushb : ∀ u, levelPush ξ v (q₁ u : c.total) ∈ levelDomain ξ b := fun u =>
    (flow_mem_levelDomain_iff ξ b _ _).2 (mem_levelDomain_of_mem_levelSet ξ hbI (q₁ u).2)
  have ex : levelPush ξ v (levelPush ξ b x) = x := levelPush_of_flow ξ hvreg hx.1 _ dxb
  have ey : levelPush ξ v (levelPush ξ b y) = y := levelPush_of_flow ξ hvreg hy.1 _ dyb
  have es : (q₁ 0 : c.total) = levelPush ξ b x := congrArg Subtype.val q₁.source
  have et : (q₁ 1 : c.total) = levelPush ξ b y := congrArg Subtype.val q₁.target
  let A : Set (levelSet f v) := {z | (z : c.total) ∈ levelDomain ξ b}
  have hAo : IsOpen A := (isOpen_levelDomain hbreg).preimage continuous_subtype_val
  let Q₁ : Path (⟨⟨x, hx⟩, bx⟩ : A) ⟨⟨y, hy⟩, by'⟩ :=
    { toFun := fun u => ⟨⟨levelPush ξ v (q₁ u : c.total), push u⟩, pushb u⟩
      continuous_toFun := ((continuous_levelPush_comp ξ hvreg
        (continuous_subtype_val.comp q₁.continuous) hq₁).subtype_mk push).subtype_mk pushb
      source' := Subtype.ext (Subtype.ext (by
        change levelPush ξ v (q₁ 0 : c.total) = x
        rw [es, ex]))
      target' := Subtype.ext (Subtype.ext (by
        change levelPush ξ v (q₁ 1 : c.total) = y
        rw [et, ey])) }
  let S : Set A := {z | ((z : levelSet f v) : c.total) ∉ levelDomain ξ w}
  have hSc : IsClosed S := ((isOpen_levelDomain hwreg).preimage
    (continuous_subtype_val.comp continuous_subtype_val)).isClosed_compl
  have hSs : ∀ z ∈ S, IsSliceAt S z := by
    intro z hz
    have thin := (thin_slice_level (ξ := ξ) (t := v) (v := h) (s := w) (d := q + 2) (m := s + 3)
      (by omega) hvI.1 hvh hhw hw1
      (fun p hp hpi => by
        rcases hcrit p hp with e | e | e
        · exact absurd hpi.1 (by linarith)
        · exact e
        · exact absurd hpi.2 (by linarith))
      (fun p hp e => hhigh p hp e) z.1 hz).1 (by omega)
    exact (IsThinAt.preimage (f := (Subtype.val : A → levelSet f v)) hAo.isOpenEmbedding_subtypeVal
      thin).isSliceAt
  obtain ⟨q₂, hq₂, hq₂Q⟩ := exists_path_disjoint hSc hSs Q₁ (not_not.2 wx) (not_not.2 wy)
  let val : C(A, c.total) :=
    ⟨fun z => ((z : levelSet f v) : c.total), continuous_subtype_val.comp continuous_subtype_val⟩
  let Q : Path x y := q₂.map val.continuous
  refine ⟨Q, fun u => ⟨(q₂ u).1.2, (q₂ u).2, not_not.1 (hq₂ u)⟩, ?_⟩
  have h₁ : Q.Homotopic (Q₁.map val.continuous) := hq₂Q.map val
  refine h₁.trans ?_
  have key := flowPath_trans_homotopic ξ (q₁.map continuous_subtype_val)
    (fun u => levelTime ξ v (q₁ u : c.total))
    (continuous_levelTime_comp ξ hvreg (continuous_subtype_val.comp q₁.continuous) hq₁)
    (Q₁.map val.continuous) (fun _ => rfl) κ.symm
    (fun s => by
      have e : levelTime ξ v (q₁ 0 : c.total) = -levelTime ξ b x := by
        rw [es]
        exact levelTime_of_flow ξ hvreg hx.1 _ dxb
      rw [e]
      change flow ξ (((σ s : I) : ℝ) * levelTime ξ b x) x =
        flow ξ ((s : ℝ) * -levelTime ξ b x) (flow ξ (levelTime ξ b x) x)
      rw [flow_flow, unitInterval.coe_symm_eq]
      congr 1
      ring)
    μ.symm
    (fun s => by
      have e : levelTime ξ v (q₁ 1 : c.total) = -levelTime ξ b y := by
        rw [et]
        exact levelTime_of_flow ξ hvreg hy.1 _ dyb
      rw [e]
      change flow ξ (((σ s : I) : ℝ) * levelTime ξ b y) y =
        flow ξ ((s : ℝ) * -levelTime ξ b y) (flow ξ (levelTime ξ b y) y)
      rw [flow_flow, unitInterval.coe_symm_eq]
      congr 1
      ring)
  have h₂ : (q₁.map continuous_subtype_val).Homotopic (κ.symm.trans (P.trans μ)) :=
    (hq₁q.map ⟨Subtype.val, continuous_subtype_val⟩).trans hp₀
  have k₁ := Path.Homotopic.Quotient.eq.mpr key
  have k₂ := Path.Homotopic.Quotient.eq.mpr h₂
  refine Path.Homotopic.Quotient.eq.mp ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at k₁ k₂
  rw [k₂] at k₁
  have k₃ := congrArg (fun p => (Path.Homotopic.Quotient.mk κ).trans p) k₁
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans] at k₃
  rw [k₃, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

end Novikov.SmoothCobordism.HandleSlide
