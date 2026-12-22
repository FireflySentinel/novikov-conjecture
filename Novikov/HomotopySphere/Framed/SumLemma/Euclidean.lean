module

public import Novikov.HomotopySphere.Framed.Cobordant.Tube
public import Novikov.HomotopySphere.Framed.Sum

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere.Framed

variable {N k : ℕ}

structure Data (N k : ℕ) where
  dom : Set (Fin N → ℝ)
  isOpen_dom : IsOpen dom
  map : (Fin N → ℝ) → (Fin k → ℝ)
  continuousOn_map : ContinuousOn map dom
  isCompact_zeros : IsCompact {y | y ∈ dom ∧ map y = 0}

def cubeChart (N : ℕ) : OpenPartialHomeomorph (Fin N → ℝ) (Fin N → ℝ) :=
  (isOpenEmbedding_cubeCoords N).toOpenPartialHomeomorph _

theorem cubeChart_symm_cubeCoords (x : Fin N → ℝ) : (cubeChart N).symm (cubeCoords N x) = x :=
  (isOpenEmbedding_cubeCoords N).toOpenPartialHomeomorph_left_inv _

theorem continuousOn_cubeChart_symm :
    ContinuousOn (cubeChart N).symm (range (cubeCoords N)) := by
  have h := (cubeChart N).continuousOn_symm
  rwa [cubeChart, IsOpenEmbedding.toOpenPartialHomeomorph_target] at h

namespace Data

def zeros (D : Data N k) : Set (Fin N → ℝ) := {y | y ∈ D.dom ∧ D.map y = 0}

def push (D : Data N k) : Datum N k where
  dom := cubeCoords N '' D.dom
  isOpen_dom := (isOpenEmbedding_cubeCoords N).isOpenMap _ D.isOpen_dom
  dom_subset := image_subset_iff.mpr fun x _ => cubeCoords_mem_cubeInterior _ x
  map y := D.map ((cubeChart N).symm y)
  continuousOn_map := D.continuousOn_map.comp
    (continuousOn_cubeChart_symm.mono (image_subset_range _ _)) <| by
      rintro _ ⟨x, hx, rfl⟩
      rwa [cubeChart_symm_cubeCoords]
  isCompact_zeros := by
    have e : {y | y ∈ cubeCoords N '' D.dom ∧ D.map ((cubeChart N).symm y) = 0} =
        cubeCoords N '' D.zeros := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, h⟩
        rw [cubeChart_symm_cubeCoords] at h
        exact ⟨x, ⟨hx, h⟩, rfl⟩
      · rintro ⟨x, ⟨hx, h⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, by rwa [cubeChart_symm_cubeCoords]⟩
    rw [e]
    exact D.isCompact_zeros.image (isOpenEmbedding_cubeCoords N).continuous

theorem push_zeros (D : Data N k) : D.push.zeros = cubeCoords N '' D.zeros := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    change D.map ((cubeChart N).symm (cubeCoords N x)) = 0 at h
    rw [cubeChart_symm_cubeCoords] at h
    exact ⟨x, ⟨hx, h⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    change D.map ((cubeChart N).symm (cubeCoords N x)) = 0
    rwa [cubeChart_symm_cubeCoords]

theorem push_map_cubeCoords (D : Data N k) (x : Fin N → ℝ) :
    D.push.map (cubeCoords N x) = D.map x := by
  change D.map ((cubeChart N).symm (cubeCoords N x)) = D.map x
  rw [cubeChart_symm_cubeCoords]

def cls [NeZero N] (D : Data N k) : StableGroup N k := D.push.cls

theorem cls_congr [NeZero N] {D₀ D₁ : Data N k} (hz : D₀.zeros = D₁.zeros)
    (h : EqOn D₀.map D₁.map (D₀.dom ∩ D₁.dom)) : D₀.cls = D₁.cls := by
  refine Datum.cls_congr (by rw [push_zeros, push_zeros, hz]) ?_
  rintro _ ⟨⟨x, hx, rfl⟩, ⟨x', hx', e⟩⟩
  obtain rfl := (isOpenEmbedding_cubeCoords N).injective e
  rw [push_map_cubeCoords, push_map_cubeCoords]
  exact h ⟨hx, hx'⟩

theorem cls_eq_of_family [NeZero N] (D₀ D₁ : Data N k) (W : Set ((Fin N → ℝ) × ℝ))
    (hW : IsOpen W) (G : (Fin N → ℝ) × ℝ → (Fin k → ℝ)) (hG : ContinuousOn G W)
    (hZ : IsCompact {p | p ∈ W ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ G p = 0})
    (h₀ : ∀ y, (y, (0 : ℝ)) ∈ W ∧ G (y, 0) = 0 ↔ y ∈ D₀.zeros)
    (h₁ : ∀ y, (y, (1 : ℝ)) ∈ W ∧ G (y, 1) = 0 ↔ y ∈ D₁.zeros)
    (e₀ : ∀ y ∈ D₀.dom, (y, (0 : ℝ)) ∈ W → G (y, 0) = D₀.map y)
    (e₁ : ∀ y ∈ D₁.dom, (y, (1 : ℝ)) ∈ W → G (y, 1) = D₁.map y) : D₀.cls = D₁.cls := by
  set c : (Fin N → ℝ) × ℝ → (Fin N → ℝ) × ℝ := fun p => (cubeCoords N p.1, p.2) with hc
  have hce : IsOpenEmbedding c := (isOpenEmbedding_cubeCoords N).prodMap IsOpenEmbedding.id
  set G' : (Fin N → ℝ) × ℝ → (Fin k → ℝ) := fun p => G ((cubeChart N).symm p.1, p.2) with hG'
  have hGc : ∀ x t, G' (cubeCoords N x, t) = G (x, t) := fun x t => by
    simp [hG', cubeChart_symm_cubeCoords]
  have hmem : ∀ x t, (cubeCoords N x, t) ∈ c '' W ↔ (x, t) ∈ W := fun x t =>
    hce.injective.mem_set_image (a := (x, t))
  have hzero : ∀ (D : Data N k) (t : ℝ), (∀ y, (y, t) ∈ W ∧ G (y, t) = 0 ↔ y ∈ D.zeros) →
      ∀ z, (z, t) ∈ c '' W ∧ G' (z, t) = 0 ↔ z ∈ D.push.zeros := by
    intro D t h z
    rw [push_zeros]
    constructor
    · rintro ⟨⟨⟨x, s⟩, hxs, e⟩, h0⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [hGc] at h0
      exact ⟨x, (h x).1 ⟨hxs, h0⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [hmem, hGc]
      exact (h x).2 hx
  have hagree : ∀ (D : Data N k) (t : ℝ), (∀ y ∈ D.dom, (y, t) ∈ W → G (y, t) = D.map y) →
      ∀ z ∈ D.push.dom, (z, t) ∈ c '' W → G' (z, t) = D.push.map z := by
    rintro D t h _ ⟨x, hx, rfl⟩ hw
    rw [hmem] at hw
    rw [hGc, push_map_cubeCoords]
    exact h x hx hw
  refine Datum.cls_eq_of_family D₀.push D₁.push (c '' W) (hce.isOpenMap _ hW) G' ?_ ?_ ?_
    (hzero D₀ 0 h₀) (hzero D₁ 1 h₁) (hagree D₀ 0 e₀) (hagree D₁ 1 e₁)
  · refine hG.comp (f := fun p : (Fin N → ℝ) × ℝ => ((cubeChart N).symm p.1, p.2)) ?_ ?_
    · refine (continuousOn_cubeChart_symm.comp continuousOn_fst ?_).prodMk continuousOn_snd
      rintro _ ⟨⟨x, t⟩, -, rfl⟩
      exact mem_range_self x
    · rintro _ ⟨⟨x, t⟩, h, rfl⟩
      change ((cubeChart N).symm (cubeCoords N x), t) ∈ W
      rwa [cubeChart_symm_cubeCoords]
  · have e : {p | p ∈ c '' W ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ G' p = 0} =
        c '' {p | p ∈ W ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ G p = 0} := by
      ext p
      constructor
      · rintro ⟨⟨⟨x, t⟩, hxt, rfl⟩, ht, h0⟩
        change G' (cubeCoords N x, t) = 0 at h0
        rw [hGc] at h0
        exact ⟨(x, t), ⟨hxt, ht, h0⟩, rfl⟩
      · rintro ⟨⟨x, t⟩, ⟨hxt, ht, h0⟩, rfl⟩
        refine ⟨⟨(x, t), hxt, rfl⟩, ht, ?_⟩
        change G' (cubeCoords N x, t) = 0
        rwa [hGc]
    rw [e]
    exact hZ.image hce.continuous
  · rintro ⟨z, t⟩ ⟨⟨x, s⟩, -, e⟩ - -
    obtain ⟨rfl, -⟩ := Prod.mk.inj e
    exact cubeCoords_mem_cubeInterior _ x

theorem cls_segment [NeZero N] {D₀ D₁ : Data N k} (hz : D₀.zeros = D₁.zeros)
    (h : ∀ y ∈ D₀.dom, y ∈ D₁.dom → ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • D₀.map y + t • D₁.map y = 0 → D₀.map y = 0) : D₀.cls = D₁.cls := by
  have h₁ : ∀ y, y ∈ D₀.zeros → y ∈ D₁.zeros := fun y hy => hz ▸ hy
  have h₂ : ∀ y, y ∈ D₁.zeros → y ∈ D₀.zeros := fun y hy => hz.symm ▸ hy
  refine cls_eq_of_family D₀ D₁ ((D₀.dom ∩ D₁.dom) ×ˢ univ)
    ((D₀.isOpen_dom.inter D₁.isOpen_dom).prod isOpen_univ)
    (fun p => (1 - p.2) • D₀.map p.1 + p.2 • D₁.map p.1) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((continuousOn_const.sub continuousOn_snd).smul
        (D₀.continuousOn_map.comp continuousOn_fst fun p hp => hp.1.1)).add
      (continuousOn_snd.smul (D₁.continuousOn_map.comp continuousOn_fst fun p hp => hp.1.2))
  · have e : {p : (Fin N → ℝ) × ℝ | p ∈ (D₀.dom ∩ D₁.dom) ×ˢ univ ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
        (1 - p.2) • D₀.map p.1 + p.2 • D₁.map p.1 = 0} = D₀.zeros ×ˢ Icc (0 : ℝ) 1 := by
      ext ⟨y, t⟩
      constructor
      · rintro ⟨⟨hd, -⟩, ht, h0⟩
        exact ⟨⟨hd.1, h y hd.1 hd.2 t ht h0⟩, ht⟩
      · rintro ⟨hy, ht⟩
        have hy' := h₁ y hy
        refine ⟨⟨⟨hy.1, hy'.1⟩, mem_univ _⟩, ht, ?_⟩
        change (1 - t) • D₀.map y + t • D₁.map y = 0
        rw [hy.2, hy'.2, smul_zero, smul_zero, add_zero]
    rw [e]
    exact D₀.isCompact_zeros.prod isCompact_Icc
  · intro y
    constructor
    · rintro ⟨⟨hd, -⟩, h0⟩
      exact ⟨hd.1, by simpa using h0⟩
    · intro hy
      have hy' := h₁ y hy
      exact ⟨⟨⟨hy.1, hy'.1⟩, mem_univ _⟩, by simp [hy.2]⟩
  · intro y
    constructor
    · rintro ⟨⟨hd, -⟩, h0⟩
      exact ⟨hd.2, by simpa using h0⟩
    · intro hy
      have hy' := h₂ y hy
      exact ⟨⟨⟨hy'.1, hy.1⟩, mem_univ _⟩, by simp [hy.2]⟩
  · intro y _ _
    simp
  · intro y _ _
    simp

theorem cls_linear [NeZero N] {D₀ D₁ : Data N k}
    (A : ℝ → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) (hA : Continuous A)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective (A t)) (hA0 : ∀ v, A 0 v = v)
    (hdom : D₁.dom = D₀.dom) (hmap : ∀ y ∈ D₀.dom, D₁.map y = A 1 (D₀.map y)) :
    D₀.cls = D₁.cls := by
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, A t (D₀.map y) = 0 ↔ D₀.map y = 0 := fun t ht y =>
    (map_eq_zero_iff (A t) (hinj t ht))
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine cls_eq_of_family D₀ D₁ (D₀.dom ×ˢ univ) (D₀.isOpen_dom.prod isOpen_univ)
    (fun p => A p.2 (D₀.map p.1)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hA.comp continuous_snd).continuousOn.clm_apply
      (D₀.continuousOn_map.comp continuousOn_fst fun p hp => hp.1)
  · have e : {p : (Fin N → ℝ) × ℝ | p ∈ D₀.dom ×ˢ univ ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
        A p.2 (D₀.map p.1) = 0} = D₀.zeros ×ˢ Icc (0 : ℝ) 1 := by
      ext ⟨y, t⟩
      constructor
      · rintro ⟨⟨hd, -⟩, ht, h0⟩
        exact ⟨⟨hd, (hz t ht y).1 h0⟩, ht⟩
      · rintro ⟨hy, ht⟩
        exact ⟨⟨hy.1, mem_univ _⟩, ht, (hz t ht y).2 hy.2⟩
    rw [e]
    exact D₀.isCompact_zeros.prod isCompact_Icc
  · intro y
    change (y, (0 : ℝ)) ∈ D₀.dom ×ˢ univ ∧ A 0 (D₀.map y) = 0 ↔ y ∈ D₀.dom ∧ D₀.map y = 0
    rw [hA0]
    simp
  · intro y
    change (y, (1 : ℝ)) ∈ D₀.dom ×ˢ univ ∧ A 1 (D₀.map y) = 0 ↔ y ∈ D₁.dom ∧ D₁.map y = 0
    rw [hdom]
    refine ⟨fun h => ⟨h.1.1, ?_⟩, fun h => ⟨⟨h.1, mem_univ _⟩, ?_⟩⟩
    · rw [hmap y h.1.1]
      exact h.2
    · rw [← hmap y h.1]
      exact h.2
  · intro y _ _
    exact hA0 _
  · intro y hy h
    exact (hmap y (hdom ▸ hy)).symm

def move (D : Data N k) (h : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) : Data N k where
  dom := h.symm ⁻¹' D.dom
  isOpen_dom := D.isOpen_dom.preimage h.symm.continuous
  map y := D.map (h.symm y)
  continuousOn_map := D.continuousOn_map.comp h.symm.continuous.continuousOn fun _ h => h
  isCompact_zeros := h.symm.isCompact_preimage.mpr D.isCompact_zeros

theorem move_zeros (D : Data N k) (h : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) :
    (D.move h).zeros = h.symm ⁻¹' D.zeros := rfl

theorem cls_move [NeZero N] (D : Data N k) (Φ : Datum.Motion N) (h0 : ∀ y, Φ.toFun 0 y = y) :
    (D.move (Φ.at 1)).cls = D.cls := by
  symm
  have hinv0 : ∀ y, Φ.invFun 0 y = y := fun y => by
    conv_lhs => rw [← h0 y]
    exact Φ.left_inv 0 y
  refine cls_eq_of_family D (D.move (Φ.at 1)) ((fun p => Φ.invFun p.2 p.1) ⁻¹' D.dom)
    (D.isOpen_dom.preimage Φ.continuous_invFun) (fun p => D.map (Φ.invFun p.2 p.1))
    (D.continuousOn_map.comp Φ.continuous_invFun.continuousOn fun _ hp => hp) ?_ ?_ ?_ ?_ ?_
  · have e : {p : (Fin N → ℝ) × ℝ | p ∈ (fun p => Φ.invFun p.2 p.1) ⁻¹' D.dom ∧
        p.2 ∈ Icc (0 : ℝ) 1 ∧ D.map (Φ.invFun p.2 p.1) = 0} =
        (fun q : (Fin N → ℝ) × ℝ => (Φ.toFun q.2 q.1, q.2)) '' (D.zeros ×ˢ Icc (0 : ℝ) 1) := by
      ext ⟨y, t⟩
      constructor
      · rintro ⟨hd, ht, h⟩
        exact ⟨(Φ.invFun t y, t), ⟨⟨hd, h⟩, ht⟩, by simp [Φ.right_inv]⟩
      · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        refine ⟨?_, hs, ?_⟩
        · change Φ.invFun s (Φ.toFun s x) ∈ D.dom
          rw [Φ.left_inv]
          exact hx.1
        · rw [Φ.left_inv]
          exact hx.2
    rw [e]
    exact (D.isCompact_zeros.prod isCompact_Icc).image (Φ.continuous_toFun.prodMk continuous_snd)
  · intro y
    change Φ.invFun 0 y ∈ D.dom ∧ D.map (Φ.invFun 0 y) = 0 ↔ y ∈ D.zeros
    rw [hinv0]
    rfl
  · intro y
    rfl
  · intro y _ _
    change D.map (Φ.invFun 0 y) = D.map y
    rw [hinv0]
  · intro y _ _
    rfl

open Classical in
def union (D D' : Data N k) (h : Disjoint D.dom D'.dom) : Data N k where
  dom := D.dom ∪ D'.dom
  isOpen_dom := D.isOpen_dom.union D'.isOpen_dom
  map y := if y ∈ D.dom then D.map y else D'.map y
  continuousOn_map := by
    refine ContinuousOn.union_of_isOpen ?_ ?_ D.isOpen_dom D'.isOpen_dom
    · exact D.continuousOn_map.congr fun y hy => ite_eq_left hy
    · exact D'.continuousOn_map.congr fun y hy => ite_eq_right fun c => h.le_bot ⟨c, hy⟩
  isCompact_zeros := by
    have e : {y | y ∈ D.dom ∪ D'.dom ∧ (if y ∈ D.dom then D.map y else D'.map y) = 0} =
        D.zeros ∪ D'.zeros := by
      have hd : ∀ y ∈ D'.dom, y ∉ D.dom := fun y hy c => h.le_bot ⟨c, hy⟩
      ext y
      constructor
      · rintro ⟨hy | hy, h0⟩
        · rw [ite_eq_left hy] at h0
          exact Or.inl ⟨hy, h0⟩
        · rw [ite_eq_right (hd y hy)] at h0
          exact Or.inr ⟨hy, h0⟩
      · rintro (⟨hy, h0⟩ | ⟨hy, h0⟩)
        · exact ⟨Or.inl hy, by rwa [ite_eq_left hy]⟩
        · exact ⟨Or.inr hy, by rwa [ite_eq_right (hd y hy)]⟩
    rw [e]
    exact D.isCompact_zeros.union D'.isCompact_zeros

theorem union_zeros (D D' : Data N k) (h : Disjoint D.dom D'.dom) :
    (D.union D' h).zeros = D.zeros ∪ D'.zeros := by
  have hd : ∀ y ∈ D'.dom, y ∉ D.dom := fun y hy c => h.le_bot ⟨c, hy⟩
  ext y
  constructor
  · rintro ⟨hy | hy, h0⟩
    · rw [show (D.union D' h).map y = D.map y from ite_eq_left hy] at h0
      exact Or.inl ⟨hy, h0⟩
    · rw [show (D.union D' h).map y = D'.map y from ite_eq_right (hd y hy)] at h0
      exact Or.inr ⟨hy, h0⟩
  · rintro (⟨hy, h0⟩ | ⟨hy, h0⟩)
    · exact ⟨Or.inl hy, (show (D.union D' h).map y = D.map y from ite_eq_left hy).trans h0⟩
    · exact ⟨Or.inr hy,
        (show (D.union D' h).map y = D'.map y from ite_eq_right (hd y hy)).trans h0⟩

theorem union_map_left {D D' : Data N k} (h : Disjoint D.dom D'.dom) {y : Fin N → ℝ}
    (hy : y ∈ D.dom) : (D.union D' h).map y = D.map y := ite_eq_left hy

theorem union_map_right {D D' : Data N k} (h : Disjoint D.dom D'.dom) {y : Fin N → ℝ}
    (hy : y ∈ D'.dom) : (D.union D' h).map y = D'.map y := ite_eq_right fun c => h.le_bot ⟨c, hy⟩

def shiftMotion [NeZero N] (c : ℝ) : Datum.Motion N where
  toFun t y := update y 0 (y 0 - t * c)
  invFun t y := update y 0 (y 0 + t * c)
  continuous_toFun := continuous_fst.update 0 (by fun_prop)
  continuous_invFun := continuous_fst.update 0 (by fun_prop)
  left_inv t y := by simp
  right_inv t y := by simp

theorem cls_union_zero [NeZero N] (D D' : Data N k) (h : Disjoint D.dom D'.dom)
    (hD : ∀ y ∈ D.dom, y 0 < 0) (hD' : ∀ y ∈ D'.dom, 0 < y 0) :
    (D.union D' h).cls = D'.cls * D.cls := by
  have hP : ∀ y ∈ D.push.dom, 0 < y 0 ∧ y 0 < 1 / 2 := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Real.sigmoid_pos _, ?_⟩
    change Real.sigmoid (x 0) < 1 / 2
    have h := Real.sigmoid_lt (hD x hx)
    rwa [Real.sigmoid_zero, inv_eq_one_div] at h
  have hQ : ∀ y ∈ D'.push.dom, 1 / 2 < y 0 ∧ y 0 < 1 := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, Real.sigmoid_lt_one _⟩
    change 1 / 2 < Real.sigmoid (x 0)
    have h := Real.sigmoid_lt (hD' x hx)
    rwa [Real.sigmoid_zero, inv_eq_one_div] at h
  have key : ∀ (E : Datum N k) (b : ℝ) (hb : b ∈ Icc (0 : ℝ) (1 / 2)),
      (∀ y ∈ E.dom, b < y 0 ∧ y 0 < b + 1 / 2) →
      ∃ E₀ : Datum N k, (E₀.place b hb).dom = E.dom ∧ EqOn (E₀.place b hb).map E.map E.dom ∧
        (E₀.place b hb).zeros = E.zeros := by
    intro E b hb hE
    set s := squeeze (N := N) (1 / 2) b (by norm_num) with hs
    have hsymm : ∀ y : Fin N → ℝ, s.symm y = update y 0 (2 * (y 0 - b)) := fun y => by
      change update y 0 _ = update y 0 _
      congr 1
      ring
    have hmem : ∀ y ∈ E.dom, s.symm y ∈ cubeInterior N := fun y hy => by
      rw [hsymm]
      exact update_zero_mem_cubeInterior (E.dom_subset hy)
        ⟨by linarith [(hE y hy).1], by linarith [(hE y hy).2]⟩
    refine ⟨E.transport s.symm fun y hy => hmem y hy.1, ?_⟩
    have hd : ((E.transport s.symm fun y hy => hmem y hy.1).place b hb).dom = E.dom := by
      ext y
      change (s.symm y ∈ s ⁻¹' E.dom ∩ cubeInterior N ∧ y ∈ cubeInterior N) ↔ y ∈ E.dom
      constructor
      · rintro ⟨⟨h, -⟩, -⟩
        rwa [mem_preimage, s.apply_symm_apply] at h
      · intro hy
        refine ⟨⟨?_, hmem y hy⟩, E.dom_subset hy⟩
        rwa [mem_preimage, s.apply_symm_apply]
    have hm : EqOn ((E.transport s.symm fun y hy => hmem y hy.1).place b hb).map E.map E.dom := by
      intro y _
      change E.map (s (s.symm y)) = E.map y
      rw [s.apply_symm_apply]
    refine ⟨hd, hm, ?_⟩
    ext y
    change (y ∈ _ ∧ _) ↔ (y ∈ E.dom ∧ E.map y = 0)
    rw [hd]
    exact and_congr_right fun hy => by rw [hm hy]
  obtain ⟨P, hPd, hPm, hPz⟩ := key D.push 0 (by norm_num)
    (fun y hy => ⟨(hP y hy).1, by linarith [(hP y hy).2]⟩)
  obtain ⟨Q, hQd, hQm, hQz⟩ := key D'.push (1 / 2) (by norm_num)
    (fun y hy => ⟨(hQ y hy).1, by linarith [(hQ y hy).2]⟩)
  have eP : P.cls = D.cls := by
    rw [← P.cls_place (b := 0) (by norm_num)]
    exact Datum.cls_congr hPz fun y hy => hPm hy.2
  have eQ : Q.cls = D'.cls := by
    rw [← Q.cls_place (b := 1 / 2) (by norm_num)]
    exact Datum.cls_congr hQz fun y hy => hQm hy.2
  rw [← eP, ← eQ, ← Datum.cls_disjointSum]
  have hglue : (P.disjointSum Q).zeros = P.low.zeros ∪ Q.high.zeros := by
    have hd : ∀ y ∈ Q.high.dom, y ∉ P.low.dom := fun y hy c =>
      lt_asymm (P.low_dom c) (Q.high_dom hy)
    have hl : ∀ y ∈ P.low.dom, (P.disjointSum Q).map y = P.low.map y := fun y hy => ite_eq_left hy
    have hr : ∀ y ∈ Q.high.dom, (P.disjointSum Q).map y = Q.high.map y :=
      fun y hy => ite_eq_right (hd y hy)
    ext y
    constructor
    · rintro ⟨hy | hy, h0⟩
      · exact Or.inl ⟨hy, (hl y hy).symm.trans h0⟩
      · exact Or.inr ⟨hy, (hr y hy).symm.trans h0⟩
    · rintro (⟨hy, h0⟩ | ⟨hy, h0⟩)
      · exact ⟨Or.inl hy, (hl y hy).trans h0⟩
      · exact ⟨Or.inr hy, (hr y hy).trans h0⟩
  change (D.union D' h).push.cls = _
  refine Datum.cls_congr ?_ ?_
  · rw [hglue, push_zeros, union_zeros, image_union]
    change _ = (P.place 0 _).zeros ∪ (Q.place (1 / 2) _).zeros
    rw [hPz, hQz, push_zeros, push_zeros]
  · rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    rw [push_map_cubeCoords]
    rcases hx with hx | hx
    · have hx' : cubeCoords N x ∈ D.push.dom := ⟨x, hx, rfl⟩
      have hl : cubeCoords N x ∈ P.low.dom := by
        change cubeCoords N x ∈ (P.place 0 _).dom
        rwa [hPd]
      rw [union_map_left h hx]
      refine Eq.trans ?_ (show P.low.map (cubeCoords N x) = _ from (ite_eq_left hl).symm)
      exact (push_map_cubeCoords D x).symm.trans (hPm hx').symm
    · have hx' : cubeCoords N x ∈ D'.push.dom := ⟨x, hx, rfl⟩
      have hr : cubeCoords N x ∈ Q.high.dom := by
        change cubeCoords N x ∈ (Q.place (1 / 2) _).dom
        rwa [hQd]
      have hn : cubeCoords N x ∉ P.low.dom := fun c => lt_asymm (P.low_dom c) (Q.high_dom hr)
      rw [union_map_right h hx]
      refine Eq.trans ?_ (show Q.high.map (cubeCoords N x) = _ from (ite_eq_right hn).symm)
      exact (push_map_cubeCoords D' x).symm.trans (hQm hx').symm

theorem cls_union [NeZero N] (D D' : Data N k) (h : Disjoint D.dom D'.dom) (c : ℝ)
    (hD : ∀ y ∈ D.dom, y 0 < c) (hD' : ∀ y ∈ D'.dom, c < y 0) :
    (D.union D' h).cls = D'.cls * D.cls := by
  set Φ := shiftMotion (N := N) c with hΦ
  have h0 : ∀ y, Φ.toFun 0 y = y := fun y => by simp [hΦ, shiftMotion]
  have hs : ∀ y, (Φ.at 1).symm y = update y 0 (y 0 + c) := fun y => by
    change update y 0 (y 0 + 1 * c) = _
    rw [one_mul]
  have h' : Disjoint (D.move (Φ.at 1)).dom (D'.move (Φ.at 1)).dom := h.preimage _
  have e : ((D.union D' h).move (Φ.at 1)).cls = ((D.move (Φ.at 1)).union (D'.move (Φ.at 1)) h').cls
      := by
    classical
    refine cls_congr ?_ fun y _ => rfl
    rw [union_zeros, move_zeros, move_zeros, move_zeros, union_zeros, preimage_union]
  rw [cls_move _ Φ h0] at e
  rw [e, cls_union_zero, cls_move _ Φ h0, cls_move _ Φ h0]
  · intro y hy
    change (Φ.at 1).symm y ∈ D.dom at hy
    have := hD _ hy
    rw [hs, update_self] at this
    linarith
  · intro y hy
    change (Φ.at 1).symm y ∈ D'.dom at hy
    have := hD' _ hy
    rw [hs, update_self] at this
    linarith

def restrict (D : Data N k) (U : Set (Fin N → ℝ)) (hU : IsOpen U) (h : D.zeros ⊆ U) :
    Data N k where
  dom := D.dom ∩ U
  isOpen_dom := D.isOpen_dom.inter hU
  map := D.map
  continuousOn_map := D.continuousOn_map.mono inter_subset_left
  isCompact_zeros := by
    have e : {y | y ∈ D.dom ∩ U ∧ D.map y = 0} = D.zeros :=
      Subset.antisymm (fun _ hy => ⟨hy.1.1, hy.2⟩) fun _ hy => ⟨⟨hy.1, h hy⟩, hy.2⟩
    rw [e]
    exact D.isCompact_zeros

theorem restrict_zeros (D : Data N k) (U : Set (Fin N → ℝ)) (hU : IsOpen U) (h : D.zeros ⊆ U) :
    (D.restrict U hU h).zeros = D.zeros :=
  Subset.antisymm (fun _ hy => ⟨hy.1.1, hy.2⟩) fun _ hy => ⟨⟨hy.1, h hy⟩, hy.2⟩

theorem cls_restrict [NeZero N] (D : Data N k) (U : Set (Fin N → ℝ)) (hU : IsOpen U)
    (h : D.zeros ⊆ U) : (D.restrict U hU h).cls = D.cls :=
  cls_congr (D.restrict_zeros U hU h) fun _ _ => rfl

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def ofTube (T : X × (Fin k → ℝ) → (Fin N → ℝ)) (hT : IsOpenEmbedding T) : Data N k where
  dom := range T
  isOpen_dom := hT.isOpen_range
  map := extend T Prod.snd 0
  continuousOn_map := by
    rw [← image_univ]
    refine (hT.continuousOn_image_iff).mpr ?_
    exact (continuous_snd.congr fun p => (hT.injective.extend_apply _ _ p).symm).continuousOn
  isCompact_zeros := by
    have e : {y | y ∈ range T ∧ extend T Prod.snd (0 : (Fin N → ℝ) → (Fin k → ℝ)) y = 0} =
        range fun x => T (x, 0) := by
      ext y
      constructor
      · rintro ⟨⟨⟨x, v⟩, rfl⟩, h⟩
        rw [hT.injective.extend_apply] at h
        exact ⟨x, by rw [show v = 0 from h]⟩
      · rintro ⟨x, rfl⟩
        exact ⟨mem_range_self _, hT.injective.extend_apply _ _ _⟩
    rw [e]
    exact isCompact_range (hT.continuous.comp (continuous_id.prodMk continuous_const))

theorem ofTube_map (T : X × (Fin k → ℝ) → (Fin N → ℝ)) (hT : IsOpenEmbedding T)
    (p : X × (Fin k → ℝ)) : (ofTube T hT).map (T p) = p.2 := hT.injective.extend_apply _ _ _

theorem ofTube_zeros (T : X × (Fin k → ℝ) → (Fin N → ℝ)) (hT : IsOpenEmbedding T) :
    (ofTube T hT).zeros = range fun x => T (x, 0) := by
  ext y
  constructor
  · rintro ⟨⟨⟨x, v⟩, rfl⟩, h⟩
    rw [ofTube_map] at h
    exact ⟨x, by rw [show v = 0 from h]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨mem_range_self _, ofTube_map T hT _⟩

theorem cls_ofTube_congr [NeZero N] {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {T : X × (Fin k → ℝ) → (Fin N → ℝ)} (hT : IsOpenEmbedding T)
    {T' : Y × (Fin k → ℝ) → (Fin N → ℝ)} (hT' : IsOpenEmbedding T') (e : X ≃ Y)
    (h : ∀ x v, T' (e x, v) = T (x, v)) : (ofTube T hT).cls = (ofTube T' hT').cls := by
  refine cls_congr ?_ ?_
  · rw [ofTube_zeros, ofTube_zeros]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨e x, h x 0⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨e.symm y, by simp only [← h, e.apply_symm_apply]⟩
  · rintro _ ⟨⟨⟨x, v⟩, rfl⟩, -⟩
    rw [ofTube_map, ← h, ofTube_map]

end Data

end Novikov.HomotopySphere.Framed

namespace Novikov.HomotopySphere

open Framed

universe u

variable {n k : ℕ}

theorem FramedEmbedding.cls_datum_eq_cls_ofTube [NeZero (n + k)]
    {M : OrientedHomotopySphere.{u} n} (F : FramedEmbedding M k) :
    F.datum.cls =
      (Data.ofTube F.tube F.isSmoothOpenEmbedding.isOpenEmbedding).cls := by
  refine Datum.cls_congr ?_ ?_
  · rw [F.datum_zeros, Data.push_zeros, Data.ofTube_zeros, ← range_comp]
    rfl
  · rintro _ ⟨⟨p, rfl⟩, -⟩
    change F.datum.map (F.cubeTube p) =
      (Data.ofTube F.tube _).push.map (cubeCoords (n + k) (F.tube p))
    rw [F.datum_map_cubeTube, Data.push_map_cubeCoords, Data.ofTube_map]

end Novikov.HomotopySphere
