module

public import Novikov.VanishingCube
public import Novikov.VanishingCutLabels

@[expose] public section

noncomputable section

open scoped Classical
open Set Filter Topology Metric

namespace Novikov.Cut

abbrev CellPattern (m : ℕ) := Fin m→Fin 3
abbrev CellCoord {m : ℕ} (p : CellPattern m) := Fin m ⊕ {j : Fin m // p j≠1}

def cellDim {m : ℕ} (p : CellPattern m) : ℕ := Fintype.card (CellCoord p)

def cellPositive {m : ℕ} (p : CellPattern m) : Prop := ∃ j, p j=2

def cutLevel (m : ℕ) := 6*delta m

def compressedLevel (m : ℕ) := realCompression (cutLevel m) (cutLevel m)

theorem compressedLevel_bounds (m : ℕ) : compressedLevel m∈Set.Ioo (-1:ℝ) 1 := by
  rw [← realCompression_range (cutLevel m)]
  exact Set.mem_range_self _

def stretchCell {m : ℕ} (p : CellPattern m) (x : CellCoord p→ℝ) (j : Fin m) : ℝ :=
  if h : p j=1 then compressedLevel m else
    let u := x (Sum.inr ⟨j,h⟩)
    if p j=0 then (-1:ℝ)+(u+1)*(compressedLevel m+1)/2
      else compressedLevel m+(u+1)*(1-compressedLevel m)/2

theorem stretchCell_continuous {m : ℕ} (p : CellPattern m) (j : Fin m) : Continuous fun x=>stretchCell p x j := by
  unfold stretchCell
  split
  · exact continuous_const
  · dsimp only
    split <;> fun_prop

def cellChart {m : ℕ} (p : CellPattern m) (x : CellCoord p→ℝ) : Sigma m :=
  fun j=>sphereSquare (cutLevel m) (x (Sum.inl j),stretchCell p x j)

theorem cellChart_continuous {m : ℕ} (p : CellPattern m) : Continuous (cellChart p) :=
  continuous_pi fun j=>(sphereSquare_continuous _).comp ((continuous_apply _).prodMk (stretchCell_continuous p j))

def cellSign (a t : ℝ) : Fin 3 := if t < a then 0 else if t=a then 1 else 2

def pointPattern {m : ℕ} (s : Sigma m) : CellPattern m :=
  fun j=>cellSign (cutLevel m) (sphereCoordinates (s j)).2

def cellInterior {m : ℕ} (p : CellPattern m) : Set (Sigma m) :=
  {s | (∀ j, s j≠OnePoint.infty) ∧ pointPattern s=p}

def cellClosed {m : ℕ} (p : CellPattern m) : Set (Sigma m) := cellChart p '' Metric.closedBall 0 1

theorem cellClosed_compact {m : ℕ} (p : CellPattern m) : IsCompact (cellClosed p) :=
  (isCompact_closedBall _ _).image (cellChart_continuous p)

theorem cellClosed_closed {m : ℕ} (p : CellPattern m) : IsClosed (cellClosed p) := (cellClosed_compact p).isClosed

def unstretchCell {m : ℕ} (p : CellPattern m) (s : Sigma m) (j : {j : Fin m // p j≠1}) : ℝ :=
  let u := realCompression (cutLevel m) (sphereCoordinates (s j)).2
  if p j=0 then 2*(u+1)/(compressedLevel m+1)-1 else 2*(u-compressedLevel m)/(1-compressedLevel m)-1

def cellInverse {m : ℕ} (p : CellPattern m) (s : Sigma m) : CellCoord p→ℝ :=
  Sum.elim (fun j=>realCompression 0 (sphereCoordinates (s j)).1) (unstretchCell p s)

theorem cellSign_eq_zero {a t : ℝ} : cellSign a t=0 ↔ t < a := by
  by_cases h : t < a <;> by_cases h' : t=a <;> simp [cellSign,h,h']

theorem cellSign_eq_one {a t : ℝ} : cellSign a t=1 ↔ t=a := by
  by_cases h : t < a <;> by_cases h' : t=a <;> simp [cellSign,h,h'] at *

theorem cellSign_eq_two {a t : ℝ} : cellSign a t=2 ↔ a < t := by
  by_cases h : t < a
  · simp [cellSign,h,not_lt_of_ge h.le]
  · by_cases h' : t=a
    · simp [cellSign,h']
    · simp [cellSign,h,h',lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h')]

theorem cellInverse_mem_interior {m : ℕ} {p : CellPattern m} {s : Sigma m} (hs : s∈cellInterior p) :
    cellInverse p s ∈ Metric.ball 0 1 := by
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one]
  rintro (j|j)
  · change ‖realCompression 0 (sphereCoordinates (s j)).1‖<1
    apply abs_lt.mpr
    change realCompression 0 (sphereCoordinates (s j)).1∈Set.Ioo (-1:ℝ) 1
    rw [← realCompression_range 0]
    exact Set.mem_range_self _
  · change |unstretchCell p s j| < 1
    have hc := compressedLevel_bounds m
    have h := congrFun hs.2 j.val
    have hu : realCompression (cutLevel m) (sphereCoordinates (s j)).2∈Set.Ioo (-1:ℝ) 1 := by
      rw [← realCompression_range (cutLevel m)]
      exact Set.mem_range_self _
    unfold unstretchCell
    dsimp only
    split
    · rename_i he
      have ht : (sphereCoordinates (s j)).2 < cutLevel m := cellSign_eq_zero.mp (h.trans he)
      have hU := realCompression_strictMono (cutLevel m) ht
      apply abs_lt.mpr
      constructor
      · have hp : 0<2*(realCompression (cutLevel m) (sphereCoordinates (s j)).2+1)/(compressedLevel m+1) :=
          div_pos (by linarith [hu.1]) (by linarith [hc.1])
        linarith
      · have hq : 2*(realCompression (cutLevel m) (sphereCoordinates (s j)).2+1)/(compressedLevel m+1)<2 := by
          rw [div_lt_iff₀ (by linarith [hc.1])]
          change realCompression (cutLevel m) (sphereCoordinates (s j)).2 < compressedLevel m at hU
          linarith
        linarith
    · rename_i he
      have hp2 : p j=2 := by
        have h1 := j.property
        have := (p j).isLt
        omega
      have ht : cutLevel m<(sphereCoordinates (s j)).2 := cellSign_eq_two.mp (h.trans hp2)
      have hU := realCompression_strictMono (cutLevel m) ht
      change compressedLevel m < realCompression (cutLevel m) (sphereCoordinates (s j)).2 at hU
      apply abs_lt.mpr
      constructor
      · have hp : 0<2*(realCompression (cutLevel m) (sphereCoordinates (s j)).2-compressedLevel m)/(1-compressedLevel m) :=
          div_pos (by linarith) (by linarith [hc.2])
        linarith
      · have hq : 2*(realCompression (cutLevel m) (sphereCoordinates (s j)).2-compressedLevel m)/(1-compressedLevel m)<2 := by
          rw [div_lt_iff₀ (by linarith [hc.2])]
          linarith [hu.2]
        linarith

theorem cellChart_inverse {m : ℕ} {p : CellPattern m} {s : Sigma m} (hs : s∈cellInterior p) :
    cellChart p (cellInverse p s) = s := by
  funext j
  refine Eq.trans ?_ (sphereCoe_coordinates (hs.1 j))
  apply (sphereSquare_coe_iff _ _ _).mpr
  apply Prod.ext
  · rfl
  · change stretchCell p (cellInverse p s) j=realCompression (cutLevel m) (sphereCoordinates (s j)).2
    have hc := compressedLevel_bounds m
    unfold stretchCell
    split
    · rename_i h
      have h' := cellSign_eq_one.mp ((congrFun hs.2 j).trans h)
      simp [h',compressedLevel]
    · rename_i h
      unfold cellInverse unstretchCell
      dsimp only [Sum.elim_inr]
      split
      · rename_i h'
        field_simp [show compressedLevel m+1≠0 by linarith [hc.1]]
        ring
      · rename_i h'
        field_simp [show 1-compressedLevel m≠0 by linarith [hc.2]]
        ring

theorem stretchCell_strict {m : ℕ} (p : CellPattern m) {x : CellCoord p→ℝ}
    (hx : x ∈ Metric.ball 0 1) (j : Fin m) :
    stretchCell p x j∈Set.Ioo (-1:ℝ) 1 ∧
      (p j=0 → stretchCell p x j < compressedLevel m) ∧
      (p j=1 → stretchCell p x j=compressedLevel m) ∧
      (p j=2 → compressedLevel m < stretchCell p x j) := by
  have hc := compressedLevel_bounds m
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one] at hx
  unfold stretchCell
  split
  · rename_i h
    exact ⟨hc,by simp [h],fun _=>rfl,by simp [h]⟩
  · rename_i h
    have hu := abs_lt.mp (hx (Sum.inr ⟨j,h⟩))
    dsimp only
    split
    · rename_i h0
      have h1 : -1 < -1+(x (Sum.inr ⟨j,h⟩)+1)*(compressedLevel m+1)/2 := by
        have := mul_pos (show 0 < x (Sum.inr ⟨j,h⟩)+1 by linarith) (show 0 < compressedLevel m+1 by linarith [hc.1])
        linarith
      have h2 : -1+(x (Sum.inr ⟨j,h⟩)+1)*(compressedLevel m+1)/2 < compressedLevel m := by
        have := mul_pos (show 0<1-x (Sum.inr ⟨j,h⟩) by linarith) (show 0 < compressedLevel m+1 by linarith [hc.1])
        nlinarith
      exact ⟨⟨h1,h2.trans hc.2⟩,fun _=>h2,fun h' => (h h').elim,by simp [h0]⟩
    · rename_i h0
      have h2 : p j=2 := by omega
      have h1 : compressedLevel m < compressedLevel m+(x (Sum.inr ⟨j,h⟩)+1)*(1-compressedLevel m)/2 := by
        have := mul_pos (show 0 < x (Sum.inr ⟨j,h⟩)+1 by linarith) (show 0<1-compressedLevel m by linarith [hc.2])
        linarith
      have h3 : compressedLevel m+(x (Sum.inr ⟨j,h⟩)+1)*(1-compressedLevel m)/2<1 := by
        have := mul_pos (show 0<1-x (Sum.inr ⟨j,h⟩) by linarith) (show 0<1-compressedLevel m by linarith [hc.2])
        nlinarith
      exact ⟨⟨hc.1.trans h1,h3⟩,fun h'=> (h0 h').elim,fun h'=>(h h').elim,fun _=>h1⟩

theorem cellChart_mem_interior {m : ℕ} (p : CellPattern m) {x : CellCoord p→ℝ}
    (hx : x∈Metric.ball 0 1) : cellChart p x∈cellInterior p := by
  have hx' := (pi_norm_lt_iff zero_lt_one).mp (show ‖x‖<1 by simpa [Metric.mem_ball,dist_zero_right] using hx)
  have hr (j : Fin m) : (x (Sum.inl j),stretchCell p x j)∈Set.Ioo (-1:ℝ) 1 ×ˢ Set.Ioo (-1:ℝ) 1 :=
    ⟨abs_lt.mp (hx' _),(stretchCell_strict p hx j).1⟩
  have hn (j : Fin m) : cellChart p x j≠OnePoint.infty := fun h=> (sphereSquare_infty _).mp h (hr j)
  refine ⟨hn,?_⟩
  funext j
  obtain ⟨w,hw⟩ := (show (x (Sum.inl j),stretchCell p x j)∈Set.range (planeCompression (cutLevel m)) by
    rw [planeCompression_range]; exact hr j)
  have he : cellChart p x j=(w:Sphere) := (sphereSquare_coe_iff _ _ _).mpr hw.symm
  have hT : stretchCell p x j=realCompression (cutLevel m) w.2 := (congrArg Prod.snd hw).symm
  change cellSign (cutLevel m) (sphereCoordinates (cellChart p x j)).2=p j
  rw [he,sphereCoordinates_coe]
  have hs := stretchCell_strict p hx j
  rcases (show p j=0 ∨ p j=1 ∨ p j=2 by omega) with h0|h1|h2
  · rw [h0,cellSign_eq_zero]
    apply (realCompression_strictMono (cutLevel m)).lt_iff_lt.mp
    rw [← hT]
    exact hs.2.1 h0
  · rw [h1,cellSign_eq_one]
    apply (realCompression_strictMono (cutLevel m)).injective
    rw [← hT]
    exact hs.2.2.1 h1
  · rw [h2,cellSign_eq_two]
    apply (realCompression_strictMono (cutLevel m)).lt_iff_lt.mp
    rw [← hT]
    exact hs.2.2.2 h2

theorem cellInverse_chart_of_pattern {m : ℕ} {p : CellPattern m} {x : CellCoord p→ℝ}
    (h : cellChart p x∈cellInterior p) : cellInverse p (cellChart p x)=x := by
  have he (j : Fin m) : planeCompression (cutLevel m) (sphereCoordinates (cellChart p x j)) =
      (x (Sum.inl j),stretchCell p x j) :=
    ((sphereSquare_coe_iff _ _ _).mp (sphereCoe_coordinates (h.1 j)).symm).symm
  funext k
  rcases k with j|j
  · exact congrArg Prod.fst (he j)
  · change unstretchCell p (cellChart p x) j=x (Sum.inr j)
    unfold unstretchCell
    dsimp only
    rw [show realCompression (cutLevel m) (sphereCoordinates (cellChart p x j)).2=stretchCell p x j from congrArg Prod.snd (he j)]
    rw [stretchCell,dite_eq_right j.property]
    have hc := compressedLevel_bounds m
    split
    · field_simp [show compressedLevel m+1≠0 by linarith [hc.1]]; ring
    · field_simp [show 1-compressedLevel m≠0 by linarith [hc.2]]; ring

theorem cellInverse_chart {m : ℕ} {p : CellPattern m} {x : CellCoord p→ℝ}
    (hx : x∈Metric.ball 0 1) : cellInverse p (cellChart p x)=x :=
  cellInverse_chart_of_pattern (cellChart_mem_interior p hx)

theorem cellInterior_eq_image {m : ℕ} (p : CellPattern m) :
    cellInterior p=cellChart p '' Metric.ball 0 1 := by
  ext s
  constructor
  · intro hs
    exact ⟨cellInverse p s,cellInverse_mem_interior hs,cellChart_inverse hs⟩
  · rintro ⟨x,hx,rfl⟩
    exact cellChart_mem_interior p hx

theorem cellInterior_subset_closed {m : ℕ} (p : CellPattern m) : cellInterior p⊆cellClosed p := by
  rw [cellInterior_eq_image]
  exact Set.image_mono Metric.ball_subset_closedBall

theorem stretchCell_relation {m : ℕ} (p : CellPattern m) (x : Cube (CellCoord p)) (j : Fin m) :
    (p j=0 → stretchCell p x.val j ≤ compressedLevel m) ∧
    (p j=1 → stretchCell p x.val j=compressedLevel m) ∧
    (p j=2 → compressedLevel m ≤ stretchCell p x.val j) := by
  have hc := compressedLevel_bounds m
  unfold stretchCell
  split
  · rename_i h
    simp [h]
  · rename_i h
    have hnorm : ‖x.val‖≤1 := by
      have h : dist x.val 0 ≤ (1:ℝ) := x.property
      rwa [dist_zero_right] at h
    have hu := abs_le.mp ((norm_le_pi_norm (x.val) (Sum.inr ⟨j,h⟩)).trans hnorm)
    dsimp only
    split
    · rename_i h0
      refine ⟨fun _=>?_,fun h'=> (h h').elim,by simp [h0]⟩
      nlinarith [mul_nonneg (show 0≤1-x.val (Sum.inr ⟨j,h⟩) by linarith) (show 0 ≤ compressedLevel m+1 by linarith [hc.1])]
    · rename_i h0
      refine ⟨fun h' => (h0 h').elim,fun h'=>(h h').elim,fun _=>?_⟩
      nlinarith [mul_nonneg (show 0 ≤ x.val (Sum.inr ⟨j,h⟩)+1 by linarith) (show 0≤1-compressedLevel m by linarith [hc.2])]

theorem cellChart_pattern_specializes {m : ℕ} (p : CellPattern m) (x : Cube (CellCoord p))
    (h : ∀ j, cellChart p x.val j≠OnePoint.infty) :
    ∀ j, pointPattern (cellChart p x.val) j = p j ∨ pointPattern (cellChart p x.val) j=1 := by
  intro j
  have he : stretchCell p x.val j=realCompression (cutLevel m) (sphereCoordinates (cellChart p x.val j)).2 :=
    congrArg Prod.snd ((sphereSquare_coe_iff _ _ _).mp (sphereCoe_coordinates (h j)).symm)
  have hst := stretchCell_relation p x j
  rcases (show p j=0 ∨ p j=1 ∨ p j=2 by omega) with h0|h1|h2
  · have ht : (sphereCoordinates (cellChart p x.val j)).2 ≤ cutLevel m := by
      apply (realCompression_strictMono _).le_iff_le.mp
      rw [← he]
      exact hst.1 h0
    rcases lt_or_eq_of_le ht with hlt|heq
    · left; exact (cellSign_eq_zero.mpr hlt).trans h0.symm
    · right; exact cellSign_eq_one.mpr heq
  · right
    apply cellSign_eq_one.mpr
    apply (realCompression_strictMono _).injective
    rw [← he]
    exact hst.2.1 h1
  · have ht : cutLevel m≤(sphereCoordinates (cellChart p x.val j)).2 := by
      apply (realCompression_strictMono _).le_iff_le.mp
      rw [← he]
      exact hst.2.2 h2
    rcases lt_or_eq_of_le ht with hlt|heq
    · left; exact (cellSign_eq_two.mpr hlt).trans h2.symm
    · right; exact cellSign_eq_one.mpr heq.symm

theorem cellDim_strict_of_specializes {m : ℕ} {p q : CellPattern m}
    (h : ∀ j, q j=p j ∨ q j=1) (hne : q≠p) : cellDim q < cellDim p := by
  have hh : ∃ j, p j≠1 ∧ q j=1 := by
    by_contra! hn
    apply hne
    funext j
    rcases h j with he|he
    · exact he
    · have hp : p j=1 := by
        by_contra hp
        exact hn j hp he
      exact he.trans hp.symm
  let f : {j : Fin m // q j≠1}→{j : Fin m // p j≠1} := fun j=>⟨j.val,by
    rcases h j with he|he
    · exact fun hp=>j.property (he.trans hp)
    · exact (j.property he).elim⟩
  have hf : Function.Injective f := fun x y hxy=>Subtype.ext (congrArg (fun a : {j : Fin m // p j≠1}=>a.val) hxy)
  obtain ⟨j,hp,hq⟩ := hh
  have hsurj : ¬Function.Surjective f := by
    intro hsurj
    obtain ⟨k,hk⟩ := hsurj ⟨j,hp⟩
    have he := congrArg (fun a : {j : Fin m // p j≠1}=>a.val) hk
    exact k.property (he ▸ hq)
  unfold cellDim
  simp only [Fintype.card_sum]
  exact Nat.add_lt_add_left (Fintype.card_lt_of_injective_not_surjective f hf hsurj) _

theorem cellChart_boundary_lower {m : ℕ} (p : CellPattern m) (x : Cube (CellCoord p))
    (hx : ‖x.val‖=1) (hZ : cellChart p x.val∉cutZeroSet m) :
    cellDim (pointPattern (cellChart p x.val)) < cellDim p := by
  have hf (j : Fin m) : cellChart p x.val j≠OnePoint.infty := fun h=>hZ (Or.inl ⟨j,h⟩)
  have h := cellChart_pattern_specializes p x hf
  apply cellDim_strict_of_specializes h
  intro he
  have hMem : cellChart p x.val∈cellInterior p := ⟨hf,he⟩
  have hc := cellInverse_mem_interior hMem
  rw [cellInverse_chart_of_pattern hMem] at hc
  simp [Metric.mem_ball,dist_zero_right,hx] at hc

theorem cellInterior_off_zero {m : ℕ} (p : CellPattern m) {s : Sigma m} (hs : s∈cellInterior p) :
    s∉cutZeroSet m ↔ cellPositive p := by
  constructor
  · intro hZ
    have hh : ∃ j, cutLevel m < (sphereCoordinates (s j)).2 := by
      by_contra! H
      exact hZ (Or.inr H)
    obtain ⟨j,hj⟩ := hh
    exact ⟨j,(congrFun hs.2 j).symm.trans (cellSign_eq_two.mpr hj)⟩
  · rintro ⟨j,hj⟩ hZ
    rcases hZ with h|h
    · obtain ⟨k,hk⟩ := h
      exact hs.1 k hk
    · have hj' := cellSign_eq_two.mp ((congrFun hs.2 j).trans hj)
      exact not_lt_of_ge (h j) hj'

theorem cutZeroSet_closed (m : ℕ) : IsClosed (cutZeroSet m) := by
  rw [← isOpen_compl_iff]
  have hfinite : IsOpen ({s : Sigma m | ∀ j, s j≠OnePoint.infty} : Set (Sigma m)) := by
    rw [show ({s : Sigma m | ∀ j, s j≠OnePoint.infty} : Set (Sigma m)) = ⋂ j : Fin m, (fun s : Sigma m=>s j) ⁻¹' ({OnePoint.infty} : Set Sphere)ᶜ from by ext; simp]
    exact isOpen_iInter_of_finite fun j=>isOpen_compl_singleton.preimage (continuous_apply j)
  have he : (cutZeroSet m)ᶜ = {s : Sigma m | ∀ j, s j≠OnePoint.infty} ∩
      ⋃ j : Fin m, (fun s : Sigma m=>s j) ⁻¹' ((↑) '' {x : ℝ×ℝ | cutLevel m < x.2} : Set Sphere) := by
    ext s
    constructor
    · intro hs
      change s∉cutZeroSet m at hs
      have hf : ∀ j, s j≠OnePoint.infty := fun j hj=>hs (Or.inl ⟨j,hj⟩)
      refine ⟨hf,Set.mem_iUnion.mpr ?_⟩
      have h : ∃ j, cutLevel m < (sphereCoordinates (s j)).2 := by
        by_contra! H
        exact hs (Or.inr H)
      obtain ⟨j,hj⟩ := h
      exact ⟨j,sphereCoordinates (s j),hj,sphereCoe_coordinates (hf j)⟩
    · rintro ⟨hf,hj⟩ hZ
      obtain ⟨j,y,hy,he⟩ := Set.mem_iUnion.mp hj
      rcases hZ with h|h
      · obtain ⟨k,hk⟩ := h
        exact hf k hk
      · have hh := h j
        change (y:Sphere)=s j at he
        rw [← he,sphereCoordinates_coe] at hh
        exact not_lt_of_ge hh hy
  rw [he]
  exact hfinite.inter (isOpen_iUnion fun j=> (OnePoint.isOpenMap_coe _ (isOpen_lt continuous_const continuous_snd)).preimage (continuous_apply j))

theorem cellCoordinates_continuous {m : ℕ} (p : CellPattern m) (j : Fin m) :
    Continuous fun s : cellInterior p=>sphereCoordinates (s.val j) := by
  apply OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
  have he : ((fun x : ℝ×ℝ=>(x:Sphere)) ∘ fun s : cellInterior p=>sphereCoordinates (s.val j)) =
      (fun s : cellInterior p=>s.val j) := by
    funext s
    exact sphereCoe_coordinates (s.property.1 j)
  rw [he]
  exact (continuous_apply j).comp continuous_subtype_val

theorem cellInverse_continuous {m : ℕ} (p : CellPattern m) :
    Continuous fun s : cellInterior p=>cellInverse p s.val := by
  apply continuous_pi
  rintro (j|j)
  · exact (realCompression_openEmbedding 0).continuous.comp (cellCoordinates_continuous p j).fst
  · change Continuous fun s : cellInterior p=>unstretchCell p s.val j
    have hu : Continuous fun s : cellInterior p=>realCompression (cutLevel m) (sphereCoordinates (s.val j)).2 :=
      (realCompression_openEmbedding _).continuous.comp (cellCoordinates_continuous p j.val).snd
    unfold unstretchCell
    by_cases h : p j=0
    · simp only [h,ite_true]
      exact ((continuous_const.mul (hu.add continuous_const)).div_const _).sub continuous_const
    · simp only [h,ite_false]
      exact ((continuous_const.mul (hu.sub continuous_const)).div_const _).sub continuous_const

def cellInteriorHomeomorph {m : ℕ} (p : CellPattern m) : CubeInterior (CellCoord p) ≃ₜ cellInterior p where
  toFun x := ⟨cellChart p x.val,cellChart_mem_interior p x.property⟩
  invFun s := ⟨cellInverse p s.val,cellInverse_mem_interior s.property⟩
  left_inv x := Subtype.ext (cellInverse_chart x.property)
  right_inv s := Subtype.ext (cellChart_inverse s.property)
  continuous_toFun := ((cellChart_continuous p).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (cellInverse_continuous p).subtype_mk _

end Novikov.Cut
