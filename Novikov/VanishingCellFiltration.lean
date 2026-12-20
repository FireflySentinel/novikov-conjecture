module

public import Novikov.VanishingCellCharts
public import Novikov.VanishingAttach
public import Novikov.VanishingSections
public import Novikov.VanishingMatching

@[expose] public section

noncomputable section

open Bost WithLp Set Filter Topology Metric
open scoped Classical Matrix Pointwise

namespace Novikov.Cut

def cutSkeleton (m k : ℕ) : Set (Sigma m) := cutZeroSet m ∪
  {s | s∉cutZeroSet m ∧ cellDim (pointPattern s)≤k}

theorem cutSkeleton_mono {m k l : ℕ} (h : k≤l) : cutSkeleton m k⊆cutSkeleton m l := by
  rintro s (hs|⟨hs,hk⟩)
  · exact Or.inl hs
  · exact Or.inr ⟨hs,hk.trans h⟩

theorem cutSkeleton_zero (m : ℕ) : cutSkeleton m 0=cutZeroSet m := by
  ext s
  constructor
  · rintro (hs|⟨hs,hk⟩)
    · exact hs
    · exfalso
      obtain ⟨j,hj⟩ := cutLabels_exists_active hs
      have hdim : 0<cellDim (pointPattern s) := Fintype.card_pos_iff.mpr ⟨Sum.inl j⟩
      omega
  · exact Or.inl

theorem cellDim_le_twice {m : ℕ} (p : CellPattern m) : cellDim p≤2*m := by
  have h := Fintype.card_le_of_injective (fun j : {j : Fin m // p j≠1} => j.val) Subtype.val_injective
  unfold cellDim
  simp only [Fintype.card_sum,Fintype.card_fin] at *
  omega

theorem cutSkeleton_full (m : ℕ) : cutSkeleton m (2*m)=Set.univ := by
  ext s
  constructor
  · exact fun _=>Set.mem_univ _
  · intro _
    by_cases hs : s∈cutZeroSet m
    · exact Or.inl hs
    · exact Or.inr ⟨hs,cellDim_le_twice _⟩

theorem cellChart_in_skeleton {m k : ℕ} {p : CellPattern m} (hp : cellDim p≤k) (x : Cube (CellCoord p)) :
    cellChart p x.val∈cutSkeleton m k := by
  by_cases hZ : cellChart p x.val∈cutZeroSet m
  · exact Or.inl hZ
  · refine Or.inr ⟨hZ,?_⟩
    have hn : ‖x.val‖≤1 := by have h : dist x.val 0 ≤ (1:ℝ) := x.property; rwa [dist_zero_right] at h
    rcases lt_or_eq_of_le hn with hlt|heq
    · have he := (cellChart_mem_interior p (show x.val∈Metric.ball 0 1 by simpa [Metric.mem_ball,dist_zero_right] using hlt)).2
      rwa [he]
    · exact (cellChart_boundary_lower p x heq hZ).le.trans hp

theorem cutSkeleton_eq_closed (m k : ℕ) : cutSkeleton m k=cutZeroSet m ∪
    ⋃ p : {p : CellPattern m // cellPositive p ∧ cellDim p≤k}, cellClosed p.val := by
  ext s
  constructor
  · rintro (hZ|⟨hZ,hk⟩)
    · exact Or.inl hZ
    · have hF : ∀ j, s j≠OnePoint.infty := fun j h=>hZ (Or.inl ⟨j,h⟩)
      have hi : s∈cellInterior (pointPattern s) := ⟨hF,rfl⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨pointPattern s,(cellInterior_off_zero _ hi).mp hZ,hk⟩,cellInterior_subset_closed _ hi⟩)
  · rintro (hZ|h)
    · exact Or.inl hZ
    · obtain ⟨p,x,hx,rfl⟩ := Set.mem_iUnion.mp h
      exact cellChart_in_skeleton p.property.2 ⟨x,hx⟩

theorem cutSkeleton_closed (m k : ℕ) : IsClosed (cutSkeleton m k) := by
  rw [cutSkeleton_eq_closed]
  exact (cutZeroSet_closed m).union (isClosed_iUnion_of_finite fun p=>cellClosed_closed p.val)

abbrev CutCell (m k : ℕ) := {p : CellPattern m // cellPositive p ∧ cellDim p=k+1}

def cutAttachment (m k : ℕ) : CellAttachment (Sigma m) (CutCell m k) where
  previous := cutSkeleton m k
  previous_closed := cutSkeleton_closed m k
  coord p := CellCoord p.val
  chart p := ⟨fun x=>cellChart p.val x.val,(cellChart_continuous _).comp continuous_subtype_val⟩
  boundary p x hx := by
    by_cases hZ : cellChart p.val x.val∈cutZeroSet m
    · exact Or.inl hZ
    · refine Or.inr ⟨hZ,?_⟩
      change cellDim (pointPattern (cellChart p.val x.val))≤k
      have hh := cellChart_boundary_lower p.val x hx hZ
      rw [p.property.2] at hh
      omega
  interior p x hx := by
    have hi := cellChart_mem_interior p.val (show x.val∈Metric.ball 0 1 by simpa [Metric.mem_ball,dist_zero_right] using hx)
    have hZ := (cellInterior_off_zero _ hi).mpr p.property.1
    rintro (h|⟨_,hd⟩)
    · exact hZ h
    · change cellDim (pointPattern (cellChart p.val x.val))≤k at hd
      rw [hi.2,p.property.2] at hd
      omega
  interior_unique p q x y hx hy he := by
    have hp := cellChart_mem_interior p.val (show x.val∈Metric.ball 0 1 by simpa [Metric.mem_ball,dist_zero_right] using hx)
    have hq := cellChart_mem_interior q.val (show y.val∈Metric.ball 0 1 by simpa [Metric.mem_ball,dist_zero_right] using hy)
    have hEq : p=q := by
      apply Subtype.ext
      exact hp.2.symm.trans ((congrArg pointPattern he).trans hq.2)
    subst q
    have hxy : x.val=y.val := (cellInverse_chart_of_pattern hp).symm.trans ((congrArg (cellInverse p.val) he).trans (cellInverse_chart_of_pattern hq))
    exact congrArg (fun u=>⟨p,u⟩ : Cube _→Σ p : CutCell m k,Cube (CellCoord p.val)) (Subtype.ext hxy)

theorem cutAttachment_attached (m k : ℕ) : (cutAttachment m k).attached = cutSkeleton m (k+1) := by
  ext s
  constructor
  · rintro (hs|h)
    · exact cutSkeleton_mono (Nat.le_succ _) hs
    · obtain ⟨p,x,rfl⟩ := Set.mem_iUnion.mp h
      exact cellChart_in_skeleton p.property.2.le x
  · rintro (hZ|⟨hZ,hd⟩)
    · exact Or.inl (Or.inl hZ)
    · by_cases hk : cellDim (pointPattern s)≤k
      · exact Or.inl (Or.inr ⟨hZ,hk⟩)
      · have hf : ∀ j, s j≠OnePoint.infty := fun j h=>hZ (Or.inl ⟨j,h⟩)
        have hi : s∈cellInterior (pointPattern s) := ⟨hf,rfl⟩
        let p : CutCell m k := ⟨pointPattern s,(cellInterior_off_zero _ hi).mp hZ,by omega⟩
        have hx := cellInverse_mem_interior hi
        exact Or.inr (Set.mem_iUnion.mpr ⟨p,⟨cellInverse p.val s,Metric.ball_subset_closedBall hx⟩,cellChart_inverse hi⟩)

theorem cutAttachment_chart_interior {m k : ℕ} (p : CutCell m k) (x : Cube (CellCoord p.val))
    (h : (cutAttachment m k).chart p x∉(cutAttachment m k).previous) : x.val∈Metric.ball 0 1 := by
  have hn := ((cutAttachment m k).chart_interior_iff p x).mp h
  change ‖x.val‖<1 at hn
  rw [Metric.mem_ball,dist_zero_right]
  exact hn

section Matching

variable {G A ι : Type*} [Group G] [Fintype ι]
  [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} [α.PreservesStar]

local notation "Mtx" => Matrix ι ι (CrossedProduct α)

def cellLabels {m : ℕ} (p : CellPattern m) (z : ι→EFin G) (i : ι) (j : Fin m) : Set G :=
  if p j=0 then Set.univ else (topSet (z i) (j.val+1) : Set G)

omit [Group G] [Fintype ι] in
theorem cellLabels_interior {m : ℕ} (p : CellPattern m) (z : ι→EFin G) {s : Sigma m}
    (hs : s∈cellInterior p) : cutLabels z s=cellLabels p z := by
  funext i j
  unfold cutLabels cellLabels
  have h := congrFun hs.2 j
  by_cases hp : p j=0
  · have hlt := cellSign_eq_zero.mp (h.trans hp)
    have hact : ¬cutActive s j := fun h' => not_lt_of_ge h'.2 hlt
    simp [hact,hp]
  · have hact : cutActive s j := by
      refine ⟨hs.1,le_of_not_gt fun hlt=>hp (h.symm.trans (cellSign_eq_zero.mpr hlt))⟩
    simp [hact,hp]

omit [Fintype ι] [α.PreservesStar] in
theorem cellLabels_face_match {m : ℕ} (p : CellPattern m) (z : ι→EFin G) {s : Sigma m}
    (hs : ∀ j, s j≠OnePoint.infty) (hsp : ∀ j, pointPattern s j=p j ∨ pointPattern s j=1)
    {a : Mtx} (ha : CrossedProduct.Matches α (cutLabels z s) a) :
    CrossedProduct.Matches α (cellLabels p z) a := by
  intro i k g h
  apply ha i k g
  intro he
  apply h
  funext j
  by_cases hp : p j=0
  · simp [cellLabels,hp]
  · have hs0 : pointPattern s j≠0 := by
      rcases hsp j with heq|heq
      · exact heq.symm ▸ hp
      · simp [heq]
    have hact : cutActive s j := ⟨hs,le_of_not_gt fun hlt=>hs0 (cellSign_eq_zero.mpr hlt)⟩
    have he' := congrFun he j
    change g • cutLabels z s k j = cutLabels z s i j at he'
    simpa [cutLabels,hact,cellLabels,hp] using he'

def cellMatching {m : ℕ} (p : CellPattern m) (z : ι→EFin G) : NonUnitalStarSubalgebra ℂ Mtx :=
  CrossedProduct.matchingAlgebra α (cellLabels p z)

instance cellMatchingContinuousStar {m : ℕ} (p : CellPattern m) (z : ι→EFin G) :
    ContinuousStar (cellMatching (α:=α) p z) where
  continuous_star := (continuous_star.comp continuous_subtype_val).subtype_mk _

theorem cellMatching_vanishes {m : ℕ} (p : CellPattern m) (z : ι→EFin G) (hp : cellPositive p)
    (hv : ∀ H : Subgroup G, Finite H → Subsingleton (ReducedRationalWitt (CrossedProduct (α.restrict H.subtype)))) :
    Subsingleton (ReducedRationalWitt (cellMatching (α:=α) p z)) := by
  have hx : (0 : CellCoord p→ℝ)∈Metric.ball 0 1 := by simp
  have hi := cellChart_mem_interior p hx
  have hz := (cellInterior_off_zero _ hi).mpr hp
  have he := cellLabels_interior p z hi
  have hh := cutLabels_matrix_vanishes (α:=α) z hz hv
  unfold cellMatching
  rwa [he] at hh

def cutSkeletonIdeal {m : ℕ} (z : ι→EFin G) (k : ℕ) :
    NonUnitalStarSubalgebra ℂ C(cutSkeleton m k,Mtx) :=
  matchingSectionIdeal α (fun s=>cutLabels z s.val) {s | s.val∈cutZeroSet m}

def skeletonRestrict {m : ℕ} (z : ι→EFin G) (k : ℕ) :
    cutSkeletonIdeal (m:=m) (α:=α) z (k+1) →⋆ₙₐ[ℂ] cutSkeletonIdeal (m:=m) (α:=α) z k where
  toFun a := ⟨a.val.comp ⟨Set.inclusion (cutSkeleton_mono (Nat.le_succ k)),continuous_inclusion _⟩,
    ⟨fun s=>a.property.1 ⟨s.val,cutSkeleton_mono (Nat.le_succ k) s.property⟩,
      fun s hs=>a.property.2 ⟨s.val,cutSkeleton_mono (Nat.le_succ k) s.property⟩ hs⟩⟩
  map_zero' := by apply Subtype.ext; ext s i j g; rfl
  map_add' _ _ := by apply Subtype.ext; ext s i j g; rfl
  map_mul' _ _ := by apply Subtype.ext; ext s i j g; rfl
  map_smul' _ _ := by apply Subtype.ext; ext s i j g; rfl
  map_star' _ := by apply Subtype.ext; ext s i j g; rfl

def attachmentToSkeleton {m k : ℕ} : (cutAttachment m k).attached→cutSkeleton m (k+1) :=
  Set.inclusion ((cutAttachment_attached m k).le)

def skeletonToAttachment {m k : ℕ} : cutSkeleton m (k+1)→(cutAttachment m k).attached :=
  Set.inclusion ((cutAttachment_attached m k).ge)

theorem skeletonToAttachment_continuous {m k : ℕ} : Continuous (skeletonToAttachment (m:=m) (k:=k)) :=
  continuous_inclusion ((cutAttachment_attached m k).ge)

theorem cellBoundary_match {m : ℕ} (z : ι→EFin G) (k : ℕ) (p : CutCell m k)
    (f : cutSkeletonIdeal (m:=m) (α:=α) z k) (u : CubeBoundary (CellCoord p.val)) :
    f.val ((cutAttachment m k).boundaryMap p u)∈cellMatching (α:=α) p.val z := by
  let s := (cutAttachment m k).boundaryMap p u
  by_cases hZ : s.val∈cutZeroSet m
  · rw [f.property.2 s hZ]
    exact (cellMatching p.val z).zero_mem
  · have hF : ∀ j, s.val j≠OnePoint.infty := fun j hj=>hZ (Or.inl ⟨j,hj⟩)
    let x : Cube (CellCoord p.val) := ⟨u.val,by have h : dist u.val 0=1 := u.property; exact h.le⟩
    exact cellLabels_face_match p.val z hF (cellChart_pattern_specializes p.val x hF) (f.property.1 s)

open scoped Matrix.Norms.Elementwise in
theorem skeletonRestrict_surjective {m : ℕ} (z : ι→EFin G) (k : ℕ) :
    Function.Surjective (skeletonRestrict (m:=m) (α:=α) z k) := by
  intro f
  let D := cutAttachment m k
  let _ : NormedSpace ℝ Mtx := NormedSpace.restrictScalars ℝ ℂ Mtx
  let g : C(D.attached,Mtx) := D.extend f.val
  have hg (p : CutCell m k) (x : Cube (CellCoord p.val)) :
      g (D.chartIn p x)∈cellMatching (α:=α) p.val z :=
    D.extend_cell_mem f.val p ((cellMatching (α:=α) p.val z).toSubmodule.restrictScalars ℝ)
      (cellBoundary_match z k p f) x
  let H : C(cutSkeleton m (k+1),Mtx) := g.comp ⟨skeletonToAttachment,skeletonToAttachment_continuous⟩
  have hOld (s : cutSkeleton m (k+1)) (hs : s.val∈cutSkeleton m k) : H s = f.val ⟨s.val,hs⟩ :=
    D.extend_old f.val ⟨s.val,hs⟩
  refine ⟨⟨H,⟨?_,?_⟩⟩,?_⟩
  · intro s
    by_cases hs : s.val∈cutSkeleton m k
    · rw [hOld s hs]
      exact f.property.1 ⟨s.val,hs⟩
    · let y := skeletonToAttachment s
      rcases y.property with h|h
      · exact (hs h).elim
      · obtain ⟨p,x,hx⟩ := Set.mem_iUnion.mp h
        have hpt := cutAttachment_chart_interior p x (fun h'=>hs (hx ▸ h'))
        have hi : y.val∈cellInterior p.val := hx ▸ cellChart_mem_interior p.val hpt
        have he := cellLabels_interior p.val z hi
        change CrossedProduct.Matches α (cutLabels z y.val) (g y)
        rw [he]
        exact (show D.chartIn p x=y from Subtype.ext hx) ▸ hg p x
  · intro s hs
    rw [hOld s (Or.inl hs)]
    exact f.property.2 ⟨s.val,Or.inl hs⟩ hs
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro s
    exact hOld ⟨s.val,cutSkeleton_mono (Nat.le_succ _) s.property⟩ s.property

def cellSuspension {m : ℕ} (z : ι→EFin G) (p : CellPattern m) :
    NonUnitalStarSubalgebra ℂ C(Cube (CellCoord p),Mtx) :=
  matchingSectionIdeal α (fun _=>cellLabels p z) {x | ‖x.val‖=1}

def skeletonKernel {m : ℕ} (z : ι→EFin G) (k : ℕ) :=
  LTheory.nonUnitalKernel (skeletonRestrict (m:=m) (α:=α) z k)

theorem skeletonKernel_old_zero {m : ℕ} (z : ι→EFin G) (k : ℕ) (a : skeletonKernel (m:=m) (α:=α) z k)
    (s : cutSkeleton m k) : a.val.val ⟨s.val,cutSkeleton_mono (Nat.le_succ k) s.property⟩=0 := by
  exact congrArg (fun x : cutSkeletonIdeal (m:=m) (α:=α) z k=>x.val s) a.property

def restrictCell {m : ℕ} (z : ι→EFin G) (k : ℕ) (a : skeletonKernel (m:=m) (α:=α) z k) (p : CutCell m k) :
    cellSuspension (α:=α) z p.val := by
  let D := cutAttachment m k
  let xmap : C(Cube (CellCoord p.val),cutSkeleton m (k+1)) :=
    ⟨fun x=>attachmentToSkeleton (D.chartIn p x),(continuous_inclusion _).comp (D.chartIn_continuous p)⟩
  refine ⟨a.val.val.comp xmap,⟨?_,?_⟩⟩
  · intro x
    by_cases h : D.chart p x∈D.previous
    · have h0 := skeletonKernel_old_zero (m:=m) z k a ⟨D.chart p x,h⟩
      change CrossedProduct.Matches α (cellLabels p.val z) (a.val.val (xmap x))
      rw [show a.val.val (xmap x)=0 from h0]
      exact (cellMatching p.val z).zero_mem
    · have hx := cutAttachment_chart_interior p x h
      have he := cellLabels_interior p.val z (cellChart_mem_interior p.val hx)
      change CrossedProduct.Matches α (cellLabels p.val z) (a.val.val (xmap x))
      rw [← he]
      exact a.val.property.1 (xmap x)
  · intro x hx
    exact skeletonKernel_old_zero (m:=m) z k a ⟨D.chart p x,D.boundary p x hx⟩

theorem cellSuspension_old_zero {m : ℕ} (z : ι→EFin G) (k : ℕ)
    (b : ∀ p : CutCell m k, cellSuspension (α:=α) z p.val)
    (p : CutCell m k) (x : Cube (CellCoord p.val))
    (h : (cutAttachment m k).chart p x∈(cutAttachment m k).previous) : (b p).val x=0 := by
  apply (b p).property.2
  have hle := (cutAttachment m k).cube_mem_norm p x
  exact le_antisymm hle (le_of_not_gt (fun hh=>(cutAttachment m k).interior p x hh h))

def glueCellFunctions {m : ℕ} (z : ι→EFin G) (k : ℕ)
    (b : ∀ p : CutCell m k, cellSuspension (α:=α) z p.val) : C(cutSkeleton m (k+1),Mtx) :=
  let D := cutAttachment m k
  (D.patch (ContinuousMap.const _ 0) (fun p=>(b p).val) (fun p x h=>cellSuspension_old_zero z k b p x h)).comp
    ⟨skeletonToAttachment,skeletonToAttachment_continuous⟩

theorem glueCellFunctions_old {m : ℕ} (z : ι→EFin G) (k : ℕ)
    (b : ∀ p : CutCell m k, cellSuspension (α:=α) z p.val) (s : cutSkeleton m k) :
    glueCellFunctions (m:=m) z k b ⟨s.val,cutSkeleton_mono (Nat.le_succ k) s.property⟩=0 :=
  (cutAttachment m k).patch_old (ContinuousMap.const _ 0) (fun p=>(b p).val) (fun p x h=>cellSuspension_old_zero z k b p x h) s

theorem glueCellFunctions_chart {m : ℕ} (z : ι→EFin G) (k : ℕ)
    (b : ∀ p : CutCell m k, cellSuspension (α:=α) z p.val) (p : CutCell m k)
    (x : Cube (CellCoord p.val)) :
    glueCellFunctions (m:=m) z k b (attachmentToSkeleton ((cutAttachment m k).chartIn p x))=(b p).val x :=
  (cutAttachment m k).patch_cell (ContinuousMap.const _ 0) (fun p=>(b p).val) (fun p x h=>cellSuspension_old_zero z k b p x h) p x

def glueCellKernel {m : ℕ} (z : ι→EFin G) (k : ℕ)
    (b : ∀ p : CutCell m k, cellSuspension (α:=α) z p.val) : skeletonKernel (m:=m) (α:=α) z k := by
  let D := cutAttachment m k
  let H := glueCellFunctions (m:=m) z k b
  have hOld (s : cutSkeleton m (k+1)) (hs : s.val∈cutSkeleton m k) : H s=0 :=
    glueCellFunctions_old (m:=m) z k b ⟨s.val,hs⟩
  refine ⟨⟨H,⟨?_,?_⟩⟩,?_⟩
  · intro s
    by_cases hs : s.val∈cutSkeleton m k
    · rw [hOld s hs]
      exact (CrossedProduct.matchingAlgebra α (cutLabels z s.val)).zero_mem
    · let y := skeletonToAttachment s
      rcases y.property with h|h
      · exact (hs h).elim
      · obtain ⟨p,x,hx⟩ := Set.mem_iUnion.mp h
        have hpt := cutAttachment_chart_interior p x (fun h'=>hs (hx ▸ h'))
        have hi : s.val∈cellInterior p.val := hx ▸ cellChart_mem_interior p.val hpt
        change CrossedProduct.Matches α (cutLabels z s.val) (H s)
        rw [cellLabels_interior p.val z hi]
        have hsEq : attachmentToSkeleton (D.chartIn p x)=s := Subtype.ext hx
        rw [← hsEq]
        exact (show H (attachmentToSkeleton (D.chartIn p x))∈cellMatching (α:=α) p.val z from
          by rw [show H (attachmentToSkeleton (D.chartIn p x))=(b p).val x from glueCellFunctions_chart (m:=m) z k b p x]; exact (b p).property.1 x)
  · intro s hs
    exact hOld s (Or.inl hs)
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro s
    exact hOld ⟨s.val,cutSkeleton_mono (Nat.le_succ _) s.property⟩ s.property

theorem restrictCell_glue {m : ℕ} (z : ι→EFin G) (k : ℕ)
    (b : ∀ p : CutCell m k, cellSuspension (α:=α) z p.val) (p : CutCell m k) :
    restrictCell (m:=m) z k (glueCellKernel (m:=m) z k b) p=b p := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  exact glueCellFunctions_chart (m:=m) z k b p x

theorem glueCell_restrict {m : ℕ} (z : ι→EFin G) (k : ℕ) (a : skeletonKernel (m:=m) (α:=α) z k) :
    glueCellKernel (m:=m) z k (restrictCell (m:=m) z k a)=a := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousMap.ext
  intro s
  change glueCellFunctions (m:=m) z k (restrictCell (m:=m) z k a) s=a.val.val s
  by_cases hs : s.val∈cutSkeleton m k
  · rw [show glueCellFunctions (m:=m) z k (restrictCell (m:=m) z k a) s=0 from glueCellFunctions_old (m:=m) z k _ ⟨s.val,hs⟩]
    exact (skeletonKernel_old_zero (m:=m) z k a ⟨s.val,hs⟩).symm
  · let y := skeletonToAttachment s
    rcases y.property with h|h
    · exact (hs h).elim
    · obtain ⟨p,x,hx⟩ := Set.mem_iUnion.mp h
      have he : attachmentToSkeleton ((cutAttachment m k).chartIn p x)=s := Subtype.ext hx
      rw [← he]
      exact glueCellFunctions_chart (m:=m) z k (restrictCell (m:=m) z k a) p x

def cutSkeletonKernelEquiv {m : ℕ} (z : ι→EFin G) (k : ℕ) :
    skeletonKernel (m:=m) (α:=α) z k ≃⋆ₐ[ℂ] (∀ p : CutCell m k, cellSuspension (α:=α) z p.val) where
  toFun := restrictCell (m:=m) z k
  invFun := glueCellKernel (m:=m) z k
  left_inv := glueCell_restrict (m:=m) z k
  right_inv b := funext (restrictCell_glue (m:=m) z k b)
  map_add' a b := by funext p; apply Subtype.ext; ext x i j g; rfl
  map_mul' a b := by funext p; apply Subtype.ext; ext x i j g; rfl
  map_smul' _ _ := by funext p; apply Subtype.ext; ext x i j g; rfl
  map_star' _ := by funext p; apply Subtype.ext; ext x i j g; rfl

end Matching
end Novikov.Cut
