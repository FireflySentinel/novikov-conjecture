module

public import Novikov.Microbundle.Basic
public import Novikov.Microbundle.DiffBundle
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov

open TopologicalMicrobundle

section Charts

variable {m n : ℕ} {M E : Type*} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace m) M]
  [TopologicalSpace E] [ChartedSpace (ModelProd
    (ModelProd (EuclideanHalfSpace 1) (ManifoldHalfSpace m)) (Fin n → ℝ)) E]

abbrev cylinderModel (m : ℕ) := (𝓡∂ 1).prod (manifoldModel m)

variable (m) in
structure IsSmoothChartOver (ζ : TopologicalMicrobundle (unitInterval × M) E (Fin n → ℝ))
    (k : OpenPartialHomeomorph E ((unitInterval × M) × (Fin n → ℝ)))
    (A : Set (unitInterval × M)) : Prop where
  fst_eq : ∀ z ∈ k.source, (k z).1 = ζ.projection z
  smooth : ContMDiffOn ((cylinderModel m).prod 𝓘(ℝ, Fin n → ℝ)) ((cylinderModel m).prod 𝓘(ℝ, Fin n → ℝ)) ∞ k k.source
  smooth_symm : ContMDiffOn ((cylinderModel m).prod 𝓘(ℝ, Fin n → ℝ)) ((cylinderModel m).prod 𝓘(ℝ, Fin n → ℝ)) ∞
    k.symm k.target
  zero : ∀ a ∈ A, ζ.sectionMap a ∈ k.source ∧ k (ζ.sectionMap a) = (a, 0)

variable {ζ : TopologicalMicrobundle (unitInterval × M) E (Fin n → ℝ)}
  {k k₁ k₂ : OpenPartialHomeomorph E ((unitInterval × M) × (Fin n → ℝ))}
  {A A₁ A₂ : Set (unitInterval × M)}

theorem IsSmoothChartOver.mono (h : IsSmoothChartOver m ζ k A) (hA : A₁ ⊆ A) :
    IsSmoothChartOver m ζ k A₁ :=
  ⟨h.fst_eq, h.smooth, h.smooth_symm, fun a ha => h.zero a (hA ha)⟩

theorem IsSmoothChartOver.projection_symm (h : IsSmoothChartOver m ζ k A)
    {q : (unitInterval × M) × (Fin n → ℝ)} (hq : q ∈ k.target) :
    ζ.projection (k.symm q) = q.1 := by
  rw [← h.fst_eq _ (k.map_target hq), k.right_inv hq]

end Charts

section Retraction

variable {m n : ℕ} {M E : Type*} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace m) M]
  [TopologicalSpace E] [ChartedSpace (ModelProd
    (ModelProd (EuclideanHalfSpace 1) (ManifoldHalfSpace m)) (Fin n → ℝ)) E]
  {ζ : TopologicalMicrobundle (unitInterval × M) E (Fin n → ℝ)} {ι : Type*}
  (lam : ι → M → ℝ) (hlam : ∀ α x, lam α x ∈ Icc (0 : ℝ) 1)
  (chart : ι → OpenPartialHomeomorph E ((unitInterval × M) × (Fin n → ℝ)))

def shrinkTime (α : ι) (t : unitInterval) (x : M) : unitInterval :=
  ⟨(1 - lam α x) * t, mul_nonneg (by linarith [(hlam α x).2]) t.2.1,
    (mul_le_mul (show 1 - lam α x ≤ 1 by linarith [(hlam α x).1]) t.2.2 t.2.1
      zero_le_one).trans (one_mul 1).le⟩

theorem shrinkTime_of_notMem (α : ι) (t : unitInterval) {x : M}
    (hx : x ∉ closure (support (lam α))) : shrinkTime lam hlam α t x = t := by
  have h : lam α x = 0 := by
    by_contra hne
    exact hx (subset_closure hne)
  refine Subtype.ext ?_
  change (1 - lam α x) * (t : ℝ) = t
  rw [h, sub_zero, one_mul]

open Classical in
def moveTo (ζ : TopologicalMicrobundle (unitInterval × M) E (Fin n → ℝ)) (α : ι)
    (s : unitInterval) (w : E) : E :=
  if (ζ.projection w).2 ∈ closure (support (lam α)) then
    (chart α).symm ((s, (ζ.projection w).2), (chart α w).2) else w

def MoveValid (ζ : TopologicalMicrobundle (unitInterval × M) E (Fin n → ℝ)) (α : ι)
    (s : unitInterval) (w : E) : Prop :=
  (ζ.projection w).2 ∈ closure (support (lam α)) →
    w ∈ (chart α).source ∧ ((s, (ζ.projection w).2), (chart α w).2) ∈ (chart α).target

def forward (ζ : TopologicalMicrobundle (unitInterval × M) E (Fin n → ℝ)) : List ι → E → E
  | [], w => w
  | α :: l, w => forward ζ l (moveTo lam chart ζ α
      (shrinkTime lam hlam α (ζ.projection w).1 (ζ.projection w).2) w)

def forwardDomain (ζ : TopologicalMicrobundle (unitInterval × M) E (Fin n → ℝ)) :
    List ι → Set E
  | [] => univ
  | α :: l => {w | MoveValid lam chart ζ α
      (shrinkTime lam hlam α (ζ.projection w).1 (ζ.projection w).2) w ∧
      moveTo lam chart ζ α (shrinkTime lam hlam α (ζ.projection w).1 (ζ.projection w).2) w ∈
        forwardDomain ζ l}

def finalTime : List ι → unitInterval → M → unitInterval
  | [], t, _ => t
  | α :: l, t, x => finalTime l (shrinkTime lam hlam α t x) x

def backward (ζ : TopologicalMicrobundle (unitInterval × M) E (Fin n → ℝ)) :
    List ι → unitInterval → E → E
  | [], _, w => w
  | α :: l, t, w => moveTo lam chart ζ α t
      (backward ζ l (shrinkTime lam hlam α t (ζ.projection w).2) w)

def backwardDomain (ζ : TopologicalMicrobundle (unitInterval × M) E (Fin n → ℝ)) :
    List ι → Set (unitInterval × E)
  | [] => univ
  | α :: l => {q | (shrinkTime lam hlam α q.1 (ζ.projection q.2).2, q.2) ∈ backwardDomain ζ l ∧
      MoveValid lam chart ζ α q.1 (backward lam hlam chart ζ l
        (shrinkTime lam hlam α q.1 (ζ.projection q.2).2) q.2)}

variable {V : ι → Set M} (hsupp : ∀ α, closure (support (lam α)) ⊆ V α)
  (hchart : ∀ α, IsSmoothChartOver m ζ (chart α) (univ ×ˢ V α))

include hchart

theorem projection_moveTo {α : ι} {s : unitInterval} {w : E} (hv : MoveValid lam chart ζ α s w)
    (hs : (ζ.projection w).2 ∉ closure (support (lam α)) → s = (ζ.projection w).1) :
    ζ.projection (moveTo lam chart ζ α s w) = (s, (ζ.projection w).2) := by
  by_cases h : (ζ.projection w).2 ∈ closure (support (lam α))
  · rw [moveTo, ite_eq_left h]
    exact (hchart α).projection_symm (hv h).2
  · rw [moveTo, ite_eq_right h, hs h]

theorem projection_forwardStep {α : ι} {w : E}
    (hv : MoveValid lam chart ζ α
      (shrinkTime lam hlam α (ζ.projection w).1 (ζ.projection w).2) w) :
    ζ.projection (moveTo lam chart ζ α
      (shrinkTime lam hlam α (ζ.projection w).1 (ζ.projection w).2) w) =
      (shrinkTime lam hlam α (ζ.projection w).1 (ζ.projection w).2, (ζ.projection w).2) :=
  projection_moveTo lam chart hchart hv fun h => shrinkTime_of_notMem lam hlam α _ h

theorem moveTo_symm {α : ι} {s t : unitInterval} {w : E} (hv : MoveValid lam chart ζ α s w)
    (hs : (ζ.projection w).2 ∉ closure (support (lam α)) → s = (ζ.projection w).1)
    (ht : (ζ.projection w).1 = t) :
    MoveValid lam chart ζ α t (moveTo lam chart ζ α s w) ∧
      moveTo lam chart ζ α t (moveTo lam chart ζ α s w) = w := by
  have hp := projection_moveTo lam chart hchart hv hs
  have hx : (ζ.projection (moveTo lam chart ζ α s w)).2 = (ζ.projection w).2 := by rw [hp]
  by_cases h : (ζ.projection w).2 ∈ closure (support (lam α))
  · obtain ⟨h1, h2⟩ := hv h
    have e : moveTo lam chart ζ α s w =
        (chart α).symm ((s, (ζ.projection w).2), (chart α w).2) := ite_eq_left h
    have hsrc : moveTo lam chart ζ α s w ∈ (chart α).source := e ▸ (chart α).map_target h2
    have hco : (chart α (moveTo lam chart ζ α s w)).2 = (chart α w).2 := by
      rw [e, (chart α).right_inv h2]
    have hw : ((t, (ζ.projection w).2), (chart α w).2) = chart α w := by
      refine Prod.ext ?_ rfl
      rw [(hchart α).fst_eq w h1, ← ht]
    refine ⟨fun _ => ⟨hsrc, ?_⟩, ?_⟩
    · rw [hx, hco, hw]; exact (chart α).map_source h1
    · have h' : (ζ.projection (moveTo lam chart ζ α s w)).2 ∈ closure (support (lam α)) :=
        hx.symm ▸ h
      refine (ite_eq_left h').trans ?_
      rw [hx, hco, hw, (chart α).left_inv h1]
  · have e : moveTo lam chart ζ α s w = w := ite_eq_right h
    rw [e]
    exact ⟨fun h' => absurd h' h, ite_eq_right h⟩

theorem backward_forward (l : List ι) {z : E} (hz : z ∈ forwardDomain lam hlam chart ζ l)
    {t : unitInterval} (ht : (ζ.projection z).1 = t) :
    ((ζ.projection (forward lam hlam chart ζ l z)).2 = (ζ.projection z).2) ∧
      (t, forward lam hlam chart ζ l z) ∈ backwardDomain lam hlam chart ζ l ∧
      backward lam hlam chart ζ l t (forward lam hlam chart ζ l z) = z := by
  induction l generalizing z t with
  | nil => exact ⟨rfl, mem_univ _, rfl⟩
  | cons α l ih =>
    obtain ⟨hv, hz'⟩ := hz
    have hp := projection_forwardStep lam hlam chart hchart hv
    have hf : forward lam hlam chart ζ (α :: l) z = forward lam hlam chart ζ l
        (moveTo lam chart ζ α
          (shrinkTime lam hlam α (ζ.projection z).1 (ζ.projection z).2) z) := rfl
    set s := shrinkTime lam hlam α (ζ.projection z).1 (ζ.projection z).2 with hs
    set w := moveTo lam chart ζ α s z with hw
    have hwt : (ζ.projection w).1 = s := by rw [hp]
    have hwx : (ζ.projection w).2 = (ζ.projection z).2 := by rw [hp]
    obtain ⟨h1, h2, h3⟩ := ih hz' hwt
    have hx : (ζ.projection (forward lam hlam chart ζ l w)).2 = (ζ.projection z).2 :=
      h1.trans hwx
    have hs' : shrinkTime lam hlam α t
        (ζ.projection (forward lam hlam chart ζ l w)).2 = s := by
      rw [hx, ← ht]
    have hm := moveTo_symm lam chart hchart hv
      (fun h => shrinkTime_of_notMem lam hlam α _ h) ht
    rw [hf]
    refine ⟨hx, ⟨?_, ?_⟩, ?_⟩
    · change (shrinkTime lam hlam α t (ζ.projection (forward lam hlam chart ζ l w)).2,
        forward lam hlam chart ζ l w) ∈ backwardDomain lam hlam chart ζ l
      rw [hs']; exact h2
    · change MoveValid lam chart ζ α t (backward lam hlam chart ζ l
        (shrinkTime lam hlam α t (ζ.projection (forward lam hlam chart ζ l w)).2)
        (forward lam hlam chart ζ l w))
      rw [hs', h3]
      exact hm.1
    · change moveTo lam chart ζ α t (backward lam hlam chart ζ l
        (shrinkTime lam hlam α t (ζ.projection (forward lam hlam chart ζ l w)).2)
        (forward lam hlam chart ζ l w)) = z
      rw [hs', h3]
      exact hm.2

theorem forward_backward (l : List ι) {t : unitInterval} {w : E}
    (hq : (t, w) ∈ backwardDomain lam hlam chart ζ l)
    (hw : (ζ.projection w).1 = finalTime lam hlam l t (ζ.projection w).2) :
    ζ.projection (backward lam hlam chart ζ l t w) =
        (if l = [] then ζ.projection w else (t, (ζ.projection w).2)) ∧
      backward lam hlam chart ζ l t w ∈ forwardDomain lam hlam chart ζ l ∧
      forward lam hlam chart ζ l (backward lam hlam chart ζ l t w) = w := by
  induction l generalizing t with
  | nil => exact ⟨by rw [ite_eq_left rfl]; rfl, mem_univ _, rfl⟩
  | cons α l ih =>
    obtain ⟨h1, h2⟩ := hq
    set s := shrinkTime lam hlam α t (ζ.projection w).2 with hs
    obtain ⟨h3, h4, h5⟩ := ih h1 hw
    have hb : backward lam hlam chart ζ (α :: l) t w =
        moveTo lam chart ζ α t (backward lam hlam chart ζ l s w) := rfl
    set z' := backward lam hlam chart ζ l s w with hz'
    have hz't : ζ.projection z' = (s, (ζ.projection w).2) := by
      rw [h3]
      split_ifs with hl
      · refine Prod.ext ?_ rfl
        rw [hw, hl]
        rfl
      · rfl
    have hz'x : (ζ.projection z').2 = (ζ.projection w).2 := by rw [hz't]
    have hsx : (ζ.projection z').2 ∉ closure (support (lam α)) → t = (ζ.projection z').1 := by
      intro h
      rw [hz't, hs]
      exact (shrinkTime_of_notMem lam hlam α t (hz'x ▸ h)).symm
    have hp := projection_moveTo lam chart hchart h2 hsx
    rw [hz'x] at hp
    have hz's : (ζ.projection z').1 = s := by rw [hz't]
    have hm := moveTo_symm lam chart hchart h2 hsx hz's
    set z := moveTo lam chart ζ α t z' with hz
    have hzt : (ζ.projection z).1 = t := by rw [hp]
    have hzx : (ζ.projection z).2 = (ζ.projection w).2 := by rw [hp]
    have hsz : shrinkTime lam hlam α (ζ.projection z).1 (ζ.projection z).2 = s := by
      rw [hzt, hzx]
    rw [hb]
    refine ⟨by rw [ite_eq_right (List.cons_ne_nil _ _)]; exact hp, ⟨?_, ?_⟩, ?_⟩
    · rw [hsz]; exact hm.1
    · rw [hsz, hm.2]; exact h4
    · change forward lam hlam chart ζ l (moveTo lam chart ζ α
        (shrinkTime lam hlam α (ζ.projection z).1 (ζ.projection z).2) z) = w
      rw [hsz, hm.2]; exact h5

theorem projection_forward (l : List ι) {z : E} (hz : z ∈ forwardDomain lam hlam chart ζ l) :
    ζ.projection (forward lam hlam chart ζ l z) =
      (finalTime lam hlam l (ζ.projection z).1 (ζ.projection z).2, (ζ.projection z).2) := by
  induction l generalizing z with
  | nil => rfl
  | cons α l ih =>
    obtain ⟨hv, hz'⟩ := hz
    have hp := projection_forwardStep lam hlam chart hchart hv
    change ζ.projection (forward lam hlam chart ζ l (moveTo lam chart ζ α
      (shrinkTime lam hlam α (ζ.projection z).1 (ζ.projection z).2) z)) = _
    rw [ih hz', hp]
    rfl

end Retraction

end Novikov
