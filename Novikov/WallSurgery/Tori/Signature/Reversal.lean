module

public import Novikov.WallSurgery.Tori.Signature.PinchFilling
public import Novikov.WallSurgery.Tori.Signature.TorusBordism

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped unitInterval Manifold ContDiff

namespace Novikov.CollarPinch

open Novikov.WallSurgery.Tori (Torus)

def cylinderEnds (X : Type) : Set (X × I) := {w | (w.2 : ℝ) = 0 ∨ (w.2 : ℝ) = 1}

section Cylinder

variable (X : Type) [TopologicalSpace X]

theorem isClosed_cylinderEnds : IsClosed (cylinderEnds X) :=
  (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).union
    (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)

def cylinderCollarMap : C((X ⊕ X) × I, X × I) :=
  (⟨Sum.elim (fun z => (z.1, quarter z.2)) (fun z => (z.1, σ (quarter z.2))),
    (continuous_fst.prodMk (quarter.continuous.comp continuous_snd)).sumElim
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp (quarter.continuous.comp continuous_snd)))⟩ :
    C((X × I) ⊕ (X × I), X × I)).comp
      ⟨Homeomorph.sumProdDistrib, Homeomorph.sumProdDistrib.continuous⟩

theorem cylinderCollarMap_injective : Function.Injective (cylinderCollarMap X) := by
  have hq (t : I) : (quarter t : ℝ) ≤ 1 / 4 := by
    change (t : ℝ) / 4 ≤ 1 / 4
    linarith [t.2.2]
  rintro ⟨x | x, t⟩ ⟨y | y, t'⟩ e
  · have h := Prod.ext_iff.mp e
    rw [show x = y from h.1, show t = t' from quarter_injective h.2]
  · have h : (quarter t : ℝ) = 1 - quarter t' := congrArg Subtype.val (Prod.ext_iff.mp e).2
    linarith [hq t, hq t']
  · have h : 1 - (quarter t : ℝ) = quarter t' := congrArg Subtype.val (Prod.ext_iff.mp e).2
    linarith [hq t, hq t']
  · have h := Prod.ext_iff.mp e
    rw [show x = y from h.1, show t = t' from quarter_injective (unitInterval.symm_bijective.injective h.2)]

theorem range_cylinderCollarMap_zero :
    range (fun e => cylinderCollarMap X (e, 0)) = cylinderEnds X := by
  have h0 : quarter 0 = 0 := Subtype.ext (zero_div (4 : ℝ))
  ext ⟨x, u⟩
  constructor
  · rintro ⟨y | y, e⟩
    · obtain ⟨-, rfl⟩ := Prod.ext_iff.mp e
      exact Or.inl (congrArg Subtype.val h0)
    · obtain ⟨-, rfl⟩ := Prod.ext_iff.mp e
      refine Or.inr ?_
      change 1 - (quarter 0 : ℝ) = 1
      rw [h0]
      exact sub_zero 1
  · rintro (h | h)
    · refine ⟨Sum.inl x, Prod.ext rfl (h0.trans (Subtype.ext h.symm))⟩
    · refine ⟨Sum.inr x, Prod.ext rfl (Subtype.ext ?_)⟩
      change 1 - (quarter 0 : ℝ) = u
      rw [h0, h]
      exact sub_zero 1

theorem isOpen_cylinderCollarMap : IsOpen (cylinderCollarMap X '' {z | z.2 < 1}) := by
  have e : cylinderCollarMap X '' {z | z.2 < 1} =
      {w | (w.2 : ℝ) < 1 / 4 ∨ 3 / 4 < (w.2 : ℝ)} := by
    ext ⟨x, u⟩
    constructor
    · rintro ⟨⟨y | y, t⟩, ht, e⟩
      · have ht' : (t : ℝ) < 1 := ht
        have h : (t : ℝ) / 4 = u := congrArg Subtype.val (Prod.ext_iff.mp e).2
        exact Or.inl (show (u : ℝ) < 1 / 4 by linarith)
      · have ht' : (t : ℝ) < 1 := ht
        have h : 1 - (t : ℝ) / 4 = u := congrArg Subtype.val (Prod.ext_iff.mp e).2
        exact Or.inr (show 3 / 4 < (u : ℝ) by linarith)
    · have h0 := u.2.1
      have h1 := u.2.2
      rintro (h | h)
      · have h' : (u : ℝ) < 1 / 4 := h
        refine ⟨(Sum.inl x, ⟨4 * u, by linarith, by linarith⟩),
          show 4 * (u : ℝ) < 1 by linarith, Prod.ext rfl (Subtype.ext ?_)⟩
        change 4 * (u : ℝ) / 4 = u
        ring
      · have h' : 3 / 4 < (u : ℝ) := h
        refine ⟨(Sum.inr x, ⟨4 * (1 - u), by linarith, by linarith⟩),
          show 4 * (1 - (u : ℝ)) < 1 by linarith, Prod.ext rfl (Subtype.ext ?_)⟩
        change 1 - 4 * (1 - (u : ℝ)) / 4 = u
        ring
  rw [e]
  have hc : Continuous fun w : X × I => (w.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  exact (isOpen_lt hc continuous_const).union (isOpen_lt continuous_const hc)

theorem exists_chart_cylinder {d : ℕ} [ChartedSpace (Fin d → ℝ) X] (w : X × I)
    (hw : w ∉ cylinderEnds X) :
    ∃ φ : OpenPartialHomeomorph (X × I) (Fin (d + 1) → ℝ), w ∈ φ.source := by
  obtain ⟨x, u⟩ := w
  have h0 : 0 < (u : ℝ) := u.2.1.lt_of_ne fun e => hw (Or.inl e.symm)
  have h1 : (u : ℝ) < 1 := u.2.2.lt_of_ne fun e => hw (Or.inr e)
  let c : Ioo (0 : ℝ) 1 → I := fun t => ⟨t.1, t.2.1.le, t.2.2.le⟩
  have hc : IsOpenEmbedding c := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_subtype_val.subtype_mk _)
      (fun a b e => Subtype.ext (congrArg (fun w : I => (w : ℝ)) e)) fun O hO => ?_
    have e : c '' O = Subtype.val ⁻¹' (Subtype.val '' O) := by
      ext w
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, e⟩
        exact ⟨t, ht, Subtype.ext e⟩
    rw [e]
    exact (isOpen_Ioo.isOpenMap_subtype_val O hO).preimage continuous_subtype_val
  have he : IsOpenEmbedding (Prod.map (id : X → X) c) := IsOpenEmbedding.id.prodMap hc
  let z : X × Ioo (0 : ℝ) 1 := (x, ⟨u, h0, h1⟩)
  exact exists_chart_of_isOpenEmbedding _ he
    (((chartAt (Fin d → ℝ) x).prod (intervalChart 0 1 ⟨z.2⟩)).transHomeomorph
      (stackCoordinates d)) z ⟨mem_chart_source _ _, mem_univ _⟩

theorem dense_cylinderInterior : Dense {w : X × I | 0 < (w.2 : ℝ) ∧ (w.2 : ℝ) < 1} := by
  have hI : Dense (Ioo (0 : I) 1) := fun u => by
    rw [closure_Ioo (zero_ne_one' I)]
    exact ⟨u.2.1, u.2.2⟩
  refine (dense_univ.prod hI).mono ?_
  rintro ⟨x, u⟩ ⟨-, h⟩
  exact ⟨h.1, h.2⟩

end Cylinder

theorem torus_neg_eq {m n : ℕ} (P M : ClosedOrientedManifold.{0} (m + 1))
    (e : P.space ≃ₜ M.space) (wP : Chains ℤ P.space (m + 1)) (w : Chains ℤ M.space (m + 1))
    (hwP : boundary ℤ m wP = 0) (hw : boundary ℤ m w = 0)
    (fP : integralAbsoluteHomologyEquiv P.space (m + 1) P.fundamentalClass =
      (singularComplex ℤ P.space).cycleClass wP
        (((singularComplex ℤ P.space).mem_cycles_succ m wP).mpr hwP))
    (fM : integralAbsoluteHomologyEquiv M.space (m + 1) M.fundamentalClass =
      (singularComplex ℤ M.space).cycleClass w
        (((singularComplex ℤ M.space).mem_cycles_succ m w).mpr hw))
    (hrel : push ℤ (e : C(P.space, M.space)) (m + 1) wP + w ∈
      LinearMap.range (boundary ℤ (m + 1)))
    (tM : C(M.space, Torus n)) (hP : PontryaginDef.IsSmoothAtlas P)
    (hM : PontryaginDef.IsSmoothAtlas M) [Nonempty P.space] [Nonempty M.space] (p j : ℕ)
    (hj : 0 < j) (hp : p + 4 * j = m + 1) (x : rationalCohomology (TopCat.of (Torus n)) p)
    (LP : rationalCohomology P.space (4 * j)) (LM : rationalCohomology M.space (4 * j))
    (hLP : PontryaginDef.IsSmoothHirzebruchLClass P j LP)
    (hLM : PontryaginDef.IsSmoothHirzebruchLClass M j LM) :
    rationalCupProduct P.space p (4 * j) (m + 1) hp (rationalCohomologyMap
        (TopCat.ofHom (tM.comp (e : C(P.space, M.space)))) p x) LP P.rationalFundamentalClass =
      -rationalCupProduct M.space p (4 * j) (m + 1) hp (rationalCohomologyMap
        (TopCat.ofHom tM) p x) LM M.rationalFundamentalClass := by
  let := M.charts
  have := M.hausdorff
  have := M.compact
  have := M.secondCountable
  let F : Fin 2 → ClosedOrientedManifold.{0} (m + 1) := fun i =>
    match i with
    | 0 => P
    | 1 => M
  let top : C(M.space, M.space × I) := ⟨fun y => (y, 1), continuous_id.prodMk continuous_const⟩
  let bottom : C(M.space, M.space × I) :=
    ⟨fun y => (y, 0), continuous_id.prodMk continuous_const⟩
  let β : ∀ i, C((F i).space, M.space × I) := fun i =>
    match i with
    | 0 => top.comp (e : C(P.space, M.space))
    | 1 => bottom
  let cyc : ∀ i, Chains ℤ (F i).space (m + 1) := fun i =>
    match i with
    | 0 => wP
    | 1 => w
  have hcyc : ∀ i, boundary ℤ m (cyc i) = 0 := fun i =>
    match i with
    | 0 => hwP
    | 1 => hw
  have hfund : ∀ i, integralAbsoluteHomologyEquiv (F i).space (m + 1) (F i).fundamentalClass =
      (singularComplex ℤ (F i).space).cycleClass (cyc i)
        (((singularComplex ℤ (F i).space).mem_cycles_succ m (cyc i)).mpr (hcyc i)) := fun i =>
    match i with
    | 0 => fP
    | 1 => fM
  let f : ∀ i, (F i).space ⟶ TopCat.of (Torus n) := fun i =>
    match i with
    | 0 => TopCat.ofHom (tM.comp (e : C(P.space, M.space)))
    | 1 => TopCat.ofHom tM
  let L : ∀ i, rationalCohomology (F i).space (4 * j) := fun i =>
    match i with
    | 0 => LP
    | 1 => LM
  have hL : ∀ i, PontryaginDef.IsSmoothHirzebruchLClass (F i) j (L i) := fun i =>
    match i with
    | 0 => hLP
    | 1 => hLM
  have hsm : ∀ i, PontryaginDef.IsSmoothAtlas (F i) := fun i =>
    match i with
    | 0 => hP
    | 1 => hM
  have hne : ∀ i, Nonempty (F i).space := fun i =>
    match i with
    | 0 => inferInstanceAs (Nonempty P.space)
    | 1 => inferInstanceAs (Nonempty M.space)
  have i0 : Function.Injective (β 0) := fun a b c => e.injective (Prod.mk.inj c).1
  have i1 : Function.Injective (β 1) := fun a b c => (Prod.mk.inj c).1
  have n01 (a : P.space) (b : M.space) : β 0 a ≠ β 1 b := fun c =>
    one_ne_zero (Prod.mk.inj c).2
  have hβ : Function.Injective fun x : Σ i, (F i).space => β x.1 x.2 := by
    rintro ⟨i, a⟩ ⟨k, b⟩ c
    match i, k, a, b, c with
    | 0, 0, a, b, c => exact congrArg (Sigma.mk 0) (i0 c)
    | 0, 1, a, b, c => exact (n01 a b c).elim
    | 1, 0, a, b, c => exact (n01 b a c.symm).elim
    | 1, 1, a, b, c => exact congrArg (Sigma.mk 1) (i1 c)
  have hβr : range (fun x : Σ i, (F i).space => β x.1 x.2) = cylinderEnds M.space := by
    ext ⟨y, u⟩
    constructor
    · rintro ⟨⟨i, a⟩, c⟩
      match i, a, c with
      | 0, a, c =>
        obtain ⟨-, rfl⟩ := Prod.ext_iff.mp c
        exact Or.inr rfl
      | 1, a, c =>
        obtain ⟨-, rfl⟩ := Prod.ext_iff.mp c
        exact Or.inl rfl
    · rintro (h | h)
      · exact ⟨⟨1, y⟩, Prod.ext rfl (Subtype.ext h.symm)⟩
      · exact ⟨⟨0, e.symm y⟩, Prod.ext (e.apply_symm_apply y) (Subtype.ext h.symm)⟩
  have hsum : ∑ i, (1 : ℤ) • push ℤ (β i) (m + 1) (cyc i) ∈
      LinearMap.range (boundary ℤ (m + 1)) := by
    obtain ⟨ξ, hξ⟩ := hrel
    have hh : top.Homotopic bottom := ⟨{
      toContinuousMap := ⟨fun q => (q.2, σ q.1), continuous_snd.prodMk
        (unitInterval.continuous_symm.comp continuous_fst)⟩
      map_zero_left := fun y => Prod.ext rfl unitInterval.symm_zero
      map_one_left := fun y => Prod.ext rfl unitInterval.symm_one }⟩
    have h1 := push_sub_push_mem_range hh (m + 1) w
      (((singularComplex ℤ M.space).mem_cycles_succ m w).mpr hw)
    have split : push ℤ (β 0) (m + 1) wP =
        push ℤ top (m + 1) (push ℤ (e : C(P.space, M.space)) (m + 1) wP) :=
      (push_comp ℤ (e : C(P.space, M.space)) top (m + 1) wP).symm
    have h2 : push ℤ (β 0) (m + 1) wP =
        boundary ℤ (m + 1) (push ℤ top (m + 2) ξ) - push ℤ top (m + 1) w := by
      rw [split, ← push_boundary, hξ, map_add, add_sub_cancel_right]
    rw [Fin.sum_univ_two, one_smul, one_smul, h2]
    change boundary ℤ (m + 1) (push ℤ top (m + 2) ξ) - push ℤ top (m + 1) w +
      push ℤ bottom (m + 1) w ∈ _
    rw [sub_add]
    exact Submodule.sub_mem _ (LinearMap.mem_range_self _ _) h1
  have : Nonempty (ChartedSpace (Fin (m + 2) → ℝ) ((cylinderEnds M.space)ᶜ : Set _)) :=
    nonempty_chartedSpace_of_isOpen _ (isClosed_cylinderEnds _).isOpen_compl
      fun y hy => exists_chart_cylinder _ y hy
  obtain ⟨charts⟩ := this
  let K := manifoldCollarOfEmbedding (cylinderEnds M.space) (cylinderCollarMap M.space)
    (cylinderCollarMap_injective _) (range_cylinderCollarMap_zero _) (isOpen_cylinderCollarMap _)
  have hfill : Nonempty (TopologicalFilling (Y := TopCat.of (Torus n)) F (fun _ => 1) f) := by
    refine nonempty_topologicalFilling_of_halfSpaces (W := M.space × I) (cylinderEnds M.space) K F
      (fun _ => 1) (fun _ => isUnit_one) β hβ hβr cyc hcyc hfund hsum _
      (fun y _ => dense_cylinderInterior M.space y) (fun y hy => ?_)
      (tM.comp ⟨Prod.fst, continuous_fst⟩) f (fun i => ?_)
    · obtain ⟨v, u⟩ := y
      obtain ⟨hu0, hu1⟩ := hy
      obtain ⟨χ, hχ, hχ0⟩ := exists_openEmbedding_centered
        (E := Fin (m + 1) → ℝ) (Z := M.space) v
      let g : C(NNReal × (Fin (m + 1) → ℝ), M.space × I) :=
        ⟨fun z => (χ z.2, halfTime u z.1),
          (χ.continuous.comp continuous_snd).prodMk ((halfTime u).continuous.comp continuous_fst)⟩
      have hg : IsOpenEmbedding g :=
        ((hχ.prodMap (isOpenEmbedding_halfTime hu0 hu1)).comp
          (Homeomorph.prodComm _ _).isOpenEmbedding : _)
      have hz : halfTime u 0 = 0 := Subtype.ext (by
        rw [halfTime_val hu1]
        change 4 * (u : ℝ) * 0 / _ = 0
        rw [mul_zero, zero_div])
      have hq : halfTime u (1 / 4) = u := Subtype.ext (by
        rw [halfTime_val hu1]
        have e1 : 4 * (u : ℝ) * ((1 / 4 : NNReal) : ℝ) = u := by
          rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
          ring
        rw [e1, sub_add_cancel, div_one])
      refine ⟨1, χ, g, hχ, hg, fun q => Prod.ext rfl hz, fun s q hr => ?_,
        Prod.ext hχ0 hq⟩
      rcases hr with hr | hr
      · exact (isOpenEmbedding_halfTime hu0 hu1).injective ((Subtype.ext hr).trans hz.symm)
      · exact absurd hr (halfTime_lt_one hu1 s).ne
    · match i with
      | 0 => exact fun _ => rfl
      | 1 => exact fun _ => rfl
  obtain ⟨W⟩ := hfill
  have key := Novikov.WallSurgery.Tori.torusFilling_sum_cup_eq_zero W (fun _ => isUnit_one) hsm
    hne p j hj hp x L hL
  rw [Fin.sum_univ_two] at key
  change ((1 : ℤ) : ℚ) * rationalCupProduct P.space p (4 * j) (m + 1) hp
        (rationalCohomologyMap (f 0) p x) LP P.rationalFundamentalClass +
      ((1 : ℤ) : ℚ) * rationalCupProduct M.space p (4 * j) (m + 1) hp
        (rationalCohomologyMap (f 1) p x) LM M.rationalFundamentalClass = 0 at key
  rw [Int.cast_one, one_mul, one_mul] at key
  exact eq_neg_of_add_eq_zero_left key

end Novikov.CollarPinch
