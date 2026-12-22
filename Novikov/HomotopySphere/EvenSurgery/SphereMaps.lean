module

public import Novikov.HomotopySphere.EvenSurgery.Hurewicz
public import Novikov.HomotopySphere.EvenSurgery.Orthogonality
public import Novikov.SmoothCobordism.Slide.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup OAI.Topology.HomotopyGroup.BasedSimplex
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (CompactManifold HandleSphere)

universe u

section Sum

variable {Y : Type} [TopologicalSpace Y] (y : Y) (k : ℕ)

def basedCycle (f : BasedSimplex y k) : Chains ℤ Y k :=
  generator f.simplex - generator (ContinuousMap.const (Simplex k) y)

theorem boundary_const_generator (m : ℕ) :
    Chains.boundary ℤ m (generator (ContinuousMap.const (Simplex (m + 1)) y)) =
      (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val) •
        generator (ContinuousMap.const (Simplex m) y) := by
  rw [boundary_generator, Finset.sum_smul]
  rfl

theorem sum_alternating (m : ℕ) : ∑ i : Fin m, (-1 : ℤ) ^ i.val = if Even m then 0 else 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i), neg_one_geom_sum]

theorem basedCycle_mem (j : ℕ) (f : BasedSimplex y (j + 1)) :
    basedCycle y (j + 1) f ∈ (singularComplex ℤ Y).cycles (j + 1) := by
  refine ((singularComplex ℤ Y).mem_cycles_succ j _).2 ?_
  change Chains.boundary ℤ j (basedCycle y (j + 1) f) = 0
  rw [basedCycle, map_sub, sub_eq_zero, boundary_generator, boundary_generator]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show f.simplex.comp (facet i) = (ContinuousMap.const (Simplex (j + 1)) y).comp (facet i) from
    ContinuousMap.ext fun t => f.boundary_eq _ (SimplexBoundary.facet_mem_boundary ..)]

def basedClass (j : ℕ) (f : BasedSimplex y (j + 1)) : Homology ℤ Y (j + 1) :=
  (singularComplex ℤ Y).cycleClass _ (basedCycle_mem y j f)

theorem basedClass_const (j : ℕ) : basedClass y j (BasedSimplex.const y (j + 1)) = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  refine ⟨0, ?_⟩
  change (singularComplex ℤ Y).d (j + 1) 0 = basedCycle y (j + 1) (BasedSimplex.const y (j + 1))
  rw [map_zero, basedCycle]
  exact (sub_self _).symm

theorem sum_basedClass_of_hasFilling (j : ℕ) (v : Fin (j + 3) → BasedSimplex y (j + 1))
    (h : HasFilling v) : ∑ i, (-1 : ℤ) ^ i.val • basedClass y j (v i) = 0 := by
  obtain ⟨a, ha⟩ := h
  have hb : Chains.boundary ℤ (j + 1) (generator a -
        generator (ContinuousMap.const (Simplex (j + 2)) y)) =
      ∑ i : Fin (j + 3), (-1 : ℤ) ^ i.val • basedCycle y (j + 1) (v i) := by
    rw [map_sub, boundary_generator, boundary_const_generator, Finset.sum_smul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [basedCycle, smul_sub, ha i]
  let z (i : Fin (j + 3)) : (singularComplex ℤ Y).cycles (j + 1) :=
    ⟨basedCycle y (j + 1) (v i), basedCycle_mem y j (v i)⟩
  have hz : ∑ i : Fin (j + 3), (-1 : ℤ) ^ i.val • basedClass y j (v i) =
      (singularComplex ℤ Y).quotientMap (j + 1) (∑ i : Fin (j + 3), (-1 : ℤ) ^ i.val • z i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    rfl
  rw [hz]
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  refine ⟨generator a - generator (ContinuousMap.const (Simplex (j + 2)) y), ?_⟩
  refine hb.trans ?_
  change _ = ((singularComplex ℤ Y).cycles (j + 1)).subtype (∑ i, (-1 : ℤ) ^ i.val • z i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  rfl

theorem basedClass_eq_of_homotopyClass (j : ℕ) (f g : BasedSimplex y (j + 1))
    (h : f.homotopyClass = g.homotopyClass) : basedClass y j f = basedClass y j g := by
  let F : Fin (j + 3) → BasedSimplex y (j + 1) := fun i =>
    if i = (0 : Fin (j + 2)).castSucc ∨ i = (0 : Fin (j + 2)).succ then f
    else BasedSimplex.const y (j + 1)
  have hF : HasFilling F := Degeneracy.hasFilling_adjacent (0 : Fin (j + 2)) f
  have h0 : (0 : Fin (j + 2)).castSucc = (0 : Fin (j + 3)) := rfl
  have h1 : (0 : Fin (j + 2)).succ = (1 : Fin (j + 3)) := rfl
  have hG : HasFilling (update F 1 g) := by
    refine hasFilling_of_homotopic hF fun i => ?_
    by_cases hi : i = 1
    · subst hi
      rw [update_self]
      refine Eq.trans ?_ h
      exact congrArg _ (ite_eq_left (Or.inr h1.symm))
    · rw [update_of_ne hi]
  have e1 := sum_basedClass_of_hasFilling y j _ hF
  have e2 := sum_basedClass_of_hasFilling y j _ hG
  have hF0 : F 0 = f := ite_eq_left (Or.inl h0.symm)
  have hF1 : F 1 = f := ite_eq_left (Or.inr h1.symm)
  have hdiff : ∑ i : Fin (j + 3), (-1 : ℤ) ^ i.val •
        (basedClass y j (F i) - basedClass y j (update F 1 g i)) =
      -(basedClass y j f - basedClass y j g) := by
    rw [Finset.sum_eq_single (1 : Fin (j + 3))]
    · rw [update_self, hF1, show ((1 : Fin (j + 3)) : ℕ) = 1 from rfl, pow_one, neg_one_smul]
    · intro i _ hi
      rw [update_of_ne hi, sub_self]
      exact zsmul_zero _
    · exact fun h => absurd (Finset.mem_univ _) h
  simp only [zsmul_sub, Finset.sum_sub_distrib] at hdiff
  rw [e1, e2, sub_zero] at hdiff
  exact sub_eq_zero.1 (neg_eq_zero.1 hdiff.symm)

theorem exists_based_eq_class (j : ℕ) (hj : 1 ≤ j) [SimplyConnectedSpace Y]
    (hH : ∀ i, 0 < i → i < j + 1 → Subsingleton (Homology ℤ Y i))
    (x : Homology ℤ Y (j + 1)) : ∃ f : BasedSimplex y (j + 1), basedClass y j f = x := by
  let p := fillingRelation y (j + 1)
  let := p.addCommGroup (by omega : 4 ≤ j + 1 + 2)
  let H : HomotopyClasses y (j + 1) → Homology ℤ Y (j + 1) :=
    Quotient.lift (basedClass y j) fun f g h =>
      basedClass_eq_of_homotopyClass y j f g (Quotient.sound h)
  have hH0 : H 0 = 0 := by
    change H (BasedSimplex.homotopyClass (BasedSimplex.const y (j + 1))) = 0
    exact basedClass_const y j
  have hadd (a b : HomotopyClasses y (j + 1)) : H (a + b) = H a + H b := by
    have ht : p.FillsTriple 0 a (p.plus 0 (by omega) a b) b := p.fillsTriple_plus 0 (by omega) a b
    obtain ⟨v, hv, hfill⟩ := ht
    have e := sum_basedClass_of_hasFilling y j v hfill
    have hv' (i : Fin (j + 3)) : basedClass y j (v i) =
        H (p.tripleBlock 0 a (p.plus 0 (by omega) a b) b i.val) :=
      congrArg H (hv i)
    simp only [hv'] at e
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at e
    have rest (i : Fin j) : H (p.tripleBlock 0 a (p.plus 0 (by omega) a b) b
        i.succ.succ.succ.val) = 0 := by
      have : p.tripleBlock 0 a (p.plus 0 (by omega) a b) b i.succ.succ.succ.val = p.basepoint := by
        refine ite_eq_right fun h => ?_
        have := h.2
        simp only [Fin.val_succ] at this
        omega
      rw [this]
      exact hH0
    rw [Finset.sum_eq_zero fun i _ => by
      rw [rest]
      exact zsmul_zero _] at e
    change (-1 : ℤ) ^ 0 • H a + ((-1 : ℤ) ^ 1 • H (p.plus 0 (by omega) a b) +
      ((-1 : ℤ) ^ 2 • H b + 0)) = 0 at e
    rw [pow_zero, one_smul, pow_one, neg_one_smul, neg_one_sq, one_smul, add_zero] at e
    change H (p.plus 0 (by omega) a b) = H a + H b
    have e' : H a + H b - H (p.plus 0 (by omega) a b) = 0 := by
      rw [← e]
      abel
    exact (sub_eq_zero.1 e').symm
  let Φ : HomotopyClasses y (j + 1) →+ Homology ℤ Y (j + 1) := AddMonoidHom.mk' H hadd
  have hv : ∀ i < j + 1, Hurewicz.Vanishes y i := vanishes_of_homology_lt y (j + 1) hH
  obtain ⟨t⟩ := Hurewicz.SimplexHomotopies.exists_of_vanishes (x := y) (p := fun i => i < j + 1)
    (n := j + 1) (fun i _ hi => hv i hi) (fun i _ hi => by omega)
  obtain ⟨P, e, he, key⟩ := exists_prism_identity t
  let E (s : SingularSimplex Y (j + 1)) : BasedSimplex y (j + 1) :=
    Hurewicz.SimplexHomotopies.basedEndpoint t le_rfl (show j < j + 1 by omega) s
  let cls : Chains ℤ Y (j + 1) →ₗ[ℤ] HomotopyClasses y (j + 1) :=
    linearExtend fun s => (E s).homotopyClass
  obtain ⟨z, hz, rfl⟩ := (singularComplex ℤ Y).exists_representative (j + 1) x
  let z' : Chains ℤ Y (j + 1) := z
  have hz' : Chains.boundary ℤ j z' = 0 := ((singularComplex ℤ Y).mem_cycles_succ j _).1 hz
  obtain ⟨f, hf⟩ := Quotient.exists_rep (cls z')
  refine ⟨f, ?_⟩
  have hfc : basedClass y j f = Φ (cls z') := by
    rw [← hf]
    rfl
  have total : ∀ c : Chains ℤ Y (j + 1), ∃ a : ℤ, ∃ w : (singularComplex ℤ Y).cycles (j + 1),
      w.1 = e (j + 1) c - a • generator (ContinuousMap.const (Simplex (j + 1)) y) ∧
      (singularComplex ℤ Y).quotientMap (j + 1) w = Φ (cls c) := by
    intro c
    induction c using Chains.induction with
    | z =>
      refine ⟨0, 0, ?_, ?_⟩
      · simp only [map_zero, zero_smul]
        exact (sub_self _).symm
      · rw [map_zero, map_zero, map_zero]
    | add a b ha hb =>
      obtain ⟨p₁, w₁, h₁, k₁⟩ := ha
      obtain ⟨p₂, w₂, h₂, k₂⟩ := hb
      refine ⟨p₁ + p₂, w₁ + w₂, ?_, ?_⟩
      · change w₁.1 + w₂.1 = _
        rw [h₁, h₂, map_add, add_smul]
        abel
      · rw [map_add, map_add, map_add, k₁, k₂]
    | unit s r =>
      refine ⟨r, r • ⟨basedCycle y (j + 1) (E s), basedCycle_mem y j (E s)⟩, ?_, ?_⟩
      · change r • basedCycle y (j + 1) (E s) = _
        rw [basedCycle, smul_sub, map_smul, he]
        rfl
      · have h1 : cls (r • generator s) = r • (E s).homotopyClass := by
          rw [map_smul]
          exact congrArg _ (linearExtend_generator _ _)
        rw [map_zsmul, h1, map_zsmul]
        rfl
  obtain ⟨a, w, hw, hwc⟩ := total z'
  have hk := key z'
  let v : Chains ℤ Y (j + 1) := w.1
  have hv0 : v = e (j + 1) z' - a • generator (ContinuousMap.const (Simplex (j + 1)) y) := hw
  rw [hz', map_zero, add_zero] at hk
  have hcw : Chains.boundary ℤ j (a • generator (ContinuousMap.const (Simplex (j + 1)) y)) = 0 := by
    have h' : a • generator (ContinuousMap.const (Simplex (j + 1)) y) =
        z' - Chains.boundary ℤ (j + 1) (P (j + 1) z') - v := by
      rw [hk, sub_sub_cancel, hv0, sub_sub_cancel]
    have sq : Chains.boundary ℤ j (Chains.boundary ℤ (j + 1) (P (j + 1) z')) = 0 :=
      (singularComplex ℤ Y).d_sq j (P (j + 1) z')
    have w0 : Chains.boundary ℤ j v = 0 :=
      ((singularComplex ℤ Y).mem_cycles_succ j _).1 w.2
    rw [h', map_sub, map_sub, hz', sq, w0, sub_zero, sub_zero]
  have hbound : ∃ b, Chains.boundary ℤ (j + 1) b =
      a • generator (ContinuousMap.const (Simplex (j + 1)) y) := by
    rcases Nat.even_or_odd j with heven | hodd
    · refine ⟨a • generator (ContinuousMap.const (Simplex (j + 2)) y), ?_⟩
      rw [map_smul, boundary_const_generator, sum_alternating, ite_eq_right, one_smul]
      rw [show j + 1 + 2 = j + 2 + 1 by omega, Nat.even_add_one, not_not]
      exact heven.add even_two
    · refine ⟨0, ?_⟩
      have h₁ : Chains.boundary ℤ j (generator (ContinuousMap.const (Simplex (j + 1)) y)) =
          generator (ContinuousMap.const (Simplex j) y) := by
        rw [boundary_const_generator, sum_alternating, ite_eq_right, one_smul]
        rw [show j + 2 = j + 1 + 1 from rfl, Nat.even_add_one, not_not]
        exact hodd.add_one
      have ha0 : a = 0 := by
        rw [map_smul, h₁] at hcw
        exact (smul_eq_zero.1 hcw).resolve_right (Finsupp.single_ne_zero.2 one_ne_zero)
      rw [map_zero, ha0, zero_smul]
  obtain ⟨b, hb⟩ := hbound
  rw [hfc, ← hwc]
  refine ((singularComplex ℤ Y).cycleClass_eq_iff w.2 hz).2 ?_
  refine ⟨-(P (j + 1) z' + b), ?_⟩
  change Chains.boundary ℤ (j + 1) (-(P (j + 1) z' + b)) = v - z'
  rw [map_neg, map_add, hb, hv0]
  have : Chains.boundary ℤ (j + 1) (P (j + 1) z') = z' - e (j + 1) z' := hk
  rw [this]
  abel

end Sum

theorem exists_simplex_collapse (j : ℕ) :
    ∃ (q : C(Simplex (j + 1), HandleSphere (j + 1 + 1))) (p₀ : HandleSphere (j + 1 + 1)),
      (∀ y ∈ SimplexBoundary.boundary (j + 1), q y = p₀) ∧ Surjective q ∧
      ∀ y y', q y = q y' → y = y' ∨
        (y ∈ SimplexBoundary.boundary (j + 1) ∧ y' ∈ SimplexBoundary.boundary (j + 1)) := by
  classical
  let E := Fin (j + 1) → ℝ
  obtain ⟨e, he⟩ := exists_simplex_cube_homeomorph (j + 1)
  have hcube : (interior (Icc (0 : E) 1)).Nonempty := by
    refine ⟨fun _ => 1 / 2, ?_⟩
    rw [interior_unitCube]
    exact fun i _ => ⟨by norm_num, by norm_num⟩
  obtain ⟨h, hint, -, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_Icc (0 : E) 1) hcube (isBounded_Icc _ _)
  let val : Simplex (j + 1) → E := fun y i => (e y i : ℝ)
  have hval : Continuous val := continuous_pi fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp e.continuous)
  have hmem (y : Simplex (j + 1)) : val y ∈ Icc (0 : E) 1 :=
    ⟨fun i => (e y i).2.1, fun i => (e y i).2.2⟩
  have hinj : Injective val := fun a b hab =>
    e.injective (funext fun i => Subtype.ext (congrFun hab i))
  have hsurj (w : E) (hw : w ∈ Icc (0 : E) 1) : ∃ y, val y = w :=
    ⟨e.symm fun i => ⟨w i, hw.1 i, hw.2 i⟩, funext fun i => by
      change ((e (e.symm _) i : I) : ℝ) = w i
      rw [e.apply_symm_apply]⟩
  have hbd (y : Simplex (j + 1)) : y ∈ SimplexBoundary.boundary (j + 1) ↔
      val y ∈ frontier (Icc (0 : E) 1) := by
    rw [he y, isClosed_Icc.frontier_eq, interior_unitCube, Set.mem_sdiff, and_iff_right (hmem y),
      mem_univ_pi, not_forall]
    refine exists_congr fun i => ?_
    rw [mem_Ioo, not_and_or, not_lt, not_lt, ← Set.Icc.coe_eq_zero, ← Set.Icc.coe_eq_one]
    exact or_congr ⟨fun hi => hi.le, fun hi => le_antisymm hi (e y i).2.1⟩
      ⟨fun hi => hi.ge, fun hi => le_antisymm (e y i).2.2 hi⟩
  let c : OnePoint E ≃ₜ HandleSphere (j + 1 + 1) :=
    onePointEquivSphereOfFinrankEq (ι := Fin (j + 1 + 1))
      (by rw [Module.finrank_fin_fun, Fintype.card_fin])
  let q₀ : Simplex (j + 1) → OnePoint E := fun y => ballCollapse E (h (val y))
  have hq₀ : Continuous q₀ := (continuous_ballCollapse E).comp (h.continuous.comp hval)
  have hout (y : Simplex (j + 1)) (hy : y ∈ SimplexBoundary.boundary (j + 1)) :
      q₀ y = OnePoint.infty := by
    refine ballCollapse_of_notMem E _ ?_
    have : h (val y) ∈ sphere (0 : E) 1 := hfr ▸ mem_image_of_mem h ((hbd y).1 hy)
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 this]
    exact lt_irrefl 1
  have hin (y : Simplex (j + 1)) (hy : y ∉ SimplexBoundary.boundary (j + 1)) :
      h (val y) ∈ ball (0 : E) 1 := by
    rw [← hint]
    refine mem_image_of_mem h ?_
    by_contra hn
    exact hy ((hbd y).2 ⟨subset_closure (hmem y), hn⟩)
  refine ⟨⟨c ∘ q₀, c.continuous.comp hq₀⟩, c OnePoint.infty,
    fun y hy => congrArg c (hout y hy), fun s => ?_, fun y y' hyy => ?_⟩
  · obtain ⟨w, rfl⟩ := c.surjective s
    induction w using OnePoint.rec with
    | infty =>
      have : vertex (0 : Fin (j + 1 + 1)) ∈ SimplexBoundary.boundary (j + 1) :=
        ⟨1, by
          change (vertex (0 : Fin (j + 1 + 1))).1 1 = 0
          exact Pi.single_eq_of_ne (show (1 : Fin (j + 1 + 1)) ≠ 0 from one_ne_zero) (1 : ℝ)⟩
      exact ⟨_, congrArg c (hout _ this)⟩
    | coe w =>
      have hb : (Homeomorph.unitBall w : E) ∈ ball (0 : E) 1 := (Homeomorph.unitBall w).2
      obtain ⟨x, hx, hxw⟩ : (Homeomorph.unitBall w : E) ∈ h '' interior (Icc (0 : E) 1) := by
        rw [hint]
        exact hb
      obtain ⟨y, rfl⟩ := hsurj x (interior_subset hx)
      refine ⟨y, congrArg c ?_⟩
      change ballCollapse E (h (val y)) = w
      rw [hxw, ballCollapse_of_mem E _ hb]
      exact congrArg _ (Homeomorph.unitBall.symm_apply_apply w)
  · have h' : q₀ y = q₀ y' := c.injective hyy
    by_cases hy : y ∈ SimplexBoundary.boundary (j + 1)
    · by_cases hy' : y' ∈ SimplexBoundary.boundary (j + 1)
      · exact Or.inr ⟨hy, hy'⟩
      · rw [hout y hy] at h'
        change _ = ballCollapse E (h (val y')) at h'
        rw [ballCollapse_of_mem E _ (hin y' hy')] at h'
        exact absurd h' (OnePoint.infty_ne_coe _)
    · by_cases hy' : y' ∈ SimplexBoundary.boundary (j + 1)
      · rw [hout y' hy'] at h'
        change ballCollapse E (h (val y)) = _ at h'
        rw [ballCollapse_of_mem E _ (hin y hy)] at h'
        exact absurd h' (OnePoint.coe_ne_infty _)
      · refine Or.inl (hinj (h.injective ?_))
        change ballCollapse E (h (val y)) = ballCollapse E (h (val y')) at h'
        rw [ballCollapse_of_mem E _ (hin y hy), ballCollapse_of_mem E _ (hin y' hy')] at h'
        exact congrArg Subtype.val (Homeomorph.unitBall.symm.injective (OnePoint.coe_injective h'))

theorem exists_sphere_map_zero (j : ℕ) (hj : 1 ≤ j) {Y : Type} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (y₀ : Y)
    (hH : ∀ i, 0 < i → i < j + 1 → Subsingleton (Homology ℤ Y i))
    (x : Homology ℤ Y (j + 1)) :
    ∃ (g : C(HandleSphere (j + 1 + 1), Y))
      (w : Homology ℤ (HandleSphere (j + 1 + 1)) (j + 1)),
      AddSubgroup.zmultiples w = ⊤ ∧ Homology.map ℤ g (j + 1) w = x := by
  let S := HandleSphere (j + 1 + 1)
  obtain ⟨q, p₀, hqb, hqs, hqi⟩ := exists_simplex_collapse j
  have hq : IsQuotientMap q :=
    (q.continuous.isClosedMap).isQuotientMap q.continuous hqs
  let Q : BasedSimplex p₀ (j + 1) := ⟨q, hqb⟩
  let w := basedClass p₀ j Q
  have desc {Z : Type} [TopologicalSpace Z] (z₀ : Z) (f : BasedSimplex z₀ (j + 1)) :
      ∃ g : C(S, Z), Homology.map ℤ g (j + 1) w = basedClass z₀ j f := by
    have hfac : FactorsThrough f.simplex q := fun a b hab => by
      rcases hqi a b hab with h | ⟨ha, hb⟩
      · rw [h]
      · rw [f.boundary_eq a ha, f.boundary_eq b hb]
    let g : C(S, Z) := hq.lift f.simplex hfac
    have hg : g.comp q = f.simplex := hq.lift_comp _ hfac
    have hgp : g p₀ = z₀ := by
      have hv : vertex (0 : Fin (j + 1 + 1)) ∈ SimplexBoundary.boundary (j + 1) :=
        ⟨1, by
          change (vertex (0 : Fin (j + 1 + 1))).1 1 = 0
          exact Pi.single_eq_of_ne (show (1 : Fin (j + 1 + 1)) ≠ 0 from one_ne_zero) (1 : ℝ)⟩
      rw [← hqb _ hv]
      exact (DFunLike.congr_fun hg _).trans (f.boundary_eq _ hv)
    refine ⟨g, ?_⟩
    have hmap : push ℤ g (j + 1) (basedCycle p₀ (j + 1) Q) = basedCycle z₀ (j + 1) f := by
      rw [basedCycle, basedCycle, map_sub, push_generator, push_generator]
      congr 2
      exact ContinuousMap.ext fun _ => hgp
    refine ((inducedMap ℤ g).homologyMap_cycleClass (basedCycle_mem p₀ j Q)).trans ?_
    exact congrArg ((singularComplex ℤ Z).quotientMap (j + 1)) (Subtype.ext hmap)
  have : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
    (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < j + 1 + 1)) 0 zero_le_one)
  have : SimplyConnectedSpace S :=
    SmoothCobordism.Slide.simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have hHS : ∀ i, 0 < i → i < j + 1 → Subsingleton (Homology ℤ S i) := fun i h0 hi =>
    subsingleton_homology_sphere h0 (by omega)
  obtain ⟨f, hf⟩ := exists_based_eq_class y₀ j (by omega) hH x
  obtain ⟨g, hg⟩ := desc y₀ f
  refine ⟨g, w, ?_, hg.trans hf⟩
  obtain ⟨gen, hgen⟩ := (OddSurgery.isAddCyclic_homology_sphere (j + 1) (by omega)).exists_generator
  obtain ⟨f', hf'⟩ := exists_based_eq_class p₀ j (by omega) hHS gen
  obtain ⟨g', hg'⟩ := desc p₀ f'
  have hgw : Homology.map ℤ g' (j + 1) w = gen := hg'.trans hf'
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen w)
  obtain ⟨d, hd⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen (Homology.map ℤ g' (j + 1) gen))
  have hfree (n : ℤ) (hn : n • gen = 0) : n = 0 := by
    obtain ⟨c, θ, -, hθ, -, -, hcd⟩ := exists_collapse_cocycle (E := Fin (j + 1) → ℝ)
      (j := j) (by omega) (Module.finrank_fin_fun ℝ)
    obtain ⟨-, -, -, z, hz, hθz⟩ := hcd 0
    obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.1
      (hgen ((singularComplex ℤ S).cycleClass z hz))
    have h0 : n • (singularComplex ℤ S).cycleClass z hz = 0 := by
      rw [← ha, smul_comm, hn]
      exact zsmul_zero _
    have h1 : (singularComplex ℤ S).quotientMap (j + 1) (n • ⟨z, hz⟩) = 0 :=
      (map_zsmul _ n _).trans h0
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
    have h2 : θ (n • z) = 0 := by
      have hb' : Chains.boundary ℤ (j + 1) b = n • z := hb
      rw [← hb']
      exact LinearMap.congr_fun hθ b
    have h3 : n • θ z = 0 := (map_zsmul θ.toAddMonoidHom n z).symm.trans h2
    exact (smul_eq_zero.1 h3).resolve_right hθz
  have hmd : m * d = 1 := by
    have h1 : gen = (m * d) • gen := by
      conv_lhs => rw [← hgw, ← hm]
      rw [mul_smul, hd]
      exact map_zsmul (Homology.map ℤ g' (j + 1)).toAddMonoidHom m gen
    have h2 : (m * d - 1) • gen = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.1 (hfree _ h2)
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen v)
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨a * d, ?_⟩
  rw [← ha, ← hm, ← mul_smul, mul_assoc, mul_comm d m, hmd, mul_one]

theorem exists_sphere_map (j : ℕ) (hj : 1 ≤ j) {X : Type u} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [SimplyConnectedSpace X]
    (hH : ∀ i, 0 < i → i < j + 1 → Subsingleton (Homology ℤ X i))
    (x : Homology ℤ X (j + 1)) :
    ∃ (g : C(HandleSphere (j + 1 + 1), X))
      (w : Homology ℤ (HandleSphere (j + 1 + 1)) (j + 1)),
      AddSubgroup.zmultiples w = ⊤ ∧ Homology.map ℤ g (j + 1) w = x := by
  have := small_of_secondCountable X
  let Y := Shrink.{0} X
  let : TopologicalSpace Y := TopologicalSpace.induced (equivShrink X).symm inferInstance
  let e : Y ≃ₜ X := (equivShrink X).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : SimplyConnectedSpace Y := e.toHomotopyEquiv.simplyConnectedSpace
  have hHY : ∀ i, 0 < i → i < j + 1 → Subsingleton (Homology ℤ Y i) := fun i h0 hi => by
    have := hH i h0 hi
    have hinj : Injective (Homology.map ℤ (e : C(Y, X)) i) :=
      injective_homology_of_homeomorph e.symm i
    exact ⟨fun a b => hinj (Subsingleton.elim _ _)⟩
  have back : ((e : C(Y, X)).comp (e.symm : C(X, Y))) = ContinuousMap.id X :=
    ContinuousMap.ext fun a => e.apply_symm_apply a
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨g, w, hw, hg⟩ := exists_sphere_map_zero j hj y₀ hHY
    (Homology.map ℤ (e.symm : C(X, Y)) (j + 1) x)
  refine ⟨(e : C(Y, X)).comp g, w, hw, ?_⟩
  refine (LinearMap.congr_fun (Homology.map_comp ℤ g (e : C(Y, X)) (j + 1)) w).trans ?_
  change Homology.map ℤ (e : C(Y, X)) (j + 1) (Homology.map ℤ g (j + 1) w) = x
  rw [hg]
  refine (LinearMap.congr_fun (Homology.map_comp ℤ (e.symm : C(X, Y)) (e : C(Y, X)) (j + 1))
    x).symm.trans ?_
  rw [back]
  exact LinearMap.congr_fun (Homology.map_id ℤ X (j + 1)) x

namespace Filling

variable {n k : ℕ} {M : OrientedHomotopySphere.{u} n} (F : Filling k M)

def Carries (f : C(HandleSphere (k + 1), F.total)) (x : F.homology) : Prop :=
  ∃ g : Homology ℤ (HandleSphere (k + 1)) k, AddSubgroup.zmultiples g = ⊤ ∧
    Homology.map ℤ f k g = x

theorem exists_interior_sphere (hk : 3 ≤ k) (x : F.homology) :
    ∃ f : C(HandleSphere (k + 1), F.total),
      (∀ s, (manifoldModel (n + 1)).IsInteriorPoint (f s)) ∧ F.Carries f x := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := F.isConnectedBelow.1
  have : SimplyConnectedSpace F.total :=
    simplyConnectedSpace_of_subsingleton_pi (F.isConnectedBelow.2 1 one_pos (by omega))
  obtain ⟨g, w, hw, hg⟩ := exists_sphere_map j (by omega) (X := F.total)
    (fun i h0 hi => F.subsingleton_homology h0 hi) x
  have : Nonempty M.space := by
    obtain ⟨e⟩ := M.homotopyEquivSphere
    exact ⟨e.invFun ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  have : Nonempty M.toCompactManifold := this
  obtain ⟨r, hr, hrb⟩ := OddSurgery.exists_push_into_interior F.boundary
  refine ⟨r.comp g, fun s => ?_, w, hw, ?_⟩
  · rcases (manifoldModel (n + 1)).isInteriorPoint_or_isBoundaryPoint (r (g s)) with h | h
    · exact h
    · exact absurd (F.boundary.range_eq.ge h) (hrb (g s))
  · have h1 : Homology.map ℤ r (j + 1) x = x := by
      rw [← Homology.map_eq_of_homotopic ℤ hr, Homology.map_id]
      rfl
    refine (LinearMap.congr_fun (Homology.map_comp ℤ g r (j + 1)) w).trans ?_
    change Homology.map ℤ r (j + 1) (Homology.map ℤ g (j + 1) w) = x
    rw [hg, h1]

end Filling

end Novikov.HomotopySphere.EvenSurgery
