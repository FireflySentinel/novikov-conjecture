module

public import Novikov.WallSurgery.Normal.BelowMiddle.Gluing
public import Novikov.HomotopySphere.OddSurgery.Connectivity
public import Novikov.HomotopySphere.OddSurgery.Parity.Trace

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Normal

universe u v w

open SmoothCobordism (closedModel cobordismModel CompactManifold RelativeCobordism SurgeryTube
  Surgery HandleSphere openUnitBall)
open Novikov.HomotopySphere.OddSurgery
  (exists_displacement exists_homotopy_avoiding surgeryCore isOpenEmbedding_surgeryCore tubeCore
    surgeryBelt surgeryOld range_surgeryOld discCentre)
open Novikov.HomotopySphere.OddSurgery.Parity
  (HandleCell cellMap isOpenEmbedding_cellMap range_old_union_range_cellMap cellMap_mem_range_old
    cellMap_high highCells highHomeomorph oldEquiv)

theorem exists_disc_extension_ne_zero {r c : ℕ} (h : r < c)
    (f : C(HandleSphere r, EuclideanSpace ℝ (Fin c))) (hf : ∀ z, f z ≠ 0) :
    ∃ g : C(closedBall (0 : EuclideanSpace ℝ (Fin r)) 1, EuclideanSpace ℝ (Fin c)),
      (∀ x, g x ≠ 0) ∧ ∀ z, g (sphereToBall z) = f z := by
  let A : Set (closedBall (0 : EuclideanSpace ℝ (Fin r)) 1) := {x | ‖x.1‖ = 1}
  have hA : IsClosed A :=
    isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
  let f₀ : C(A, Fin c → ℝ) :=
    ⟨fun a => WithLp.ofLp (f ⟨a.1.1, mem_sphere_zero_iff_norm.2 a.2⟩),
      (PiLp.continuous_ofLp 2 _).comp (f.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))⟩
  obtain ⟨g₀, hg₀⟩ := ContinuousMap.exists_restrict_eq hA f₀
  let g : closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 → EuclideanSpace ℝ (Fin c) :=
    fun x => WithLp.toLp 2 (g₀ x)
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp g₀.continuous
  have hgA (z : HandleSphere r) : g (sphereToBall z) = f z := by
    have h : g₀ (sphereToBall z) = WithLp.ofLp (f z) :=
      DFunLike.congr_fun hg₀ ⟨sphereToBall z, norm_sphereToBall z⟩
    change WithLp.toLp 2 (g₀ (sphereToBall z)) = f z
    rw [h, WithLp.toLp_ofLp]
  obtain ⟨d, hd, -, -, hdA, hne⟩ := exists_displacement
    (fun x : closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 => WithLp.ofLp x.1)
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
    (fun x y e => Subtype.ext (WithLp.ofLp_injective 2 e)) h univ g hg.continuousOn
    (by
      have e : {x | x ∈ (univ : Set (closedBall (0 : EuclideanSpace ℝ (Fin r)) 1)) ∧
          ‖g x‖ ≤ 1 / 2} = {x | ‖g x‖ ≤ 1 / 2} := by simp
      rw [e]
      exact (isClosed_le hg.norm continuous_const).isCompact)
    A hA (fun a ha _ => by
      have e : a = sphereToBall ⟨a.1, mem_sphere_zero_iff_norm.2 ha⟩ := rfl
      rw [e, hgA]
      exact hf _)
  refine ⟨⟨fun x => g x + d x, hg.add (continuousOn_univ.1 hd)⟩, fun x => hne x (mem_univ _),
    fun z => ?_⟩
  change g (sphereToBall z) + d (sphereToBall z) = f z
  rw [hdA _ (norm_sphereToBall z) (mem_univ _), add_zero, hgA]

theorem isConnectedMap_prodMap {A : Type*} {B : Type*} {P : Type*} {Q : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace P] [TopologicalSpace Q] {i : C(A, B)} {j : C(P, Q)}
    {k : ℕ} (hi : IsConnectedMap k i) (hj : IsConnectedMap k j) :
    IsConnectedMap k (i.prodMap j) := by
  intro n hn α
  have bd (z : HandleSphere n) :
      α.disc (sphereToBall z) = (i (α.sphere z).1, j (α.sphere z).2) := α.disc_sphere z
  obtain ⟨h₁, b₁, ⟨H₁⟩⟩ := hi n hn ⟨ContinuousMap.fst.comp α.sphere,
    ContinuousMap.fst.comp α.disc, fun z => congrArg Prod.fst (bd z)⟩
  obtain ⟨h₂, b₂, ⟨H₂⟩⟩ := hj n hn ⟨ContinuousMap.snd.comp α.sphere,
    ContinuousMap.snd.comp α.disc, fun z => congrArg Prod.snd (bd z)⟩
  refine ⟨h₁.prodMk h₂, fun z => Prod.ext (b₁ z) (b₂ z),
    ⟨⟨⟨⟨fun w => (H₁ w, H₂ w), H₁.continuous.prodMk H₂.continuous⟩,
      fun x => Prod.ext (H₁.apply_zero x) (H₂.apply_zero x),
      fun x => Prod.ext (H₁.apply_one x) (H₂.apply_one x)⟩,
      fun t x hx => Prod.ext (H₁.eq_fst t hx) (H₂.eq_fst t hx)⟩⟩⟩

def ballLineHomotopy {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K) (f g : C(X, K)) (S : Set X)
    (h : ∀ x ∈ S, f x = g x) : f.HomotopyRel g S where
  toFun w := ⟨(1 - (w.1 : ℝ)) • (f w.2).1 + (w.1 : ℝ) • (g w.2).1,
    hK (f w.2).2 (g w.2).2 (sub_nonneg.2 w.1.2.2) w.1.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by
    have ht : Continuous fun w : I × X => (w.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact Continuous.subtype_mk (((continuous_const.sub ht).smul
      (continuous_subtype_val.comp (f.continuous.comp continuous_snd))).add
      (ht.smul (continuous_subtype_val.comp (g.continuous.comp continuous_snd)))) _
  map_zero_left x := Subtype.ext (by simp)
  map_one_left x := Subtype.ext (by simp)
  prop' t x hx := Subtype.ext (by
    change (1 - (t : ℝ)) • (f x).1 + (t : ℝ) • (g x).1 = (f x).1
    rw [h x hx, ← add_smul, sub_add_cancel, one_smul])

theorem isConnectedMap_sphereToBall (m : ℕ) :
    IsConnectedMap m (⟨sphereToBall, continuous_subtype_val.subtype_mk _⟩ :
      C(HandleSphere (m + 1), closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) := by
  intro r hr α
  have bd (z : HandleSphere r) : α.disc (sphereToBall z) = sphereToBall (α.sphere z) :=
    α.disc_sphere z
  obtain ⟨g, hg, hgb⟩ := exists_disc_extension_ne_zero (c := m + 1) (by omega)
    ⟨fun z => (α.sphere z).1, continuous_subtype_val.comp α.sphere.continuous⟩ fun z h => by
      have h' := mem_sphere_zero_iff_norm.1 (α.sphere z).2
      change (α.sphere z).1 = 0 at h
      rw [h, norm_zero] at h'
      exact zero_ne_one h'
  have hmem (x) : ‖g x‖⁻¹ • g x ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hg x))]
  let h : C(closedBall (0 : EuclideanSpace ℝ (Fin r)) 1, HandleSphere (m + 1)) :=
    ⟨fun x => ⟨_, hmem x⟩, ((g.continuous.norm.inv₀ fun x => norm_ne_zero_iff.2 (hg x)).smul
      g.continuous).subtype_mk _⟩
  have hb (z : HandleSphere r) : h (sphereToBall z) = α.sphere z := by
    refine Subtype.ext ?_
    have e : g (sphereToBall z) = (α.sphere z).1 := hgb z
    change ‖g (sphereToBall z)‖⁻¹ • g (sphereToBall z) = (α.sphere z).1
    rw [e, mem_sphere_zero_iff_norm.1 (α.sphere z).2, inv_one, one_smul]
  refine ⟨h, hb, ⟨ballLineHomotopy (convex_closedBall _ _) _ α.disc _ fun x hx => ?_⟩⟩
  obtain ⟨z, rfl⟩ := hx
  change sphereToBall (h (sphereToBall z)) = _
  rw [hb, bd]

theorem isConnectedMap_puncturedBall {q r : ℕ} (hr : r < q) :
    IsConnectedMap r (⟨Subtype.val, continuous_subtype_val⟩ :
      C({x : openUnitBall q // x.1 ≠ 0}, openUnitBall q)) := by
  intro n hn α
  have bd (z : HandleSphere n) : α.disc (sphereToBall z) = (α.sphere z).1 := α.disc_sphere z
  let f : C(HandleSphere n, EuclideanSpace ℝ (Fin q)) :=
    ⟨fun z => (α.sphere z).1.1, continuous_subtype_val.comp
      (continuous_subtype_val.comp α.sphere.continuous)⟩
  obtain ⟨g, hg, hgb⟩ := exists_disc_extension_ne_zero (c := q) (by omega) f
    fun z => (α.sphere z).2
  obtain ⟨R, hR0, hR1, hR⟩ : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ z, ‖f z‖ ≤ R := by
    rcases isEmpty_or_nonempty (HandleSphere n) with h | h
    · exact ⟨1 / 2, by norm_num, by norm_num, fun z => h.elim z⟩
    · obtain ⟨z₀, -, hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
        f.continuous.norm.continuousOn
      refine ⟨‖f z₀‖, norm_pos_iff.2 (α.sphere z₀).2, ?_, fun z => hz (mem_univ z)⟩
      exact mem_ball_zero_iff.1 (α.sphere z₀).1.2
  let ρ (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : EuclideanSpace ℝ (Fin q) :=
    (min ‖g x‖ R / ‖g x‖) • g x
  have hρ (x) : ‖ρ x‖ = min ‖g x‖ R := by
    have h0 : 0 < ‖g x‖ := norm_pos_iff.2 (hg x)
    change ‖(min ‖g x‖ R / ‖g x‖) • g x‖ = _
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_min h0.le hR0.le) h0.le),
      div_mul_cancel₀ _ h0.ne']
  have hρc : Continuous ρ :=
    ((g.continuous.norm.min continuous_const).div g.continuous.norm
      fun x => norm_ne_zero_iff.2 (hg x)).smul g.continuous
  have hmem (x) : ρ x ∈ openUnitBall q :=
    mem_ball_zero_iff.2 ((hρ x).trans_lt ((min_le_right _ _).trans_lt hR1))
  have hne (x) : ρ x ≠ 0 :=
    norm_pos_iff.1 (by rw [hρ]; exact lt_min (norm_pos_iff.2 (hg x)) hR0)
  let h : C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, {x : openUnitBall q // x.1 ≠ 0}) :=
    ⟨fun x => ⟨⟨ρ x, hmem x⟩, hne x⟩, (hρc.subtype_mk _).subtype_mk _⟩
  have hb (z : HandleSphere n) : h (sphereToBall z) = α.sphere z := by
    refine Subtype.ext (Subtype.ext ?_)
    have e : g (sphereToBall z) = (α.sphere z).1.1 := hgb z
    have le : ‖(α.sphere z).1.1‖ ≤ R := hR z
    change (min ‖g (sphereToBall z)‖ R / ‖g (sphereToBall z)‖) • g (sphereToBall z) =
      (α.sphere z).1.1
    rw [e, min_eq_left le, div_self (norm_ne_zero_iff.2 (α.sphere z).2), one_smul]
  refine ⟨h, hb, ⟨ballLineHomotopy (K := ball (0 : EuclideanSpace ℝ (Fin q)) 1) (convex_ball _ _)
    _ α.disc _ fun x hx => ?_⟩⟩
  obtain ⟨z, rfl⟩ := hx
  change (h (sphereToBall z)).1 = α.disc (sphereToBall z)
  rw [hb]
  exact (bd z).symm

variable {k q m : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {T : SurgeryTube V q m} {s : Surgery T V'}
  {c : RelativeCobordism V V' B}

theorem isConnectedMap_tubeComplement (T : SurgeryTube V q m) :
    IsConnectedMap m (⟨Subtype.val, continuous_subtype_val⟩ : C(T.complement, V)) := by
  intro r hr α
  have bd (z : HandleSphere r) : α.disc (sphereToBall z) = (α.sphere z).1 := α.disc_sphere z
  have hcore : tubeCore (surgeryCore T) = T.core := rfl
  obtain ⟨f, ⟨H⟩, hf⟩ := exists_homotopy_avoiding (surgeryCore T) (isOpenEmbedding_surgeryCore T)
    (fun x : closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 => WithLp.ofLp x.1)
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
    (fun x y e => Subtype.ext (WithLp.ofLp_injective 2 e)) (show r < m + 1 by omega) α.disc
    (range sphereToBall) (isCompact_range (continuous_subtype_val.subtype_mk _)).isClosed (by
      rintro _ ⟨z, rfl⟩
      rw [bd, hcore]
      exact (α.sphere z).2)
  let h : C(closedBall (0 : EuclideanSpace ℝ (Fin r)) 1, T.complement) :=
    ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩
  have hb (z : HandleSphere r) : h (sphereToBall z) = α.sphere z :=
    Subtype.ext ((H.fst_eq_snd ⟨z, rfl⟩).symm.trans (bd z))
  refine ⟨h, hb, ?_⟩
  have e : (⟨Subtype.val, continuous_subtype_val⟩ : C(T.complement, V)).comp h = f :=
    ContinuousMap.ext fun _ => rfl
  rw [e]
  refine ContinuousMap.HomotopicRel.symm ⟨H⟩ |> fun ⟨K⟩ => ⟨⟨K.toHomotopy, fun t x hx => ?_⟩⟩
  exact (K.eq_fst t hx).trans rfl

def lowerMap (c : RelativeCobordism V V' B) : C(V, c.total) :=
  ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩

def upperMap (c : RelativeCobordism V V' B) : C(V', c.total) :=
  ⟨c.upper, c.upper_isSmoothEmbedding.isEmbedding.continuous⟩

theorem SurgeryTrace.mem_complement_of_notMem_core (τ : SurgeryTrace T s c) {x : V}
    (hx : x ∉ T.core) (t : unitInterval) : ((x, t) : V × unitInterval) ∈ τ.tube.complement := by
  rintro ⟨a, ha⟩
  change τ.tube.toFun (a, SmoothCobordism.halfSpaceOrigin (m + 1 + 1)) = ((x, t) : V × unitInterval)
    at ha
  rw [τ.tube_apply] at ha
  exact hx ⟨a, congrArg (fun z : V × unitInterval => z.1) ha⟩

theorem SurgeryTrace.continuous_coreDisc (τ : SurgeryTrace T s c) : Continuous τ.coreDisc := by
  let C₁ : Set (closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) := {x | ‖x.1‖ ≤ 1 / 2}
  let C₂ : Set (closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) := {x | 1 / 2 ≤ ‖x.1‖}
  have hnorm : Continuous fun x : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 => ‖x.1‖ :=
    continuous_norm.comp continuous_subtype_val
  have hC₁ : IsClosed C₁ := isClosed_le hnorm continuous_const
  have hC₂ : IsClosed C₂ := isClosed_le continuous_const hnorm
  have hne (x : C₂) : ‖x.1.1‖ ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (show 1 / 2 ≤ ‖x.1.1‖ from x.2)).ne'
  have hz (x : C₂) : ‖x.1.1‖⁻¹ • x.1.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin q)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne x)]
  have ht (x : C₂) : 5 / 6 * (2 - 2 * ‖x.1.1‖) ∈ Icc (0 : ℝ) 1 := by
    have h₁ : ‖x.1.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.1.2
    have h₂ : 1 / 2 ≤ ‖x.1.1‖ := x.2
    constructor <;> linarith
  have hlt (x : C₂) : (5 / 6 * (2 - 2 * ‖x.1.1‖) : ℝ) < 1 := by
    have h₂ : 1 / 2 ≤ ‖x.1.1‖ := x.2
    linarith
  let g (x : C₂) : c.total := τ.handle.old ⟨(T.toFun (⟨_, hz x⟩, 0), ⟨_, ht x⟩),
    τ.mem_complement _ _ (hlt x)⟩
  have hg : Continuous g := by
    have hn : Continuous fun x : C₂ => ‖x.1.1‖ := hnorm.comp continuous_subtype_val
    have h₁ : Continuous fun x : C₂ => (⟨_, hz x⟩ : HandleSphere q) :=
      Continuous.subtype_mk ((hn.inv₀ hne).smul
        (continuous_subtype_val.comp continuous_subtype_val)) _
    have h₂ : Continuous fun x : C₂ => (⟨_, ht x⟩ : unitInterval) :=
      (continuous_const.mul (continuous_const.sub (continuous_const.mul hn))).subtype_mk _
    have h₃ : Continuous fun x : C₂ => T.toFun (⟨_, hz x⟩, 0) :=
      T.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp (h₁.prodMk continuous_const)
    refine τ.handle.old_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp ?_
    exact IsInducing.subtypeVal.continuous_iff.2 (h₃.prodMk h₂)
  have h₁ (x : C₁) : τ.coreDisc x.1 = τ.handle.disc
      (⟨x.1.1, mem_ball_zero_iff.2 (lt_of_le_of_lt x.2 (by norm_num))⟩,
        ⟨0, mem_ball_self one_pos⟩) := dite_eq_left x.2
  have h₂ (x : C₂) : τ.coreDisc x.1 = g x := by
    by_cases hx : ‖x.1.1‖ ≤ 1 / 2
    · have e : ‖x.1.1‖ = 1 / 2 := le_antisymm hx x.2
      rw [h₁ ⟨x.1, hx⟩]
      symm
      refine (τ.handle.old_eq_disc _ _ _).2 ⟨norm_ne_zero_iff.1 (hne x), ⟨_, hz x⟩,
        (smul_inv_smul₀ (hne x) _).symm, ?_⟩
      change ((T.toFun (⟨_, hz x⟩, 0), ⟨_, ht x⟩) : V × unitInterval) = τ.tube.toFun (_, _)
      rw [τ.tube_apply]
      refine Prod.ext (congrArg (fun w => T.toFun (⟨_, hz x⟩, w)) ?_) (Subtype.ext ?_)
      · refine PiLp.ext fun i => ?_
        change (0 : ℝ) = ‖x.1.1‖ * (2 * (0 : ℝ) / (1 + ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2))
        rw [mul_zero, zero_div, mul_zero]
      · change 5 / 6 * (2 - 2 * ‖x.1.1‖) = 1 - ‖x.1.1‖ *
          ((1 - ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2) /
            (1 + ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2)) /
          (2 * (1 + ‖x.1.1‖ * ((1 - ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2) /
            (1 + ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2))))
        rw [e, norm_zero]
        norm_num
    · exact dite_eq_right hx
  have c₁ : ContinuousOn τ.coreDisc C₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr ?_ fun x => (h₁ x).symm
    exact τ.handle.disc_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const)
  have c₂ : ContinuousOn τ.coreDisc C₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hg.congr fun x => (h₂ x).symm
  have hu : C₁ ∪ C₂ = univ := eq_univ_of_forall fun x => le_total ‖x.1‖ (1 / 2)
  rw [← continuousOn_univ, ← hu]
  exact (continuousOn_union_iff_of_isClosed hC₁ hC₂).2 ⟨c₁, c₂⟩

theorem SurgeryTrace.isConnectedMap_complement_bottom (τ : SurgeryTrace T s c) (n : ℕ) :
    IsConnectedMap n (⟨fun x => ⟨(x, 0), τ.mem_complement x 0 (by norm_num)⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩ : C(V, τ.tube.complement)) := by
  let p : C(τ.tube.complement, V) :=
    ⟨fun a => (show V × unitInterval from a.1).1, continuous_fst.comp continuous_subtype_val⟩
  have ha : Continuous fun z : I × τ.tube.complement => (show V × unitInterval from z.2.1) :=
    (show Continuous fun a : τ.tube.complement => (show V × unitInterval from a.1) from
      continuous_subtype_val).comp continuous_snd
  have hmem (l : I) (a : τ.tube.complement) :
      (((show V × unitInterval from a.1).1, l * (show V × unitInterval from a.1).2) :
        V × unitInterval) ∈ τ.tube.complement := by
    by_cases hl : (l : ℝ) = 1
    · have : l = 1 := Subtype.ext hl
      rw [this, one_mul]
      exact a.2
    · refine τ.mem_complement _ _ ?_
      change (l : ℝ) * ((show V × unitInterval from a.1).2 : ℝ) < 1
      exact (mul_le_of_le_one_right l.2.1 (show V × unitInterval from a.1).2.2.2).trans_lt
        (lt_of_le_of_ne l.2.2 hl)
  refine isConnectedMap_of_retraction _ p (fun _ => rfl)
    { toFun := fun z => ⟨_, hmem z.1 z.2⟩
      continuous_toFun := IsInducing.subtypeVal.continuous_iff.2
        ((continuous_fst.comp ha).prodMk (continuous_fst.mul (continuous_snd.comp ha)))
      map_zero_left := fun a => Subtype.ext (Prod.ext rfl (zero_mul _))
      map_one_left := fun a => Subtype.ext (Prod.ext rfl (one_mul _))
      prop' := fun t a hx => ?_ } n
  obtain ⟨x, rfl⟩ := hx
  exact Subtype.ext (Prod.ext rfl (mul_zero _))

theorem SurgeryTrace.isConnectedBelowMap_lower (τ : SurgeryTrace T s c) :
    IsConnectedBelowMap q (lowerMap c) := by
  intro r hr α
  let U : Set c.total := range τ.handle.old
  let N : Set c.total := range (cellMap τ.handle)
  have hf := isOpenEmbedding_cellMap τ.handle
  have hU : IsOpen U := τ.handle.old_isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  have hN : IsOpen N := hf.isOpen_range
  let P₀ := {x : openUnitBall q // x.1 ≠ 0}
  let g : P₀ × closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → c.total := fun p =>
    cellMap τ.handle (p.1.1, p.2)
  have hg : IsEmbedding g :=
    hf.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)
  have hgr : range g = U ∩ N := by
    ext w
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(cellMap_mem_range_old τ.handle (p.1.1, p.2)).2 p.1.2, mem_range_self _⟩
    · rintro ⟨h₁, ⟨p, rfl⟩⟩
      exact ⟨(⟨p.1, (cellMap_mem_range_old τ.handle p).1 h₁⟩, p.2), rfl⟩
  let e : P₀ × closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ≃ₜ (U ∩ N : Set c.total) :=
    hg.toHomeomorph.trans (Homeomorph.setCongr hgr)
  let eN : HandleCell q (m + 1) ≃ₜ N := hf.isEmbedding.toHomeomorph
  have hincl : IsConnectedMap r (⟨Subtype.val, continuous_subtype_val⟩ : C(U, c.total)) := by
    refine isConnectedMap_val_of_union hU hN (range_old_union_range_cellMap τ.handle) r ?_
    have h : (⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
        C((U ∩ N : Set c.total), N)) = ((ContinuousMap.mk eN eN.continuous).comp
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(P₀, openUnitBall q)).prodMap
            (ContinuousMap.id _))).comp (ContinuousMap.mk e.symm e.symm.continuous) := by
      refine ContinuousMap.ext fun w => ?_
      obtain ⟨p, rfl⟩ := e.surjective w
      change inclusion inter_subset_right (e p) = eN (((⟨Subtype.val, continuous_subtype_val⟩ :
        C(P₀, openUnitBall q)).prodMap (ContinuousMap.id _)) (e.symm (e p)))
      rw [e.symm_apply_apply]
      rfl
    rw [h]
    exact isConnectedMap_comp (isConnectedMap_homeomorph e.symm r)
      (isConnectedMap_comp (isConnectedMap_prodMap (isConnectedMap_puncturedBall hr)
        (isConnectedMap_homeomorph (Homeomorph.refl _) r)) (isConnectedMap_homeomorph eN r))
  have h : lowerMap c = ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, c.total)).comp
      (ContinuousMap.mk (oldEquiv τ.handle) (oldEquiv τ.handle).continuous)).comp
      ⟨fun x => ⟨(x, 0), τ.mem_complement x 0 (by norm_num)⟩,
        (continuous_id.prodMk continuous_const).subtype_mk _⟩ :=
    ContinuousMap.ext fun x => τ.lower_eq x _
  have hfin : IsConnectedMap r (lowerMap c) := by
    rw [h]
    exact isConnectedMap_comp (τ.isConnectedMap_complement_bottom r)
      (isConnectedMap_comp (isConnectedMap_homeomorph (oldEquiv τ.handle) r) hincl)
  exact hfin r le_rfl α

theorem SurgeryTrace.isConnectedMap_upper (τ : SurgeryTrace T s c) :
    IsConnectedMap m (upperMap c) := by
  let U : Set c.total := range τ.handle.old
  let N : Set c.total := range (cellMap τ.handle)
  have hf := isOpenEmbedding_cellMap τ.handle
  have hU : IsOpen U := τ.handle.old_isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  have hN : IsOpen N := hf.isOpen_range
  have ho := s.old_isSmoothOpenEmbedding.isOpenEmbedding
  have hn := s.new_isSmoothOpenEmbedding.isOpenEmbedding
  let V₁ : Set V' := range s.old
  let V₂ : Set V' := range s.new
  let eo : T.complement ≃ₜ V₁ := ho.isEmbedding.toHomeomorph
  let en : openUnitBall q × HandleSphere (m + 1) ≃ₜ V₂ := hn.isEmbedding.toHomeomorph
  let eN : HandleCell q (m + 1) ≃ₜ N := hf.isEmbedding.toHomeomorph
  let sph : C(HandleSphere (m + 1), closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨sphereToBall, continuous_subtype_val.subtype_mk _⟩
  have new_eq (x : openUnitBall q) (y : HandleSphere (m + 1)) :
      c.upper (s.new (x, y)) = cellMap τ.handle (x, sphereToBall y) := by
    have hy : ‖(sphereToBall y).1‖ = 1 := norm_sphereToBall y
    have hh : (x, sphereToBall y) ∈ highCells q (m + 1) := by
      change 1 / 2 < ‖(sphereToBall y).1‖
      rw [hy]
      norm_num
    rw [τ.upper_new, cellMap_high τ.handle ⟨_, hh⟩]
    refine congrArg τ.handle.rim (Prod.ext rfl (Subtype.ext (Prod.ext (Subtype.ext ?_)
      (Subtype.ext ?_))))
    · change y.1 = ‖(sphereToBall y).1‖⁻¹ • y.1
      rw [hy, inv_one, one_smul]
    · change (0 : ℝ) = 1 - ‖(sphereToBall y).1‖
      rw [hy, sub_self]
  have old_eq (a : T.complement) : c.upper (s.old a) =
      τ.handle.old ⟨(a.1, 1), τ.mem_complement_of_notMem_core a.2 1⟩ := τ.upper_old a _
  have m₁ (w : V₁) : c.upper w.1 ∈ U := by
    obtain ⟨a, ha⟩ := w.2
    rw [← ha, old_eq]
    exact mem_range_self _
  have m₂ (w : V₂) : c.upper w.1 ∈ N := by
    obtain ⟨⟨x, y⟩, ha⟩ := w.2
    rw [← ha, new_eq]
    exact mem_range_self _
  have hup : Continuous c.upper := c.upper_isSmoothEmbedding.isEmbedding.continuous
  let φ₁ : C(V₁, U) :=
    ⟨fun w => ⟨c.upper w.1, m₁ w⟩, (hup.comp continuous_subtype_val).subtype_mk _⟩
  let φ₂ : C(V₂, N) :=
    ⟨fun w => ⟨c.upper w.1, m₂ w⟩, (hup.comp continuous_subtype_val).subtype_mk _⟩
  let φ₁₂ : C((V₁ ∩ V₂ : Set V'), (U ∩ N : Set c.total)) :=
    ⟨fun w => ⟨c.upper w.1, m₁ ⟨w.1, w.2.1⟩, m₂ ⟨w.1, w.2.2⟩⟩,
      (hup.comp continuous_subtype_val).subtype_mk _⟩
  have c₁ : IsConnectedMap m φ₁ := by
    let bot : C(V, τ.tube.complement) := ⟨fun x => ⟨(x, 0), τ.mem_complement x 0 (by norm_num)⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
    let top : C(T.complement, τ.tube.complement) :=
      ⟨fun a => ⟨(a.1, 1), τ.mem_complement_of_notMem_core a.2 1⟩,
        (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
    let inc : C(T.complement, V) := ⟨Subtype.val, continuous_subtype_val⟩
    have htop : IsConnectedMap m top := by
      refine isConnectedMap_congr (f := bot.comp inc) ?_
        (isConnectedMap_comp (isConnectedMap_tubeComplement T)
          (τ.isConnectedMap_complement_bottom m))
      exact ⟨{ toFun := fun z => ⟨(z.2.1, z.1), τ.mem_complement_of_notMem_core z.2.2 z.1⟩
               continuous_toFun := IsInducing.subtypeVal.continuous_iff.2
                 ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
               map_zero_left := fun _ => rfl
               map_one_left := fun _ => rfl }⟩
    have h : φ₁ = ((ContinuousMap.mk (oldEquiv τ.handle) (oldEquiv τ.handle).continuous).comp
        top).comp (ContinuousMap.mk eo.symm eo.symm.continuous) := by
      refine ContinuousMap.ext fun w => ?_
      obtain ⟨a, rfl⟩ := eo.surjective w
      change φ₁ (eo a) = oldEquiv τ.handle (top (eo.symm (eo a)))
      rw [eo.symm_apply_apply]
      exact Subtype.ext (old_eq a)
    rw [h]
    exact isConnectedMap_comp (isConnectedMap_homeomorph eo.symm m)
      (isConnectedMap_comp htop (isConnectedMap_homeomorph (oldEquiv τ.handle) m))
  have c₂ : IsConnectedMap m φ₂ := by
    have h : φ₂ = ((ContinuousMap.mk eN eN.continuous).comp
        ((ContinuousMap.id (openUnitBall q)).prodMap sph)).comp
        (ContinuousMap.mk en.symm en.symm.continuous) := by
      refine ContinuousMap.ext fun w => ?_
      obtain ⟨p, rfl⟩ := en.surjective w
      change φ₂ (en p) = eN (((ContinuousMap.id (openUnitBall q)).prodMap sph) (en.symm (en p)))
      rw [en.symm_apply_apply]
      exact Subtype.ext (new_eq p.1 p.2)
    rw [h]
    exact isConnectedMap_comp (isConnectedMap_homeomorph en.symm m)
      (isConnectedMap_comp (isConnectedMap_prodMap
        (isConnectedMap_homeomorph (Homeomorph.refl _) m) (isConnectedMap_sphereToBall m))
        (isConnectedMap_homeomorph eN m))
  have c₁₂ : IsConnectedMap m φ₁₂ := by
    let P₀ := {x : openUnitBall q // x.1 ≠ 0}
    have belt (x : openUnitBall q) (y : HandleSphere (m + 1)) :
        s.new (x, y) ∈ V₁ ↔ x.1 ≠ 0 := by
      have h : V₁ = (tubeCore (surgeryBelt s))ᶜ := by
        rw [← range_surgeryOld s]
        ext w
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨⟨a.1, a.2⟩, rfl⟩
        · rintro ⟨a, rfl⟩
          exact ⟨⟨a.1, a.2⟩, rfl⟩
      rw [h]
      constructor
      · intro hx h0
        refine hx ⟨y, ?_⟩
        change s.new (discCentre q, y) = s.new (x, y)
        rw [show discCentre q = x from Subtype.ext h0.symm]
      · rintro hx ⟨y', hy'⟩
        have h' := congrArg Prod.fst (hn.injective hy')
        exact hx (congrArg Subtype.val h'.symm)
    let g : P₀ × HandleSphere (m + 1) → V' := fun p => s.new (p.1.1, p.2)
    let g' : P₀ × closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → c.total := fun p =>
      cellMap τ.handle (p.1.1, p.2)
    have hg : IsEmbedding g :=
      hn.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)
    have hg' : IsEmbedding g' :=
      hf.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)
    have hgr : range g = V₁ ∩ V₂ := by
      ext w
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨(belt p.1.1 p.2).2 p.1.2, mem_range_self _⟩
      · rintro ⟨h₁, ⟨⟨x, y⟩, rfl⟩⟩
        exact ⟨(⟨x, (belt x y).1 h₁⟩, y), rfl⟩
    have hgr' : range g' = U ∩ N := by
      ext w
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨(cellMap_mem_range_old τ.handle (p.1.1, p.2)).2 p.1.2, mem_range_self _⟩
      · rintro ⟨h₁, ⟨p, rfl⟩⟩
        exact ⟨(⟨p.1, (cellMap_mem_range_old τ.handle p).1 h₁⟩, p.2), rfl⟩
    let e : P₀ × HandleSphere (m + 1) ≃ₜ (V₁ ∩ V₂ : Set V') :=
      hg.toHomeomorph.trans (Homeomorph.setCongr hgr)
    let e' : P₀ × closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ≃ₜ (U ∩ N : Set c.total) :=
      hg'.toHomeomorph.trans (Homeomorph.setCongr hgr')
    have h : φ₁₂ = ((ContinuousMap.mk e' e'.continuous).comp
        ((ContinuousMap.id P₀).prodMap sph)).comp
        (ContinuousMap.mk e.symm e.symm.continuous) := by
      refine ContinuousMap.ext fun w => ?_
      obtain ⟨p, rfl⟩ := e.surjective w
      change φ₁₂ (e p) = e' (((ContinuousMap.id P₀).prodMap sph) (e.symm (e p)))
      rw [e.symm_apply_apply]
      exact Subtype.ext (new_eq p.1.1 p.2)
    rw [h]
    exact isConnectedMap_comp (isConnectedMap_homeomorph e.symm m)
      (isConnectedMap_comp (isConnectedMap_prodMap
        (isConnectedMap_homeomorph (Homeomorph.refl _) m) (isConnectedMap_sphereToBall m))
        (isConnectedMap_homeomorph e' m))
  exact isConnectedMap_of_openCover (upperMap c) (V₁ := V₁) (V₂ := V₂) (W₁ := U) (W₂ := N)
    ho.isOpen_range hn.isOpen_range hU hN s.covers (range_old_union_range_cellMap τ.handle) m
    φ₁ φ₂ φ₁₂ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) c₁ c₂ c₁₂

end Novikov.WallSurgery.Normal
