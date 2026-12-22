module

public import Novikov.WallSurgery.Odd.FingerSpheres
public import Novikov.WallSurgery.Odd.FingerDegreeCross
public import Novikov.WallSurgery.Odd.FingerFrame

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover deckAction)
open Novikov.LefschetzDuality (translate)
open scoped RealInnerProductSpace Classical

namespace Novikov.WallSurgery.Odd

universe u v

section Setting

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z} {f H G : ι → FramedTube U P.map k}
  {i j : ι} {a : π} {ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
  {m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)} {r σ κ : ℝ}
  {x1 z1 : EuclideanSpace ℝ (Fin k)} {e' : EuclideanSpace ℝ (Fin k)} {ε : ℤˣ}

theorem coverAvoid_apply_congr {M : Type u} [TopologicalSpace M] {φ : C(M, Y)} {T : Type*}
    [TopologicalSpace T] (C : Set M) {g g' : C(T, Cover U φ)} {h : ∀ t, (g t).1.1 ∈ Cᶜ}
    {h' : ∀ t, (g' t).1.1 ∈ Cᶜ} {t t' : T} (e : g t = g' t') :
    coverAvoid C g h t = coverAvoid C g' h' t' :=
  Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun y : Cover U φ => y.1.1) e))
    (congrArg (fun y : Cover U φ => y.1.2) e))

variable (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e')
  (E : IsFingerTubes P f H G i j a ℓ m σ κ x1 z1)

include D E

theorem tube_parallel_far (l : ι) (s : S)
    (h : l = j → s ∉ germBall (k := k) true x1 (σ * squash 2)) :
    G l (s, (basePoint k).1) = parallelSheet H κ l s := by
  by_cases hl : l = j
  · subst hl
    exact E.outer (s, (basePoint k).1) (h rfl)
  · exact E.off l hl (s, (basePoint k).1)

theorem tube_parallel_nearZ (l : ι) {s : S} (hs : s ∈ nearZ σ z1) :
    G l (s, (basePoint k).1) = parallelSheet H κ l s :=
  tube_parallel_far D E l s fun _ h =>
    germ_disjoint D (germ_x1_subset D squash_two_le h) hs

theorem chartBase_notMem_cross {v : V} (hv : v ∈ crossRegion e') :
    chartBase (f i) ℓ σ x1 z1 v ∉ coreUnion G := by
  rw [chartBase_mem_coreUnion_fingers D E]
  rintro (h | h)
  · exact hv.2 h
  · have h1 := hv.1
    rw [h.1, inner_zero_right] at h1
    exact lt_irrefl 0 h1

theorem chartBase_notMem_flat {v : V} (hv : v ∈ flatRegion k) :
    chartBase (f i) ℓ σ x1 z1 v ∉ coreUnion G := by
  rw [chartBase_mem_coreUnion_fingers D E]
  rintro (h | h)
  · exact hv.1.ne h.1
  · exact hv.2 h

omit E

theorem cross_mem_one (x : F₂) : (widthX σ κ e', (3 : ℝ), x) ∈ crossRegion e' := by
  obtain ⟨c, hc, h⟩ := (widthX_spec D).2.2
  refine ⟨?_, fun ⟨h1, _⟩ => ?_⟩
  · change 0 < ⟪e', widthX σ κ e'⟫
    rw [h, inner_smul_right, real_inner_self_eq_norm_sq, D.unit, one_pow, mul_one]
    exact hc
  · change (3 : ℝ) = fingerHeight (widthX σ κ e') at h1
    rw [(widthX_spec D).2.1] at h1
    norm_num at h1

theorem cross_mem_two (x : F₂) :
    (widthX σ κ e' + (20 * bumpTen x) • e', (3 : ℝ), x) ∈ crossRegion e' := by
  obtain ⟨c, hc, h⟩ := (widthX_spec D).2.2
  have hb := bumpTen_nonneg x
  refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · change 0 < ⟪e', widthX σ κ e' + (20 * bumpTen x) • e'⟫
    rw [h, ← add_smul, inner_smul_right, real_inner_self_eq_norm_sq, D.unit, one_pow, mul_one]
    linarith
  · change x = 0 at h2
    change (3 : ℝ) = fingerHeight (widthX σ κ e' + (20 * bumpTen x) • e') at h1
    rw [h2, bumpTen_one (by rw [norm_zero]; norm_num), h, ← add_smul,
      fingerHeight_eq_zero (by
        rw [norm_smul, D.unit, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith)] at h1
    norm_num at h1

include E

def crossedSheet (l : ι) : C(S, Cover U P.map) :=
  ⟨fun s => if l = i ∧ s ∈ nearZ σ z1 then pushZ f i ℓ σ κ x1 z1 e' 1 s
    else G l (s, (basePoint k).1), by
    have h0 : Continuous fun p : ℝ × S => G l (p.2, (basePoint k).1) :=
      (G l).continuous.comp (continuous_snd.prodMk continuous_const)
    by_cases hl : l = i
    · subst hl
      simp only [true_and]
      have h := continuous_glueZ D h0 fun p hp _ => tube_parallel_nearZ D E l hp
      exact h.comp (continuous_const.prodMk continuous_id :
        Continuous fun s : S => ((1 : ℝ), s))
    · simp only [hl, false_and, ite_false]
      exact (G l).continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem crossedSheet_notMem (l : ι) (s : S) :
    (crossedSheet D E l s).1.1 ∈ (coreUnion G)ᶜ := by
  change (if l = i ∧ s ∈ nearZ σ z1 then pushZ f i ℓ σ κ x1 z1 e' 1 s
    else G l (s, (basePoint k).1)).1.1 ∈ (coreUnion G)ᶜ
  split_ifs
  · change chartBase (f i) ℓ σ x1 z1
      (widthX σ κ e' + (20 * 1 * bumpTen (fingerZ σ z1 s)) • e', 3, fingerZ σ z1 s) ∉ coreUnion G
    rw [mul_one]
    exact chartBase_notMem_cross D E (cross_mem_two D _)
  · exact E.system.notMem_coreUnion l s (ne_zero_of_mem_unit_sphere (basePoint k))

theorem cross_difference_chart (hk : 2 ≤ k) (hF : IsFingerFrame ℓ m ε)
    (hg : ∀ s, (((G i).comp (parallel k)) s).1.1 ∈ (coreUnion G)ᶜ)
    (e : C(crossRegion e', Cover U (offMap P.map (coreUnion G))))
    (he : ∀ v, coverForget (coreUnion G) (e v) = sheetZ f i ℓ σ x1 z1 v.1) :
    (sphereImage (coverAvoid (coreUnion G) ((G i).comp (parallel k)) hg) :
        Homology ℤ (Cover U (offMap P.map (coreUnion G))) k) -
      sphereImage (coverAvoid (coreUnion G) (crossedSheet D E i) (crossedSheet_notMem D E i)) =
      (-((-1) ^ k * (ε : ℤ))) • sphereImage (e.comp (crossSection m e' D.unit)) := by
  have hk1 : 1 ≤ k := le_trans one_le_two hk
  have hσ := D.offset.σpos
  have hbase : Continuous (Cover.base U P.map) := isLocalHomeomorph_coverBase.continuous
  have hs : Continuous fun v : crossRegion e' => sheetZ f i ℓ σ x1 z1 v.1 :=
    continuous_sheetZ.comp continuous_subtype_val
  have hemb : IsEmbedding e := by
    refine IsEmbedding.of_comp e.continuous (coverForget (coreUnion G)).continuous ?_
    have h : (coverForget (coreUnion G) ∘ e) = fun v : crossRegion e' =>
        sheetZ f i ℓ σ x1 z1 v.1 := funext he
    rw [h]
    exact IsEmbedding.of_comp hs hbase
      ((isOpenEmbedding_chartBase D.source hσ).isEmbedding.comp IsEmbedding.subtypeVal)
  have hfor : ∀ (x y : Cover U (offMap P.map (coreUnion G))),
      coverForget (coreUnion G) x = coverForget (coreUnion G) y → x = y := fun x y h =>
    Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun q : Cover U P.map => q.1.1) h))
      (congrArg (fun q : Cover U P.map => q.1.2) h))
  have hv1 : Continuous fun x : F₂ => (widthX σ κ e', (3 : ℝ), x) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hv2 : Continuous fun x : F₂ =>
      (widthX σ κ e' + (20 * bumpTen x) • e', (3 : ℝ), x) :=
    (continuous_const.add ((continuous_const.mul continuous_bumpTen).smul continuous_const)).prodMk
      (continuous_const.prodMk continuous_id)
  set w1 : F₂ → S := fun x => crossRetract m e' ⟨_, cross_mem_one D x⟩ with hw1d
  set w2 : F₂ → S := fun x => crossRetract m e' ⟨_, cross_mem_two D x⟩ with hw2d
  have hw1 : Continuous w1 := (crossRetract m e').continuous.comp (hv1.subtype_mk _)
  have hw2 : Continuous w2 := (crossRetract m e').continuous.comp (hv2.subtype_mk _)
  have hf1 : ∀ x, 2 ≤ ‖x‖ → w1 x = basePoint k := fun x hx => cross_far D.mbase _ hx
  have hf2 : ∀ x, 2 ≤ ‖x‖ → w2 x = basePoint k := fun x hx => cross_far D.mbase _ hx
  obtain ⟨R, hR, hRd⟩ := hF.miso
  obtain ⟨c0, hc0, hw⟩ := (widthX_spec D).2.2
  have hdeg := sphereImage_cross hk1 (m := m) (e' := e') (c0 := c0) D.mbase R hR hRd hc0
    (hw ▸ (widthX_spec D).2.1) D.unit (fun x => (widthX σ κ e', 3, x))
    (fun x => (widthX σ κ e' + (20 * bumpTen x) • e', 3, x))
    (fun x => by rw [hw]) (fun x => by rw [hw, ← add_smul]) (cross_mem_one D) (cross_mem_two D)
    w1 w2 (fun _ => rfl) (fun _ => rfl) hw1 hw2 hf1 hf2 z1 σ hσ
  refine sphereImage_sub_of_chart hk1 e hemb (crossRetract m e') (crossSection m e' D.unit)
    (crossRetract_comp_section m e' D.unit) (crossSection_comp_retract m e' D.unit) _ _
    (coreZ σ 11 z1) (nearZ σ z1) (isCompact_coreCap false z1 _).isClosed
    (isOpen_germBall false z1 σ) (coreCap_subset hσ false z1) (fun s hn => ?_)
    (fun s => ⟨_, cross_mem_one D (fingerZ σ z1 s)⟩)
    (fun s => ⟨_, cross_mem_two D (fingerZ σ z1 s)⟩) (fun s hs => hfor _ _ ?_)
    (fun s hs => hfor _ _ ?_) (capSphereMap false w1 (basePoint k) hw1 hf1 z1 σ hσ)
    (capSphereMap false w2 (basePoint k) hw2 hf2 z1 σ hσ) (fun s hn => ?_) (fun s hs => ?_)
    (fun s hs => ?_) _ hdeg
  · refine coverAvoid_apply_congr (coreUnion G) ?_
    change G i (s, (basePoint k).1) = if i = i ∧ s ∈ nearZ σ z1 then
      pushZ f i ℓ σ κ x1 z1 e' 1 s else G i (s, (basePoint k).1)
    split_ifs with h
    · rw [pushZ_eq_of_far D h.2 hn]
      exact tube_parallel_nearZ D E i h.2
    · rfl
  · rw [he]
    change G i (s, (basePoint k).1) = sheetZ f i ℓ σ x1 z1 (widthX σ κ e', 3, fingerZ σ z1 s)
    rw [tube_parallel_nearZ D E i hs]
    exact sheetZ_germ D hs
  · rw [he]
    change (if i = i ∧ s ∈ nearZ σ z1 then pushZ f i ℓ σ κ x1 z1 e' 1 s
      else G i (s, (basePoint k).1)) = sheetZ f i ℓ σ x1 z1
      (widthX σ κ e' + (20 * bumpTen (fingerZ σ z1 s)) • e', 3, fingerZ σ z1 s)
    rw [ite_eq_left (And.intro rfl hs), pushZ, mul_one]
  · change capMap false w1 (basePoint k) z1 σ s = capMap false w2 (basePoint k) z1 σ s
    unfold capMap
    split_ifs with h
    · have hx : 11 ≤ ‖fingerZ σ z1 s‖ := le_norm_stretch_of_notMem hσ h hn
      exact (hf1 _ (le_trans (by norm_num) hx)).trans (hf2 _ (le_trans (by norm_num) hx)).symm
    · rfl
  · change capMap false w1 (basePoint k) z1 σ s = _
    rw [capMap, ite_eq_left (show s ∈ germBall (k := k) false z1 σ from hs)]
    rfl
  · change capMap false w2 (basePoint k) z1 σ s = _
    rw [capMap, ite_eq_left (show s ∈ germBall (k := k) false z1 σ from hs)]
    rfl

end Setting

end Novikov.WallSurgery.Odd
