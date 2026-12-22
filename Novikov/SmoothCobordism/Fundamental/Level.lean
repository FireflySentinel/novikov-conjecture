module

public import Novikov.SmoothCobordism.Fundamental.Nice
public import Novikov.SmoothCobordism.LevelGroup.Basic
public import Novikov.SmoothCobordism.Slide.Moves

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Module Novikov.SmoothCobordism.HandleHomology
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.LevelGroup

universe u

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  (ξ : f.GradientLikeField)

theorem injective_fundamentalGroup_of_reflects {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {g : C(X, Y)} (h : Reflects g) (x : X) :
    Injective (FundamentalGroup.map g x) := by
  refine (injective_iff_map_eq_one _).2 fun a ha => ?_
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
  have e : a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
    (congrArg FundamentalGroup.fromPath hp).symm
  rw [e] at ha ⊢
  have hn : (p.map g.continuous).Homotopic (Path.refl (g x)) := by
    refine Path.Homotopic.Quotient.exact ?_
    exact congrArg FundamentalGroup.toPath ha
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 (h x p hn))

theorem niceLevel_one_lt (hξ : ξ.IsNice) (hlow : ∀ l < 2, ξ.criticalOfIndex l = ∅) :
    ∀ p ∈ f.criticalPoints, niceLevel k 1 < f p := by
  intro p hp
  have h2 : 2 ≤ ξ.index p hp := by
    by_contra h
    exact (hlow _ (not_le.1 h)).le (show p ∈ ξ.criticalOfIndex (ξ.index p hp) from ⟨hp, rfl⟩)
  rw [hξ.value_eq hp]
  refine (niceLevel_lt_niceValue 1).trans_le ?_
  unfold niceValue
  gcongr
  exact_mod_cast (show 1 ≤ ξ.index p hp by omega)

theorem isGoodLevel_nice (hξ : ξ.IsNice) (hlow : ∀ l < 2, ξ.criticalOfIndex l = ∅)
    (hbase : IsGoodLevel ξ (niceLevel k 1) (niceLevel k 1)) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n + 1 ≤ k) (hk : 3 ≤ k) : IsGoodLevel ξ (niceLevel k 1) (niceLevel k (n + 1)) := by
  have hb0 : 0 < niceLevel k 1 := by
    refine (niceLevel_nonneg (k := k) 0).trans_lt (niceLevel_strictMono (by omega))
  have hb := niceLevel_one_lt ξ hξ hlow
  have key : ∀ n, 1 ≤ n → n + 1 ≤ k →
      IsGoodLevel ξ (niceLevel k 1) (niceLevel k n) →
      IsGoodLevel ξ (niceLevel k 1) (niceLevel k (n + 1)) := by
    intro n hn1 hn h
    have hlt1 : niceLevel k (n + 1) < 1 := by
      refine (niceLevel_strictMono (show n + 1 < k + 3 by omega)).trans_le
        (niceLevel_le_one le_rfl)
    have hcrit : ∀ p ∈ f.criticalPoints,
        f p ∈ Icc (niceLevel k n) (niceLevel k (n + 1)) → p ∈ ξ.criticalOfIndex n := by
      intro p hp h
      exact hξ.mem_slab hp ⟨h.1.lt_of_ne (hξ.ne_niceLevel hp n).symm,
        h.2.lt_of_ne (hξ.ne_niceLevel hp (n + 1))⟩
    set d : ℕ := max (n - 1) 1 with hd
    refine isGoodLevel_step ξ (b := niceLevel k 1) (t := niceLevel k n) (v := niceValue k n)
      (t' := niceLevel k (n + 1)) (d := d) (m := k + 2 - (d + 1)) (by omega) (by omega)
      (by omega) hb0 (niceLevel_strictMono.monotone hn1) (niceLevel_lt_niceValue n)
      (niceValue_lt_niceLevel n) hlt1 hb (fun p hp h => ?_) (fun p hp h => ?_) h
    · exact hξ n p (hcrit p hp h)
    · have hm : p ∈ ξ.criticalOfIndex n := hcrit p hp (by
        rw [h]
        exact ⟨(niceLevel_lt_niceValue n).le, (niceValue_lt_niceLevel n).le⟩)
      have h2 : 2 ≤ n := by
        by_contra h
        exact (hlow n (not_le.1 h)).le hm
      rwa [show d + 1 = n by omega]
  induction n, hn1 using Nat.le_induction with
  | base => exact key 1 le_rfl hn hbase
  | succ m hm ih => exact key (m + 1) (by omega) hn (ih (by omega))

end Novikov.SmoothCobordism.LevelGroup

namespace Novikov.SmoothCobordism.Slide

universe u

open Whitney RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField LevelGroup

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s α β : ℕ}
  {x : c.total} {f : c.MorseFunction} {ξ : f.GradientLikeField} (m : Marking ξ q s α β x)
  {b : ℝ}

include m in
theorem Marking.pathConnectedSpace_of_good (hreg : IsRegularLevel f m.value)
    (h : IsGoodLevel ξ b m.value) : PathConnectedSpace m.LevelInterior := by
  have := h.1
  set e := levelInteriorHomeomorph ξ m hreg
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

theorem Marking.injective_interiorInclusion_of_good (hreg : IsRegularLevel f m.value)
    (h : IsGoodLevel ξ b m.value) (v : m.LevelInterior) :
    Injective (FundamentalGroup.map m.interiorInclusion v) := by
  refine injective_fundamentalGroup_of_reflects ?_ v
  set e := levelInteriorHomeomorph ξ m hreg
  have e1 : m.interiorInclusion = (valMap (levelSet f m.value)).comp (e : C(_, _)) :=
    ContinuousMap.ext fun _ => rfl
  rw [e1]
  exact h.2.1.comp (reflects_homeomorph e)

theorem Marking.injective_compl_belt_of_good (hreg : IsRegularLevel f m.value)
    (h : IsGoodLevel ξ b m.value) (hb0 : 0 < b) (hba : b < m.value)
    (hb : ∀ p ∈ f.criticalPoints, b < f p)
    (hbelow : ∀ p ∈ f.criticalPoints, f p < m.value → ∃ j, m.low j = p)
    (v : ↥(⋃ j, range (m.beltInterior j))ᶜ) :
    Injective (FundamentalGroup.map (complementInclusion (⋃ j, range (m.beltInterior j))) v) := by
  refine injective_fundamentalGroup_of_reflects ?_ v
  set e := levelInteriorHomeomorph ξ m hreg with he
  set A : Set m.LevelInterior := ⋃ j, range (m.beltInterior j) with hA
  have hbreg : IsRegularLevel f b := fun p hp h => (hb p hp).ne' h
  have hb01 : b ∈ Ioo (0 : ℝ) 1 := ⟨hb0, hba.trans m.value_lt_one⟩
  have ha01 : m.value ∈ Ioo (0 : ℝ) 1 := ⟨m.value_pos, m.value_lt_one⟩
  have hbelt : ∀ (y : m.LevelInterior) j,
      y ∈ range (m.beltInterior j) ↔ (e y).1 ∈ ξ.rightHandSet (m.low j) := by
    intro y j
    have h1 : y ∈ range (m.beltInterior j) ↔ y.val ∈ range (m.belt j) :=
      ⟨fun ⟨z, hz⟩ => ⟨z, congrArg ManifoldInterior.val hz⟩,
        fun ⟨z, hz⟩ => ⟨z, ManifoldInterior.val_injective hz⟩⟩
    rw [h1, m.range_belt]
    rfl
  have hiff : ∀ y, y ∈ A ↔ (e y).1 ∉ levelDomain ξ b := by
    intro y
    have hy : f (e y).1 = m.value := (e y).2.1
    rw [notMem_levelDomain_iff_right ξ hbreg hb01 hreg ha01 hba hy, hA, mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      have hp : m.low j ∈ f.criticalPoints :=
        (m.range_low ▸ mem_range_self j : m.low j ∈ ξ.criticalOfIndex (q + 2)).1
      exact ⟨m.low j, hp, hb _ hp, m.apply_low_lt j, (hbelt y j).mp hj⟩
    · rintro ⟨p, hp, -, hpv, hyp⟩
      obtain ⟨j, rfl⟩ := hbelow p hp hpv
      exact ⟨j, (hbelt y j).mpr hyp⟩
  have himg : ∀ y : (Aᶜ : Set m.LevelInterior),
      (e y.1).1 ∈ levelSet f m.value ∩ levelDomain ξ b := fun y =>
    ⟨(e y.1).2, not_not.mp fun h' => y.2 ((hiff _).mpr h')⟩
  have hback : ∀ z : (levelSet f m.value ∩ levelDomain ξ b : Set c.total),
      e.symm ⟨z.1, z.2.1⟩ ∈ Aᶜ := fun z h' => by
    have h1 := (hiff _).mp h'
    rw [e.apply_symm_apply] at h1
    exact h1 z.2.2
  let e' : (Aᶜ : Set m.LevelInterior) ≃ₜ (levelSet f m.value ∩ levelDomain ξ b : Set c.total) :=
    { toFun := fun y => ⟨(e y.1).1, himg y⟩
      invFun := fun z => ⟨e.symm ⟨z.1, z.2.1⟩, hback z⟩
      left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
      right_inv := fun z => Subtype.ext
        (show (e (e.symm ⟨z.1, z.2.1⟩)).1 = z.1 by rw [e.apply_symm_apply])
      continuous_toFun := (continuous_subtype_val.comp
        (e.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  have e1 : (valMap (levelSet f m.value ∩ levelDomain ξ b)).comp (e' : C(_, _)) =
      (m.interiorInclusion).comp (complementInclusion A) :=
    ContinuousMap.ext fun _ => rfl
  have h1 : Reflects ((m.interiorInclusion).comp (complementInclusion A)) := by
    rw [← e1]
    exact h.2.2.2.comp (reflects_homeomorph e')
  exact fun x p hp => h1 x p (hp.map m.interiorInclusion)

end Novikov.SmoothCobordism.Slide
