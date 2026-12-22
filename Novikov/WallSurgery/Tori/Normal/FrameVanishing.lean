module

public import Novikov.WallSurgery.Tori.Normal.GrassCover
public import Novikov.SerreClass.Element.PlaneClass
public import Novikov.LinearClassifying
public import Novikov.SerreClass.GrassmannPontryagin

@[expose] public section

noncomputable section

open Set Function Topology Matrix CategoryTheory Novikov.PontryaginDef Novikov.Serre

namespace Novikov.WallSurgery.Tori

variable {m K d : ℕ} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

def FrameVanishing (d : ℕ) (X : C(Y, NormalGrass m K)) : Prop :=
  ∀ (j : ℕ) (c : LinearStableCochain (4*(j+1))), IsLinearStableCocycle c →
    LinearNormalizedPontryagin j c →
      ∀ a, IsFrameClass (d := d) (fun w => 1 - (X w).1) c a → a = 0

theorem isProjField_complement (hd : m = K + d) (X : C(Y, NormalGrass m K)) :
    IsProjField d (fun w => 1 - (X w).1) := by
  refine ⟨continuous_const.sub (continuous_subtype_val.comp X.continuous), fun w => ?_,
    fun w => (IsIdempotentElem.one_sub (X w).2.2.1 : IsIdempotentElem _), fun w => ?_⟩
  · rw [transpose_sub, transpose_one, (X w).2.1]
  · rw [trace_sub, trace_one, trace_eq_rank_of_idempotent (X w).2.2.1, (X w).2.2.2,
      Fintype.card_fin, hd]
    push_cast
    ring

theorem FrameVanishing.comp {X : C(Y, NormalGrass m K)} (h : FrameVanishing d X)
    (hd : m = K + d) (g : C(Z, Y)) : FrameVanishing d (X.comp g) := by
  intro j c hc hn a ha
  obtain ⟨b, hb⟩ := exists_isFrameClass (c := c) (isProjField_complement hd X)
  rw [ha.unique (hb.comp g), h j c hc hn b hb, map_zero]

theorem FrameVanishing.homotopic {X X' : C(Y, NormalGrass m K)} (hX : FrameVanishing d X)
    (e : X.Homotopic X') (hd : m = K + d) : FrameVanishing d X' := by
  obtain ⟨H⟩ := e
  intro j c hc hn a ha
  have hp := isProjField_complement hd H.toContinuousMap
  obtain ⟨b, hb⟩ := exists_isFrameClass (c := c) (isProjField_complement hd X)
  have h₀ : IsFrameClass (d := d) (fun x => 1 - (H (0, x)).1) c b := by
    have e : (fun x => 1 - (H (0, x)).1) = fun x => 1 - (X x).1 :=
      funext fun x => by rw [H.apply_zero]
    rw [e]
    exact hb
  have h₁ : IsFrameClass (d := d) (fun x => 1 - (H (1, x)).1) c a := by
    have e : (fun x => 1 - (H (1, x)).1) = fun x => 1 - (X' x).1 :=
      funext fun x => by rw [H.apply_one]
    rw [e]
    exact ha
  rw [← IsFrameClass.homotopy hp h₀ h₁]
  exact hX j c hc hn b hb

theorem isFrameClass_planeForget (hq : m = K + d) (v : C(Y, OrientedPlane m K)) {j : ℕ}
    (c : LinearStableCochain j) :
    IsFrameClass (d := d) (fun w => 1 - ((planeForget m K).comp v w).1) c
      (rationalCohomologyMap (TopCat.ofHom v) j (planeTangentClass hq c)) := by
  have e : (fun w => 1 - ((planeForget m K).comp v w).1) = fun w => complementMatrix (v w) :=
    funext fun w => one_sub_planeForget (v w)
  rw [e]
  exact isFrameClass_plane hq v c

theorem frameVanishing_planeForget_iff (hq : m = K + d) (v : C(Y, OrientedPlane m K)) :
    FrameVanishing d ((planeForget m K).comp v) ↔
      ∀ (j : ℕ) (c : LinearStableCochain (4*(j+1))), IsLinearStableCocycle c →
        LinearNormalizedPontryagin j c →
          rationalCohomologyMap (TopCat.ofHom v) (4*(j+1)) (planeTangentClass hq c) = 0 := by
  constructor
  · intro h j c hc hn
    exact h j c hc hn _ (isFrameClass_planeForget hq v c)
  · intro h j c hc hn a ha
    rw [ha.unique (isFrameClass_planeForget hq v c)]
    exact h j c hc hn

theorem pullback_planeTangentClass_planeSum (hq : m = K + d) (hs : m + m = (K + K) + (d + d))
    (v w : C(Y, OrientedPlane m K))
    (hv : ∀ (j : ℕ) (c : LinearStableCochain (4*(j+1))), IsLinearStableCocycle c →
      LinearNormalizedPontryagin j c →
        rationalCohomologyMap (TopCat.ofHom v) (4*(j+1)) (planeTangentClass hq c) = 0)
    (i : ℕ) (c : LinearStableCochain (4*(i+1))) (hc : IsLinearStableCocycle c)
    (hn : LinearNormalizedPontryagin i c) :
    rationalCohomologyMap (TopCat.ofHom ((planeSum m K m K).comp (v.prodMk w))) (4*(i+1))
        (planeTangentClass hs c) =
      rationalCohomologyMap (TopCat.ofHom w) (4*(i+1)) (planeTangentClass hq c) := by
  choose c₀ hc₀ hn₀ using fun j => exists_linearNormalizedPontryagin j
  set c' := Function.update c₀ i c with hc'
  have cc : ∀ j, IsLinearStableCocycle (c' j) := by
    intro j
    rcases eq_or_ne j i with rfl | h
    · rw [hc', update_self]
      exact hc
    · rw [hc', update_of_ne h]
      exact hc₀ j
  have cn : ∀ j, LinearNormalizedPontryagin j (c' j) := by
    intro j
    rcases eq_or_ne j i with rfl | h
    · rw [hc', update_self]
      exact hn
    · rw [hc', update_of_ne h]
      exact hn₀ j
  have ci : c' i = c := update_self _ _ _
  have sum := planeTangentClass_planeSum (i := i) hq hq hs c' cc cn
  dsimp only at sum
  rw [ci] at sum
  set P : TopCat.of Y ⟶ TopCat.of (OrientedPlane m K × OrientedPlane m K) :=
    TopCat.ofHom (v.prodMk w) with hP
  have split : TopCat.ofHom ((planeSum m K m K).comp (v.prodMk w)) =
      P ≫ TopCat.ofHom (planeSum m K m K) := rfl
  have first : ∀ (n : ℕ) (a : rationalCohomology (TopCat.of (OrientedPlane m K)) n),
      rationalCohomologyMap P n (rationalCohomologyMap (TopCat.ofHom ContinuousMap.fst) n a) =
        rationalCohomologyMap (TopCat.ofHom v) n a := fun n a =>
    (cohomologyMap_comp P (TopCat.ofHom ContinuousMap.fst) n a).symm
  have second : ∀ (n : ℕ) (a : rationalCohomology (TopCat.of (OrientedPlane m K)) n),
      rationalCohomologyMap P n (rationalCohomologyMap (TopCat.ofHom ContinuousMap.snd) n a) =
        rationalCohomologyMap (TopCat.ofHom w) n a := fun n a =>
    (cohomologyMap_comp P (TopCat.ofHom ContinuousMap.snd) n a).symm
  rw [split, cohomologyMap_comp, sum, map_add, map_add, map_sum, first, second,
    hv i c hc hn, zero_add, add_eq_left]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [rationalCupProduct_pullback, first, hv a.val (c' a.val) (cc _) (cn _),
    rationalCupProduct_zero_left]

theorem FrameVanishing.sum (hq : m = K + d) (v w : C(Y, OrientedPlane m K))
    (hv : FrameVanishing d ((planeForget m K).comp v))
    (hw : FrameVanishing d ((planeForget m K).comp w)) :
    FrameVanishing (d + d) ((grassSum m K).comp
      (((planeForget m K).comp v).prodMk ((planeForget m K).comp w))) := by
  have hs : m + m = (K + K) + (d + d) := by omega
  have e : (grassSum m K).comp (((planeForget m K).comp v).prodMk ((planeForget m K).comp w)) =
      (planeForget (m + m) (K + K)).comp ((planeSum m K m K).comp (v.prodMk w)) :=
    ContinuousMap.ext fun y => (planeForget_planeSum (v y) (w y)).symm
  rw [e, frameVanishing_planeForget_iff hs]
  intro i c hc hn
  rw [pullback_planeTangentClass_planeSum hq hs v w
    ((frameVanishing_planeForget_iff hq v).1 hv) i c hc hn]
  exact (frameVanishing_planeForget_iff hq w).1 hw i c hc hn

theorem FrameVanishing.of_sum_const (hq : m = K + d) (v : C(Y, OrientedPlane m K))
    (V : OrientedPlane m K)
    (h : FrameVanishing (d + d) ((grassSum m K).comp
      (((planeForget m K).comp v).prodMk (ContinuousMap.const Y (planeForget m K V))))) :
    FrameVanishing d ((planeForget m K).comp v) := by
  have hs : m + m = (K + K) + (d + d) := by omega
  have e : (grassSum m K).comp
        (((planeForget m K).comp v).prodMk (ContinuousMap.const Y (planeForget m K V))) =
      (planeForget (m + m) (K + K)).comp
        ((planeSum m K m K).comp (v.prodMk (ContinuousMap.const Y V))) :=
    ContinuousMap.ext fun y => (planeForget_planeSum (v y) V).symm
  rw [e, frameVanishing_planeForget_iff hs] at h
  rw [frameVanishing_planeForget_iff hq]
  intro i c hc hn
  have z : ∀ (j : ℕ) (c : LinearStableCochain (4*(j+1))),
      rationalCohomologyMap (TopCat.ofHom (ContinuousMap.const Y V)) (4*(j+1))
        (planeTangentClass hq c) = 0 := fun j c => cohomologyMap_const V _ (by omega) _
  choose c₀ hc₀ hn₀ using fun j => exists_linearNormalizedPontryagin j
  set c' := Function.update c₀ i c with hc'
  have cc : ∀ j, IsLinearStableCocycle (c' j) := by
    intro j
    rcases eq_or_ne j i with rfl | h
    · rw [hc', update_self]
      exact hc
    · rw [hc', update_of_ne h]
      exact hc₀ j
  have cn : ∀ j, LinearNormalizedPontryagin j (c' j) := by
    intro j
    rcases eq_or_ne j i with rfl | h
    · rw [hc', update_self]
      exact hn
    · rw [hc', update_of_ne h]
      exact hn₀ j
  have ci : c' i = c := update_self _ _ _
  have sum := planeTangentClass_planeSum (i := i) hq hq hs c' cc cn
  dsimp only at sum
  rw [ci] at sum
  have total := h i c hc hn
  set P : TopCat.of Y ⟶ TopCat.of (OrientedPlane m K × OrientedPlane m K) :=
    TopCat.ofHom (v.prodMk (ContinuousMap.const Y V)) with hP
  have split : TopCat.ofHom ((planeSum m K m K).comp (v.prodMk (ContinuousMap.const Y V))) =
      P ≫ TopCat.ofHom (planeSum m K m K) := rfl
  have first : ∀ (n : ℕ) (a : rationalCohomology (TopCat.of (OrientedPlane m K)) n),
      rationalCohomologyMap P n (rationalCohomologyMap (TopCat.ofHom ContinuousMap.fst) n a) =
        rationalCohomologyMap (TopCat.ofHom v) n a := fun n a =>
    (cohomologyMap_comp P (TopCat.ofHom ContinuousMap.fst) n a).symm
  have second : ∀ (n : ℕ) (a : rationalCohomology (TopCat.of (OrientedPlane m K)) n),
      rationalCohomologyMap P n (rationalCohomologyMap (TopCat.ofHom ContinuousMap.snd) n a) =
        rationalCohomologyMap (TopCat.ofHom (ContinuousMap.const Y V)) n a := fun n a =>
    (cohomologyMap_comp P (TopCat.ofHom ContinuousMap.snd) n a).symm
  have cross : ∑ a : Fin i, rationalCohomologyMap P (4*(i+1))
      (rationalCupProduct (TopCat.of (OrientedPlane m K × OrientedPlane m K))
        (4*(a.val+1)) (4*(i-a.val)) (4*(i+1)) (by have := a.isLt; omega)
        (rationalCohomologyMap (TopCat.ofHom ContinuousMap.fst) (4*(a.val+1))
          (planeTangentClass hq (c' a.val)))
        (show rationalCohomology (TopCat.of (OrientedPlane m K × OrientedPlane m K))
            (4*(i-a.val)) from
          (show 4*(i-a.val-1+1) = 4*(i-a.val) by have := a.isLt; omega) ▸
            rationalCohomologyMap (TopCat.ofHom ContinuousMap.snd) (4*(i-a.val-1+1))
              (planeTangentClass hq (c' (i-a.val-1))))) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have zs : ∀ (n r : ℕ) (e : r = n)
        (b : rationalCohomology (TopCat.of (OrientedPlane m K)) r),
        rationalCohomologyMap (TopCat.ofHom (ContinuousMap.const Y V)) r b = 0 →
        rationalCohomologyMap P n (show rationalCohomology
          (TopCat.of (OrientedPlane m K × OrientedPlane m K)) n from
            e ▸ rationalCohomologyMap (TopCat.ofHom ContinuousMap.snd) r b) = 0 := by
      intro n r e b hb
      subst e
      exact (second _ b).trans hb
    rw [rationalCupProduct_pullback]
    rw [zs _ _ _ _ (z _ _), rationalCupProduct_zero_right]
  rw [split, cohomologyMap_comp, sum, map_add, map_add, map_sum, first, second, z, add_zero,
    cross, add_zero] at total
  exact total

end Novikov.WallSurgery.Tori
