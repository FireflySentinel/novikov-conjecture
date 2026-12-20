module

public import Novikov.UniversalCovering
public import Novikov.UniversalBundle
public import Novikov.RealizationModel
public import Novikov.RelativeAssemblyBar
public import Novikov.TransverseAdCoverMap

@[expose] public section

noncomputable section

open CategoryTheory Topology Set
open scoped Classical unitInterval Pointwise

namespace Novikov

variable (G : Type) [Group G]

def borelCopy (S : Type) := S

instance borelCopy_topologicalSpace (S : Type) : TopologicalSpace (borelCopy S) := ⊥

instance borelCopy_discreteTopology (S : Type) : DiscreteTopology (borelCopy S) := ⟨rfl⟩

instance borelCopy_mulAction (S : Type) [MulAction G S] : MulAction G (borelCopy S) :=
  inferInstanceAs (MulAction G S)

instance borelCopy_continuousConstSMul (S : Type) [MulAction G S] :
    ContinuousConstSMul G (borelCopy S) := ⟨fun _ => continuous_of_discreteTopology⟩

abbrev borelOrbitSpace (S : Type) [MulAction G S] :=
  MulAction.orbitRel.Quotient G (borelCopy S × UniversalGroupSpace G)

variable (S : Type) [MulAction G S]

def borelOrbitMk (s : S) (e : UniversalGroupSpace G) : borelOrbitSpace G S :=
  Quotient.mk (MulAction.orbitRel G (borelCopy S × UniversalGroupSpace G)) (s, e)

theorem borelOrbitMk_smul (g : G) (s : S) (e : UniversalGroupSpace G) :
    borelOrbitMk G S (g • s) (g • e) = borelOrbitMk G S s e :=
  Quotient.sound ⟨g, rfl⟩

theorem universalGroup_smul_cancel {g : G} {e : UniversalGroupSpace G} (h : g • e = e) : g = 1 := by
  let : IsCancelSMul G (UniversalGroupSpace G) :=
    (universalGroupProjection_isQuotientCoveringMap G).isCancelSMul
  exact IsCancelSMul.right_cancel g 1 e (h.trans (one_smul G e).symm)

theorem borelQuotient_isQuotientCoveringMap :
    IsQuotientCoveringMap
      (Quotient.mk (MulAction.orbitRel G (borelCopy S × UniversalGroupSpace G))) G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  toContinuousConstSMul := inferInstance
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint x := by
    obtain ⟨U, hU, h⟩ := universalGroupProjection_disjoint x.2
    refine ⟨Prod.snd ⁻¹' U, continuous_snd.continuousAt.preimage_mem_nhds hU, fun g hg => ?_⟩
    obtain ⟨w, ⟨v, hv, rfl⟩, hw⟩ := hg
    exact h g ⟨g • v.2, ⟨v.2, hv, rfl⟩, hw⟩

def borelOrbitProjection : C(borelOrbitSpace G S, RealizationModel (groupNerve G)) where
  toFun := Quotient.lift (fun x : borelCopy S × UniversalGroupSpace G =>
    universalGroupProjection G x.2) (fun a b h => by
      obtain ⟨g, rfl⟩ := h
      exact universalGroupProjection_smul g b.2)
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    ((universalGroupProjection_isCoveringMap G).continuous.comp continuous_snd)

theorem borelOrbitProjection_mk (s : S) (e : UniversalGroupSpace G) :
    borelOrbitProjection G S (borelOrbitMk G S s e) = universalGroupProjection G e := rfl

def borelBaseLift (b : RealizationModel (groupNerve G)) : UniversalGroupSpace G :=
  Function.surjInv (universalGroupProjection_isQuotientCoveringMap G).surjective b

theorem universalGroupProjection_borelBaseLift (b : RealizationModel (groupNerve G)) :
    universalGroupProjection G (borelBaseLift G b) = b :=
  Function.surjInv_eq _ b

theorem exists_borelOrbitLabel (y : borelOrbitSpace G S) :
    ∃ s : S, borelOrbitMk G S s (borelBaseLift G (borelOrbitProjection G S y)) = y := by
  induction y using Quotient.ind with
  | _ x =>
    obtain ⟨s, e⟩ := x
    obtain ⟨g, hg⟩ := (universalGroupProjection_isQuotientCoveringMap G).apply_eq_iff_mem_orbit.mp
      (universalGroupProjection_borelBaseLift G (universalGroupProjection G e)).symm
    change g • borelBaseLift G (universalGroupProjection G e) = e at hg
    refine ⟨g⁻¹ • (show S from s), ?_⟩
    change borelOrbitMk G S (g⁻¹ • (show S from s))
      (borelBaseLift G (universalGroupProjection G e)) = borelOrbitMk G S s e
    rw [← borelOrbitMk_smul G S g, smul_inv_smul, hg]

def borelOrbitLabel (y : borelOrbitSpace G S) : S :=
  (exists_borelOrbitLabel G S y).choose

theorem borelOrbitMk_label (y : borelOrbitSpace G S) :
    borelOrbitMk G S (borelOrbitLabel G S y)
      (borelBaseLift G (borelOrbitProjection G S y)) = y :=
  (exists_borelOrbitLabel G S y).choose_spec

theorem borelOrbitMk_left_injective {s t : S} {e : UniversalGroupSpace G}
    (h : borelOrbitMk G S s e = borelOrbitMk G S t e) : s = t := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  have h₁ : g • t = s := congrArg Prod.fst hg
  have h₂ : g • e = e := congrArg Prod.snd hg
  rw [universalGroup_smul_cancel G h₂, one_smul] at h₁
  exact h₁.symm

theorem borelOrbitLabel_eq (y : borelOrbitSpace G S) (s : S)
    (h : borelOrbitMk G S s (borelBaseLift G (borelOrbitProjection G S y)) = y) :
    borelOrbitLabel G S y = s :=
  borelOrbitMk_left_injective G S ((borelOrbitMk_label G S y).trans h.symm)

def borelOrbitMap {T : Type} [MulAction G T] (φ : S →[G] T) :
    C(borelOrbitSpace G S, borelOrbitSpace G T) where
  toFun := Quotient.map (fun x : borelCopy S × UniversalGroupSpace G =>
      ((show borelCopy T from φ x.1), x.2)) (fun a b h => by
    obtain ⟨g, rfl⟩ := h
    exact ⟨g, Prod.ext (map_smul φ g (show S from b.1)).symm rfl⟩)
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp
      ((continuous_of_discreteTopology (f := fun s : borelCopy S =>
        (show borelCopy T from φ s))).prodMap continuous_id))

theorem borelOrbitProjection_map {T : Type} [MulAction G T] (φ : S →[G] T)
    (y : borelOrbitSpace G S) :
    borelOrbitProjection G T (borelOrbitMap G S φ y) = borelOrbitProjection G S y := by
  induction y using Quotient.ind with
  | _ x => rfl

theorem borelOrbitLabel_map {T : Type} [MulAction G T] (φ : S →[G] T)
    (y : borelOrbitSpace G S) :
    borelOrbitLabel G T (borelOrbitMap G S φ y) = φ (borelOrbitLabel G S y) := by
  refine borelOrbitLabel_eq G T _ _ ?_
  rw [borelOrbitProjection_map]
  exact congrArg (borelOrbitMap G S φ) (borelOrbitMk_label G S y)

theorem exists_borelDeck {b c : RealizationModel (groupNerve G)}
    (δ : Path.Homotopic.Quotient b c) :
    ∃ h : G, ((universalGroupProjection_isCoveringMap G).monodromy δ
      ⟨borelBaseLift G b, universalGroupProjection_borelBaseLift G b⟩).1 =
        h • borelBaseLift G c := by
  let x := (universalGroupProjection_isCoveringMap G).monodromy δ
    ⟨borelBaseLift G b, universalGroupProjection_borelBaseLift G b⟩
  obtain ⟨h, hh⟩ := (universalGroupProjection_isQuotientCoveringMap G).apply_eq_iff_mem_orbit.mp
    (show universalGroupProjection G x.1 = universalGroupProjection G (borelBaseLift G c) from
      x.2.trans (universalGroupProjection_borelBaseLift G c).symm)
  exact ⟨h, hh.symm⟩

def borelDeck {b c : RealizationModel (groupNerve G)} (δ : Path.Homotopic.Quotient b c) : G :=
  (exists_borelDeck G δ).choose

theorem borelDeck_spec {b c : RealizationModel (groupNerve G)}
    (δ : Path.Homotopic.Quotient b c) :
    ((universalGroupProjection_isCoveringMap G).monodromy δ
      ⟨borelBaseLift G b, universalGroupProjection_borelBaseLift G b⟩).1 =
        borelDeck G δ • borelBaseLift G c :=
  (exists_borelDeck G δ).choose_spec

theorem borelDeck_eq {b c : RealizationModel (groupNerve G)}
    (δ : Path.Homotopic.Quotient b c) (h : G)
    (e : ((universalGroupProjection_isCoveringMap G).monodromy δ
      ⟨borelBaseLift G b, universalGroupProjection_borelBaseLift G b⟩).1 =
        h • borelBaseLift G c) : borelDeck G δ = h := by
  have he : h • borelBaseLift G c = borelDeck G δ • borelBaseLift G c :=
    e.symm.trans (borelDeck_spec G δ)
  have h₁ : (h⁻¹ * borelDeck G δ) • borelBaseLift G c = borelBaseLift G c := by
    rw [mul_smul, ← he, inv_smul_smul]
  exact (inv_mul_eq_one.mp (universalGroup_smul_cancel G h₁)).symm

theorem universalGroup_monodromy_smul {b c : RealizationModel (groupNerve G)}
    (δ : Path.Homotopic.Quotient b c) (g : G)
    (e : universalGroupProjection G ⁻¹' {b}) :
    ((universalGroupProjection_isCoveringMap G).monodromy δ
        ⟨g • e.1, (universalGroupProjection_smul g e.1).trans e.2⟩).1 =
      g • ((universalGroupProjection_isCoveringMap G).monodromy δ e).1 := by
  induction δ using Quotient.ind with
  | _ γ =>
    let cov := universalGroupProjection_isCoveringMap G
    let Γ := cov.liftPath γ e.1 (γ.source.trans e.2.symm)
    let Γ' : C(I, UniversalGroupSpace G) :=
      ⟨fun t => g • Γ t, (continuous_const_smul g).comp Γ.continuous⟩
    refine cov.monodromy_eq_apply_one (Γ := Γ') (funext fun t => ?_)
      (congrArg (g • ·) (cov.liftPath_zero γ e.1 (γ.source.trans e.2.symm)))
    exact (universalGroupProjection_smul g (Γ t)).trans
      (congrFun (cov.liftPath_lifts γ e.1 (γ.source.trans e.2.symm)) t)

theorem borelDeck_refl (b : RealizationModel (groupNerve G)) :
    borelDeck G (Path.Homotopic.Quotient.refl b) = 1 := by
  refine borelDeck_eq G _ 1 ?_
  rw [(universalGroupProjection_isCoveringMap G).monodromy_refl, one_smul]
  rfl

theorem borelDeck_trans {a b c : RealizationModel (groupNerve G)}
    (δ : Path.Homotopic.Quotient a b) (ε : Path.Homotopic.Quotient b c) :
    borelDeck G (δ.trans ε) = borelDeck G δ * borelDeck G ε := by
  refine borelDeck_eq G _ _ ?_
  rw [(universalGroupProjection_isCoveringMap G).monodromy_trans_apply, mul_smul,
    ← borelDeck_spec G ε,
    ← universalGroup_monodromy_smul G ε (borelDeck G δ)
      ⟨borelBaseLift G b, universalGroupProjection_borelBaseLift G b⟩]
  exact congrArg (fun z => ((universalGroupProjection_isCoveringMap G).monodromy ε z).1)
    (Subtype.ext (borelDeck_spec G δ))

theorem borelOrbitLabel_path {y z : borelOrbitSpace G S} (γ : Path.Homotopic.Quotient y z) :
    (borelDeck G (γ.map (borelOrbitProjection G S)))⁻¹ • borelOrbitLabel G S y =
      borelOrbitLabel G S z := by
  induction γ using Quotient.ind with
  | _ γ =>
    let cov := universalGroupProjection_isCoveringMap G
    let q := borelQuotient_isQuotientCoveringMap G S
    let δ := γ.map (borelOrbitProjection G S).continuous
    have h0 : δ 0 = universalGroupProjection G (borelBaseLift G (borelOrbitProjection G S y)) :=
      δ.source.trans (universalGroupProjection_borelBaseLift G _).symm
    have h0' : γ.toContinuousMap 0 =
        Quotient.mk (MulAction.orbitRel G (borelCopy S × UniversalGroupSpace G))
          (borelOrbitLabel G S y, borelBaseLift G (borelOrbitProjection G S y)) :=
      γ.source.trans (borelOrbitMk_label G S y).symm
    let Δ := q.isCoveringMap.liftPath γ.toContinuousMap _ h0'
    have hΔ := q.isCoveringMap.liftPath_lifts γ.toContinuousMap _ h0'
    have hΔ0 := q.isCoveringMap.liftPath_zero γ.toContinuousMap _ h0'
    have hfst : (Δ 1).1 = borelOrbitLabel G S y :=
      (PreconnectedSpace.constant (inferInstanceAs (PreconnectedSpace I))
        (continuous_fst.comp Δ.continuous) (x := 1) (y := 0)).trans (congrArg Prod.fst hΔ0)
    let Γ : C(I, UniversalGroupSpace G) := ⟨fun t => (Δ t).2, continuous_snd.comp Δ.continuous⟩
    have hΓ : Γ = cov.liftPath δ.toContinuousMap _ h0 :=
      (cov.eq_liftPath_iff' h0).mpr ⟨funext fun t =>
        congrArg (borelOrbitProjection G S) (congrFun hΔ t), congrArg Prod.snd hΔ0⟩
    have h1 : (Δ 1).2 = borelDeck G (Path.Homotopic.Quotient.mk δ) •
        borelBaseLift G (borelOrbitProjection G S z) :=
      (DFunLike.congr_fun hΓ 1).trans (borelDeck_spec G (Path.Homotopic.Quotient.mk δ))
    have hz : borelOrbitMk G S (borelOrbitLabel G S y)
        (borelDeck G (Path.Homotopic.Quotient.mk δ) •
          borelBaseLift G (borelOrbitProjection G S z)) = z := by
      have h := (congrFun hΔ 1).trans γ.target
      rw [← hfst, ← h1]
      exact h
    refine (borelOrbitLabel_eq G S z _ ?_).symm
    change borelOrbitMk G S ((borelDeck G (Path.Homotopic.Quotient.mk δ))⁻¹ • borelOrbitLabel G S y)
      (borelBaseLift G (borelOrbitProjection G S z)) = z
    refine Eq.trans ?_ hz
    rw [← borelOrbitMk_smul G S (borelDeck G (Path.Homotopic.Quotient.mk δ)), smul_inv_smul]

end Novikov
