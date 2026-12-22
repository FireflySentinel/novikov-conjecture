module

public import Novikov.WallSurgery.Tori.Signature.BordismNumber
public import Novikov.WallSurgery.Tori.Signature.TraceBordism
public import Novikov.WallSurgery.Tori.Signature.TraceHomotopy

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

attribute [local instance] ClosedOrientedManifold.charts

open PontryaginDef

variable {d r q : ℕ}

theorem cupNumber_eq_add_of_surgery (hd : d = r + q) (hq : 0 < q)
    (X P Y : ClosedOrientedManifold.{0} d) (hX : IsSmoothAtlas X) (hP : IsSmoothAtlas P)
    (hY : IsSmoothAtlas Y) {V : TopCat.{0}} (a : X.space ⟶ V) (b : P.space ⟶ V)
    (c : Y.space ⟶ V) (j : C(Torus r × EuclideanSpace ℝ (Fin q), X.space))
    (hj : IsOpenEmbedding j) (p : C(Torus r × EuclideanSpace ℝ (Fin q), P.space))
    (hp : IsOpenEmbedding p)
    (hjs : IsLocalDiffeomorph (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q)))
      𝓘(ℝ, Fin d → ℝ) ∞ fun t : (Fin r → ℝ) × EuclideanSpace ℝ (Fin q) => j (torusMk t.1, t.2))
    (hps : IsLocalDiffeomorph (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q)))
      𝓘(ℝ, Fin d → ℝ) ∞ fun t : (Fin r → ℝ) × EuclideanSpace ℝ (Fin q) => p (torusMk t.1, t.2))
    (eX : C(boxComplement X j, Y.space)) (heX : IsOpenEmbedding eX)
    (eP : C(boxComplement P p, Y.space)) (heP : IsOpenEmbedding eP)
    (heXs : ∀ f : X.space → Y.space, (∀ u : boxComplement X j, f u.1 = eX u) →
      ∀ u ∈ boxComplement X j, IsLocalDiffeomorphAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ f u)
    (hePs : ∀ f : P.space → Y.space, (∀ v : boxComplement P p, f v.1 = eP v) →
      ∀ v ∈ boxComplement P p, IsLocalDiffeomorphAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ f v)
    (cover : range eX ∪ range eP = univ)
    (overlap : ∀ u v, eX u = eP v ↔ ∃ t w, 1 < ‖w‖ ∧ ‖w‖ < 2 ∧ u.1 = j (t, w) ∧
      v.1 = p (t, (2 / ‖w‖ ^ 2) • w))
    (glue : ∀ t w, ‖w‖ ≤ 2 → a (j (t, w)) = b (p (t, w)))
    (cX : ∀ u : boxComplement X j, u.1 ∉ openBox X j 2 → c (eX u) = a u.1)
    (cXneck : ∀ (u : boxComplement X j) t w, u.1 = j (t, w) → ‖w‖ < 2 →
      c (eX u) = a (j (t, (2 / ‖w‖) • w)))
    (cP : ∀ v : boxComplement P p, v.1 ∉ openBox P p 2 → c (eP v) = b v.1)
    (cPneck : ∀ (v : boxComplement P p) t w, v.1 = p (t, w) → ‖w‖ < 2 →
      c (eP v) = b (p (t, (2 / ‖w‖) • w)))
    (ε : ℤˣ)
    (oX : ∀ u : boxComplement X j, u.1 ∉ openBox X j 2 → PreservesPointClass X Y eX heX.injective u 1)
    (oP : ∀ v : boxComplement P p, v.1 ∉ openBox P p 2 →
      PreservesPointClass P Y eP heP.injective v ε)
    (k i : ℕ) (hk : k + 4 * i = d) (x : rationalCohomology V k)
    (LX : rationalCohomology X.space (4 * i)) (hLX : IsSmoothHirzebruchLClass X i LX)
    (LP : rationalCohomology P.space (4 * i)) (hLP : IsSmoothHirzebruchLClass P i LP)
    (LY : rationalCohomology Y.space (4 * i)) (hLY : IsSmoothHirzebruchLClass Y i LY) :
    rationalCupProduct Y.space k (4 * i) d hk (rationalCohomologyMap c k x) LY
        Y.rationalFundamentalClass =
      rationalCupProduct X.space k (4 * i) d hk (rationalCohomologyMap a k x) LX
          X.rationalFundamentalClass +
        ((ε : ℤ) : ℚ) * rationalCupProduct P.space k (4 * i) d hk (rationalCohomologyMap b k x) LP
          P.rationalFundamentalClass := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  let T : SurgeryTrace.Trace m r q :=
    { sheet := fun s => match s with
        | true => X
        | false => P
      smooth := fun s => match s with
        | true => hX
        | false => hP
      box := fun s => match s with
        | true => j
        | false => p
      box_open := fun s => match s with
        | true => hj
        | false => hp
      box_smooth := fun s => match s with
        | true => hjs
        | false => hps }
  have inversion (w : EuclideanSpace ℝ (Fin q)) (hw : 0 < ‖w‖) :
      (2 / ‖(2 / ‖w‖ ^ 2) • w‖ ^ 2) • ((2 / ‖w‖ ^ 2) • w) = w := by
    rw [SurgeryTrace.norm_inversion hw, smul_smul,
      show 2 / (2 / ‖w‖) ^ 2 * (2 / ‖w‖ ^ 2) = 1 by field_simp, one_smul]
  have flipped (u : boxComplement P p) (v : boxComplement X j) : eP u = eX v ↔
      ∃ t w, 1 < ‖w‖ ∧ ‖w‖ < 2 ∧ u.1 = p (t, w) ∧ v.1 = j (t, (2 / ‖w‖ ^ 2) • w) := by
    have turn (w : EuclideanSpace ℝ (Fin q)) (h₁ : 1 < ‖w‖) (h₂ : ‖w‖ < 2) :
        1 < ‖(2 / ‖w‖ ^ 2) • w‖ ∧ ‖(2 / ‖w‖ ^ 2) • w‖ < 2 := by
      have pos : 0 < ‖w‖ := zero_lt_one.trans h₁
      rw [SurgeryTrace.norm_inversion pos, one_lt_div pos, div_lt_iff₀ pos]
      exact ⟨h₂, by linarith⟩
    rw [eq_comm, overlap]
    constructor
    · rintro ⟨t, w, h₁, h₂, hv, hu⟩
      refine ⟨t, _, (turn w h₁ h₂).1, (turn w h₁ h₂).2, hu, ?_⟩
      rw [inversion w (zero_lt_one.trans h₁)]
      exact hv
    · rintro ⟨t, w, h₁, h₂, hu, hv⟩
      refine ⟨t, _, (turn w h₁ h₂).1, (turn w h₁ h₂).2, hv, ?_⟩
      rw [inversion w (zero_lt_one.trans h₁)]
      exact hu
  let A : SurgeryTrace.Attach T :=
    { target := Y
      smooth := hY
      map := fun s => match s with
        | true => eX
        | false => eP
      isOpen := fun s => match s with
        | true => heX
        | false => heP
      localDiffeo := fun s => match s with
        | true => heXs
        | false => hePs
      cover := fun y => by
        rcases (cover.symm ▸ mem_univ y : y ∈ range eX ∪ range eP) with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact ⟨true, u, hu⟩
        · exact ⟨false, u, hu⟩
      overlap := fun s s' h => by
        subst h
        cases s
        · exact flipped
        · exact overlap }
  obtain ⟨cs, sm, K, h, hK, hz⟩ := T.exists_bordism A
  let sheets : ∀ s, C((T.sheet s).space, V) := fun s => match s with
    | true => a.hom
    | false => b.hom
  have glue₂ (s : Bool) (z : Torus r × EuclideanSpace ℝ (Fin q)) (hz' : ‖z.2‖ ≤ 2) :
      sheets s (T.box s z) = sheets (!s) (T.box (!s) z) := by
    cases s
    · exact (glue z.1 z.2 hz').symm
    · exact glue z.1 z.2 hz'
  let g : C(T.Total, V) := T.lift sheets fun s z hz' => glue₂ s z (hz'.trans one_le_two)
  obtain ⟨a', c', g', cO', cN', Ha, ⟨Hc, Hc₀, Hc₁⟩, ⟨Hg, Hg₀, Hg₁⟩⟩ :=
    T.exists_surgery_homotopies A sheets c.hom glue₂
      (fun s => match s with
        | true => cX
        | false => cP)
      (fun s => match s with
        | true => cXneck
        | false => cPneck)
      g (fun _ _ _ => rfl)
  have homology := integralHomologyMap_fundamentalClass_surgery hd hq X P Y
    (V := TopCat.of T.Total) (TopCat.ofHom (a' true)) (TopCat.ofHom (a' false)) (TopCat.ofHom c')
    j hj p hp eX heX eP heP cover overlap g' (cO' true) (cN' true) (cO' false) (cN' false) ε oX oP
  have natural (M : ClosedOrientedManifold.{0} (m + 1)) (f : M.space ⟶ TopCat.of T.Total) :
      integralToRationalHomology (TopCat.of T.Total) (m + 1)
          (integralHomologyMap f (m + 1) M.fundamentalClass) =
        rationalHomologyMap f (m + 1) M.rationalFundamentalClass :=
    (ConcreteCategory.congr_hom (integralToRationalHomology_natural f (m + 1))
      M.fundamentalClass).symm
  have rational : rationalHomologyMap (TopCat.ofHom c') (m + 1) Y.rationalFundamentalClass =
      rationalHomologyMap (TopCat.ofHom (a' true)) (m + 1) X.rationalFundamentalClass +
        ((ε : ℤ) : ℚ) •
          rationalHomologyMap (TopCat.ofHom (a' false)) (m + 1) P.rationalFundamentalClass := by
    have e := congrArg (integralToRationalHomology (TopCat.of T.Total) (m + 1)) homology
    rw [map_add, map_zsmul] at e
    refine (natural Y _).symm.trans (e.trans (congrArg₂ (· + ·) (natural X _) ?_))
    refine (congrArg (fun z => (ε : ℤ) • z) (natural P _)).trans ?_
    exact (Int.cast_smul_eq_zsmul ℚ (ε : ℤ)
      (rationalHomologyMap (TopCat.ofHom (a' false)) (m + 1) P.rationalFundamentalClass)).symm
  let inX : X.space ⟶ (T.edge A).space :=
    TopCat.ofHom ⟨T.wall A true, continuous_inl.comp continuous_inl⟩
  let inP : P.space ⟶ (T.edge A).space :=
    TopCat.ofHom ⟨T.wall A false, continuous_inl.comp continuous_inr⟩
  let inY : Y.space ⟶ (T.edge A).space := TopCat.ofHom ⟨T.cap A, continuous_inr⟩
  let edge : (T.edge A).space ⟶ TopCat.of T.Total :=
    h.hom ≫ singularSubspaceIncl (X := TopCat.of T.Total) T.boundary
  have atX (x : X.space) : edge (inX x) = T.pt true x 0 := by
    change ((h.hom (T.wall A true x) : T.boundary) : T.Total) = _
    rw [hz, T.collarMap_wall]
    change T.pt true x (0 / 4) = _
    rw [zero_div]
  have atP (x : P.space) : edge (inP x) = T.pt false x 0 := by
    change ((h.hom (T.wall A false x) : T.boundary) : T.Total) = _
    rw [hz, T.collarMap_wall]
    change T.pt false x (0 / 4) = _
    rw [zero_div]
  have atY (y : Y.space) : edge (inY y) = T.side A (y, 0) := by
    change ((h.hom (T.cap A y) : T.boundary) : T.Total) = _
    rw [hz, T.collarMap_cap]
  have moveX : rationalHomologyMap (inX ≫ edge) (m + 1) =
      rationalHomologyMap (TopCat.ofHom (a' true)) (m + 1) := by
    obtain ⟨H, H₀, H₁⟩ := Ha true
    exact rationalHomologyMap_homotopy
      { toContinuousMap := H
        map_zero_left := fun x => (H₀ x).trans (atX x).symm
        map_one_left := H₁ } _
  have moveP : rationalHomologyMap (inP ≫ edge) (m + 1) =
      rationalHomologyMap (TopCat.ofHom (a' false)) (m + 1) := by
    obtain ⟨H, H₀, H₁⟩ := Ha false
    exact rationalHomologyMap_homotopy
      { toContinuousMap := H
        map_zero_left := fun x => (H₀ x).trans (atP x).symm
        map_one_left := H₁ } _
  have moveY : rationalHomologyMap (inY ≫ edge) (m + 1) =
      rationalHomologyMap (TopCat.ofHom c') (m + 1) :=
    rationalHomologyMap_homotopy
      { toContinuousMap := Hc
        map_zero_left := fun y => (Hc₀ y).trans (atY y).symm
        map_one_left := Hc₁ } _
  rw [← moveX, ← moveP, ← moveY] at rational
  have number := cupNumber_eq_of_fundamentalClass (Z := TopCat.of T.Total) (A := T.boundary) K
    (T.edge A) (T.smooth_edge A) h hK X P Y hX hP hY inX inP inY
    (IsOpenEmbedding.inl.comp IsOpenEmbedding.inl)
    (IsOpenEmbedding.inl.comp IsOpenEmbedding.inr) IsOpenEmbedding.inr
    (T.isLocalDiffeomorphAt_wall A true) (T.isLocalDiffeomorphAt_wall A false)
    (T.isLocalDiffeomorphAt_cap A) (ε : ℤ) rational (TopCat.ofHom g) k i hk x LX hLX LP hLP LY hLY
  have onX : inX ≫ h.hom ≫ singularSubspaceIncl (X := TopCat.of T.Total) T.boundary ≫
      TopCat.ofHom g = a := by
    ext x
    change g (edge (inX x)) = a x
    rw [atX]
    rfl
  have onP : inP ≫ h.hom ≫ singularSubspaceIncl (X := TopCat.of T.Total) T.boundary ≫
      TopCat.ofHom g = b := by
    ext x
    change g (edge (inP x)) = b x
    rw [atP]
    rfl
  have onY : rationalCohomologyMap
      (inY ≫ h.hom ≫ singularSubspaceIncl (X := TopCat.of T.Total) T.boundary ≫
      TopCat.ofHom g) k =
      rationalCohomologyMap c k := by
    have e : rationalHomologyMap
        (inY ≫ h.hom ≫ singularSubspaceIncl (X := TopCat.of T.Total) T.boundary ≫
      TopCat.ofHom g) k =
        rationalHomologyMap c k :=
      rationalHomologyMap_homotopy
        { toContinuousMap := Hg
          map_zero_left := fun y => (Hg₀ y).trans (congrArg g (atY y)).symm
          map_one_left := Hg₁ } _
    exact LinearMap.ext fun v => LinearMap.ext fun w =>
      congrArg v (LinearMap.congr_fun e w)
  rw [onX, onP, onY] at number
  exact number

end Novikov.WallSurgery.Tori
