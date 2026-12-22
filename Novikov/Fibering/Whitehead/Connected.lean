module

public import Novikov.Fibering.Whitehead.Lifting
public import Novikov.HomotopySphere.EvenSurgery.Hurewicz
public import Novikov.WallSurgery.Even.Defs
public import OAI.Topology.HomotopyGroup.HomotopyExtension
public import OAI.Topology.SingularHomology.Excision
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

noncomputable section

open Set Function Topology ContinuousMap Metric Bornology
open scoped unitInterval

namespace Novikov.Fibering.Whitehead

open Novikov.Serre Novikov.Wall Novikov.WallSurgery.Normal Novikov.WallSurgery.Even
  Novikov.SmoothCobordism OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains OAI.Topology.HomotopyGroup

theorem exists_simplex_ball_homeomorph (m : ℕ) :
    ∃ e : Simplex m ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
      ∀ t, t ∈ SimplexBoundary.boundary m ↔ ‖(e t : EuclideanSpace ℝ (Fin m))‖ = 1 := by
  obtain ⟨c, hc⟩ := Novikov.HomotopySphere.EvenSurgery.exists_simplex_cube_homeomorph m
  let L := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin m => ℝ).symm
  let Q : Set (Fin m → ℝ) := Icc 0 1
  have inner : interior Q = univ.pi fun _ => Ioo (0 : ℝ) 1 := by
    change interior (Icc (0 : Fin m → ℝ) 1) = _
    rw [← pi_univ_Icc, interior_pi_set finite_univ]
    simp only [Pi.zero_apply, Pi.one_apply, interior_Icc]
  have conv : Convex ℝ (L '' Q) := (convex_Icc (0 : Fin m → ℝ) 1).linear_image L.toLinearMap
  have ne : (interior (L '' Q)).Nonempty := by
    change (interior (L.toHomeomorph '' Q)).Nonempty
    rw [← L.toHomeomorph.image_interior, inner]
    exact Set.Nonempty.image _ ⟨fun _ => 1 / 2, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  have cpt : IsCompact (L '' Q) := isCompact_Icc.image L.continuous
  obtain ⟨h, -, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    conv ne cpt.isBounded
  let g := L.toHomeomorph.trans h
  have image : g '' Q = closedBall 0 1 := by
    rw [← hcl, cpt.isClosed.closure_eq, Set.image_image]
    rfl
  have front : g '' frontier Q = sphere 0 1 := by
    rw [← hfr]
    change _ = h '' frontier (L.toHomeomorph '' Q)
    rw [← L.toHomeomorph.image_frontier, Set.image_image]
    rfl
  let q : (Fin m → I) ≃ₜ Q :=
    { toFun := fun y => ⟨fun j => y j, fun j => (y j).2.1, fun j => (y j).2.2⟩
      invFun := fun s j => ⟨s.1 j, s.2.1 j, s.2.2 j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun j =>
        continuous_subtype_val.comp (continuous_apply j)) _
      continuous_invFun := continuous_pi fun j => Continuous.subtype_mk
        ((continuous_apply j).comp continuous_subtype_val) _ }
  let e := c.trans (q.trans ((g.image Q).trans (Homeomorph.setCongr image)))
  refine ⟨e, fun t => ?_⟩
  have val : (e t : EuclideanSpace ℝ (Fin m)) = g (q (c t)).1 := rfl
  have mem : (q (c t)).1 ∈ frontier Q ↔ c t ∈ Cube.boundary (Fin m) := by
    have hI : (q (c t)).1 ∈ Q := (q (c t)).2
    rw [show frontier Q = Q \ interior Q from isClosed_Icc.frontier_eq, inner, mem_sdiff,
      and_iff_right hI, mem_univ_pi, not_forall]
    refine exists_congr fun j => ?_
    have e' : (q (c t)).1 j = (c t j : ℝ) := rfl
    rw [e', ← Set.Icc.coe_eq_zero, ← Set.Icc.coe_eq_one, mem_Ioo, not_and_or, not_lt, not_lt]
    exact or_congr ⟨fun hj => le_antisymm hj (c t j).2.1, fun hj => hj.le⟩
      ⟨fun hj => le_antisymm (c t j).2.2 hj, fun hj => hj.ge⟩
  rw [hc, ← mem, val, ← mem_sphere_zero_iff_norm, ← front]
  exact (g.injective.mem_set_image).symm

universe u v

section Cover

variable {π : Type} [Group π] {M : Type u} {Y : Type v} [TopologicalSpace M] [TopologicalSpace Y]
  (U : UniversalCover π Y) (φ : C(M, Y))

theorem exists_relative_lift {k m : ℕ} (hφ : IsConnectedMap k φ) (hm : m ≤ k)
    (a : C(SimplexBoundary.boundary m, Cover U φ)) (D : C(Simplex m, U.space))
    (hD : ∀ s, D s.1 = Cover.map U φ (a s)) :
    ∃ h : C(Simplex m, Cover U φ), (∀ s : SimplexBoundary.boundary m, h s.1 = a s) ∧
      ((Cover.map U φ).comp h).HomotopicRel D (SimplexBoundary.boundary m) := by
  obtain ⟨e, he⟩ := exists_simplex_ball_homeomorph m
  have bd : ∀ z : HandleSphere m, e.symm (sphereToBall z) ∈ SimplexBoundary.boundary m :=
    fun z => by
      rw [he, e.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.mp z.2
  have stb : Continuous (sphereToBall (q := m)) := continuous_subtype_val.subtype_mk _
  let α : SphereDatum φ m :=
    { sphere := (Cover.base U φ).comp (a.comp ⟨fun z => ⟨e.symm (sphereToBall z), bd z⟩,
        (e.symm.continuous.comp stb).subtype_mk _⟩)
      disc := U.proj.comp (D.comp ⟨e.symm, e.symm.continuous⟩)
      disc_sphere := fun z => by
        change U.proj (D (e.symm (sphereToBall z))) = _
        rw [hD ⟨_, bd z⟩]
        exact ((a ⟨_, bd z⟩).2).symm }
  obtain ⟨h₀, h₀s, ⟨H⟩⟩ := hφ m hm α
  have hcov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  let H' : C(I × Simplex m, Y) := ⟨fun q => H (σ q.1, e q.2), H.continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk (e.continuous.comp continuous_snd))⟩
  have H0 : ∀ x, H' (0, x) = U.proj (D x) := fun x => by
    change H (σ 0, e x) = _
    rw [unitInterval.symm_zero, H.apply_one]
    change U.proj (D (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  let Γ := hcov.liftHomotopy H' D H0
  have pΓ : ∀ q, U.proj (Γ q) = H' q := fun q => congrFun (hcov.liftHomotopy_lifts H' D H0) q
  have Γ0 : ∀ x, Γ (0, x) = D x := fun x => hcov.liftHomotopy_zero H' D H0 x
  have hover : ∀ x, φ (h₀ (e x)) = U.proj (Γ (1, x)) := fun x => by
    rw [pΓ]
    change _ = H (σ 1, e x)
    rw [unitInterval.symm_one, H.apply_zero]
    rfl
  let h : C(Simplex m, Cover U φ) := ⟨fun x => ⟨(h₀ (e x), Γ (1, x)), hover x⟩,
    ((h₀.continuous.comp e.continuous).prodMk
      (Γ.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have sph : ∀ s : SimplexBoundary.boundary m,
      ∃ z : HandleSphere m, sphereToBall z = e s.1 := fun s =>
    ⟨⟨(e s.1 : EuclideanSpace ℝ (Fin m)), mem_sphere_zero_iff_norm.mpr ((he s.1).mp s.2)⟩,
      Subtype.ext rfl⟩
  have const : ∀ (s : SimplexBoundary.boundary m) (t : I), Γ (t, s.1) = D s.1 := by
    intro s t
    obtain ⟨z, hz⟩ := sph s
    have c : (fun t => Γ (t, s.1)) = fun _ => D s.1 := by
      refine hcov.eq_of_comp_eq (Γ.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const (funext fun t => ?_) 0 (Γ0 s.1)
      change U.proj (Γ (t, s.1)) = U.proj (D s.1)
      rw [pΓ]
      change H (σ t, e s.1) = _
      rw [H.eq_snd (σ t) ⟨z, hz⟩]
      change U.proj (D (e.symm (e s.1))) = _
      rw [e.symm_apply_apply]
    exact congrFun c t
  have h₀bd : ∀ s : SimplexBoundary.boundary m, h₀ (e s.1) = (a s).1.1 := by
    intro s
    obtain ⟨z, hz⟩ := sph s
    rw [← hz, h₀s z]
    change (a ⟨e.symm (sphereToBall z), bd z⟩).1.1 = _
    congr 3
    exact Subtype.ext (show e.symm (sphereToBall z) = s.1 by rw [hz, e.symm_apply_apply])
  have hs : ∀ s : SimplexBoundary.boundary m, h s.1 = a s := fun s =>
    Subtype.ext (Prod.ext (h₀bd s) ((const s 1).trans (hD s)))
  refine ⟨h, hs, ⟨⟨⟨fun q => Γ (σ q.1, q.2), Γ.continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩,
    fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩⟩
  · change Γ (σ 0, x) = Γ (1, x)
    rw [unitInterval.symm_zero]
  · change Γ (σ 1, x) = D x
    rw [unitInterval.symm_one, Γ0]
  · change Γ (σ t, x) = Γ (1, x)
    rw [const ⟨x, hx⟩, const ⟨x, hx⟩]

end Cover

section Compression

variable {A B K : Type u} [TopologicalSpace A] [TopologicalSpace B]

def mixI (u x y : I) : I :=
  ⟨(1 - (u : ℝ)) * x + u * y, by
    have h1 : (0 : ℝ) ≤ 1 - u := by linarith [u.2.2]
    refine ⟨add_nonneg (mul_nonneg h1 x.2.1) (mul_nonneg u.2.1 y.2.1), ?_⟩
    have h2 := mul_le_mul_of_nonneg_left x.2.2 h1
    have h3 := mul_le_mul_of_nonneg_left y.2.2 u.2.1
    linarith⟩

theorem continuous_mixI {Z : Type*} [TopologicalSpace Z] {a b c : Z → I} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun z => mixI (a z) (b z) (c z) := by
  have a' := continuous_subtype_val.comp ha
  exact Continuous.subtype_mk (((continuous_const.sub a').mul (continuous_subtype_val.comp hb)).add
    (a'.mul (continuous_subtype_val.comp hc))) _

theorem mixI_zero (x y : I) : mixI 0 x y = x :=
  Subtype.ext (by
    change (1 - ((0 : I) : ℝ)) * x + ((0 : I) : ℝ) * y = x
    rw [Set.Icc.coe_zero]
    ring)

theorem mixI_one (x y : I) : mixI 1 x y = y :=
  Subtype.ext (by
    change (1 - ((1 : I) : ℝ)) * x + ((1 : I) : ℝ) * y = y
    rw [Set.Icc.coe_one]
    ring)

theorem mixI_self (u x : I) : mixI u x x = x :=
  Subtype.ext (by
    change (1 - (u : ℝ)) * x + (u : ℝ) * x = x
    ring)

def mixSimplex {m : ℕ} (x y : Simplex m) (u : I) : Simplex m :=
  ⟨fun j => (1 - (u : ℝ)) * x.1 j + u * y.1 j, fun j => by
    have h1 : (0 : ℝ) ≤ 1 - u := by linarith [u.2.2]
    exact add_nonneg (mul_nonneg h1 (x.2.1 j)) (mul_nonneg u.2.1 (y.2.1 j)), by
    have hx : (∑ j, x.1 j) = 1 := x.2.2
    have hy : (∑ j, y.1 j) = 1 := y.2.2
    change (∑ j, ((1 - (u : ℝ)) * x.1 j + u * y.1 j)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy]
    ring⟩

theorem continuous_mixSimplex {m : ℕ} {Z : Type*} [TopologicalSpace Z] {a b : Z → Simplex m}
    {c : Z → I} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun z => mixSimplex (a z) (b z) (c z) := by
  have c' := continuous_subtype_val.comp hc
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  exact ((continuous_const.sub c').mul ((continuous_apply j).comp
    (continuous_subtype_val.comp ha))).add
    (c'.mul ((continuous_apply j).comp (continuous_subtype_val.comp hb)))

theorem mixSimplex_zero {m : ℕ} (x y : Simplex m) : mixSimplex x y 0 = x :=
  Subtype.ext (funext fun j => by
    change (1 - ((0 : I) : ℝ)) * x.1 j + ((0 : I) : ℝ) * y.1 j = x.1 j
    rw [Set.Icc.coe_zero]
    ring)

theorem mixSimplex_one {m : ℕ} (x y : Simplex m) : mixSimplex x y 1 = y :=
  Subtype.ext (funext fun j => by
    change (1 - ((1 : I) : ℝ)) * x.1 j + ((1 : I) : ℝ) * y.1 j = y.1 j
    rw [Set.Icc.coe_one]
    ring)

variable (f : C(A, B)) (e : C(A, K → I))

theorem null_of_relative_lift [Nonempty A] [PathConnectedSpace B] (m : ℕ)
    (lift : ∀ (a : C(SimplexBoundary.boundary m, A)) (D : C(Simplex m, B)),
      (∀ s, D s.1 = f (a s)) → ∃ h : C(Simplex m, A),
        (∀ s : SimplexBoundary.boundary m, h s.1 = a s) ∧
          (f.comp h).HomotopicRel D (SimplexBoundary.boundary m))
    (z : B × (K → I)) (v : C(SimplexBoundary.boundary m, PathFibre (f.prodMk e) z)) :
    ∃ w, v.Homotopic (ContinuousMap.const _ w) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (SimplexBoundary.boundary 0) :=
      ⟨fun s => by
        obtain ⟨j, hj⟩ := s.2
        have h : (∑ k, s.1.1 k) = 1 := s.1.2.2
        rw [Fin.fin_one_eq_zero j] at hj
        rw [Fin.sum_univ_one] at h
        exact zero_ne_one (hj.symm.trans h)⟩
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    let γ₁ := PathConnectedSpace.somePath (f a₀) z.1
    let γ : C(I, B × (K → I)) := ⟨fun t => (γ₁ t, fun k => mixI t (e a₀ k) (z.2 k)),
      γ₁.continuous.prodMk (continuous_pi fun k =>
        continuous_mixI continuous_id continuous_const continuous_const)⟩
    have γ0 : γ 0 = (f.prodMk e) a₀ :=
      Prod.ext γ₁.source (funext fun k => mixI_zero _ _)
    have γ1 : γ 1 = z := Prod.ext γ₁.target (funext fun k => mixI_one _ _)
    refine ⟨⟨⟨(a₀, γ), γ0⟩, γ1⟩, ?_⟩
    have : v = ContinuousMap.const _ ⟨⟨(a₀, γ), γ0⟩, γ1⟩ :=
      ContinuousMap.ext fun s => isEmptyElim s
    rw [this]
  let a : C(SimplexBoundary.boundary m, A) := ⟨fun s => (v s).1.1.1,
    continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp v.continuous))⟩
  let γ : SimplexBoundary.boundary m × I → B × (K → I) := fun q => (v q.1).1.1.2 q.2
  have γc : Continuous γ := continuous_eval.comp
    (((continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      (v.continuous.comp continuous_fst))))).prodMk continuous_snd)
  have γ0 : ∀ s, γ (s, 0) = (f (a s), e (a s)) := fun s => (v s).1.2
  have γ1 : ∀ s, γ (s, 1) = z := fun s => (v s).2
  have : CompactSpace (SimplexBoundary.boundary m) :=
    isCompact_iff_compactSpace.mp (isClosed_boundary m).isCompact
  let κ : C(SimplexBoundary.boundary m × I, Simplex m) :=
    ⟨fun q => conePoint m q.1 q.2, continuous_conePoint m⟩
  have quot : IsQuotientMap κ :=
    IsClosedMap.isQuotientMap κ.continuous.isClosedMap κ.continuous (surjective_conePoint m hm)
  let q₀ : C(SimplexBoundary.boundary m × I, B) := ⟨fun q => (γ (q.1, σ q.2)).1,
    continuous_fst.comp (γc.comp (continuous_fst.prodMk
      (unitInterval.continuous_symm.comp continuous_snd)))⟩
  have fac : Function.FactorsThrough q₀ κ := by
    rintro ⟨s, ρ⟩ ⟨s', ρ'⟩ h
    obtain ⟨rfl, h0 | rfl⟩ := conePoint_inj m h
    · subst h0
      change (γ (s, σ 0)).1 = (γ (s', σ 0)).1
      rw [unitInterval.symm_zero, γ1, γ1]
    · rfl
  let D := quot.lift q₀ fac
  have Dκ : ∀ s ρ, D (conePoint m s ρ) = (γ (s, σ ρ)).1 := fun s ρ =>
    DFunLike.congr_fun (quot.lift_comp q₀ fac) (s, ρ)
  have hD : ∀ s, D s.1 = f (a s) := by
    intro s
    rw [← conePoint_one m s, Dκ, unitInterval.symm_one, γ0]
  obtain ⟨h, hs, ⟨H⟩⟩ := lift a D hD
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : SimplexBoundary.boundary m, True := by
    obtain ⟨q, -⟩ := surjective_conePoint m hm (vertex 0)
    exact ⟨q.1, trivial⟩
  let c := conePoint m s₀ 0
  have mixc : ∀ (s : SimplexBoundary.boundary m) (u : I),
      mixSimplex s.1 c u = conePoint m s (σ u) := by
    intro s u
    refine Subtype.ext (funext fun j => ?_)
    change (1 - (u : ℝ)) * s.1.1 j +
      u * ((1 - ((0 : I) : ℝ)) * (1 / (m + 1)) + ((0 : I) : ℝ) * s₀.1.1 j) =
      (1 - ((σ u : I) : ℝ)) * (1 / (m + 1)) + ((σ u : I) : ℝ) * s.1.1 j
    rw [Set.Icc.coe_zero, unitInterval.coe_symm_eq]
    ring
  have Dc : D c = z.1 := by rw [Dκ, unitInterval.symm_zero, γ1]
  let two : I → I := fun u => projIcc 0 1 zero_le_one (2 * (u : ℝ))
  let two' : I → I := fun u => projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1)
  have twoc : Continuous two := continuous_projIcc.comp
    (continuous_const.mul continuous_subtype_val)
  have two'c : Continuous two' := continuous_projIcc.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  let first : Simplex m × I → B := fun q =>
    if (q.2 : ℝ) ≤ 1 / 2 then H (two q.2, q.1) else D (mixSimplex q.1 c (two' q.2))
  have firstc : Continuous first := by
    refine Continuous.if_le (H.continuous.comp ((twoc.comp continuous_snd).prodMk continuous_fst))
      (D.continuous.comp (continuous_mixSimplex continuous_fst continuous_const
        (two'c.comp continuous_snd)))
      (continuous_subtype_val.comp continuous_snd) continuous_const fun q hq => ?_
    have h1 : two q.2 = 1 := by
      change projIcc (0 : ℝ) 1 zero_le_one (2 * (q.2 : ℝ)) = 1
      rw [hq, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
      rfl
    have h2 : two' q.2 = 0 := by
      change projIcc (0 : ℝ) 1 zero_le_one (2 * (q.2 : ℝ) - 1) = 0
      rw [hq, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left]
      rfl
    rw [h1, h2, H.apply_one, mixSimplex_zero]
  let path : Simplex m × I → B × (K → I) := fun q =>
    (first q, fun k => mixI q.2 (e (h q.1) k) (z.2 k))
  have pathc : Continuous path := firstc.prodMk (continuous_pi fun k =>
    continuous_mixI continuous_snd (((continuous_apply k).comp e.continuous).comp
      (h.continuous.comp continuous_fst)) continuous_const)
  have start : ∀ x, path (x, 0) = (f.prodMk e) (h x) := by
    intro x
    refine Prod.ext ?_ (funext fun k => mixI_zero _ _)
    have h0 : ((0 : I) : ℝ) ≤ 1 / 2 := by
      rw [Set.Icc.coe_zero]
      norm_num
    have t0 : two 0 = 0 := by
      change projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : I) : ℝ)) = 0
      rw [Set.Icc.coe_zero, mul_zero, projIcc_left]
      rfl
    change (if ((0 : I) : ℝ) ≤ 1 / 2 then H (two 0, x) else _) = f (h x)
    rw [ite_eq_left h0, t0, H.apply_zero]
    rfl
  have finish : ∀ x, path (x, 1) = z := by
    intro x
    refine Prod.ext ?_ (funext fun k => mixI_one _ _)
    have h1 : ¬((1 : I) : ℝ) ≤ 1 / 2 := by
      rw [Set.Icc.coe_one]
      norm_num
    have t1 : two' 1 = 1 := by
      change projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) = 1
      rw [Set.Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
      rfl
    change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else D (mixSimplex x c (two' 1))) = z.1
    rw [ite_eq_right h1, t1, mixSimplex_one, Dc]
  let G : C(Simplex m, PathFibre (f.prodMk e) z) :=
    ⟨fun x => ⟨⟨(h x, ⟨fun t => path (x, t), pathc.comp (continuous_const.prodMk continuous_id)⟩),
      start x⟩, finish x⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk (h.continuous.prodMk ?_) _) _
      exact ContinuousMap.continuous_of_continuous_uncurry _ pathc⟩
  let incl : C(SimplexBoundary.boundary m, Simplex m) := ⟨Subtype.val, continuous_subtype_val⟩
  have G1 : (G.comp incl).Homotopic (ContinuousMap.const _ (G c)) :=
    ⟨⟨⟨fun q => G (mixSimplex q.2.1 c q.1), G.continuous.comp (continuous_mixSimplex
      (continuous_subtype_val.comp continuous_snd) continuous_const continuous_fst)⟩,
      fun s => congrArg G (mixSimplex_zero _ _), fun s => congrArg G (mixSimplex_one _ _)⟩⟩
  let den : I → ℝ := fun r => 1 - (1 - (r : ℝ)) / 2
  have denpos : ∀ r, 0 < den r := fun r => by
    have := r.2.1
    simp only [den]
    linarith
  let par : I × I → I := fun q =>
    projIcc 0 1 zero_le_one (((q.2 : ℝ) - (1 - (q.1 : ℝ)) / 2) / den q.1)
  have parc : Continuous par := by
    have r : Continuous fun q : I × I => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have half : Continuous fun q : I × I => (1 - (q.1 : ℝ)) / 2 :=
      (continuous_const.sub r).div_const 2
    exact continuous_projIcc.comp (((continuous_subtype_val.comp continuous_snd).sub half).div
      (continuous_const.sub half) fun q => (denpos q.1).ne')
  have par1 : ∀ u, par (1, u) = u := fun u => by
    have e1 : (((u : ℝ) - (1 - ((1 : I) : ℝ)) / 2) / den 1) = u := by
      simp only [den, Set.Icc.coe_one]
      ring
    change projIcc (0 : ℝ) 1 zero_le_one (((u : ℝ) - (1 - ((1 : I) : ℝ)) / 2) / den 1) = u
    rw [e1, projIcc_val]
  have par0 : ∀ u, par (0, u) = two' u := fun u => by
    have e1 : (((u : ℝ) - (1 - ((0 : I) : ℝ)) / 2) / den 0) = 2 * u - 1 := by
      simp only [den, Set.Icc.coe_zero]
      ring
    change projIcc (0 : ℝ) 1 zero_le_one (((u : ℝ) - (1 - ((0 : I) : ℝ)) / 2) / den 0) =
      projIcc (0 : ℝ) 1 zero_le_one (2 * (u : ℝ) - 1)
    rw [e1]
  have parstart : ∀ r, par (r, 0) = 0 := fun r => by
    refine projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg ?_ (denpos r).le)
    change ((0 : I) : ℝ) - (1 - (r : ℝ)) / 2 ≤ 0
    rw [Set.Icc.coe_zero]
    linarith [r.2.2]
  have parend : ∀ r, par (r, 1) = 1 := fun r => by
    have e1 : (((1 : I) : ℝ) - (1 - (r : ℝ)) / 2) / den r = 1 := by
      rw [Set.Icc.coe_one]
      exact div_self (denpos r).ne'
    change projIcc (0 : ℝ) 1 zero_le_one ((((1 : I) : ℝ) - (1 - (r : ℝ)) / 2) / den r) = 1
    rw [e1, projIcc_right]
    rfl
  let W : (I × SimplexBoundary.boundary m) × I → B × (K → I) := fun q =>
    ((γ (q.1.2, par (q.1.1, q.2))).1,
      fun k => mixI q.1.1 (mixI q.2 (e (a q.1.2) k) (z.2 k)) ((γ (q.1.2, q.2)).2 k))
  have Wc : Continuous W := by
    have s : Continuous fun q : (I × SimplexBoundary.boundary m) × I => q.1.2 :=
      continuous_snd.comp continuous_fst
    have r : Continuous fun q : (I × SimplexBoundary.boundary m) × I => q.1.1 :=
      continuous_fst.comp continuous_fst
    refine (continuous_fst.comp (γc.comp (s.prodMk (parc.comp (r.prodMk continuous_snd))))).prodMk
      (continuous_pi fun k => continuous_mixI r (continuous_mixI continuous_snd
        (((continuous_apply k).comp e.continuous).comp (a.continuous.comp s)) continuous_const)
        ((continuous_apply k).comp (continuous_snd.comp (γc.comp (s.prodMk continuous_snd)))))
  have Wstart : ∀ (r : I) (s : SimplexBoundary.boundary m),
      W ((r, s), 0) = (f.prodMk e) (a s) := by
    intro r s
    refine Prod.ext ?_ (funext fun k => ?_)
    · change (γ (s, par (r, 0))).1 = f (a s)
      rw [parstart, γ0]
    · change mixI r (mixI 0 (e (a s) k) (z.2 k)) ((γ (s, 0)).2 k) = e (a s) k
      rw [mixI_zero, γ0, mixI_self]
  have Wend : ∀ (r : I) (s : SimplexBoundary.boundary m), W ((r, s), 1) = z := by
    intro r s
    refine Prod.ext ?_ (funext fun k => ?_)
    · change (γ (s, par (r, 1))).1 = z.1
      rw [parend, γ1]
    · change mixI r (mixI 1 (e (a s) k) (z.2 k)) ((γ (s, 1)).2 k) = z.2 k
      rw [mixI_one, γ1, mixI_self]
  have W0 : ∀ (s : SimplexBoundary.boundary m) (u : I), W ((0, s), u) = path (s.1, u) := by
    intro s u
    refine Prod.ext ?_ (funext fun k => ?_)
    · change (γ (s, par (0, u))).1 = first (s.1, u)
      rw [par0]
      simp only [first]
      split_ifs with hu
      · have t0 : two' u = 0 :=
          projIcc_of_le_left zero_le_one (by linarith)
        rw [t0, γ0, H.eq_fst _ s.2]
        change _ = f (h s.1)
        rw [hs]
      · rw [mixc, Dκ, unitInterval.symm_symm]
    · change mixI 0 (mixI u (e (a s) k) (z.2 k)) ((γ (s, u)).2 k) = mixI u (e (h s.1) k) (z.2 k)
      rw [mixI_zero, hs]
  have W1 : ∀ (s : SimplexBoundary.boundary m) (u : I), W ((1, s), u) = γ (s, u) := by
    intro s u
    refine Prod.ext ?_ (funext fun k => mixI_one _ _)
    change (γ (s, par (1, u))).1 = (γ (s, u)).1
    rw [par1]
  have G2 : (G.comp incl).Homotopic v := by
    refine ⟨⟨⟨fun q => ⟨⟨(a q.2, ⟨fun t => W (q, t),
      Wc.comp (continuous_const.prodMk continuous_id)⟩), Wstart q.1 q.2⟩, Wend q.1 q.2⟩, ?_⟩,
      fun s => ?_, fun s => ?_⟩⟩
    · refine Continuous.subtype_mk (Continuous.subtype_mk
        ((a.continuous.comp continuous_snd).prodMk ?_) _) _
      exact ContinuousMap.continuous_of_continuous_uncurry _ Wc
    · exact Subtype.ext (Subtype.ext (Prod.ext (hs s).symm (ContinuousMap.ext (W0 s))))
    · exact Subtype.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext (W1 s))))
  exact ⟨G c, G2.symm.trans G1⟩

variable (ι : C(A, B))

structure Compression (m : ℕ) where
  lift : ∀ k, C(Simplex k, B) → C(Simplex k, MappingPathSpace ι)
  ends : ∀ k ≤ m, ∀ τ x, pathEnd ι (lift k τ x) = τ x
  base : ∀ k ≤ m, ∀ τ : C(Simplex k, A), lift k (ι.comp τ) = (pathSection ι).comp τ
  face : ∀ k, k + 1 ≤ m → ∀ (τ : C(Simplex (k + 1), B)) (i : Fin (k + 2)),
    (lift (k + 1) τ).comp (facet i) = lift k (τ.comp (facet i))

variable {ι}

theorem Compression.exists_boundary_lift {m : ℕ} (S : Compression ι m)
    (τ : C(Simplex (m + 1), B)) :
    ∃ g : C(SimplexBoundary.boundary (m + 1), MappingPathSpace ι),
      (∀ (i : Fin (m + 2)) (p : Simplex m),
        g ⟨facet i p, SimplexBoundary.facet_mem_boundary i p⟩ = S.lift m (τ.comp (facet i)) p) ∧
      ∀ s, pathEnd ι (g s) = τ s.1 := by
  let F : Fin (m + 2) → C(Simplex m, MappingPathSpace ι) := fun i => S.lift m (τ.comp (facet i))
  have agree : ∀ i ∈ (univ : Set (Fin (m + 2))), ∀ j ∈ (univ : Set (Fin (m + 2))),
      ∀ p q : Simplex m, facet i p = facet j q → F i p = F j q := by
    intro i _ j _ p q h
    have low : ∀ (m : ℕ) (S : Compression ι m) (τ : C(Simplex (m + 1), B))
        (i j : Fin (m + 2)) (p q : Simplex m), facet i p = facet j q →
        S.lift m (τ.comp (facet i)) p = S.lift m (τ.comp (facet j)) q := by
      intro m S τ i j p q h
      cases m with
      | zero =>
        by_cases t : i = j
        · subst t
          rw [(SimplexBoundary.isClosedEmbedding_facet i).injective h]
        · exact (Hurewicz.boundary_zero ▸
            SimplexBoundary.mem_boundary_of_overlap t h).elim
      | succ m =>
        refine SimplexBoundary.agree_of_face_identities
          (f := fun i : Fin (m + 3) => S.lift (m + 1) (τ.comp (facet i))) (V := univ) ?_
          i j p (mem_univ _) (mem_univ _) q h
        intro i j l _ _
        rw [S.face m le_rfl, S.face m le_rfl, ContinuousMap.comp_assoc,
          ContinuousMap.comp_assoc, facet_facet l]
    exact low m S τ i j p q h
  obtain ⟨g₁, hg₁⟩ := FaceGluing.glue_faces univ F agree
  have into : ∀ s : SimplexBoundary.boundary (m + 1),
      s.1 ∈ SimplexBoundary.faceUnion (univ : Set (Fin (m + 2))) := fun s => by
    rw [SimplexBoundary.faceUnion_univ]
    exact s.2
  refine ⟨g₁.comp ⟨fun s => ⟨s.1, into s⟩, continuous_subtype_val.subtype_mk _⟩,
    fun i p => hg₁ i (mem_univ _) p, fun s => ?_⟩
  obtain ⟨i, hi⟩ := s.2
  obtain ⟨p, hp⟩ := (SimplexBoundary.mem_range_facet s.1 i).mpr hi
  have e : s = ⟨facet i p, SimplexBoundary.facet_mem_boundary i p⟩ := Subtype.ext hp.symm
  rw [e]
  exact (congrArg (pathEnd ι) (hg₁ i (mem_univ _) p)).trans (S.ends m le_rfl _ p)

theorem exists_simplex_compression (inj : Injective ι) (k : ℕ)
    (null : ∀ (y : B) (v : C(SimplexBoundary.boundary k, PathFibre ι y)),
      ∃ w, v.Homotopic (ContinuousMap.const _ w))
    (τ : C(Simplex k, B)) (g : C(SimplexBoundary.boundary k, MappingPathSpace ι))
    (hg : ∀ s, pathEnd ι (g s) = τ s.1)
    (hb : ∀ α : C(Simplex k, A), τ = ι.comp α → ∀ s, g s = pathSection ι (α s.1)) :
    ∃ T : C(Simplex k, MappingPathSpace ι), (∀ x, pathEnd ι (T x) = τ x) ∧
      (∀ s : SimplexBoundary.boundary k, T s.1 = g s) ∧
      ∀ α : C(Simplex k, A), τ = ι.comp α → T = (pathSection ι).comp α := by
  by_cases h : ∃ α : C(Simplex k, A), τ = ι.comp α
  · obtain ⟨α, rfl⟩ := h
    refine ⟨(pathSection ι).comp α, fun x => rfl, fun s => (hb α rfl s).symm, fun β hβ => ?_⟩
    have : α = β := ContinuousMap.ext fun x => inj (DFunLike.congr_fun hβ x)
    rw [this]
  · obtain ⟨T, hT, hTg⟩ := exists_lift_simplex ι k null τ g hg
    exact ⟨T, hT, hTg, fun α hα => absurd ⟨α, hα⟩ h⟩

theorem nonempty_compression [Nonempty A] (inj : Injective ι) (n : ℕ)
    (null : ∀ k ≤ n, ∀ (y : B) (v : C(SimplexBoundary.boundary k, PathFibre ι y)),
      ∃ w, v.Homotopic (ContinuousMap.const _ w)) :
    ∀ m ≤ n, Nonempty (Compression ι m) := by
  classical
  intro m
  induction m with
  | zero =>
    intro h0
    have empty : IsEmpty (SimplexBoundary.boundary 0) :=
      ⟨fun s => by
        obtain ⟨j, hj⟩ := s.2
        have h : (∑ k, s.1.1 k) = 1 := s.1.2.2
        rw [Fin.fin_one_eq_zero j] at hj
        rw [Fin.sum_univ_one] at h
        exact zero_ne_one (hj.symm.trans h)⟩
    have ex := fun τ : C(Simplex 0, B) => exists_simplex_compression inj 0 (null 0 h0) τ
      ⟨fun s => isEmptyElim s, continuous_of_const fun s => isEmptyElim s⟩
      (fun s => isEmptyElim s) (fun _ _ s => isEmptyElim s)
    choose T hT _ hTb using ex
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    let L : ∀ k, C(Simplex k, B) → C(Simplex k, MappingPathSpace ι) :=
      Function.update (fun k _ => ContinuousMap.const _ (pathSection ι a₀)) 0 T
    have L0 : L 0 = T := Function.update_self ..
    refine ⟨⟨L, fun k hk τ x => ?_, fun k hk α => ?_, fun k hk => by omega⟩⟩
    · obtain rfl := Nat.eq_zero_of_le_zero hk
      rw [L0]
      exact hT τ x
    · obtain rfl := Nat.eq_zero_of_le_zero hk
      rw [L0]
      exact hTb _ α rfl
  | succ m ih =>
    intro hm
    obtain ⟨S⟩ := ih (by omega)
    have ex : ∀ τ : C(Simplex (m + 1), B), ∃ T : C(Simplex (m + 1), MappingPathSpace ι),
        (∀ x, pathEnd ι (T x) = τ x) ∧
        (∀ i, T.comp (facet i) = S.lift m (τ.comp (facet i))) ∧
        ∀ α : C(Simplex (m + 1), A), τ = ι.comp α → T = (pathSection ι).comp α := by
      intro τ
      obtain ⟨g₀, hg₀, hg⟩ := S.exists_boundary_lift τ
      let F : Fin (m + 2) → C(Simplex m, MappingPathSpace ι) := fun i =>
        S.lift m (τ.comp (facet i))
      have gbd : ∀ s : SimplexBoundary.boundary (m + 1), ∃ (i : Fin (m + 2)) (p : Simplex m),
          s.1 = facet i p ∧ g₀ s = F i p := by
        intro s
        obtain ⟨i, hi⟩ := s.2
        obtain ⟨p, hp⟩ := (SimplexBoundary.mem_range_facet s.1 i).mpr hi
        refine ⟨i, p, hp.symm, ?_⟩
        have e : s = ⟨facet i p, SimplexBoundary.facet_mem_boundary i p⟩ := Subtype.ext hp.symm
        rw [e]
        exact hg₀ i p
      have hb : ∀ α : C(Simplex (m + 1), A), τ = ι.comp α → ∀ s,
          g₀ s = pathSection ι (α s.1) := by
        intro α hα s
        obtain ⟨i, p, hs, hv⟩ := gbd s
        rw [hv, hs]
        have := S.base m le_rfl (α.comp (facet i))
        change S.lift m (τ.comp (facet i)) p = _
        rw [hα, ContinuousMap.comp_assoc, this]
        rfl
      obtain ⟨T, hT, hTg, hTb⟩ := exists_simplex_compression inj (m + 1) (null (m + 1) hm) τ g₀
        hg hb
      refine ⟨T, hT, fun i => ContinuousMap.ext fun p => ?_, hTb⟩
      exact (hTg ⟨facet i p, SimplexBoundary.facet_mem_boundary i p⟩).trans (by
        exact hg₀ i p)
    choose T hT hTf hTb using ex
    let L := Function.update S.lift (m + 1) T
    have top : L (m + 1) = T := Function.update_self ..
    have low : ∀ k ≤ m, L k = S.lift k := fun k hk =>
      Function.update_of_ne (by omega : k ≠ m + 1) ..
    refine ⟨⟨L, fun k hk τ x => ?_, fun k hk α => ?_, fun k hk τ i => ?_⟩⟩
    · by_cases h : k = m + 1
      · subst h
        rw [top]
        exact hT τ x
      · rw [low k (by omega)]
        exact S.ends k (by omega) τ x
    · by_cases h : k = m + 1
      · subst h
        rw [top]
        exact hTb _ α rfl
      · rw [low k (by omega)]
        exact S.base k (by omega) α
    · by_cases h : k = m
      · subst h
        rw [top, low k le_rfl]
        exact hTf τ i
      · rw [low (k + 1) (by omega), low k (by omega)]
        exact S.face k (by omega) τ i

theorem exists_cycle_of_compression [Nonempty A] {n : ℕ} (S : Compression ι (n + 1))
    (z : Chains ℤ A n) (c : Chains ℤ B (n + 1))
    (h : push ℤ ι n z = Chains.boundary ℤ n c) :
    ∃ d : Chains ℤ A (n + 1), Chains.boundary ℤ n d = z := by
  let r : ∀ k, Chains ℤ B k →ₗ[ℤ] Chains ℤ A k := fun k =>
    linearExtend fun τ => generator ((pathRetraction ι).comp (S.lift k τ))
  have rgen : ∀ k (τ : C(Simplex k, B)),
      r k (generator τ) = generator ((pathRetraction ι).comp (S.lift k τ)) := fun k τ =>
    linearExtend_generator _ _
  have comm : (Chains.boundary ℤ n).comp (r (n + 1)) = (r n).comp (Chains.boundary ℤ n) := by
    refine hom_ext fun τ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, rgen, boundary_generator, boundary_generator,
      map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, rgen, ContinuousMap.comp_assoc, S.face n le_rfl]
  have retr : (r n).comp (push ℤ ι n) = LinearMap.id := by
    refine hom_ext fun τ => ?_
    rw [LinearMap.comp_apply, push_generator, rgen, S.base n (Nat.le_succ n),
      LinearMap.id_apply, ← ContinuousMap.comp_assoc, pathRetraction_comp_pathSection,
      ContinuousMap.id_comp]
  refine ⟨r (n + 1) c, ?_⟩
  have h1 := LinearMap.congr_fun comm c
  have h2 := LinearMap.congr_fun retr z
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
  rw [LinearMap.comp_apply, LinearMap.id_apply] at h2
  rw [h1, ← h, h2]

end Compression

section Homology

variable {π : Type} [Group π] {M Y : Type u} [TopologicalSpace M] [TopologicalSpace Y]
  [CompactSpace M] [T2Space M] (U : UniversalCover π Y) (φ : C(M, Y))

theorem homology_injective_of_connectedMap (j : ℕ) (hφ : IsConnectedMap (j + 1) φ) (n : ℕ)
    (hn : n < j + 1) (x : Homology ℤ (Cover U φ) n)
    (hx : (inducedMap ℤ (Cover.map U φ)).homologyMap n x = 0) : x = 0 := by
  obtain ⟨z, hz, rfl⟩ := (singularComplex ℤ (Cover U φ)).exists_representative n x
  rw [(singularComplex ℤ (Cover U φ)).cycleClass_eq_zero_iff]
  rcases isEmpty_or_nonempty (Cover U φ) with h | h
  · have : z = 0 := by
      have : IsEmpty (SingularSimplex (Cover U φ) n) :=
        ⟨fun τ => isEmptyElim (τ (vertex 0))⟩
      exact Subsingleton.elim (α := SingularSimplex (Cover U φ) n →₀ ℤ) z 0
    rw [this]
    exact Submodule.zero_mem _
  let f := Cover.map U φ
  let e : C(Cover U φ, C(M, I) → I) :=
    ⟨fun a g => g (Cover.base U φ a), continuous_pi fun g =>
      g.continuous.comp (Cover.base U φ).continuous⟩
  let ι := f.prodMk e
  have inj : Injective ι := by
    intro a b hab
    refine Subtype.ext (Prod.ext ?_ (congrArg Prod.fst hab))
    by_contra hne
    obtain ⟨g, g0, g1, g01⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := a.1.1)) (isClosed_singleton (x := b.1.1))
      (disjoint_singleton.mpr hne)
    have := congrFun (congrArg Prod.snd hab) ⟨fun m => ⟨g m, g01 m⟩, g.continuous.subtype_mk _⟩
    have v : g a.1.1 = g b.1.1 := congrArg Subtype.val this
    rw [g0 rfl, g1 rfl] at v
    exact zero_ne_one v
  have null : ∀ k ≤ j + 1, ∀ (y : U.space × (C(M, I) → I))
      (v : C(SimplexBoundary.boundary k, PathFibre ι y)),
      ∃ w, v.Homotopic (ContinuousMap.const _ w) := fun k hk y v =>
    null_of_relative_lift f e k (fun a D hD => exists_relative_lift U φ hφ hk a D hD) y v
  obtain ⟨S⟩ := nonempty_compression inj (j + 1) null (n + 1) (by omega)
  let s : C(U.space, U.space × (C(M, I) → I)) :=
    ⟨fun y => (y, fun _ => 0), continuous_id.prodMk continuous_const⟩
  have homotopic : ContinuousMap.Homotopic ι (s.comp f) := by
    refine ⟨⟨⟨fun q => (f q.2, fun g => σ q.1 * e q.2 g), ?_⟩, fun a => ?_, fun a => ?_⟩⟩
    · refine (f.continuous.comp continuous_snd).prodMk (continuous_pi fun g => ?_)
      exact Continuous.subtype_mk ((continuous_subtype_val.comp
        (unitInterval.continuous_symm.comp continuous_fst)).mul
        (continuous_subtype_val.comp ((continuous_apply g).comp
          (e.continuous.comp continuous_snd)))) _
    · refine Prod.ext rfl (funext fun g => ?_)
      change σ 0 * e a g = e a g
      rw [unitInterval.symm_zero, one_mul]
    · refine Prod.ext rfl (funext fun g => ?_)
      change σ 1 * e a g = 0
      rw [unitInterval.symm_one, zero_mul]
  have zero : Homology.map ℤ ι n ((singularComplex ℤ (Cover U φ)).cycleClass z hz) = 0 := by
    rw [Homology.map_eq_of_homotopic ℤ homotopic, Homology.map_comp, LinearMap.comp_apply]
    change Homology.map ℤ s n ((inducedMap ℤ f).homologyMap n _) = 0
    rw [hx, map_zero]
  change (inducedMap ℤ ι).homologyMap n _ = 0 at zero
  rw [ChainMap.homologyMap_cycleClass,
    (singularComplex ℤ (U.space × (C(M, I) → I))).cycleClass_eq_zero_iff] at zero
  obtain ⟨c, hc⟩ := zero
  exact exists_cycle_of_compression S z c hc.symm

end Homology

end Novikov.Fibering.Whitehead
