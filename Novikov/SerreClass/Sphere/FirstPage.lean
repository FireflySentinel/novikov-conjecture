module

public import Novikov.SerreClass.FibreAcyclic
public import Novikov.SerreClass.Connected
public import Novikov.SerreClass.Sphere.FilteredComplex

@[expose] public section

noncomputable section

open Set

namespace Novikov.Serre

universe u

variable {R : Type} [CommRing R] {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
  {p : C(E, B)} {x : E}

variable (R p x) in
def flatChains (n : ℕ) : Submodule R (NChains R E n) :=
  Submodule.span R (cube '' {u : Cube E n | IsBased x u ∧ Skeletal (p x) 2 (p.comp u)})

theorem cube_mem_flatChains {n : ℕ} {u : Cube E n} (h : IsBased x u)
    (s : Skeletal (p x) 2 (p.comp u)) : (cube u : NChains R E n) ∈ flatChains R p x n :=
  Submodule.subset_span ⟨u, ⟨h, s⟩, rfl⟩

theorem flatChains_induction {n : ℕ} {M : Submodule R (NChains R E n)}
    (h : ∀ u : Cube E n, IsBased x u → Skeletal (p x) 2 (p.comp u) → cube u ∈ M) :
    flatChains R p x n ≤ M :=
  Submodule.span_le.mpr (by rintro _ ⟨u, hu, rfl⟩; exact h u hu.1 hu.2)

theorem boundary_flatChains {n : ℕ} {c : NChains R E (n + 1)} (h : c ∈ flatChains R p x (n + 1)) :
    boundary R E n c ∈ flatChains R p x n := by
  refine flatChains_induction (M := (flatChains R p x n).comap (boundary R E n))
    (fun u hu su => ?_) h
  rw [Submodule.mem_comap, boundary_cube, cubeBoundary_eq_sum]
  have m : ∀ (i : Fin (n + 1)) (ε : Bool), cube (face i ε u) ∈ flatChains R p x n := fun i ε =>
    cube_mem_flatChains (hu.face i ε) (Skeletal.face (u := p.comp u) su i ε)
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.sub_mem _ (m i false) (m i true))

theorem filtChains_succ_le (k n : ℕ) : filtChains p x R k n ≤ filtChains p x R (k + 1) n :=
  filtChains_induction fun _ hu =>
    cube_mem_filtChains ⟨hu.1, fun z z' h => hu.2 z z' fun j hj => h j (by omega)⟩

theorem cube_mem_filt_of_fiber {n : ℕ} {c : NChains R E n} (h : c ∈ fiberChains p x R n) :
    c ∈ filtChains p x R 0 n :=
  fiberChains_induction (M := filtChains p x R 0 n) (fun _ hw => cube_mem_filtChains
    ⟨hw.1, fun _ _ _ => (hw.2 _).trans (hw.2 _).symm⟩) h

variable (R p x) in
def stage : ℕ → ∀ n, Submodule R (NChains R E n)
  | 0, _ => ⊥
  | k + 1, n => filtChains p x R k n ⊓ flatChains R p x n

theorem stage_mono (n : ℕ) : Monotone fun k => stage R p x k n := by
  refine monotone_nat_of_le_succ fun k => ?_
  cases k with
  | zero => exact bot_le
  | succ k => exact inf_le_inf_right _ (filtChains_succ_le k n)

theorem flatChains_le_stage (n : ℕ) : flatChains R p x n ≤ stage R p x (n + 1) n := by
  refine le_inf (le_trans ?_ (basedChains_le_filtChains n)) le_rfl
  exact flatChains_induction fun u hu _ => cube_mem_basedChains hu

variable (R p x) in
def flatBoundary (n : ℕ) : flatChains R p x (n + 1) →ₗ[R] flatChains R p x n :=
  (boundary R E n).restrict fun _ h => boundary_flatChains h

variable (R p x) in
def fibrationFiltered : Filtered.{0, u} R where
  C n := flatChains R p x n
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d n := flatBoundary R p x n
  d_d n c := Subtype.ext (LinearMap.congr_fun (boundary_boundary n) c.1)
  G k n := (stage R p x k n).comap (flatChains R p x n).subtype
  zero n := by
    change Submodule.comap _ ⊥ = ⊥
    rw [Submodule.comap_bot, Submodule.ker_subtype]
  mono n _ _ h := Submodule.comap_mono (stage_mono n h)
  top n := eq_top_iff.mpr fun c _ => flatChains_le_stage n c.2
  d_mem k n c h := by
    cases k with
    | zero =>
      rw [Submodule.mem_comap] at h ⊢
      change c.1 ∈ (⊥ : Submodule R _) at h
      change boundary R E n c.1 ∈ (⊥ : Submodule R _)
      rw [Submodule.mem_bot] at h ⊢
      rw [h, map_zero]
    | succ k => exact ⟨boundary_filtChains h.1, boundary_flatChains c.2⟩

variable (R p x) in
abbrev FlatIndex (k : ℕ) := {v : BaseIndex p x k // Skeletal (p x) 2 v.1}

variable (R p x) in
def fibreBd (q : ℕ) : Submodule R (NChains R E q) :=
  (fiberChains p x R (q + 1)).map (boundary R E q)

variable (R p x) in
def fibreCycles : (q : ℕ) → Submodule R (NChains R E q)
  | 0 => fiberChains p x R 0
  | q + 1 => fiberChains p x R (q + 1) ⊓ LinearMap.ker (boundary R E q)

variable (R p x) in
def FibreH (q : ℕ) : Submodule R (NChains R E q ⧸ fibreBd R p x q) :=
  (fibreCycles R p x q).map (fibreBd R p x q).mkQ

section BaseComplex

variable {M : Type*} [AddCommGroup M] [Module R M]

variable (R p x) in
def baseSingle (k : ℕ) (w : Cube B k) (hw : IsBased (p x) w) (s : Skeletal (p x) 2 w) :
    M →ₗ[R] (FlatIndex p x k →₀ M) :=
  open Classical in
  if h : ¬Degenerate w then Finsupp.lsingle ⟨⟨w, hw, h⟩, s⟩ else 0

variable (R p x M) in
def baseD (k : ℕ) : (FlatIndex p x (k + 1) →₀ M) →ₗ[R] (FlatIndex p x k →₀ M) :=
  Finsupp.lsum R fun v => ∑ i : Fin (k + 1), (-1 : R) ^ (i : ℕ) •
    (baseSingle R p x k (face i false v.1.1) (v.1.2.1.face _ _) (v.2.face _ _) -
      baseSingle R p x k (face i true v.1.1) (v.1.2.1.face _ _) (v.2.face _ _))

theorem baseD_single (k : ℕ) (v : FlatIndex p x (k + 1)) (m : M) :
    baseD R p x M k (Finsupp.single v m) = ∑ i : Fin (k + 1), (-1 : R) ^ (i : ℕ) •
      (baseSingle R p x k (face i false v.1.1) (v.1.2.1.face _ _) (v.2.face _ _) m -
        baseSingle R p x k (face i true v.1.1) (v.1.2.1.face _ _) (v.2.face _ _) m) := by
  rw [baseD, Finsupp.lsum_single]
  simp [LinearMap.sum_apply]

variable (R p x M) in
def baseCycles : (k : ℕ) → Submodule R (FlatIndex p x k →₀ M)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (baseD R p x M k)

variable (R p x M) in
def BaseFG (k : ℕ) : Prop :=
  ((baseCycles R p x M k).map (LinearMap.range (baseD R p x M k)).mkQ).FG

end BaseComplex

variable (R p x) in
def pageMap (k q : ℕ) :
    NChains R E (k + q) →ₗ[R] (FlatIndex p x k →₀ NChains R E q ⧸ fibreBd R p x q) :=
  Finsupp.mapRange.linearMap (fibreBd R p x q).mkQ ∘ₗ
    Finsupp.lcomapDomain Subtype.val Subtype.val_injective ∘ₗ
      phi (p := p) (x := x) (k := k) q

theorem pageMap_apply (k q : ℕ) (c : NChains R E (k + q)) (v : FlatIndex p x k) :
    pageMap R p x k q c v = (fibreBd R p x q).mkQ (phi (p := p) (x := x) q c v.1) :=
  rfl

theorem phi_flat {k q : ℕ} {c : NChains R E (k + q)} (hc : c ∈ flatChains R p x (k + q))
    (v : BaseIndex p x k) (hv : ¬Skeletal (p x) 2 v.1) :
    phi (p := p) (x := x) q c v = 0 := by
  refine flatChains_induction (M := LinearMap.ker (Finsupp.lapply v ∘ₗ
    phi (p := p) (x := x) (k := k) q)) (fun u _ su => ?_) hc
  change phi (p := p) (x := x) q (cube u) v = 0
  classical
  rw [phi_cube, phiCube]
  split_ifs with h
  · refine Finsupp.single_eq_of_ne fun e => hv ?_
    rw [e]
    intro z hz
    refine su _ (lt_of_le_of_lt ?_ hz)
    refine le_trans (Finset.card_le_card (t := (freeCoordinates z).image (Fin.castAdd q))
      fun j hj => ?_) Finset.card_image_le
    rw [mem_freeCoordinates] at hj
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left] at hj
      exact Finset.mem_image_of_mem _ (mem_freeCoordinates.mpr hj)
    | right j =>
      rw [Fin.append_right] at hj
      exact absurd rfl hj.1
  · rfl

theorem phiCube_nil {q : ℕ} {u : Cube E (0 + q)} (hb : IsBased x u)
    (hw : ∀ y, p (u y) = p x) :
    ∃ v : BaseIndex p x 0, ∀ u' : Cube E (0 + q), IsBased x u' → (∀ y, p (u' y) = p x) →
      (phiCube q u' : BaseIndex p x 0 →₀ NChains R E q) =
        Finsupp.single v (cube (fibCube 0 q u')) := by
  have based : ∀ w : Cube E (0 + q), (∀ y, p (w y) = p x) → Filt p 0 w := fun w h z z' _ => by
    rw [h, h]
  have nd : ¬Degenerate (baseCube p 0 q u) := fun h => h
  refine ⟨⟨baseCube p 0 q u, (Good.isBased_baseCube (p := p) (x := x)
    ⟨hb, based u hw⟩), nd⟩, fun u' hb' hw' => ?_⟩
  have e : baseCube p 0 q u' = baseCube p 0 q u :=
    ContinuousMap.ext fun a => (hw' _).trans (hw _).symm
  rw [phiCube, dite_eq_left ⟨⟨hb', based u' hw'⟩, fun h => h⟩]
  exact congrArg (fun v => Finsupp.single v _) (Subtype.ext e)

def recast {a b : ℕ} (h : a = b) : NChains R E a ≃ₗ[R] NChains R E b :=
  h ▸ LinearEquiv.refl R _

def recastCube {a b : ℕ} (h : a = b) (u : Cube E a) : Cube E b :=
  u.comp ⟨fun z i => z (Fin.cast h i), continuous_pi fun _ => continuous_apply _⟩

theorem recast_cube {a b : ℕ} (h : a = b) (u : Cube E a) :
    recast h (cube u : NChains R E a) = cube (recastCube h u) := by
  subst h
  rfl

theorem recast_mem_flatChains {a b : ℕ} (h : a = b) {c : NChains R E a}
    (hc : c ∈ flatChains R p x a) : recast h c ∈ flatChains R p x b := by
  subst h
  exact hc

theorem recast_mem_filtChains {a b k : ℕ} (h : a = b) {c : NChains R E a}
    (hc : c ∈ filtChains p x R k a) : recast h c ∈ filtChains p x R k b := by
  subst h
  exact hc

theorem recast_mem_basedChains {a b : ℕ} (h : a = b) {c : NChains R E a}
    (hc : c ∈ basedChains R x a) : recast h c ∈ basedChains R x b := by
  subst h
  exact hc

theorem recast_mem_fiberChains {a b : ℕ} (h : a = b) {c : NChains R E a}
    (hc : c ∈ fiberChains p x R a) : recast h c ∈ fiberChains p x R b := by
  subst h
  exact hc

theorem pageMap_zero_fiber {q : ℕ} {c : NChains R E q} (hc : c ∈ fiberChains p x R q) :
    ∃ v : FlatIndex p x 0,
      pageMap R p x 0 q (recast (Nat.zero_add q).symm c) =
        Finsupp.single v ((fibreBd R p x q).mkQ c) := by
  let u0 : Cube E (0 + q) := ContinuousMap.const _ x
  obtain ⟨v, hv⟩ := phiCube_nil (R := R) (p := p) (x := x) (u := u0) (fun _ => rfl)
    (fun _ => rfl)
  have sk : Skeletal (p x) 2 v.1 := fun z _ => by
    have e : z = vertexPoint fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
    rw [e]
    exact v.2.1 _
  refine ⟨⟨v, sk⟩, ?_⟩
  refine fiberChains_induction (M := LinearMap.eqLocus
    (pageMap R p x 0 q ∘ₗ (recast (Nat.zero_add q).symm).toLinearMap)
    (Finsupp.lsingle ⟨v, sk⟩ ∘ₗ (fibreBd R p x q).mkQ)) (fun w hw => ?_) hc
  change pageMap R p x 0 q (recast (Nat.zero_add q).symm (cube w)) =
    Finsupp.single ⟨v, sk⟩ ((fibreBd R p x q).mkQ (cube w))
  have hb : IsBased x (recastCube (Nat.zero_add q).symm w) := fun σ => hw.1 _
  have hf : ∀ y, p (recastCube (Nat.zero_add q).symm w y) = p x := fun y => hw.2 _
  have e : fibCube 0 q (recastCube (Nat.zero_add q).symm w) = w := by
    refine ContinuousMap.ext fun y => congrArg w (funext fun i => ?_)
    change Fin.append (0 : Fin 0 → unitInterval) y (Fin.cast (Nat.zero_add q).symm i) = y i
    have h : Fin.cast (Nat.zero_add q).symm i = Fin.natAdd 0 i := Fin.ext (by simp)
    rw [h, Fin.append_right]
  have key : phi (p := p) (x := x) (k := 0) q
      (cube (recastCube (Nat.zero_add q).symm w) : NChains R E (0 + q)) =
      Finsupp.single v (cube w) := by
    rw [phi_cube, hv _ hb hf, e]
  rw [recast_cube]
  refine Finsupp.ext fun v' => ?_
  rw [pageMap_apply, key]
  have : v' = ⟨v, sk⟩ := by
    refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun a => ?_))
    have e : a = vertexPoint fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
    rw [e]
    exact (v'.1.2.1 _).trans (v.2.1 _).symm
  rw [this, Finsupp.single_eq_same, Finsupp.single_eq_same]

theorem phi_eq_zero_of_filtChains {j q : ℕ} {c : NChains R E (j + 1 + q)}
    (hc : c ∈ filtChains p x R j (j + 1 + q)) : phi (p := p) (x := x) (k := j + 1) q c = 0 :=
  phi_filtChains_pred hc

theorem pageMap_boundary_filtChains {j q : ℕ} {r : NChains R E (j + 1 + q)}
    (hr : r ∈ filtChains p x R j (j + 1 + q)) :
    pageMap R p x j q (boundary R E (j + q) (recast (Nat.succ_add j q) r)) = 0 := by
  cases j with
  | zero =>
    have f : recast (Nat.succ_add 0 q) r ∈ fiberChains p x R (0 + q + 1) :=
      filtChains_zero_le_fiberChains _ (recast_mem_filtChains _ hr)
    have f' : recast (by omega : 0 + 1 + q = q + 1) r ∈ fiberChains p x R (q + 1) :=
      recast_mem_fiberChains _ (filtChains_zero_le_fiberChains _ hr)
    have g : ∀ (a : ℕ) (h : a = q) (c : NChains R E (a + 1)),
        recast (by omega : a = 0 + q) (boundary R E a c) =
          recast (Nat.zero_add q).symm (boundary R E q (recast (by omega : a + 1 = q + 1) c)) := by
      intro a h c
      subst h
      rfl
    have bd : boundary R E q (recast (by omega : 0 + 1 + q = q + 1) r) ∈ fiberChains p x R q := by
      refine fiberChains_induction (M := (fiberChains p x R q).comap (boundary R E q))
        (fun w hw => ?_) f'
      rw [Submodule.mem_comap, boundary_cube, cubeBoundary_eq_sum]
      have m : ∀ (i : Fin (q + 1)) (ε : Bool), cube (face i ε w) ∈ fiberChains p x R q :=
        fun i ε => cube_mem_fiberChains (hw.face i ε)
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.sub_mem _ (m i false) (m i true))
    obtain ⟨v, hv⟩ := pageMap_zero_fiber bd
    have e : boundary R E (0 + q) (recast (Nat.succ_add 0 q) r) =
        recast (Nat.zero_add q).symm (boundary R E q (recast (by omega : 0 + 1 + q = q + 1) r)) := by
      have h := g (0 + q) (Nat.zero_add q) (recast (Nat.succ_add 0 q) r)
      have t : ∀ (a b d : ℕ) (h1 : a = b) (h2 : b = d) (c : NChains R E a),
          recast h2 (recast h1 c) = recast (h1.trans h2) c := by
        intro a b d h1 h2 c
        subst h1 h2
        rfl
      rw [t] at h
      exact h
    rw [e, hv]
    refine (congrArg (Finsupp.single v) ?_).trans (Finsupp.single_zero v)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨_, f', rfl⟩
  | succ j =>
    have g : ∀ (a b : ℕ) (h : a = b) (c : NChains R E (a + 1)),
        boundary R E b (recast (congrArg (· + 1) h) c) = recast h (boundary R E a c) := by
      intro a b h c
      subst h
      rfl
    let s : NChains R E (j + 1 + q + 1) := recast (by omega : j + 1 + 1 + q = j + 1 + q + 1) r
    have hs : s ∈ filtChains p x R (j + 1) (j + 1 + q + 1) := recast_mem_filtChains _ hr
    have e : boundary R E (j + 1 + q) (recast (Nat.succ_add (j + 1) q) r) =
        boundary R E (j + 1 + q) s := rfl
    refine Finsupp.ext fun v => ?_
    rw [e, pageMap_apply, phi_boundary hs, Finsupp.smul_apply, map_smul, Finsupp.zero_apply]
    refine (congrArg _ ?_).trans (smul_zero _)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨_, phi_fiberValued (q := q + 1) hs v.1, rfl⟩

theorem card_free_append_zero {k m : ℕ} (a : Fin k → unitInterval) :
    (freeCoordinates (Fin.append a (0 : Fin m → unitInterval))).card ≤ (freeCoordinates a).card := by
  refine le_trans (Finset.card_le_card (t := (freeCoordinates a).image (Fin.castAdd m))
    fun i hi => ?_) Finset.card_image_le
  rw [mem_freeCoordinates] at hi
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left] at hi
    exact Finset.mem_image_of_mem _ (mem_freeCoordinates.mpr hi)
  | right i =>
    rw [Fin.append_right] at hi
    exact absurd rfl hi.1

theorem card_free_le_append {k m : ℕ} (a : Fin k → unitInterval) (w : Fin m → unitInterval) :
    (freeCoordinates a).card ≤ (freeCoordinates (Fin.append a w)).card :=
  Finset.card_le_card_of_injOn (Fin.castAdd m) (fun i hi => by
    rw [Finset.mem_coe, mem_freeCoordinates] at hi ⊢
    rwa [Fin.append_left]) (Fin.castAdd_injective k m).injOn

theorem pageMap_eq_zero_of_filtChains {j q : ℕ} {c : NChains R E (j + 1 + q)}
    (hc : c ∈ filtChains p x R j (j + 1 + q)) : pageMap R p x (j + 1) q c = 0 := by
  refine Finsupp.ext fun v => ?_
  rw [pageMap_apply, phi_eq_zero_of_filtChains hc, Finsupp.zero_apply, map_zero,
    Finsupp.zero_apply]

theorem pageMap_mem_FibreH {j q : ℕ} {c : NChains R E (j + 1 + q)}
    (hc : c ∈ filtChains p x R (j + 1) (j + 1 + q))
    (hd : ∀ q' (h : q = q' + 1),
      boundary R E (j + 1 + q') (recast (by omega) c) ∈ filtChains p x R j (j + 1 + q'))
    (v : FlatIndex p x (j + 1)) : pageMap R p x (j + 1) q c v ∈ FibreH R p x q := by
  rw [pageMap_apply]
  refine Submodule.mem_map_of_mem ?_
  cases q with
  | zero => exact phi_fiberValued hc v.1
  | succ q =>
    refine ⟨phi_fiberValued (q := q + 1) hc v.1, ?_⟩
    have b := phi_boundary (j := j) (q := q) hc
    have z : phi (p := p) (x := x) (k := j + 1) q (boundary R E (j + 1 + q) c) = 0 :=
      phi_eq_zero_of_filtChains (hd q rfl)
    rw [z] at b
    have b' := ((isUnit_one.neg.pow _).smul_eq_zero).mp b.symm
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun b' v.1)

section Lifting

variable {j : ℕ} {L : Lifting p x (j + 1)}

theorem homotopy_flat (H : Homotopies L) {q : ℕ} {c : NChains R E (j + 1 + q)}
    (hc : c ∈ flatChains R p x (j + 1 + q)) :
    homotopy H q c ∈ flatChains R p x (j + 1 + q + 1) := by
  refine flatChains_induction (M := (flatChains R p x (j + 1 + q + 1)).comap (homotopy H q))
    (fun u _ su => ?_) hc
  rw [Submodule.mem_comap, homotopy, NChains.lift_cube, homotopyCube]
  split_ifs with h
  swap
  · exact Submodule.zero_mem _
  refine cube_mem_flatChains (good_S H q u h.1).1 fun z hz => ?_
  obtain ⟨a, w, rfl⟩ := exists_append (k := j + 1) (q := q + 1) z
  obtain ⟨t, y, rfl⟩ : ∃ t y, w = Fin.cons t y := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
  change p ((H.S q u h.1).cube (Fin.append a (Fin.cons t y))) = p x
  rw [(H.S q u h.1).proj]
  exact su _ (lt_of_le_of_lt ((card_free_append_zero a).trans (card_free_le_append a _)) hz)

end Lifting

section Lifting

variable {j : ℕ} {L : Lifting p x (j + 1)}

theorem homotopy_filtChains_pred (H : Homotopies L) {q : ℕ} {c : NChains R E (j + 1 + q)}
    (hc : c ∈ filtChains p x R j (j + 1 + q)) :
    homotopy H q c ∈ filtChains p x R j (j + 1 + q + 1) := by
  refine filtChains_induction (M := (filtChains p x R j (j + 1 + q + 1)).comap (homotopy H q))
    (fun u hu => ?_) hc
  rw [Submodule.mem_comap, homotopy, NChains.lift_cube, homotopyCube]
  split_ifs with h
  swap
  · exact Submodule.zero_mem _
  refine cube_mem_filtChains ⟨(good_S H q u h.1).1, fun z z' hz => ?_⟩
  have key : ∀ z : Fin (j + 1 + q + 1) → unitInterval,
      p ((H.S q u h.1).cube z) = p (u (Fin.append (fun i => z (Fin.castAdd (q + 1) i)) 0)) := by
    intro z
    obtain ⟨a, w, rfl⟩ := exists_append (k := j + 1) (q := q + 1) z
    obtain ⟨t, y, rfl⟩ : ∃ t y, w = Fin.cons t y :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    change p ((H.S q u h.1).cube (Fin.append a (Fin.cons t y))) = _
    rw [(H.S q u h.1).proj]
    refine congrArg (fun a => p (u (Fin.append a 0))) (funext fun i => ?_)
    exact (Fin.append_left (α := unitInterval) a (Fin.cons t y) i).symm
  rw [key, key]
  refine hu.2 _ _ fun i hi => ?_
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left]
    exact hz _ hi
  | right i =>
    rw [Fin.append_right, Fin.append_right]

theorem psi_flat {q : ℕ} {c : BaseIndex p x (j + 1) →₀ NChains R E q} (hc : FiberValued c)
    (hs : ∀ v, ¬Skeletal (p x) 2 v.1 → c v = 0) :
    psi L q c ∈ flatChains R p x (j + 1 + q) := by
  have single : ∀ (v : BaseIndex p x (j + 1)), Skeletal (p x) 2 v.1 →
      ∀ z ∈ fiberChains p x R q, psi L q (Finsupp.single v z) ∈ flatChains R p x (j + 1 + q) := by
    intro v hv z hz
    refine fiberChains_induction (M := (flatChains R p x (j + 1 + q)).comap
      (psi L q ∘ₗ Finsupp.lsingle v)) (fun w hw => ?_) hz
    change psi L q (Finsupp.single v (cube w)) ∈ flatChains R p x (j + 1 + q)
    rw [psi_single_cube (R := R) L v q w hw]
    refine cube_mem_flatChains (L.K v.1 v.2.1 q w hw).based fun t ht => ?_
    obtain ⟨a, y, rfl⟩ := exists_append (k := j + 1) (q := q) t
    change p ((L.K v.1 v.2.1 q w hw).cube (Fin.append a y)) = p x
    rw [(L.K v.1 v.2.1 q w hw).proj]
    exact hv _ (lt_of_le_of_lt (card_free_le_append a y) ht)
  rw [← Finsupp.sum_single c, map_finsuppSum]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases hv : Skeletal (p x) 2 v.1
  · exact single v hv _ (hc v)
  · change psi L q (Finsupp.single v (c v)) ∈ _
    rw [hs v hv, Finsupp.single_zero, map_zero]
    exact Submodule.zero_mem _

theorem phi_psi {q : ℕ} {c : BaseIndex p x (j + 1) →₀ NChains R E q} (hc : FiberValued c) :
    phi (p := p) (x := x) q (psi L q c) = c := by
  refine FiberValued.induction (M := LinearMap.eqLocus
    (phi (p := p) (x := x) (k := j + 1) q ∘ₗ psi L q) LinearMap.id) (fun v w hw => ?_) hc
  change phi (p := p) (x := x) q (psi L q (Finsupp.single v (cube w))) =
    Finsupp.single v (cube w)
  have K := L.K v.1 v.2.1 q w hw
  rw [psi_single_cube (R := R) L v q w hw, phi_cube, phiCube]
  have eb : baseCube p (j + 1) q (L.K v.1 v.2.1 q w hw).cube = v.1 :=
    ContinuousMap.ext fun a => (L.K v.1 v.2.1 q w hw).proj a 0
  have ef : fibCube (j + 1) q (L.K v.1 v.2.1 q w hw).cube = w :=
    ContinuousMap.ext fun y => (L.K v.1 v.2.1 q w hw).fib y
  have g : Good p x (j + 1) (L.K v.1 v.2.1 q w hw).cube := good_K (p := p) (x := x) L v q w hw
  have nd : ¬Degenerate (baseCube p (j + 1) q (L.K v.1 v.2.1 q w hw).cube) := by
    rw [eb]
    exact v.2.2
  rw [dite_eq_left ⟨g, nd⟩, ef]
  exact congrArg (fun v => Finsupp.single v _) (Subtype.ext eb)

end Lifting

theorem exists_lifting_homotopies (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) (j : ℕ) :
    ∃ L : Lifting p x (j + 1), Nonempty (Homotopies L) := by
  obtain ⟨L⟩ := exists_lifting (p := p) (x := x) hp hpath (j + 1)
  exact ⟨L, exists_homotopies hp L⟩

theorem exists_surjective_lift (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) (j q : ℕ)
    (c : FlatIndex p x (j + 1) →₀ NChains R E q ⧸ fibreBd R p x q)
    (hc : ∀ v, c v ∈ FibreH R p x q) :
    ∃ y ∈ filtChains p x R (j + 1) (j + 1 + q), y ∈ flatChains R p x (j + 1 + q) ∧
      pageMap R p x (j + 1) q y = c ∧
      ∀ q' (h : q = q' + 1),
        boundary R E (j + 1 + q') (recast (by omega) y) ∈ filtChains p x R j (j + 1 + q') := by
  classical
  obtain ⟨L, -⟩ := exists_lifting_homotopies hp hpath j
  have lift : ∀ v, ∃ z ∈ fibreCycles R p x q, (fibreBd R p x q).mkQ z = c v := fun v => hc v
  choose z hz ez using lift
  let chat : BaseIndex p x (j + 1) →₀ NChains R E q :=
    Finsupp.onFinset (c.support.image Subtype.val)
      (fun v => if h : ∃ h : Skeletal (p x) 2 v.1, c ⟨v, h⟩ ≠ 0 then z ⟨v, h.choose⟩ else 0)
      (fun v hv => by
        split_ifs at hv with h
        · exact Finset.mem_image.mpr ⟨⟨v, h.choose⟩, Finsupp.mem_support_iff.mpr h.choose_spec, rfl⟩
        · exact absurd rfl hv)
  have val : ∀ v, chat v =
      if h : ∃ h : Skeletal (p x) 2 v.1, c ⟨v, h⟩ ≠ 0 then z ⟨v, h.choose⟩ else 0 := fun _ => rfl
  have cyc : ∀ v, chat v ∈ fibreCycles R p x q := fun v => by
    rw [val]
    split_ifs
    · exact hz _
    · exact Submodule.zero_mem _
  have fib : FiberValued chat := fun v => by
    cases q with
    | zero => exact cyc v
    | succ q => exact (cyc v).1
  have flat : ∀ v, ¬Skeletal (p x) 2 v.1 → chat v = 0 := fun v hv => by
    rw [val, dite_eq_right]
    exact fun h => hv h.choose
  refine ⟨psi L q chat, psi_mem_filtChains L fib, psi_flat fib flat, ?_, ?_⟩
  · refine Finsupp.ext fun v => ?_
    rw [pageMap_apply, phi_psi fib, val]
    split_ifs with h
    · exact ez _
    · rw [map_zero]
      by_contra hne
      exact h ⟨v.2, fun e => hne e.symm⟩
  · rintro q' rfl
    have b := boundary_psi (j := j) (q := q') L (c := chat) fib
    have z0 : baseBoundary q' chat = 0 := by
      refine Finsupp.ext fun v => ?_
      exact LinearMap.mem_ker.mp (cyc v).2
    rw [z0, map_zero, smul_zero, sub_zero] at b
    exact b

theorem exists_boundary_of_pageMap_eq_zero (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) (j q : ℕ)
    (c : NChains R E (j + 1 + q)) (hf : c ∈ filtChains p x R (j + 1) (j + 1 + q))
    (hs : c ∈ flatChains R p x (j + 1 + q))
    (hd : ∀ q' (h : q = q' + 1),
      boundary R E (j + 1 + q') (recast (by omega) c) ∈ filtChains p x R j (j + 1 + q'))
    (h0 : pageMap R p x (j + 1) q c = 0) :
    ∃ y ∈ filtChains p x R (j + 1) (j + 1 + q + 1), y ∈ flatChains R p x (j + 1 + q + 1) ∧
      c - boundary R E (j + 1 + q) y ∈ filtChains p x R j (j + 1 + q) := by
  classical
  obtain ⟨L, ⟨H⟩⟩ := exists_lifting_homotopies hp hpath j
  have mem : ∀ v, phi (p := p) (x := x) q c v ∈ fibreBd R p x q := by
    intro v
    by_cases hv : Skeletal (p x) 2 v.1
    · have := DFunLike.congr_fun h0 ⟨v, hv⟩
      rwa [pageMap_apply, Submodule.mkQ_apply, Finsupp.zero_apply,
        Submodule.Quotient.mk_eq_zero] at this
    · rw [phi_flat hs v hv]
      exact Submodule.zero_mem _
  let g : NChains R E q → NChains R E (q + 1) := fun z =>
    if h : z ∈ fibreBd R p x q ∧ z ≠ 0 then h.1.choose else 0
  have g0 : g 0 = 0 := dite_eq_right fun h => h.2 rfl
  let w := Finsupp.mapRange g g0 (phi (p := p) (x := x) (k := j + 1) q c)
  have wfib : FiberValued w := fun v => by
    change g _ ∈ _
    simp only [g]
    split_ifs with h
    · exact h.1.choose_spec.1
    · exact Submodule.zero_mem _
  have wflat : ∀ v, ¬Skeletal (p x) 2 v.1 → w v = 0 := fun v hv => by
    change g (phi (p := p) (x := x) (k := j + 1) q c v) = 0
    rw [phi_flat hs v hv, g0]
  have bw : baseBoundary q w = phi (p := p) (x := x) q c := by
    refine Finsupp.ext fun v => ?_
    change boundary R E q (g _) = _
    simp only [g]
    split_ifs with h
    · exact h.1.choose_spec.2
    · rw [map_zero]
      by_contra hne
      exact h ⟨mem v, fun e => hne e.symm⟩
  have sq : (-1 : R) ^ (j + 1) * (-1) ^ (j + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h2 := boundary_psi (j := j) (q := q) L wfib
  rw [bw] at h2
  have h1 : boundary R E (j + 1 + q) (homotopy H q c) -
      (-1 : R) ^ (j + 1) • (c - psi L q (phi (p := p) (x := x) q c)) ∈
        filtChains p x R j (j + 1 + q) := by
    cases q with
    | zero => exact homotopy_identity_zero H hf
    | succ q =>
      have h := homotopy_identity_succ H hf
      have t : homotopy H q (boundary R E (j + 1 + q) c) ∈ filtChains p x R j (j + 1 + q + 1) :=
        homotopy_filtChains_pred H (hd q rfl)
      have key : ∀ a b d : NChains R E (j + 1 + q + 1), a + b - d - b = a - d := fun a b d => by
        abel
      have this := Submodule.sub_mem _ h t
      rw [key] at this
      exact this
  refine ⟨(-1 : R) ^ (j + 1) • (homotopy H q c + psi L (q + 1) w),
    Submodule.smul_mem _ _ (Submodule.add_mem _ (homotopy_mem H hf)
      (psi_mem_filtChains (q := q + 1) L wfib)),
    Submodule.smul_mem _ _ (Submodule.add_mem _ (homotopy_flat H hs)
      (psi_flat (q := q + 1) wfib wflat)), ?_⟩
  have h3 := Submodule.smul_mem _ ((-1 : R) ^ (j + 1)) (Submodule.add_mem _ h1 h2)
  have neg := Submodule.neg_mem _ h3
  convert neg using 1
  rw [map_smul, map_add]
  simp only [smul_add, smul_sub, smul_smul, sq, one_smul]
  abel

section Transport

variable {j : ℕ} (L : Lifting p x (j + 1)) (v : FlatIndex p x (j + 1)) (i : Fin (j + 1))

theorem continuous_single_coordinate {m n : ℕ} (i : Fin m) (k : Fin n) :
    Continuous fun z : Fin n → unitInterval => (Pi.single i (z k) : Fin m → unitInterval) := by
  refine continuous_pi fun l => ?_
  by_cases h : l = i
  · subst h
    simp only [Pi.single_eq_same]
    exact continuous_apply k
  · simp only [Pi.single_eq_of_ne h]
    exact continuous_const

def edgeCube (L : Lifting p x (j + 1)) (v : FlatIndex p x (j + 1)) (i : Fin (j + 1)) {q : ℕ} (w : Cube E q) (hw : IsFib p x w) : Cube E (q + 1) :=
  (L.K v.1.1 v.1.2.1 q w hw).cube.comp
    ⟨fun z => Fin.append (Pi.single i (z 0)) (Fin.tail z),
      (continuous_append (j + 1) q).comp
        ((continuous_single_coordinate i 0).prodMk (continuous_pi fun _ => continuous_apply _))⟩

def endCube (L : Lifting p x (j + 1)) (v : FlatIndex p x (j + 1)) (i : Fin (j + 1)) {q : ℕ} (w : Cube E q) (hw : IsFib p x w) : Cube E q :=
  (L.K v.1.1 v.1.2.1 q w hw).cube.comp
    ⟨fun y => Fin.append (Pi.single i 1) y,
      (continuous_append (j + 1) q).comp (continuous_const.prodMk continuous_id)⟩

theorem card_free_single (t : unitInterval) :
    (freeCoordinates (Pi.single i t : Fin (j + 1) → unitInterval)).card < 2 := by
  refine lt_of_le_of_lt (Finset.card_le_card (t := {i}) fun k hk => ?_) (by simp)
  rw [mem_freeCoordinates] at hk
  rw [Finset.mem_singleton]
  by_contra h
  rw [Pi.single_eq_of_ne h] at hk
  exact hk.1 rfl

theorem isFib_edgeCube {q : ℕ} (w : Cube E q) (hw : IsFib p x w) :
    IsFib p x (edgeCube L v i w hw) := by
  refine ⟨fun σ => ?_, fun z => ?_⟩
  · have e : Fin.append (Pi.single i (vertexPoint σ 0)) (Fin.tail (vertexPoint σ)) =
        vertexPoint (Fin.append (Function.update (fun _ => false) i (σ 0)) (Fin.tail σ)) := by
      funext k
      induction k using Fin.addCases with
      | left k =>
        simp only [vertexPoint, Fin.append_left]
        by_cases h : k = i
        · subst h
          rw [Pi.single_eq_same, Function.update_self]
        · rw [Pi.single_eq_of_ne h, Function.update_of_ne h]
          rfl
      | right k =>
        simp only [vertexPoint, Fin.append_right]
        rfl
    change (L.K v.1.1 v.1.2.1 q w hw).cube (Fin.append _ _) = x
    rw [e]
    exact (L.K v.1.1 v.1.2.1 q w hw).based _
  · change p ((L.K v.1.1 v.1.2.1 q w hw).cube (Fin.append (Pi.single i (z 0)) (Fin.tail z))) = p x
    rw [(L.K v.1.1 v.1.2.1 q w hw).proj]
    exact v.2 _ (card_free_single i _)

theorem face_zero_edgeCube {q : ℕ} (w : Cube E q) (hw : IsFib p x w) :
    face 0 false (edgeCube L v i w hw) = w := by
  refine ContinuousMap.ext fun y => ?_
  have e : faceInclusion 0 false y = Fin.cons 0 y := by
    rw [faceInclusion_apply, Fin.insertNth_zero']
    rfl
  change (L.K v.1.1 v.1.2.1 q w hw).cube (Fin.append (Pi.single i (faceInclusion 0 false y 0))
    (Fin.tail (faceInclusion 0 false y))) = w y
  rw [e, Fin.cons_zero, Fin.tail_cons, Pi.single_zero]
  exact (L.K v.1.1 v.1.2.1 q w hw).fib y

theorem face_one_edgeCube {q : ℕ} (w : Cube E q) (hw : IsFib p x w) :
    face 0 true (edgeCube L v i w hw) = endCube L v i w hw := by
  refine ContinuousMap.ext fun y => ?_
  have e : faceInclusion 0 true y = Fin.cons 1 y := by
    rw [faceInclusion_apply, Fin.insertNth_zero']
    rfl
  change (L.K v.1.1 v.1.2.1 q w hw).cube (Fin.append (Pi.single i (faceInclusion 0 true y 0))
    (Fin.tail (faceInclusion 0 true y))) = endCube L v i w hw y
  rw [e, Fin.cons_zero, Fin.tail_cons]
  rfl

theorem face_succ_edgeCube {q : ℕ} (w : Cube E (q + 1)) (hw : IsFib p x w) (l : Fin (q + 1))
    (ε : Bool) : face l.succ ε (edgeCube L v i w hw) =
      edgeCube L v i (face l ε w) (hw.face l ε) := by
  refine ContinuousMap.ext fun z => ?_
  change (L.K v.1.1 v.1.2.1 (q + 1) w hw).cube
      (Fin.append (Pi.single i (faceInclusion l.succ ε z 0)) (Fin.tail (faceInclusion l.succ ε z))) =
    (L.K v.1.1 v.1.2.1 q (face l ε w) (hw.face l ε)).cube
      (Fin.append (Pi.single i (z 0)) (Fin.tail z))
  have e0 : faceInclusion l.succ ε z 0 = z 0 := by
    rw [faceInclusion_apply]
    conv_lhs => rw [← Fin.cons_self_tail z, Fin.insertNth_succ_cons]
    rfl
  have et : Fin.tail (faceInclusion l.succ ε z) = faceInclusion l ε (Fin.tail z) := by
    rw [faceInclusion_apply, faceInclusion_apply]
    conv_lhs => rw [← Fin.cons_self_tail z, Fin.insertNth_succ_cons, Fin.tail_cons]
  rw [e0, et, ← L.compat v.1.1 v.1.2.1 q w hw l ε, ← faceInclusion_natAdd]
  rfl

theorem edgeCube_degen {q : ℕ} (w : Cube E q) (hw : IsFib p x w) :
    edgeCube L v i (degen w) hw.degen = degen (edgeCube L v i w hw) := by
  refine ContinuousMap.ext fun z => ?_
  change (L.K v.1.1 v.1.2.1 (q + 1) (degen w) hw.degen).cube
      (Fin.append (Pi.single i (z 0)) (Fin.tail z)) =
    (L.K v.1.1 v.1.2.1 q w hw).cube
      (Fin.append (Pi.single i (Fin.init z 0)) (Fin.tail (Fin.init z)))
  rw [L.degenerate v.1.1 v.1.2.1 q w hw, degen_append]
  rfl

theorem endCube_degen {q : ℕ} (w : Cube E q) (hw : IsFib p x w) :
    endCube L v i (degen w) hw.degen = degen (endCube L v i w hw) := by
  refine ContinuousMap.ext fun y => ?_
  change (L.K v.1.1 v.1.2.1 (q + 1) (degen w) hw.degen).cube (Fin.append (Pi.single i 1) y) =
    (L.K v.1.1 v.1.2.1 q w hw).cube (Fin.append (Pi.single i 1) (Fin.init y))
  rw [L.degenerate v.1.1 v.1.2.1 q w hw, degen_append]

open Classical in
def edgeChain (L : Lifting p x (j + 1)) (v : FlatIndex p x (j + 1)) (i : Fin (j + 1)) (q : ℕ) : NChains R E q →ₗ[R] NChains R E (q + 1) :=
  NChains.lift (fun w => if h : IsFib p x w then cube (edgeCube L v i w h) else 0) fun w hw => by
    cases q with
    | zero => exact hw.elim
    | succ q =>
      obtain ⟨w', rfl⟩ := hw
      split_ifs with h
      · rw [edgeCube_degen L v i w' h.of_degen, cube_degen]
      · rfl

open Classical in
def endChain (L : Lifting p x (j + 1)) (v : FlatIndex p x (j + 1)) (i : Fin (j + 1)) (q : ℕ) : NChains R E q →ₗ[R] NChains R E q :=
  NChains.lift (fun w => if h : IsFib p x w then cube (endCube L v i w h) else 0) fun w hw => by
    cases q with
    | zero => exact hw.elim
    | succ q =>
      obtain ⟨w', rfl⟩ := hw
      split_ifs with h
      · rw [endCube_degen L v i w' h.of_degen, cube_degen]
      · rfl

theorem edgeChain_cube {q : ℕ} (w : Cube E q) (hw : IsFib p x w) :
    edgeChain L v i q (cube w : NChains R E q) = cube (edgeCube L v i w hw) := by
  rw [edgeChain, NChains.lift_cube, dite_eq_left hw]

theorem endChain_cube {q : ℕ} (w : Cube E q) (hw : IsFib p x w) :
    endChain L v i q (cube w : NChains R E q) = cube (endCube L v i w hw) := by
  rw [endChain, NChains.lift_cube, dite_eq_left hw]

theorem edgeChain_mem {q : ℕ} {z : NChains R E q} (hz : z ∈ fiberChains p x R q) :
    edgeChain L v i q z ∈ fiberChains p x R (q + 1) := by
  refine fiberChains_induction (M := (fiberChains p x R (q + 1)).comap (edgeChain L v i q))
    (fun w hw => ?_) hz
  rw [Submodule.mem_comap, edgeChain_cube L v i w hw]
  exact cube_mem_fiberChains (isFib_edgeCube L v i w hw)

theorem mkQ_endChain {q : ℕ} {z : NChains R E q} (hz : z ∈ fibreCycles R p x q) :
    (fibreBd R p x q).mkQ (endChain L v i q z) = (fibreBd R p x q).mkQ z := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  have bd : ∀ z ∈ fiberChains p x R q,
      boundary R E q (edgeChain L v i q z) ∈ fibreBd R p x q :=
    fun z hz => ⟨_, edgeChain_mem L v i hz, rfl⟩
  cases q with
  | zero =>
    have h : ∀ z ∈ fiberChains p x R 0,
        endChain L v i 0 z - z = -boundary R E 0 (edgeChain L v i 0 z) := by
      intro z hz
      refine fiberChains_induction (M := LinearMap.eqLocus (endChain L v i 0 - LinearMap.id)
        (-(boundary R E 0 ∘ₗ edgeChain L v i 0))) (fun w hw => ?_) hz
      change endChain L v i 0 (cube w) - cube w = -boundary R E 0 (edgeChain L v i 0 (cube w))
      rw [endChain_cube L v i w hw, edgeChain_cube L v i w hw, boundary_cube,
        cubeBoundary_eq_sum, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
        face_zero_edgeCube, face_one_edgeCube, neg_sub]
    rw [h z hz]
    exact Submodule.neg_mem _ (bd z hz)
  | succ q =>
    have h : ∀ z ∈ fiberChains p x R (q + 1),
        endChain L v i (q + 1) z - z = -boundary R E (q + 1) (edgeChain L v i (q + 1) z) -
          edgeChain L v i q (boundary R E q z) := by
      intro z hz
      refine fiberChains_induction (M := LinearMap.eqLocus
        (endChain L v i (q + 1) - LinearMap.id)
        (-(boundary R E (q + 1) ∘ₗ edgeChain L v i (q + 1)) -
          edgeChain L v i q ∘ₗ boundary R E q)) (fun w hw => ?_) hz
      change endChain L v i (q + 1) (cube w) - cube w =
        -boundary R E (q + 1) (edgeChain L v i (q + 1) (cube w)) -
          edgeChain L v i q (boundary R E q (cube w))
      have s : ∑ l : Fin (q + 1), (-1 : R) ^ ((l.succ : Fin (q + 2)) : ℕ) •
          (cube (face l.succ false (edgeCube L v i w hw)) -
            cube (face l.succ true (edgeCube L v i w hw)) : NChains R E (q + 1)) =
          -edgeChain L v i q (boundary R E q (cube w)) := by
        rw [boundary_cube, cubeBoundary_eq_sum, map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [face_succ_edgeCube, face_succ_edgeCube, map_smul, map_sub,
          edgeChain_cube L v i _ (hw.face l false), edgeChain_cube L v i _ (hw.face l true),
          Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
      rw [endChain_cube L v i w hw, edgeChain_cube L v i w hw, boundary_cube (edgeCube L v i w hw),
        cubeBoundary_eq_sum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul,
        face_zero_edgeCube, face_one_edgeCube, s]
      abel
    have z0 : boundary R E q z = 0 := LinearMap.mem_ker.mp hz.2
    rw [h z hz.1, z0, map_zero, sub_zero]
    exact Submodule.neg_mem _ (bd z hz.1)

end Transport

variable (R p x) in
def firstD (j q : ℕ) : NChains R E (j + 1 + q) →ₗ[R] NChains R E (j + q) :=
  boundary R E (j + q) ∘ₗ (recast (R := R) (E := E) (Nat.succ_add j q)).toLinearMap

theorem firstD_recast_boundary (j q : ℕ) (z : NChains R E (j + 1 + q + 1)) :
    firstD R j q (boundary R E (j + 1 + q) z) = 0 := by
  have g : ∀ (a b : ℕ) (h : a = b + 1) (w : NChains R E (a + 1)),
      boundary R E b (recast h (boundary R E a w)) = 0 := by
    intro a b h w
    subst h
    exact LinearMap.congr_fun (boundary_boundary b) w
  exact g (j + 1 + q) (j + q) (Nat.succ_add j q) z

theorem pageMap_firstD_psi_cube (j q : ℕ) (L : Lifting p x (j + 1)) (v : FlatIndex p x (j + 1))
    (w : Cube E q) (hw : IsFib p x w) :
    pageMap R p x j q (firstD R j q (psi L q (Finsupp.single v.1 (cube w)))) =
      ∑ i : Fin (j + 1), (-1 : R) ^ (i : ℕ) •
        (baseSingle R p x j (face i false v.1.1) (v.1.2.1.face _ _) (v.2.face _ _)
            ((fibreBd R p x q).mkQ (cube w)) -
          baseSingle R p x j (face i true v.1.1) (v.1.2.1.face _ _) (v.2.face _ _)
            ((fibreBd R p x q).mkQ (endChain L v i q (cube w)))) := by
  classical
  let K := (L.K v.1.1 v.1.2.1 q w hw).cube
  have Kp := (L.K v.1.1 v.1.2.1 q w hw).proj
  have Kf := (L.K v.1.1 v.1.2.1 q w hw).fib
  have Kb := (L.K v.1.1 v.1.2.1 q w hw).based
  have h : j + 1 + q = j + q + 1 := Nat.succ_add j q
  let K' : Cube E (j + q + 1) := recastCube h K
  have Kb' : IsBased x K' := fun σ => Kb fun k => σ (Fin.cast h k)
  have e0 : firstD R j q (psi L q (Finsupp.single v.1 (cube w))) =
      ∑ i : Fin (j + 1 + q), (-1 : R) ^ (i : ℕ) •
        (cube (face (Fin.cast h i) false K') - cube (face (Fin.cast h i) true K') :
          NChains R E (j + q)) := by
    rw [psi_single_cube (R := R) L v.1 q w hw]
    change boundary R E (j + q) (recast h (cube K)) = _
    rw [recast_cube, boundary_cube, cubeBoundary_eq_sum]
    exact (Fin.sum_congr' (fun i : Fin (j + q + 1) => (-1 : R) ^ (i : ℕ) •
      (cube (face i false K') - cube (face i true K') : NChains R E (j + q))) h).symm
  have faceval : ∀ (i : Fin (j + 1 + q)) (ε : Bool) (z : Fin (j + q) → unitInterval),
      face (Fin.cast h i) ε K' z =
        K (fun k => Fin.insertNth (α := fun _ => unitInterval) (Fin.cast h i) (endPoint ε) z
          (Fin.cast h k)) :=
    fun _ _ _ => rfl
  have low : ∀ (i : Fin (j + 1)) (ε : Bool) (a : Fin j → unitInterval)
      (y : Fin q → unitInterval),
      face (Fin.cast h (Fin.castAdd q i)) ε K' (Fin.append a y) =
        K (Fin.append (Fin.insertNth (α := fun _ => unitInterval) i (endPoint ε) a) y) := by
    intro i ε a y
    rw [faceval]
    refine congrArg K (funext fun k => ?_)
    have key : ∀ m : Fin (j + q + 1),
        Fin.insertNth (α := fun _ => unitInterval) (Fin.cast h (Fin.castAdd q i)) (endPoint ε)
          (Fin.append a y) m =
        Fin.append (Fin.insertNth (α := fun _ => unitInterval) i (endPoint ε) a) y
          (Fin.cast h.symm m) := by
      intro m
      induction m using Fin.succAboveCases (Fin.cast h (Fin.castAdd q i)) with
      | x =>
        rw [Fin.insertNth_apply_same]
        have c : Fin.cast h.symm (Fin.cast h (Fin.castAdd q i)) = Fin.castAdd q i :=
          Fin.ext rfl
        rw [c, Fin.append_left, Fin.insertNth_apply_same]
      | p m =>
        rw [Fin.insertNth_apply_succAbove]
        induction m using Fin.addCases with
        | left m =>
          have c : Fin.cast h.symm ((Fin.cast h (Fin.castAdd q i)).succAbove (Fin.castAdd q m)) =
              Fin.castAdd q (i.succAbove m) := by
            refine Fin.ext ?_
            by_cases hm : m.castSucc < i
            · rw [Fin.succAbove_of_castSucc_lt i m hm, Fin.succAbove_of_castSucc_lt]
              · rfl
              · exact hm
            · rw [Fin.succAbove_of_le_castSucc i m (not_lt.mp hm),
                Fin.succAbove_of_le_castSucc]
              · rfl
              · exact not_lt.mp hm
          rw [c, Fin.append_left, Fin.append_left, Fin.insertNth_apply_succAbove]
        | right m =>
          have c : Fin.cast h.symm ((Fin.cast h (Fin.castAdd q i)).succAbove (Fin.natAdd j m)) =
              Fin.natAdd (j + 1) m := by
            refine Fin.ext ?_
            rw [Fin.succAbove_of_le_castSucc]
            · simp
              omega
            · change (i : ℕ) ≤ j + (m : ℕ)
              have := i.isLt
              omega
          rw [c, Fin.append_right, Fin.append_right]
    rw [key]
    exact congrArg _ (Fin.ext rfl)
  have lowTerm : ∀ (i : Fin (j + 1)) (ε : Bool),
      pageMap R p x j q (cube (face (Fin.cast h (Fin.castAdd q i)) ε K')) =
        baseSingle R p x j (face i ε v.1.1) (v.1.2.1.face _ _) (v.2.face _ _)
          ((fibreBd R p x q).mkQ (cube (fibCube j q
            (face (Fin.cast h (Fin.castAdd q i)) ε K')))) := by
    intro i ε
    let F : Cube E (j + q) := face (Fin.cast h (Fin.castAdd q i)) ε K'
    have Fp : ∀ (a : Fin j → unitInterval) (y : Fin q → unitInterval),
        p (F (Fin.append a y)) = face i ε v.1.1 a := by
      intro a y
      change p (face (Fin.cast h (Fin.castAdd q i)) ε K' (Fin.append a y)) = _
      rw [low, Kp]
      rfl
    have good : Good p x j F := by
      refine ⟨Kb'.face _ _, fun z z' hz => ?_⟩
      obtain ⟨a, y, rfl⟩ := exists_append (k := j) (q := q) z
      obtain ⟨a', y', rfl⟩ := exists_append (k := j) (q := q) z'
      have ea : a = a' := funext fun k => by
        have := hz (Fin.castAdd q k) k.isLt
        rwa [Fin.append_left, Fin.append_left] at this
      rw [Fp, Fp, ea]
    have base : baseCube p j q F = face i ε v.1.1 := ContinuousMap.ext fun a => Fp a 0
    have phiF : phi (p := p) (x := x) (k := j) q (cube F : NChains R E (j + q)) =
        phiCube q F := phi_cube q F
    refine Finsupp.ext fun u => ?_
    change pageMap R p x j q (cube F) u = baseSingle R p x j (face i ε v.1.1) _ _
      ((fibreBd R p x q).mkQ (cube (fibCube j q F))) u
    rw [pageMap_apply, phiF, phiCube, baseSingle]
    by_cases hdeg : Degenerate (face i ε v.1.1)
    · rw [dite_eq_right (fun hh => hh.2 (base ▸ hdeg)), dite_eq_right (not_not_intro hdeg),
        Finsupp.zero_apply, map_zero, LinearMap.zero_apply, Finsupp.zero_apply]
    · have nd : ¬Degenerate (baseCube p j q F) := by rwa [base]
      rw [dite_eq_left ⟨good, nd⟩, dite_eq_left hdeg, Finsupp.lsingle_apply,
        Finsupp.single_apply, Finsupp.single_apply]
      by_cases hu : u.1 = ⟨face i ε v.1.1, v.1.2.1.face _ _, hdeg⟩
      · rw [ite_eq_left (show (⟨baseCube p j q F, good.isBased_baseCube, nd⟩ :
            BaseIndex p x j) = u.1 from hu.symm ▸ Subtype.ext base),
          ite_eq_left (show (⟨⟨face i ε v.1.1, v.1.2.1.face _ _, hdeg⟩, v.2.face _ _⟩ :
            FlatIndex p x j) = u from Subtype.ext hu.symm)]
      · rw [ite_eq_right (show ¬(⟨baseCube p j q F, good.isBased_baseCube, nd⟩ :
            BaseIndex p x j) = u.1 from fun e => hu (e.symm.trans (Subtype.ext base))),
          ite_eq_right (show ¬(⟨⟨face i ε v.1.1, v.1.2.1.face _ _, hdeg⟩, v.2.face _ _⟩ :
            FlatIndex p x j) = u from fun e => hu (congrArg Subtype.val e).symm), map_zero]
  have highTerm : ∀ (l : Fin q) (ε : Bool),
      pageMap R p x j q (cube (face (Fin.cast h (Fin.natAdd (j + 1) l)) ε K')) = 0 := by
    intro l ε
    let G : Cube E (j + q) := face (Fin.cast h (Fin.natAdd (j + 1) l)) ε K'
    have not : ¬(Good p x j G ∧ ¬Degenerate (baseCube p j q G)) := by
      rintro ⟨good, -⟩
      refine v.1.2.2 ?_
      have Gp : ∀ z : Fin (j + q) → unitInterval,
          p (G z) = v.1.1 (fun k => z ⟨k, by have := k.isLt; have := l.isLt; omega⟩) := by
        intro z
        change p (face (Fin.cast h (Fin.natAdd (j + 1) l)) ε K' z) = _
        rw [faceval]
        obtain ⟨a, y, e⟩ := exists_append (k := j + 1) (q := q) (fun k =>
          Fin.insertNth (α := fun _ => unitInterval) (Fin.cast h (Fin.natAdd (j + 1) l))
            (endPoint ε) z (Fin.cast h k))
        rw [e, Kp]
        refine congrArg v.1.1 (funext fun k => ?_)
        have ek := congrFun e (Fin.castAdd q k)
        rw [Fin.append_left] at ek
        rw [← ek]
        have c : Fin.cast h (Fin.castAdd q k) =
            (Fin.cast h (Fin.natAdd (j + 1) l)).succAbove
              ⟨k, by have := k.isLt; have := l.isLt; omega⟩ := by
          have lt : (⟨k, by have := k.isLt; have := l.isLt; omega⟩ : Fin (j + q)).castSucc <
              Fin.cast h (Fin.natAdd (j + 1) l) := by
            change (k : ℕ) < j + 1 + (l : ℕ)
            have := k.isLt
            omega
          rw [Fin.succAbove_of_castSucc_lt _ _ lt]
          exact Fin.ext rfl
        rw [c, Fin.insertNth_apply_succAbove]
      refine ⟨face (Fin.last j) false v.1.1, ContinuousMap.ext fun a => ?_⟩
      have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) l.isLt
      let ext : (Fin (j + 1) → unitInterval) → (Fin (j + q) → unitInterval) := fun b k =>
        if hk : (k : ℕ) < j + 1 then b ⟨k, hk⟩ else 0
      have val : ∀ b, p (G (ext b)) = v.1.1 b := by
        intro b
        rw [Gp]
        refine congrArg v.1.1 (funext fun k => ?_)
        simp only [ext, dite_eq_left k.isLt]
      change v.1.1 a = v.1.1 (faceInclusion (Fin.last j) false (Fin.init a))
      rw [← val, ← val]
      refine good.2 _ _ fun k hk => ?_
      have hk' : (k : ℕ) < j + 1 := by omega
      simp only [ext, dite_eq_left hk']
      rw [faceInclusion_apply, Fin.insertNth_last']
      have c : (⟨k, hk'⟩ : Fin (j + 1)) = Fin.castSucc ⟨k, hk⟩ := Fin.ext rfl
      rw [c, Fin.snoc_castSucc]
      rfl
    have phiG : phi (p := p) (x := x) (k := j) q (cube G : NChains R E (j + q)) =
        phiCube q G := phi_cube q G
    refine Finsupp.ext fun u => ?_
    change pageMap R p x j q (cube G) u = 0
    rw [pageMap_apply, phiG, phiCube, dite_eq_right not, Finsupp.zero_apply, map_zero]
  have fib0 : ∀ i : Fin (j + 1),
      fibCube j q (face (Fin.cast h (Fin.castAdd q i)) false K') = w := by
    intro i
    refine ContinuousMap.ext fun y => ?_
    change face (Fin.cast h (Fin.castAdd q i)) false K' (Fin.append 0 y) = w y
    rw [low]
    have z : Fin.insertNth (α := fun _ => unitInterval) i (endPoint false) 0 = 0 := by
      refine funext fun k => ?_
      induction k using Fin.succAboveCases i with
      | x =>
        rw [Fin.insertNth_apply_same]
        rfl
      | p k =>
        rw [Fin.insertNth_apply_succAbove]
        rfl
    rw [z]
    exact Kf y
  have fib1 : ∀ i : Fin (j + 1),
      fibCube j q (face (Fin.cast h (Fin.castAdd q i)) true K') = endCube L v i w hw := by
    intro i
    refine ContinuousMap.ext fun y => ?_
    change face (Fin.cast h (Fin.castAdd q i)) true K' (Fin.append 0 y) =
      K (Fin.append (Pi.single i 1) y)
    rw [low]
    have z : Fin.insertNth (α := fun _ => unitInterval) i (endPoint true) 0 = Pi.single i 1 := by
      refine funext fun k => ?_
      induction k using Fin.succAboveCases i with
      | x =>
        rw [Fin.insertNth_apply_same, Pi.single_eq_same]
        rfl
      | p k =>
        rw [Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne i k)]
        rfl
    rw [z]
  rw [e0, map_sum, Fin.sum_univ_add]
  have zero : ∑ l : Fin q, pageMap R p x j q ((-1 : R) ^ ((Fin.natAdd (j + 1) l : Fin (j + 1 + q)) : ℕ) •
      (cube (face (Fin.cast h (Fin.natAdd (j + 1) l)) false K') -
        cube (face (Fin.cast h (Fin.natAdd (j + 1) l)) true K') : NChains R E (j + q))) = 0 :=
    Finset.sum_eq_zero fun l _ => by
      rw [map_smul, map_sub, highTerm, highTerm, sub_zero, smul_zero]
  rw [zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_sub, lowTerm, lowTerm, fib0, fib1, endChain_cube L v i w hw]
  rfl

theorem pageMap_firstD (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) (j q : ℕ)
    (y : NChains R E (j + 1 + q)) (hf : y ∈ filtChains p x R (j + 1) (j + 1 + q))
    (hs : y ∈ flatChains R p x (j + 1 + q))
    (hd : firstD R j q y ∈ filtChains p x R j (j + q)) :
    pageMap R p x j q (firstD R j q y) =
      baseD R p x (NChains R E q ⧸ fibreBd R p x q) j (pageMap R p x (j + 1) q y) := by
  classical
  have hd' : ∀ q' (h : q = q' + 1),
      boundary R E (j + 1 + q') (recast (by omega) y) ∈ filtChains p x R j (j + 1 + q') := by
    rintro q' rfl
    have g : ∀ (a b : ℕ) (h : b = a) (h' : a + 1 = b + 1) (c : NChains R E (a + 1)),
        boundary R E a c = recast h (boundary R E b (recast h' c)) := by
      intro a b h h' c
      subst h
      rfl
    have e := g (j + 1 + q') (j + (q' + 1)) (by omega) (by omega)
      (recast (by omega : j + 1 + (q' + 1) = j + 1 + q' + 1) y)
    rw [e]
    refine recast_mem_filtChains _ ?_
    exact hd
  have mem := pageMap_mem_FibreH hf hd'
  obtain ⟨y', y'f, y's, ey', -⟩ := exists_surjective_lift hp hpath j q
    (pageMap R p x (j + 1) q y) mem
  obtain ⟨L, -⟩ := exists_lifting_homotopies hp hpath j
  let c := pageMap R p x (j + 1) q y
  have lift : ∀ v, ∃ z ∈ fibreCycles R p x q, (fibreBd R p x q).mkQ z = c v := fun v => mem v
  choose z hz ez using lift
  let w : NChains R E (j + 1 + q) := ∑ v ∈ c.support, psi L q (Finsupp.single v.1 (z v))
  have fiber : ∀ v, z v ∈ fiberChains p x R q := fun v => by
    cases q with
    | zero => exact hz v
    | succ q => exact (hz v).1
  have single_fib : ∀ v : FlatIndex p x (j + 1),
      FiberValued (Finsupp.single v.1 (z v)) := fun v u => by
    classical
    rw [Finsupp.single_apply]
    split_ifs
    · exact fiber v
    · exact Submodule.zero_mem _
  have wf : w ∈ filtChains p x R (j + 1) (j + 1 + q) :=
    Submodule.sum_mem _ fun v _ => psi_mem_filtChains L (single_fib v)
  have ws : w ∈ flatChains R p x (j + 1 + q) :=
    Submodule.sum_mem _ fun v _ => psi_flat (single_fib v) fun u hu =>
      Finsupp.single_eq_of_ne fun e => hu (by rw [e]; exact v.2)
  have pw : pageMap R p x (j + 1) q w = c := by
    refine Eq.trans ?_ (Finsupp.sum_single c)
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finsupp.ext fun u => ?_
    rw [pageMap_apply, phi_psi (single_fib v), Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : v = u
    · rw [ite_eq_left h, ite_eq_left (congrArg Subtype.val h), ez]
    · rw [ite_eq_right h, ite_eq_right (fun e => h (Subtype.ext e)), map_zero]
  have key : ∀ v ∈ c.support, pageMap R p x j q (firstD R j q (psi L q (Finsupp.single v.1 (z v)))) =
      baseD R p x (NChains R E q ⧸ fibreBd R p x q) j (Finsupp.single v (c v)) := by
    intro v _
    have expand : ∀ t ∈ fiberChains p x R q,
        pageMap R p x j q (firstD R j q (psi L q (Finsupp.single v.1 t))) =
          ∑ i : Fin (j + 1), (-1 : R) ^ (i : ℕ) •
            (baseSingle R p x j (face i false v.1.1) (v.1.2.1.face _ _) (v.2.face _ _)
                ((fibreBd R p x q).mkQ t) -
              baseSingle R p x j (face i true v.1.1) (v.1.2.1.face _ _) (v.2.face _ _)
                ((fibreBd R p x q).mkQ (endChain L v i q t))) := by
      intro t ht
      refine fiberChains_induction (M := LinearMap.eqLocus
        (pageMap R p x j q ∘ₗ firstD R j q ∘ₗ psi L q ∘ₗ Finsupp.lsingle v.1)
        (∑ i : Fin (j + 1), (-1 : R) ^ (i : ℕ) •
          (baseSingle R p x j (face i false v.1.1) (v.1.2.1.face _ _) (v.2.face _ _) ∘ₗ
              (fibreBd R p x q).mkQ -
            baseSingle R p x j (face i true v.1.1) (v.1.2.1.face _ _) (v.2.face _ _) ∘ₗ
              (fibreBd R p x q).mkQ ∘ₗ endChain L v i q))) (fun u hu => ?_) ht |>.trans ?_
      · change pageMap R p x j q (firstD R j q (psi L q (Finsupp.single v.1 (cube u)))) = _
        rw [pageMap_firstD_psi_cube j q L v u hu, LinearMap.sum_apply]
        rfl
      · rw [LinearMap.sum_apply]
        rfl
    rw [expand _ (fiber v), baseD_single]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mkQ_endChain L v i (hz v), ez]
  have dw : pageMap R p x j q (firstD R j q w) =
      baseD R p x (NChains R E q ⧸ fibreBd R p x q) j c := by
    change pageMap R p x j q (firstD R j q (∑ v ∈ c.support, _)) = _
    rw [map_sum, map_sum]
    refine (Finset.sum_congr rfl key).trans ?_
    rw [← map_sum]
    exact congrArg _ (Finsupp.sum_single c)
  have diff : pageMap R p x (j + 1) q (y - w) = 0 := by
    rw [map_sub, pw, sub_self]
  have dr : ∀ q' (h : q = q' + 1),
      boundary R E (j + 1 + q') (recast (by omega) (y - w)) ∈ filtChains p x R j (j + 1 + q') := by
    rintro q' rfl
    rw [map_sub, map_sub]
    refine Submodule.sub_mem _ (hd' q' rfl) ?_
    change boundary R E (j + 1 + q') (recast (by omega) (∑ v ∈ c.support, _)) ∈ _
    rw [map_sum, map_sum]
    refine Submodule.sum_mem _ fun v _ => ?_
    have b := boundary_psi (j := j) (q := q') L (single_fib v)
    have z0 : baseBoundary q' (Finsupp.single v.1 (z v)) = 0 := by
      rw [baseBoundary, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        LinearMap.mem_ker.mp (hz v).2, Finsupp.single_zero]
    rw [z0, map_zero, smul_zero, sub_zero] at b
    exact b
  obtain ⟨t, tf, -, tr⟩ := exists_boundary_of_pageMap_eq_zero hp hpath j q (y - w)
    (Submodule.sub_mem _ hf wf) (Submodule.sub_mem _ hs ws) dr diff
  have last : pageMap R p x j q (firstD R j q (y - w)) = 0 := by
    have e : y - w = (y - w - boundary R E (j + 1 + q) t) + boundary R E (j + 1 + q) t :=
      (sub_add_cancel _ _).symm
    rw [e, map_add, firstD_recast_boundary, add_zero]
    exact pageMap_boundary_filtChains tr
  rw [map_sub, map_sub, dw, sub_eq_zero] at last
  exact last

variable (R p x) in
def fibreInclusionPage (k q : ℕ) :
    (FlatIndex p x k →₀ FibreH R p x q) →ₗ[R]
      (FlatIndex p x k →₀ NChains R E q ⧸ fibreBd R p x q) :=
  Finsupp.mapRange.linearMap (FibreH R p x q).subtype

theorem baseD_mapRange {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (k : ℕ) (c : FlatIndex p x (k + 1) →₀ M) :
    baseD R p x N k (Finsupp.mapRange.linearMap f c) =
      Finsupp.mapRange.linearMap f (baseD R p x M k c) := by
  have single : ∀ (w : Cube B k) (hw : IsBased (p x) w) (s : Skeletal (p x) 2 w) (m : M),
      baseSingle R p x k w hw s (f m) =
        Finsupp.mapRange.linearMap f (baseSingle R p x k w hw s m) := by
    intro w hw s m
    classical
    rw [baseSingle, baseSingle]
    split_ifs
    · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · rw [Finsupp.lsingle_apply, Finsupp.lsingle_apply, Finsupp.mapRange.linearMap_apply,
        Finsupp.mapRange_single]
  have h : (baseD R p x N k) ∘ₗ Finsupp.mapRange.linearMap f =
      Finsupp.mapRange.linearMap f ∘ₗ baseD R p x M k := by
    refine Finsupp.lhom_ext fun v m => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, baseD_single, baseD_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_sub, single, single]
  exact LinearMap.congr_fun h c

theorem exists_fibreValued {k q : ℕ}
    (c : FlatIndex p x k →₀ NChains R E q ⧸ fibreBd R p x q) (h : ∀ v, c v ∈ FibreH R p x q) :
    ∃ c' : FlatIndex p x k →₀ FibreH R p x q, fibreInclusionPage R p x k q c' = c := by
  refine ⟨Finsupp.onFinset c.support (fun v => ⟨c v, h v⟩) (fun v hv => ?_), ?_⟩
  · exact Finsupp.mem_support_iff.mpr fun e => hv (Subtype.ext e)
  · exact Finsupp.ext fun v => rfl

theorem fibreInclusionPage_injective (k q : ℕ) :
    Function.Injective (fibreInclusionPage (E := E) R p x k q) :=
  Finsupp.mapRange_injective _ (map_zero _) (Submodule.injective_subtype _)

theorem exists_linear_fibreValued {M : Type*} [AddCommGroup M] [Module R M] {k q : ℕ}
    (f : M →ₗ[R] (FlatIndex p x k →₀ NChains R E q ⧸ fibreBd R p x q))
    (h : ∀ m v, f m v ∈ FibreH R p x q) :
    ∃ g : M →ₗ[R] (FlatIndex p x k →₀ FibreH R p x q),
      ∀ m, fibreInclusionPage R p x k q (g m) = f m := by
  choose g hg using fun m => exists_fibreValued (f m) (h m)
  refine ⟨{ toFun := g, map_add' := fun a b => ?_, map_smul' := fun r a => ?_ }, hg⟩
  · refine fibreInclusionPage_injective k q ?_
    rw [map_add, hg, hg, hg, map_add]
  · refine fibreInclusionPage_injective k q ?_
    rw [RingHom.id_apply, map_smul, hg, hg, map_smul]

theorem pageFG_zero [IsNoetherianRing R] (n : ℕ) (h : (FibreH R p x n).FG) :
    (fibrationFiltered R p x).PageFG 0 n := by
  let D := (fibrationFiltered R p x).denominator 0 n
  have fibflat : fiberChains p x R n ≤ flatChains R p x n := by
    refine fiberChains_induction fun w hw => cube_mem_flatChains hw.1 fun z _ => hw.2 z
  have cyc : fibreCycles R p x n ≤ fiberChains p x R n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact inf_le_left
  let g : fibreCycles R p x n →ₗ[R] (fibrationFiltered R p x).C n ⧸ D :=
    D.mkQ ∘ₗ Submodule.inclusion (cyc.trans fibflat)
  let f : fibreCycles R p x n →ₗ[R] NChains R E n ⧸ fibreBd R p x n :=
    (fibreBd R p x n).mkQ ∘ₗ (fibreCycles R p x n).subtype
  refine fg_of_fg_ker_range (R := R) g f (E := FibreH R p x n) (B := ⊥) h ?_ Submodule.fg_bot
    bot_le ?_ fun c hc => ?_
  · rintro _ ⟨c, rfl⟩
    exact ⟨c.1, c.2, rfl⟩
  · apply le_antisymm
    · rintro _ ⟨c, hc, rfl⟩
      have c1 : c.1 ∈ filtChains p x R 0 n := hc.1.1
      have fib : c.1 ∈ fiberChains p x R n := filtChains_zero_le_fiberChains n c1
      have mem : c.1 ∈ fibreCycles R p x n := by
        cases n with
        | zero => exact fib
        | succ n =>
          refine ⟨fib, ?_⟩
          have z : (fibrationFiltered R p x).dd (n + 1) c ∈
              (fibrationFiltered R p x).G (0 + 1 - 2) n := hc.2
          rw [show 0 + 1 - 2 = 0 from rfl, (fibrationFiltered R p x).zero,
            Submodule.mem_bot] at z
          exact LinearMap.mem_ker.mpr (congrArg Subtype.val z)
      exact ⟨⟨c.1, mem⟩, rfl⟩
    · rintro _ ⟨c, rfl⟩
      refine ⟨Submodule.inclusion (cyc.trans fibflat) c, ⟨⟨?_, (fibflat (cyc c.2))⟩, ?_⟩, rfl⟩
      · exact cube_mem_filt_of_fiber (cyc c.2)
      · change (fibrationFiltered R p x).dd n _ ∈ (fibrationFiltered R p x).G (0 + 1 - 2) (n - 1)
        rw [show 0 + 1 - 2 = 0 from rfl, (fibrationFiltered R p x).zero, Submodule.mem_bot]
        cases n with
        | zero => rfl
        | succ n => exact Subtype.ext (LinearMap.mem_ker.mp c.2.2)
  · change D.mkQ _ ∈ (⊥ : Submodule R _)
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (fibreBd R p x n).mkQ c.1 = 0 at hc
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
    obtain ⟨a, ha, e⟩ := hc
    have af : a ∈ flatChains R p x (n + 1) := by
      refine fiberChains_induction (M := flatChains R p x (n + 1))
        (fun w hw => cube_mem_flatChains hw.1 fun z _ => hw.2 z) ha
    refine Submodule.mem_sup_right ⟨⟨a, af⟩, ⟨⟨cube_mem_filt_of_fiber ha |>
      filtChains_succ_le 0 (n + 1), af⟩, ?_⟩, Subtype.ext e⟩
    refine ⟨?_, ?_⟩
    · change boundary R E n a ∈ filtChains p x R 0 n
      rw [e]
      exact cube_mem_filt_of_fiber (cyc c.2)
    · change boundary R E n a ∈ flatChains R p x n
      rw [e]
      exact fibflat (cyc c.2)

theorem pageFG_succ [IsNoetherianRing R] (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) (j q : ℕ)
    (h : BaseFG R p x (FibreH R p x q) (j + 1)) :
    (fibrationFiltered R p x).PageFG (j + 1) (j + q + 1) := by
  classical
  let K := fibrationFiltered R p x
  let D := K.denominator (j + 1) (j + q + 1)
  let S := K.cyclesAt 2 (j + 1) (j + q + 1)
  have e : j + q + 1 = j + 1 + q := (Nat.succ_add j q).symm
  have inv : ∀ (a b : ℕ) (h1 : a = b) (h2 : b = a) (y : NChains R E a),
      recast h2 (recast h1 y) = y := by
    intro a b h1 h2 y
    subst h1
    rfl
  have back : ∀ y : NChains R E (j + 1 + q), recast e (recast e.symm y) = y :=
    fun y => inv _ _ _ _ y
  have back' : ∀ y : NChains R E (j + q + 1), recast e.symm (recast e y) = y :=
    fun y => inv _ _ _ _ y
  let val : S →ₗ[R] NChains R E (j + 1 + q) :=
    (recast e).toLinearMap ∘ₗ (flatChains R p x (j + q + 1)).subtype ∘ₗ S.subtype
  have vf : ∀ c : S, val c ∈ filtChains p x R (j + 1) (j + 1 + q) := fun c =>
    recast_mem_filtChains e c.2.1.1
  have vs : ∀ c : S, val c ∈ flatChains R p x (j + 1 + q) := fun c =>
    recast_mem_flatChains e c.1.2
  have fd : ∀ c : S, firstD R j q (val c) = boundary R E (j + q) c.1.1 := fun c => by
    change boundary R E (j + q) (recast e.symm (recast e c.1.1)) = _
    rw [back']
  have dstage : ∀ c : S, boundary R E (j + q) c.1.1 ∈ stage R p x j (j + q) := fun c => by
    have h2 : K.dd (j + q + 1) c.1 ∈ K.G (j + 1 + 1 - 2) (j + q) := c.2.2
    rw [show j + 1 + 1 - 2 = j by omega] at h2
    exact h2
  have dfilt : ∀ c : S, boundary R E (j + q) c.1.1 ∈ filtChains p x R j (j + q) := by
    intro c
    have h2 := dstage c
    cases j with
    | zero =>
      change _ ∈ (⊥ : Submodule R _) at h2
      rw [(Submodule.mem_bot R).mp h2]
      exact Submodule.zero_mem _
    | succ i => exact filtChains_succ_le i _ h2.1
  have dzero : ∀ c : S, pageMap R p x j q (boundary R E (j + q) c.1.1) = 0 := by
    intro c
    have h2 := dstage c
    cases j with
    | zero =>
      change _ ∈ (⊥ : Submodule R _) at h2
      rw [(Submodule.mem_bot R).mp h2, map_zero]
    | succ i => exact pageMap_eq_zero_of_filtChains h2.1
  have d' : ∀ c : S, ∀ q' (h : q = q' + 1),
      boundary R E (j + 1 + q') (recast (by omega) (val c)) ∈ filtChains p x R j (j + 1 + q') := by
    rintro c q' rfl
    have g : ∀ (a b : ℕ) (h : b = a) (h' : a + 1 = b + 1) (c : NChains R E (a + 1)),
        boundary R E a c = recast h (boundary R E b (recast h' c)) := by
      intro a b h h' c
      subst h
      rfl
    have eq := g (j + 1 + q') (j + (q' + 1)) (by omega) (by omega)
      (recast (by omega : j + 1 + (q' + 1) = j + 1 + q' + 1) (val c))
    rw [eq]
    refine recast_mem_filtChains _ ?_
    have t : ∀ (a b d : ℕ) (h1 : a = b) (h2 : b = d) (z : NChains R E a),
        recast h2 (recast h1 z) = recast (h1.trans h2) z := by
      intro a b d h1 h2 z
      subst h1 h2
      rfl
    have v : recast (by omega : j + 1 + q' + 1 = j + (q' + 1) + 1)
        (recast (by omega : j + 1 + (q' + 1) = j + 1 + q' + 1) (val c)) = c.1.1 := by
      rw [t]
      exact back' c.1.1
    rw [v]
    exact dfilt c
  have vals : ∀ (c : S) v, pageMap R p x (j + 1) q (val c) v ∈ FibreH R p x q := fun c v =>
    pageMap_mem_FibreH (vf c) (d' c) v
  obtain ⟨Φ, hΦ⟩ := exists_linear_fibreValued (pageMap R p x (j + 1) q ∘ₗ val) vals
  have d1 : ∀ c : S, baseD R p x (NChains R E q ⧸ fibreBd R p x q) j
      (pageMap R p x (j + 1) q (val c)) = 0 := fun c => by
    rw [← pageMap_firstD hp hpath j q (val c) (vf c) (vs c) (by rw [fd]; exact dfilt c), fd]
    exact dzero c
  have cyc : ∀ c : S, baseD R p x (FibreH R p x q) j (Φ c) = 0 := fun c => by
    refine fibreInclusionPage_injective (E := E) j q ?_
    rw [map_zero]
    change Finsupp.mapRange.linearMap (FibreH R p x q).subtype
      (baseD R p x (FibreH R p x q) j (Φ c)) = 0
    rw [← baseD_mapRange]
    change baseD R p x _ j (fibreInclusionPage R p x (j + 1) q (Φ c)) = 0
    rw [hΦ]
    exact d1 c
  let B := LinearMap.range (baseD R p x (FibreH R p x q) (j + 1))
  change (S.map D.mkQ).FG
  let g : S →ₗ[R] K.C (j + q + 1) ⧸ D := D.mkQ ∘ₗ S.subtype
  let f := B.mkQ ∘ₗ Φ
  refine fg_of_fg_ker_range g f (B := ⊥) h ?_ Submodule.fg_bot bot_le
    (by rw [LinearMap.range_comp, Submodule.range_subtype]) fun c hc => ?_
  · rintro _ ⟨c, rfl⟩
    exact ⟨Φ c, LinearMap.mem_ker.mpr (cyc c), rfl⟩
  rw [Submodule.mem_bot]
  change D.mkQ c.1 = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change B.mkQ (Φ c) = 0 at hc
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
  obtain ⟨ξ, hξ⟩ := hc
  obtain ⟨y, yf, ys, ey, yd⟩ := exists_surjective_lift (R := R) hp hpath (j + 1) q
    (fibreInclusionPage R p x (j + 1 + 1) q ξ) fun v => (ξ v).2
  have e2 : j + 1 + 1 + q = j + q + 1 + 1 := by omega
  have e3 : j + 1 + q + 1 = j + q + 1 + 1 := by omega
  let y' : NChains R E (j + q + 1 + 1) := recast e2 y
  have g2 : ∀ (a : ℕ) (h1 : a = j + 1 + q) (h2 : j + 1 + 1 + q = a + 1),
      recast h1 (boundary R E a (recast h2 y)) = firstD R (j + 1) q y := by
    intro a h1 h2
    subst h1
    rfl
  have t : ∀ (a b d : ℕ) (h1 : a = b) (h2 : b = d) (z : NChains R E a),
      recast h2 (recast h1 z) = recast (h1.trans h2) z := by
    intro a b d h1 h2 z
    subst h1 h2
    rfl
  have dy' : recast e (boundary R E (j + q + 1) y') = firstD R (j + 1) q y :=
    g2 (j + q + 1) e e2
  have dyf : firstD R (j + 1) q y ∈ filtChains p x R (j + 1) (j + 1 + q) := by
    cases q with
    | zero =>
      refine basedChains_le_filtChains _ (boundary_mem_basedChains ?_)
      exact recast_mem_basedChains (Nat.succ_add (j + 1) 0) (filtChains_le_basedChains _ _ yf)
    | succ q =>
      have g : ∀ (a b : ℕ) (h : a = b) (h' : b + 1 = a + 1) (c : NChains R E (b + 1)),
          boundary R E b c = recast h (boundary R E a (recast h' c)) := by
        intro a b h h' c
        subst h
        rfl
      have eq := g (j + 1 + 1 + q) (j + 1 + (q + 1)) (by omega) (by omega)
        (recast (Nat.succ_add (j + 1) (q + 1)) y)
      change boundary R E (j + 1 + (q + 1)) (recast (Nat.succ_add (j + 1) (q + 1)) y) ∈ _
      rw [eq, t]
      exact recast_mem_filtChains _ (yd q rfl)
  have dys : firstD R (j + 1) q y ∈ flatChains R p x (j + 1 + q) :=
    boundary_flatChains (recast_mem_flatChains _ ys)
  have lift : pageMap R p x (j + 1) q (firstD R (j + 1) q y) = pageMap R p x (j + 1) q (val c) := by
    rw [pageMap_firstD hp hpath (j + 1) q y yf ys dyf, ey]
    change baseD R p x _ (j + 1) (Finsupp.mapRange.linearMap (FibreH R p x q).subtype ξ) = _
    rw [baseD_mapRange, hξ]
    exact hΦ c
  let z := val c - firstD R (j + 1) q y
  have zf : z ∈ filtChains p x R (j + 1) (j + 1 + q) := Submodule.sub_mem _ (vf c) dyf
  have zs : z ∈ flatChains R p x (j + 1 + q) := Submodule.sub_mem _ (vs c) dys
  have z0 : pageMap R p x (j + 1) q z = 0 := by rw [map_sub, lift, sub_self]
  have zd : ∀ q' (h : q = q' + 1),
      boundary R E (j + 1 + q') (recast (by omega) z) ∈ filtChains p x R j (j + 1 + q') := by
    rintro q' rfl
    rw [map_sub, map_sub]
    refine Submodule.sub_mem _ (d' c q' rfl) ?_
    have dd : boundary R E (j + 1 + q') (recast (by omega : j + 1 + (q' + 1) = j + 1 + q' + 1)
        (firstD R (j + 1) (q' + 1) y)) = 0 := by
      have g : ∀ (a b : ℕ) (h : a = b + 1) (w : NChains R E (a + 1)),
          boundary R E b (recast h (boundary R E a w)) = 0 := by
        intro a b h w
        subst h
        exact LinearMap.congr_fun (boundary_boundary b) w
      exact g (j + 1 + (q' + 1)) (j + 1 + q') (by omega) _
    rw [dd]
    exact Submodule.zero_mem _
  obtain ⟨u, uf, us, ur⟩ := exists_boundary_of_pageMap_eq_zero hp hpath j q z zf zs zd z0
  let u' : NChains R E (j + q + 1 + 1) := recast e3 u
  have du' : recast e (boundary R E (j + q + 1) u') = boundary R E (j + 1 + q) u := by
    have g : ∀ (a b : ℕ) (h : a = b) (h1 : b = a) (w : NChains R E (a + 1)),
        recast h1 (boundary R E b (recast (congrArg (· + 1) h) w)) = boundary R E a w := by
      intro a b h h1 w
      subst h
      rfl
    exact g (j + 1 + q) (j + q + 1) e.symm e u
  let Y : K.C (j + q + 1 + 1) := ⟨y' + u', Submodule.add_mem _ (recast_mem_flatChains _ ys)
    (recast_mem_flatChains _ us)⟩
  have dY : recast e (boundary R E (j + q + 1) Y.1) =
      firstD R (j + 1) q y + boundary R E (j + 1 + q) u := by
    change recast e (boundary R E (j + q + 1) (y' + u')) = _
    rw [map_add, map_add, dy', du']
  have dYf : recast e (boundary R E (j + q + 1) Y.1) ∈ filtChains p x R (j + 1) (j + 1 + q) := by
    rw [dY]
    refine Submodule.add_mem _ dyf ?_
    have h : boundary R E (j + 1 + q) u = z - (z - boundary R E (j + 1 + q) u) :=
      (sub_sub_cancel _ _).symm
    rw [h]
    exact Submodule.sub_mem _ zf (filtChains_succ_le j _ ur)
  have mem : Y ∈ K.cyclesAt 1 (j + 1 + 1) (j + q + 1 + 1) := by
    refine ⟨⟨?_, Y.2⟩, ?_⟩
    · exact Submodule.add_mem _ (recast_mem_filtChains _ yf)
        (recast_mem_filtChains _ (filtChains_succ_le (j + 1) _ uf))
    · change K.dd (j + q + 1 + 1) Y ∈ K.G (j + 1 + 1 + 1 - 1) (j + q + 1)
      rw [show j + 1 + 1 + 1 - 1 = j + 1 + 1 by omega]
      refine ⟨?_, boundary_flatChains Y.2⟩
      have h := recast_mem_filtChains (p := p) (x := x) e.symm dYf
      rwa [back'] at h
  have split : c.1 = ⟨recast e.symm (z - boundary R E (j + 1 + q) u),
      recast_mem_flatChains _ (Submodule.sub_mem _ zs
        (boundary_flatChains us))⟩ + K.d (j + q + 1) Y := by
    refine Subtype.ext ?_
    change c.1.1 = recast e.symm (z - boundary R E (j + 1 + q) u) +
      boundary R E (j + q + 1) Y.1
    have h : boundary R E (j + q + 1) Y.1 =
        recast e.symm (firstD R (j + 1) q y + boundary R E (j + 1 + q) u) := by
      rw [← dY, back']
    rw [h, ← map_add]
    have s : z - boundary R E (j + 1 + q) u +
        (firstD R (j + 1) q y + boundary R E (j + 1 + q) u) = val c := by
      change val c - firstD R (j + 1) q y - _ + _ = _
      abel
    rw [s]
    exact (back' c.1.1).symm
  rw [split]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_)
    (Submodule.mem_sup_right ⟨Y, mem, rfl⟩)
  exact ⟨recast_mem_filtChains _ ur, recast_mem_flatChains _ (Submodule.sub_mem _ zs
    (boundary_flatChains us))⟩

theorem baseFG_of_pageFG [IsNoetherianRing R] (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) (j : ℕ)
    (h : (fibrationFiltered R p x).PageFG (j + 1) (j + 1)) :
    BaseFG R p x (FibreH R p x 0) (j + 1) := by
  classical
  let K := fibrationFiltered R p x
  let D := K.denominator (j + 1) (j + 1)
  let S := K.cyclesAt 2 (j + 1) (j + 1)
  let val : S →ₗ[R] NChains R E (j + 1 + 0) :=
    (flatChains R p x (j + 1)).subtype ∘ₗ S.subtype
  have vf : ∀ c : S, val c ∈ filtChains p x R (j + 1) (j + 1 + 0) := fun c => c.2.1.1
  have vs : ∀ c : S, val c ∈ flatChains R p x (j + 1 + 0) := fun c => c.1.2
  have dstage : ∀ c : S, boundary R E j c.1.1 ∈ stage R p x j j := fun c => by
    have h2 : K.dd (j + 1) c.1 ∈ K.G (j + 1 + 1 - 2) j := c.2.2
    rw [show j + 1 + 1 - 2 = j by omega] at h2
    exact h2
  have dfilt : ∀ c : S, boundary R E j c.1.1 ∈ filtChains p x R j j := by
    intro c
    have h2 := dstage c
    cases j with
    | zero =>
      change _ ∈ (⊥ : Submodule R _) at h2
      rw [(Submodule.mem_bot R).mp h2]
      exact Submodule.zero_mem _
    | succ i => exact filtChains_succ_le i _ h2.1
  have vals : ∀ (c : S) v, pageMap R p x (j + 1) 0 (val c) v ∈ FibreH R p x 0 := fun c v =>
    pageMap_mem_FibreH (vf c) (fun q' h => absurd h (by omega)) v
  obtain ⟨Φ, hΦ⟩ := exists_linear_fibreValued (pageMap R p x (j + 1) 0 ∘ₗ val) vals
  have cyc : ∀ c : S, baseD R p x (FibreH R p x 0) j (Φ c) = 0 := fun c => by
    refine fibreInclusionPage_injective (E := E) j 0 ?_
    rw [map_zero]
    change Finsupp.mapRange.linearMap (FibreH R p x 0).subtype
      (baseD R p x (FibreH R p x 0) j (Φ c)) = 0
    rw [← baseD_mapRange]
    change baseD R p x _ j (fibreInclusionPage R p x (j + 1) 0 (Φ c)) = 0
    rw [hΦ]
    refine (pageMap_firstD hp hpath j 0 (val c) (vf c) (vs c) (dfilt c)).symm.trans ?_
    change pageMap R p x j 0 (boundary R E j c.1.1) = 0
    have h2 := dstage c
    cases j with
    | zero =>
      change _ ∈ (⊥ : Submodule R _) at h2
      rw [(Submodule.mem_bot R).mp h2, map_zero]
    | succ i => exact pageMap_eq_zero_of_filtChains h2.1
  let B := LinearMap.range (baseD R p x (FibreH R p x 0) (j + 1))
  change ((LinearMap.ker (baseD R p x (FibreH R p x 0) j)).map B.mkQ).FG
  let g := B.mkQ ∘ₗ Φ
  let f : S →ₗ[R] K.C (j + 1) ⧸ D := D.mkQ ∘ₗ S.subtype
  have dval : ∀ c : S, c.1 ∈ D → g c = 0 := by
    intro c hc
    obtain ⟨r, hr, t, ht, e⟩ := Submodule.mem_sup.mp hc
    obtain ⟨y, hy, rfl⟩ := ht
    have yf : y.1 ∈ filtChains p x R (j + 1 + 1) (j + 1 + 1 + 0) := hy.1.1
    have dy : boundary R E (j + 1) y.1 ∈ filtChains p x R (j + 1) (j + 1) := by
      have h2 : K.dd (j + 1 + 1) y ∈ K.G (j + 1 + 1 + 1 - 1) (j + 1) := hy.2
      rw [show j + 1 + 1 + 1 - 1 = j + 1 + 1 by omega] at h2
      exact h2.1
    have r0 : pageMap R p x (j + 1) 0 r.1 = 0 := pageMap_eq_zero_of_filtChains hr.1
    have d1 := pageMap_firstD (R := R) hp hpath (j + 1) 0 y.1 yf y.2 dy
    have vy : ∀ v, pageMap R p x (j + 1 + 1) 0 y.1 v ∈ FibreH R p x 0 := fun v =>
      pageMap_mem_FibreH (j := j + 1) yf (fun q' h => absurd h (by omega)) v
    obtain ⟨ξ, hξ⟩ := exists_fibreValued _ vy
    change B.mkQ (Φ c) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨ξ, fibreInclusionPage_injective (E := E) (j + 1) 0 ?_⟩
    rw [hΦ]
    change Finsupp.mapRange.linearMap (FibreH R p x 0).subtype
      (baseD R p x (FibreH R p x 0) (j + 1) ξ) = pageMap R p x (j + 1) 0 (val c)
    rw [← baseD_mapRange]
    change baseD R p x _ (j + 1) (fibreInclusionPage R p x (j + 1 + 1) 0 ξ) = _
    rw [hξ, ← d1]
    have ev : val c = r.1 + firstD R (j + 1) 0 y.1 := (congrArg Subtype.val e).symm
    rw [ev, map_add, r0, zero_add]
  refine fg_of_fg_ker_range g f (B := ⊥) h ?_ Submodule.fg_bot bot_le ?_ fun c hc => ?_
  · rintro _ ⟨c, rfl⟩
    exact ⟨c.1, c.2, rfl⟩
  · apply le_antisymm
    · rintro _ ⟨ξ, hξ, rfl⟩
      obtain ⟨y, yf, ys, ey, -⟩ := exists_surjective_lift (R := R) hp hpath j 0
        (fibreInclusionPage R p x (j + 1) 0 ξ) fun v => (ξ v).2
      have dyf : boundary R E j y ∈ filtChains p x R j j :=
        basedChains_le_filtChains _ (boundary_mem_basedChains
          (filtChains_le_basedChains _ _ yf))
      have d0 : pageMap R p x j 0 (boundary R E j y) = 0 := by
        refine (pageMap_firstD hp hpath j 0 y yf ys dyf).trans ?_
        rw [ey]
        change baseD R p x _ j (Finsupp.mapRange.linearMap (FibreH R p x 0).subtype ξ) = 0
        rw [baseD_mapRange, LinearMap.mem_ker.mp hξ, map_zero]
      have fix : ∃ t ∈ filtChains p x R j (j + 1), t ∈ flatChains R p x (j + 1) ∧
          boundary R E j (y - t) ∈ stage R p x j j := by
        cases j with
        | zero =>
          have fib : boundary R E 0 y ∈ fiberChains p x R 0 :=
            filtChains_zero_le_fiberChains _ dyf
          obtain ⟨v, hv⟩ := pageMap_zero_fiber fib
          have d0' : pageMap R p x 0 0 (boundary R E 0 y) =
              Finsupp.single v ((fibreBd R p x 0).mkQ (boundary R E 0 y)) := hv
          rw [d0', Finsupp.single_eq_zero, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero] at d0
          obtain ⟨s, hs, es⟩ := d0
          have sf : s ∈ filtChains p x R 0 (0 + 1) := cube_mem_filt_of_fiber hs
          have ss : s ∈ flatChains R p x (0 + 1) := fiberChains_induction
            (M := flatChains R p x (0 + 1))
            (fun w hw => cube_mem_flatChains hw.1 fun z _ => hw.2 z) hs
          refine ⟨s, sf, ss, ?_⟩
          rw [map_sub, es, sub_self]
          exact Submodule.zero_mem _
        | succ i =>
          have dd : boundary R E i (boundary R E (i + 1) y) = 0 :=
            LinearMap.congr_fun (boundary_boundary i) y
          obtain ⟨t, tf, ts, tr⟩ := exists_boundary_of_pageMap_eq_zero hp hpath i 0
            (boundary R E (i + 1) y) dyf (boundary_flatChains ys)
            (fun q' h => absurd h (by omega)) d0
          refine ⟨t, tf, ts, ?_⟩
          rw [map_sub]
          refine ⟨tr, Submodule.sub_mem _ (boundary_flatChains ys) (boundary_flatChains ts)⟩
      obtain ⟨t, tf, ts, td⟩ := fix
      let c : K.C (j + 1) := ⟨y - t, Submodule.sub_mem _ ys ts⟩
      have mem : c ∈ S := by
        refine ⟨⟨Submodule.sub_mem _ yf (filtChains_succ_le j _ tf), c.2⟩, ?_⟩
        change K.dd (j + 1) c ∈ K.G (j + 1 + 1 - 2) j
        rw [show j + 1 + 1 - 2 = j by omega]
        exact td
      refine ⟨⟨c, mem⟩, ?_⟩
      have t0 : pageMap R p x (j + 1) 0 t = 0 := pageMap_eq_zero_of_filtChains tf
      have eΦ : Φ ⟨c, mem⟩ = ξ := by
        refine fibreInclusionPage_injective (E := E) (j + 1) 0 ?_
        rw [hΦ]
        change pageMap R p x (j + 1) 0 (y - t) = _
        rw [map_sub, ey, t0, sub_zero]
      change B.mkQ (Φ ⟨c, mem⟩) = B.mkQ ξ
      rw [eΦ]
    · rintro _ ⟨c, rfl⟩
      exact ⟨Φ c, LinearMap.mem_ker.mpr (cyc c), rfl⟩
  · rw [Submodule.mem_bot]
    refine dval c ?_
    change D.mkQ c.1 = 0 at hc
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc

end Novikov.Serre
