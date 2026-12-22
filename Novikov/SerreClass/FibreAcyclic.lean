module

public import Novikov.SerreClass.SerreHomotopy
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace Novikov.Serre

variable {R : Type} [CommRing R]

universe u v

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
variable (p : C(E, B)) (x : E)

def filtChains (R : Type) [CommRing R] (k n : ℕ) : Submodule R (NChains R E n) :=
  Submodule.span R (cube '' {u : Cube E n | Good p x k u})

def fiberChains (R : Type) [CommRing R] (n : ℕ) : Submodule R (NChains R E n) :=
  Submodule.span R (cube '' {w : Cube E n | IsFib p x w})

abbrev BaseIndex (k : ℕ) := {v : Cube B k // IsBased (p x) v ∧ ¬Degenerate v}

variable {p x}

theorem cube_mem_filtChains {k n : ℕ} {u : Cube E n} (h : Good p x k u) :
    cube u ∈ filtChains p x R k n :=
  Submodule.subset_span ⟨u, h, rfl⟩

theorem cube_mem_fiberChains {n : ℕ} {w : Cube E n} (h : IsFib p x w) :
    cube w ∈ fiberChains p x R n :=
  Submodule.subset_span ⟨w, h, rfl⟩

theorem filtChains_induction {k n : ℕ} {M : Submodule R (NChains R E n)}
    (h : ∀ u : Cube E n, Good p x k u → cube u ∈ M) : filtChains p x R k n ≤ M :=
  Submodule.span_le.mpr fun _ ⟨u, hu, e⟩ => e ▸ h u hu

theorem fiberChains_induction {n : ℕ} {M : Submodule R (NChains R E n)}
    (h : ∀ w : Cube E n, IsFib p x w → cube w ∈ M) : fiberChains p x R n ≤ M :=
  Submodule.span_le.mpr fun _ ⟨w, hw, e⟩ => e ▸ h w hw

theorem Filt.degenerate_comp {k n : ℕ} {u : Cube E n} (h : Filt p k u) (hk : k < n) :
    Degenerate (p.comp u) := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨face (Fin.last n) false (p.comp u), ContinuousMap.ext fun z => ?_⟩
    refine h _ _ fun j hj => ?_
    change z j = faceInclusion (Fin.last n) false (Fin.init z) j
    rw [faceInclusion_apply, Fin.insertNth_last']
    have : j = (⟨j, by omega⟩ : Fin n).castSucc := Fin.ext rfl
    rw [this, Fin.snoc_castSucc]
    rfl

theorem pushChains_filtChains {k n : ℕ} (hk : k < n) {c : NChains R E n}
    (h : c ∈ filtChains p x R k n) : pushChains p n c = 0 := by
  refine filtChains_induction (M := LinearMap.ker (pushChains p n)) (fun u hu => ?_) h
  rw [LinearMap.mem_ker, pushChains_cube]
  exact cube_degenerate (hu.2.degenerate_comp hk)

theorem filtChains_le_basedChains (k n : ℕ) : filtChains p x R k n ≤ basedChains R x n :=
  filtChains_induction fun _ hu => cube_mem_basedChains hu.1

theorem basedChains_le_filtChains (n : ℕ) : basedChains R x n ≤ filtChains p x R n n :=
  basedChains_induction fun u hu => cube_mem_filtChains
    ⟨hu, fun _ _ h => congrArg (fun w => p (u w)) (funext fun j => h j j.isLt)⟩

theorem filtChains_zero_le_fiberChains (n : ℕ) : filtChains p x R 0 n ≤ fiberChains p x R n :=
  filtChains_induction fun u hu => by
    refine cube_mem_fiberChains ⟨hu.1, fun y => ?_⟩
    rw [hu.2 y (vertexPoint fun _ => false) fun j hj => absurd hj (Nat.not_lt_zero _)]
    exact congrArg p (hu.1 _)

theorem pushChains_fiberChains {n : ℕ} {c : NChains R E (n + 1)} (h : c ∈ fiberChains p x R (n + 1)) :
    pushChains p (n + 1) c = 0 := by
  refine fiberChains_induction (M := LinearMap.ker (pushChains p (n + 1))) (fun w hw => ?_) h
  rw [LinearMap.mem_ker, pushChains_cube]
  refine cube_degenerate ⟨ContinuousMap.const _ (p x), ContinuousMap.ext fun y => hw.2 y⟩

variable {k : ℕ}

open Classical in
def phiCube (q : ℕ) (u : Cube E (k + q)) : BaseIndex p x k →₀ NChains R E q :=
  if h : Good p x k u ∧ ¬Degenerate (baseCube p k q u) then
    Finsupp.single ⟨baseCube p k q u, h.1.isBased_baseCube, h.2⟩ (cube (fibCube k q u))
  else 0

theorem phiCube_degenerate (q : ℕ) (u : Cube E (k + q)) (hu : Degenerate u) :
    (phiCube (p := p) (x := x) q u : BaseIndex p x k →₀ NChains R E q) = 0 := by
  unfold phiCube
  split_ifs with h
  swap
  · rfl
  cases q with
  | zero =>
    cases k with
    | zero => exact hu.elim
    | succ j =>
    obtain ⟨u', e⟩ := hu
    refine absurd ?_ h.2
    refine ⟨face (Fin.last j) false (baseCube p (j + 1) 0 u), ContinuousMap.ext fun a => ?_⟩
    have key : ∀ b : Fin (j + 1) → unitInterval,
        baseCube p (j + 1) 0 u b = p (u' (Fin.init b)) := by
      intro b
      change p (u (Fin.append b 0)) = p (u' (Fin.init b))
      have : Fin.append b (0 : Fin 0 → unitInterval) = b :=
        funext fun i => append_apply_of_lt b 0 i i.isLt
      rw [this, e]
      rfl
    change baseCube p (j + 1) 0 u a =
      baseCube p (j + 1) 0 u (faceInclusion (Fin.last j) false (Fin.init a))
    rw [key, key]
    refine congrArg (fun z => p (u' z)) ?_
    rw [faceInclusion_apply, Fin.insertNth_last', Fin.init_snoc]
  | succ q =>
    obtain ⟨u', e⟩ := hu
    have : fibCube k (q + 1) u = degen (fibCube k q u') := by
      rw [e]
      exact fibCube_degen u'
    rw [this, cube_degen, Finsupp.single_zero]

def phi (q : ℕ) : NChains R E (k + q) →ₗ[R] (BaseIndex p x k →₀ NChains R E q) :=
  NChains.lift (phiCube q) (phiCube_degenerate q)

theorem phi_cube (q : ℕ) (u : Cube E (k + q)) :
    phi (R := R) (p := p) (x := x) q (cube u) = phiCube q u :=
  NChains.lift_cube _ _ u

theorem Filt.degenerate_baseCube {j q : ℕ} {u : Cube E (j + 1 + q)} (h : Filt p j u) :
    Degenerate (baseCube p (j + 1) q u) := by
  refine ⟨face (Fin.last j) false (baseCube p (j + 1) q u), ContinuousMap.ext fun a => ?_⟩
  refine h _ _ fun m hm => ?_
  have hm' : (m : ℕ) < j + 1 := by omega
  rw [append_apply_of_lt _ _ _ hm', append_apply_of_lt _ _ _ hm']
  change a ⟨m, hm'⟩ = faceInclusion (Fin.last j) false (Fin.init a) ⟨m, hm'⟩
  rw [faceInclusion_apply, Fin.insertNth_last']
  have : (⟨m, hm'⟩ : Fin (j + 1)) = (⟨m, hm⟩ : Fin j).castSucc := Fin.ext rfl
  rw [this, Fin.snoc_castSucc]
  rfl

theorem phi_filtChains_pred {j q : ℕ} {c : NChains R E (j + 1 + q)}
    (h : c ∈ filtChains p x R j (j + 1 + q)) :
    phi (p := p) (x := x) (k := j + 1) q c = 0 := by
  refine filtChains_induction (M := LinearMap.ker (phi (p := p) (x := x) (k := j + 1) q))
    (fun u hu => ?_) h
  rw [LinearMap.mem_ker, phi_cube, phiCube, dite_eq_right]
  exact fun h => h.2 hu.2.degenerate_baseCube

theorem boundary_cube_split {q : ℕ} (u : Cube E (k + q + 1)) :
    boundary R E (k + q) (cube u) =
      (∑ i : Fin k, (-1 : R) ^ (i : ℕ) •
        (cube (face (n := k + q) (Fin.castAdd (q + 1) i) false u) -
          cube (face (n := k + q) (Fin.castAdd (q + 1) i) true u))) +
      ∑ j : Fin (q + 1), (-1 : R) ^ (k + (j : ℕ)) •
        (cube (face (n := k + q) (Fin.natAdd k j) false u) -
          cube (face (n := k + q) (Fin.natAdd k j) true u)) := by
  rw [boundary_cube, cubeBoundary_eq_sum]
  exact Fin.sum_univ_add (a := k) (b := q + 1) fun i : Fin (k + (q + 1)) =>
    (-1 : R) ^ (i : ℕ) • (cube (face (n := k + q) i false u) - cube (face (n := k + q) i true u))

theorem low_faces_mem {j q : ℕ} {u : Cube E (j + 1 + q + 1)} (h : Good p x (j + 1) u) :
    (∑ i : Fin (j + 1), (-1 : R) ^ (i : ℕ) •
        (cube (face (n := j + 1 + q) (Fin.castAdd (q + 1) i) false u) -
          cube (face (n := j + 1 + q) (Fin.castAdd (q + 1) i) true u))) ∈
      filtChains p x R j (j + 1 + q) := by
  have m : ∀ (i : Fin (j + 1)) (ε : Bool),
      cube (face (n := j + 1 + q) (Fin.castAdd (q + 1) i) ε u) ∈ filtChains p x R j (j + 1 + q) :=
    fun i ε => cube_mem_filtChains ⟨h.1.face _ _, h.2.face_low _ i.isLt _⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.sub_mem _ (m i false) (m i true))

def baseBoundary (q : ℕ) :
    (BaseIndex p x k →₀ NChains R E (q + 1)) →ₗ[R] (BaseIndex p x k →₀ NChains R E q) :=
  Finsupp.mapRange.linearMap (boundary R E q)

theorem phi_high_face {j q : ℕ} {u : Cube E (j + 1 + q + 1)} (h : Good p x (j + 1) u)
    (i : Fin (q + 1)) (ε : Bool) :
    phi (p := p) (x := x) (k := j + 1) q
        (cube (face (n := j + 1 + q) (Fin.natAdd (j + 1) i) ε u)) =
      (open Classical in
      if hd : Degenerate (baseCube p (j + 1) (q + 1) u) then 0 else
        Finsupp.single ⟨baseCube p (j + 1) (q + 1) u, h.isBased_baseCube, hd⟩
          (cube (face i ε (fibCube (j + 1) (q + 1) u)) : NChains R E q)) := by
  have g := h.face_high i ε
  have eb := baseCube_face_high h.2 i ε
  rw [phi_cube, phiCube]
  by_cases hd : Degenerate (baseCube p (j + 1) (q + 1) u)
  · rw [dite_eq_left hd, dite_eq_right]
    rintro ⟨-, h'⟩
    rw [eb] at h'
    exact h' hd
  · rw [dite_eq_right hd, dite_eq_left ⟨g, by rw [eb]; exact hd⟩, fibCube_face_high]
    exact congrArg (fun v => Finsupp.single v _) (Subtype.ext eb)

theorem phi_boundary {j q : ℕ} {c : NChains R E (j + 1 + q + 1)}
    (hc : c ∈ filtChains p x R (j + 1) (j + 1 + q + 1)) :
    phi (p := p) (x := x) (k := j + 1) q (boundary R E (j + 1 + q) c) =
      (-1 : R) ^ (j + 1) • baseBoundary q
        (phi (p := p) (x := x) (k := j + 1) (q + 1) c) := by
  refine filtChains_induction (M := LinearMap.eqLocus
    (phi (p := p) (x := x) (k := j + 1) q ∘ₗ boundary R E (j + 1 + q))
    ((-1 : R) ^ (j + 1) • baseBoundary q ∘ₗ
      phi (p := p) (x := x) (k := j + 1) (q + 1))) (fun u hu => ?_) hc
  change phi (p := p) (x := x) (k := j + 1) q (boundary R E (j + 1 + q) (cube u)) =
    (-1 : R) ^ (j + 1) • baseBoundary q
      (phi (p := p) (x := x) (k := j + 1) (q + 1) (cube u))
  rw [boundary_cube_split, map_add, phi_filtChains_pred (low_faces_mem hu), zero_add, map_sum,
    phi_cube (p := p) (x := x) (k := j + 1) (q + 1) u, phiCube]
  simp only [map_smul, map_sub, phi_high_face hu]
  by_cases hd : Degenerate (baseCube p (j + 1) (q + 1) u)
  · rw [dite_eq_right (fun h => h.2 hd), map_zero, smul_zero]
    simp only [dite_eq_left hd, sub_self, smul_zero, Finset.sum_const_zero]
  · rw [dite_eq_left ⟨hu, hd⟩]
    simp only [dite_eq_right hd, baseBoundary, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, boundary_cube, cubeBoundary_eq_sum]
    rw [← Finsupp.lsingle_apply (R := R), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_sub, smul_smul, pow_add]
    rfl

theorem Filt.face {k n : ℕ} {u : Cube E (n + 1)} (h : Filt p k u) (i : Fin (n + 1)) (ε : Bool) :
    Filt p k (face i ε u) := by
  intro z z' hz
  refine h _ _ fun m hm => ?_
  simp only [faceInclusion_apply]
  induction m using Fin.succAboveCases i with
  | x => rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  | p t =>
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    refine hz t (lt_of_le_of_lt ?_ hm)
    by_cases h : t.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt i t h, Fin.val_castSucc]
    · rw [Fin.succAbove_of_le_castSucc i t (not_lt.mp h), Fin.val_succ]
      omega

theorem boundary_filtChains {k n : ℕ} {c : NChains R E (n + 1)}
    (h : c ∈ filtChains p x R k (n + 1)) : boundary R E n c ∈ filtChains p x R k n := by
  refine filtChains_induction (M := (filtChains p x R k n).comap (boundary R E n)) (fun u hu => ?_) h
  rw [Submodule.mem_comap, boundary_cube, cubeBoundary_eq_sum]
  have m : ∀ (i : Fin (n + 1)) (ε : Bool), cube (face i ε u) ∈ filtChains p x R k n :=
    fun i ε => cube_mem_filtChains ⟨hu.1.face _ _, hu.2.face _ _⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.sub_mem _ (m i false) (m i true))

variable (L : Lifting p x k)

open Classical in
def psiCube (v : BaseIndex p x k) (q : ℕ) (w : Cube E q) : NChains R E (k + q) :=
  if h : IsFib p x w then cube (L.K v.1 v.2.1 q w h).cube else 0

theorem psiCube_degenerate (v : BaseIndex p x k) (q : ℕ) (w : Cube E q) (hw : Degenerate w) :
    (psiCube L v q w : NChains R E (k + q)) = 0 := by
  unfold psiCube
  split_ifs with h
  swap
  · rfl
  cases q with
  | zero => exact hw.elim
  | succ q =>
    obtain ⟨w', rfl⟩ := hw
    rw [L.degenerate v.1 v.2.1 q w' h.of_degen]
    exact cube_degen (n := k + q) _

def psi (q : ℕ) : (BaseIndex p x k →₀ NChains R E q) →ₗ[R] NChains R E (k + q) :=
  Finsupp.lsum R fun v => NChains.lift (psiCube L v q) (psiCube_degenerate L v q)

theorem psi_single_cube (v : BaseIndex p x k) (q : ℕ) (w : Cube E q) (hw : IsFib p x w) :
    psi (R := R) L q (Finsupp.single v (cube w)) = cube (L.K v.1 v.2.1 q w hw).cube := by
  rw [psi, Finsupp.lsum_single, NChains.lift_cube, psiCube, dite_eq_left hw]

theorem good_K (v : BaseIndex p x k) (q : ℕ) (w : Cube E q) (hw : IsFib p x w) :
    Good p x k (L.K v.1 v.2.1 q w hw).cube := by
  refine ⟨(L.K v.1 v.2.1 q w hw).based, fun z z' h => ?_⟩
  obtain ⟨a, y, rfl⟩ := exists_append z
  obtain ⟨a', y', rfl⟩ := exists_append z'
  have e : a = a' := funext fun t => by
    have h' := h (Fin.castAdd q t) t.isLt
    rwa [Fin.append_left, Fin.append_left] at h'
  rw [(L.K v.1 v.2.1 q w hw).proj, (L.K v.1 v.2.1 q w hw).proj, e]

def FiberValued {q : ℕ} (c : BaseIndex p x k →₀ NChains R E q) : Prop :=
  ∀ v, c v ∈ fiberChains p x R q

theorem FiberValued.induction {q : ℕ} {M : Submodule R (BaseIndex p x k →₀ NChains R E q)}
    (h : ∀ (v : BaseIndex p x k) (w : Cube E q), IsFib p x w → Finsupp.single v (cube w) ∈ M)
    {c : BaseIndex p x k →₀ NChains R E q} (hc : FiberValued c) : c ∈ M := by
  rw [← Finsupp.sum_single c]
  refine Submodule.sum_mem _ fun v _ => ?_
  exact fiberChains_induction (M := M.comap (Finsupp.lsingle v)) (fun w hw => h v w hw) (hc v)

theorem psi_mem_filtChains {q : ℕ} {c : BaseIndex p x k →₀ NChains R E q} (hc : FiberValued c) :
    psi L q c ∈ filtChains p x R k (k + q) := by
  refine FiberValued.induction (M := (filtChains p x R k (k + q)).comap (psi L q))
    (fun v w hw => ?_) hc
  rw [Submodule.mem_comap, psi_single_cube L v q w hw]
  exact cube_mem_filtChains (good_K L v q w hw)

theorem boundary_psi {j q : ℕ} (L : Lifting p x (j + 1))
    {c : BaseIndex p x (j + 1) →₀ NChains R E (q + 1)} (hc : FiberValued c) :
    boundary R E (j + 1 + q) (psi L (q + 1) c) -
        (-1 : R) ^ (j + 1) • psi L q (baseBoundary q c) ∈
      filtChains p x R j (j + 1 + q) := by
  refine FiberValued.induction (M := (filtChains p x R j (j + 1 + q)).comap
    (boundary R E (j + 1 + q) ∘ₗ psi L (q + 1) -
      (-1 : R) ^ (j + 1) • psi L q ∘ₗ baseBoundary q)) (fun v w hw => ?_) hc
  change boundary R E (j + 1 + q) (psi L (q + 1) (Finsupp.single v (cube w))) -
    (-1 : R) ^ (j + 1) • psi L q (baseBoundary q (Finsupp.single v (cube w))) ∈
      filtChains p x R j (j + 1 + q)
  have e : (-1 : R) ^ (j + 1) • psi L q (baseBoundary q (Finsupp.single v (cube w : NChains R E (q + 1)))) =
      ∑ i : Fin (q + 1), (-1 : R) ^ (j + 1 + (i : ℕ)) •
        (cube (face (n := j + 1 + q) (Fin.natAdd (j + 1) i) false
            (L.K v.1 v.2.1 (q + 1) w hw).cube) -
          cube (face (n := j + 1 + q) (Fin.natAdd (j + 1) i) true
            (L.K v.1 v.2.1 (q + 1) w hw).cube)) := by
    rw [baseBoundary, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, boundary_cube,
      cubeBoundary_eq_sum, ← Finsupp.lsingle_apply (R := R), map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, map_sub, map_sub, smul_smul, ← pow_add, Finsupp.lsingle_apply,
      Finsupp.lsingle_apply, psi_single_cube L v q _ (hw.face i false),
      psi_single_cube L v q _ (hw.face i true), L.compat, L.compat]
  rw [psi_single_cube L v (q + 1) w hw, boundary_cube_split, e, add_sub_cancel_right]
  exact low_faces_mem (good_K L v (q + 1) w hw)

variable {L}

open Classical in
def homotopyCube (H : Homotopies L) (q : ℕ) (u : Cube E (k + q)) : NChains R E (k + q + 1) :=
  if h : Good p x k u ∧ ¬Degenerate u then cube (H.S q u h.1).cube else 0

def homotopy (H : Homotopies L) (q : ℕ) : NChains R E (k + q) →ₗ[R] NChains R E (k + q + 1) :=
  NChains.lift (homotopyCube H q) fun u hu => by
    rw [homotopyCube, dite_eq_right]
    exact fun h => h.2 hu

theorem good_S (H : Homotopies L) (q : ℕ) (u : Cube E (k + q)) (hu : Good p x k u) :
    Good p x k (H.S q u hu).cube := by
  have Sb : IsBased x (H.S q u hu).cube := by
    intro σ
    have e : ∀ τ : Fin (k + (q + 1)) → Bool,
        vertexPoint τ = Fin.append (vertexPoint fun i => τ (Fin.castAdd (q + 1) i))
          (Fin.cons (endPoint (τ (Fin.natAdd k 0)))
            (vertexPoint fun i => τ (Fin.natAdd k i.succ))) := by
      intro τ
      funext i
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; rfl
      | right i =>
        rw [Fin.append_right]
        induction i using Fin.cases with
        | zero => rfl
        | succ i => rfl
    rw [e σ]
    cases σ (Fin.natAdd k 0)
    · exact ((H.S q u hu).zero _ _).trans (hu.1.apply_append _ _)
    · refine ((H.S q u hu).one _ _).trans ?_
      obtain ⟨ρ, er⟩ := exists_vertexPoint_append (k := k) (q := q)
        (fun i => σ (Fin.castAdd (q + 1) i)) (fun i => σ (Fin.natAdd k i.succ))
      rw [er]
      exact (L.K (baseCube p k q u) hu.isBased_baseCube q (fibCube k q u)
        hu.isFib_fibCube).based ρ
  refine ⟨Sb, fun z z' h => ?_⟩
  obtain ⟨a, y, rfl⟩ := exists_append (k := k) (q := q + 1) z
  obtain ⟨a', y', rfl⟩ := exists_append (k := k) (q := q + 1) z'
  have e : a = a' := funext fun t => by
    have h' := h (Fin.castAdd (q + 1) t) t.isLt
    rwa [Fin.append_left, Fin.append_left] at h'
  rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail y', (H.S q u hu).proj, (H.S q u hu).proj, e]

theorem homotopy_mem (H : Homotopies L) {q : ℕ} {c : NChains R E (k + q)}
    (hc : c ∈ filtChains p x R k (k + q)) : homotopy H q c ∈ filtChains p x R k (k + q + 1) := by
  refine filtChains_induction (M := (filtChains p x R k (k + q + 1)).comap (homotopy H q))
    (fun u hu => ?_) hc
  rw [Submodule.mem_comap, homotopy, NChains.lift_cube, homotopyCube]
  split_ifs with h
  · exact cube_mem_filtChains (good_S H q u h.1)
  · exact Submodule.zero_mem _

theorem homotopy_cube_sub_mem {j q : ℕ} {L : Lifting p x (j + 1)} (H : Homotopies L)
    (u : Cube E (j + 1 + q)) (hu : Good p x (j + 1) u) :
    homotopy H q (cube u) - cube (H.S q u hu).cube ∈ filtChains p x R j (j + 1 + q + 1) := by
  rw [homotopy, NChains.lift_cube, homotopyCube]
  split_ifs with h
  · rw [sub_self]
    exact Submodule.zero_mem _
  rw [zero_sub]
  refine Submodule.neg_mem _ ?_
  have hd : Degenerate u := by
    by_contra hd
    exact h ⟨hu, hd⟩
  cases q with
  | zero =>
    obtain ⟨u', e⟩ := hd
    refine cube_mem_filtChains ⟨(good_S H 0 u hu).1, fun z z' hz => ?_⟩
    obtain ⟨a, y, rfl⟩ := exists_append (k := j + 1) (q := 1) z
    obtain ⟨a', y', rfl⟩ := exists_append (k := j + 1) (q := 1) z'
    rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail y', (H.S 0 u hu).proj,
      (H.S 0 u hu).proj]
    have key : ∀ b : Fin (j + 1) → unitInterval,
        baseCube p (j + 1) 0 u b = p (u' (Fin.init b)) := by
      intro b
      change p (u (Fin.append b 0)) = p (u' (Fin.init b))
      have : Fin.append b (0 : Fin 0 → unitInterval) = b :=
        funext fun i => append_apply_of_lt b 0 i i.isLt
      rw [this, e]
      rfl
    rw [key, key]
    refine congrArg (fun t => p (u' t)) (funext fun m => ?_)
    have h' := hz (Fin.castAdd 1 m.castSucc) (by
      change (m : ℕ) < j
      exact m.isLt)
    rw [Fin.append_left, Fin.append_left] at h'
    exact h'
  | succ q =>
    obtain ⟨u', e⟩ := hd
    have hu' : Good p x (j + 1) u' := by
      have h' := hu.face_high (Fin.last q) false
      have l : (Fin.natAdd (j + 1) (Fin.last q) : Fin (j + 1 + q + 1)) =
        Fin.last (j + 1 + q) := Fin.ext rfl
      rw [l, e, face_last_degen] at h'
      exact h'
    subst e
    rw [H.degenerate q u' hu', cube_degen]
    exact Submodule.zero_mem _

theorem psi_phi_cube {j q : ℕ} (L : Lifting p x (j + 1)) (u : Cube E (j + 1 + q))
    (hu : Good p x (j + 1) u) :
    cube (L.top u hu) - psi L q (phi (p := p) (x := x) (k := j + 1) q (cube u)) ∈
      filtChains p x R j (j + 1 + q) := by
  rw [phi_cube, phiCube]
  split_ifs with h
  · rw [psi_single_cube L _ q _ hu.isFib_fibCube]
    change cube (L.top u hu) - cube (L.top u hu) ∈ _
    rw [sub_self]
    exact Submodule.zero_mem _
  rw [map_zero, sub_zero]
  have hd : Degenerate (baseCube p (j + 1) q u) := by
    by_contra hd
    exact h ⟨hu, hd⟩
  obtain ⟨v', e⟩ := hd
  refine cube_mem_filtChains ⟨(L.K _ hu.isBased_baseCube q _ hu.isFib_fibCube).based,
    fun z z' hz => ?_⟩
  obtain ⟨a, y, rfl⟩ := exists_append z
  obtain ⟨a', y', rfl⟩ := exists_append z'
  unfold Lifting.top
  rw [(L.K _ hu.isBased_baseCube q _ hu.isFib_fibCube).proj,
    (L.K _ hu.isBased_baseCube q _ hu.isFib_fibCube).proj, e]
  refine congrArg v' (funext fun m => ?_)
  have h' := hz (Fin.castAdd q m.castSucc) m.isLt
  rw [Fin.append_left, Fin.append_left] at h'
  exact h'

theorem homotopy_identity_zero {j : ℕ} {L : Lifting p x (j + 1)} (H : Homotopies L)
    {c : NChains R E (j + 1 + 0)} (hc : c ∈ filtChains p x R (j + 1) (j + 1 + 0)) :
    boundary R E (j + 1 + 0) (homotopy H 0 c) -
        (-1 : R) ^ (j + 1) • (c - psi L 0 (phi (p := p) (x := x) (k := j + 1) 0 c)) ∈
      filtChains p x R j (j + 1 + 0) := by
  refine filtChains_induction (M := (filtChains p x R j (j + 1 + 0)).comap
    (boundary R E (j + 1 + 0) ∘ₗ homotopy H 0 -
      (-1 : R) ^ (j + 1) • (LinearMap.id - psi L 0 ∘ₗ
        phi (p := p) (x := x) (k := j + 1) 0))) (fun u hu => ?_) hc
  change boundary R E (j + 1 + 0) (homotopy H 0 (cube u)) -
    (-1 : R) ^ (j + 1) • (cube u - psi L 0
      (phi (p := p) (x := x) (k := j + 1) 0 (cube u))) ∈ filtChains p x R j (j + 1 + 0)
  have h1 : boundary R E (j + 1 + 0) (homotopy H 0 (cube u)) -
      boundary R E (j + 1 + 0) (cube (H.S 0 u hu).cube) ∈ filtChains p x R j (j + 1 + 0) := by
    rw [← map_sub]
    exact boundary_filtChains (homotopy_cube_sub_mem H u hu)
  have h2 : boundary R E (j + 1 + 0) (cube (H.S 0 u hu).cube) -
      (-1 : R) ^ (j + 1) • (cube u - cube (L.top u hu)) ∈ filtChains p x R j (j + 1 + 0) := by
    have f0 : face (n := j + 1 + 0) (Fin.natAdd (j + 1) (0 : Fin 1)) false (H.S 0 u hu).cube =
        u := by
      refine cube_append_ext fun a y => ?_
      rw [face_natAdd_append (q := 0), faceInclusion_zero_cons]
      exact (H.S 0 u hu).zero a y
    have f1 : face (n := j + 1 + 0) (Fin.natAdd (j + 1) (0 : Fin 1)) true (H.S 0 u hu).cube =
        L.top u hu := by
      refine cube_append_ext fun a y => ?_
      rw [face_natAdd_append (q := 0), faceInclusion_zero_cons]
      exact (H.S 0 u hu).one a y
    rw [boundary_cube_split (q := 0), Fin.sum_univ_one, f0, f1,
      show j + 1 + ((0 : Fin 1) : ℕ) = j + 1 from rfl, add_sub_cancel_right]
    exact low_faces_mem (good_S H 0 u hu)
  have h3 : (-1 : R) ^ (j + 1) • (cube (L.top u hu) -
      psi L 0 (phi (p := p) (x := x) (k := j + 1) 0 (cube u))) ∈
      filtChains p x R j (j + 1 + 0) := Submodule.smul_mem _ _ (psi_phi_cube L u hu)
  have := Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) h3
  convert this using 1
  module

theorem homotopy_identity_succ {j q : ℕ} {L : Lifting p x (j + 1)} (H : Homotopies L)
    {c : NChains R E (j + 1 + q + 1)} (hc : c ∈ filtChains p x R (j + 1) (j + 1 + q + 1)) :
    boundary R E (j + 1 + q + 1) (homotopy H (q + 1) c) +
        homotopy H q (boundary R E (j + 1 + q) c) -
        (-1 : R) ^ (j + 1) • (c - psi L (q + 1)
          (phi (p := p) (x := x) (k := j + 1) (q + 1) c)) ∈
      filtChains p x R j (j + 1 + q + 1) := by
  refine filtChains_induction (M := (filtChains p x R j (j + 1 + q + 1)).comap
    (boundary R E (j + 1 + q + 1) ∘ₗ homotopy H (q + 1) +
      homotopy H q ∘ₗ boundary R E (j + 1 + q) -
      (-1 : R) ^ (j + 1) • (LinearMap.id - psi L (q + 1) ∘ₗ
        phi (p := p) (x := x) (k := j + 1) (q + 1)))) (fun u hu => ?_) hc
  change boundary R E (j + 1 + q + 1) (homotopy H (q + 1) (cube u)) +
    homotopy H q (boundary R E (j + 1 + q) (cube u)) -
    (-1 : R) ^ (j + 1) • (cube u - psi L (q + 1)
      (phi (p := p) (x := x) (k := j + 1) (q + 1) (cube u))) ∈
        filtChains p x R j (j + 1 + q + 1)
  have h1 : boundary R E (j + 1 + q + 1) (homotopy H (q + 1) (cube u)) -
      boundary R E (j + 1 + q + 1) (cube (H.S (q + 1) u hu).cube) ∈
      filtChains p x R j (j + 1 + q + 1) := by
    rw [← map_sub]
    exact boundary_filtChains (homotopy_cube_sub_mem (q := q + 1) H u hu)
  have h3 : (-1 : R) ^ (j + 1) • (cube (L.top (q := q + 1) u hu) -
      psi L (q + 1) (phi (p := p) (x := x) (k := j + 1) (q + 1) (cube u))) ∈
      filtChains p x R j (j + 1 + q + 1) :=
    Submodule.smul_mem _ _ (psi_phi_cube (q := q + 1) L u hu)
  have f0 : face (n := j + 1 + q + 1) (Fin.natAdd (j + 1) (0 : Fin (q + 2))) false
      (H.S (q + 1) u hu).cube = u := by
    refine cube_append_ext (k := j + 1) (q := q + 1) fun a y => ?_
    rw [face_natAdd_append (q := q + 1), faceInclusion_zero_cons]
    exact (H.S (q + 1) u hu).zero a y
  have f1 : face (n := j + 1 + q + 1) (Fin.natAdd (j + 1) (0 : Fin (q + 2))) true
      (H.S (q + 1) u hu).cube = L.top (q := q + 1) u hu := by
    refine cube_append_ext (k := j + 1) (q := q + 1) fun a y => ?_
    rw [face_natAdd_append (q := q + 1), faceInclusion_zero_cons]
    exact (H.S (q + 1) u hu).one a y
  have h4 : homotopy H q (boundary R E (j + 1 + q) (cube u)) -
      ∑ i : Fin (q + 1), (-1 : R) ^ (j + 1 + (i : ℕ)) •
        (cube (H.S q _ (hu.face_high i false)).cube -
          cube (H.S q _ (hu.face_high i true)).cube) ∈ filtChains p x R j (j + 1 + q + 1) := by
    rw [boundary_cube_split (q := q), map_add, map_sum, map_sum, add_sub_assoc,
      ← Finset.sum_sub_distrib]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_)
      (Submodule.sum_mem _ fun i _ => ?_)
    · rw [map_smul, map_sub]
      have low : ∀ ε, homotopy H q
          (cube (face (n := j + 1 + q) (Fin.castAdd (q + 1) i) ε u)) ∈
          filtChains p x R j (j + 1 + q + 1) := by
        intro ε
        have g : Filt p j (face (n := j + 1 + q) (Fin.castAdd (q + 1) i) ε u) :=
          hu.2.face_low _ i.isLt _
        have g' : Good p x (j + 1) (face (n := j + 1 + q) (Fin.castAdd (q + 1) i) ε u) :=
          ⟨hu.1.face _ _, fun z z' h => g z z' fun m hm => h m (by omega)⟩
        have s : cube (H.S q _ g').cube ∈ filtChains p x R j (j + 1 + q + 1) := by
          refine cube_mem_filtChains ⟨(good_S H q _ g').1, fun z z' hz => ?_⟩
          obtain ⟨a, y, rfl⟩ := exists_append (k := j + 1) (q := q + 1) z
          obtain ⟨a', y', rfl⟩ := exists_append (k := j + 1) (q := q + 1) z'
          rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail y', (H.S q _ g').proj,
            (H.S q _ g').proj]
          refine g _ _ fun m hm => ?_
          have hm' : (m : ℕ) < j + 1 := by omega
          have h' := hz (Fin.castAdd (q + 1) ⟨m, hm'⟩) hm
          rw [Fin.append_left, Fin.append_left] at h'
          rw [append_apply_of_lt _ _ _ hm', append_apply_of_lt _ _ _ hm']
          exact h'
        have := Submodule.add_mem _ (homotopy_cube_sub_mem H _ g') s
        rwa [sub_add_cancel] at this
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (low false) (low true))
    · rw [map_smul, map_sub, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      rw [sub_sub_sub_comm]
      exact Submodule.sub_mem _ (homotopy_cube_sub_mem H _ (hu.face_high i false))
        (homotopy_cube_sub_mem H _ (hu.face_high i true))
  have h2 : boundary R E (j + 1 + q + 1) (cube (H.S (q + 1) u hu).cube) +
      (∑ i : Fin (q + 1), (-1 : R) ^ (j + 1 + (i : ℕ)) •
        (cube (H.S q _ (hu.face_high i false)).cube -
          cube (H.S q _ (hu.face_high i true)).cube)) -
      (-1 : R) ^ (j + 1) • (cube u - cube (L.top (q := q + 1) u hu)) ∈
      filtChains p x R j (j + 1 + q + 1) := by
    have e : boundary R E (j + 1 + q + 1) (cube (H.S (q + 1) u hu).cube) +
        (∑ i : Fin (q + 1), (-1 : R) ^ (j + 1 + (i : ℕ)) •
          (cube (H.S q _ (hu.face_high i false)).cube -
            cube (H.S q _ (hu.face_high i true)).cube)) -
        (-1 : R) ^ (j + 1) • (cube u - cube (L.top (q := q + 1) u hu)) =
        ∑ i : Fin (j + 1), (-1 : R) ^ (i : ℕ) •
          (cube (face (n := j + 1 + q + 1) (Fin.castAdd (q + 2) i) false (H.S (q + 1) u hu).cube) -
            cube (face (n := j + 1 + q + 1) (Fin.castAdd (q + 2) i) true
              (H.S (q + 1) u hu).cube)) := by
      have split := boundary_cube_split (R := R) (k := j + 1) (q := q + 1) (H.S (q + 1) u hu).cube
      change boundary R E (j + 1 + q + 1) (cube (H.S (q + 1) u hu).cube) = _ at split
      rw [split, Fin.sum_univ_succ (n := q + 1), f0, f1,
        show j + 1 + ((0 : Fin (q + 2)) : ℕ) = j + 1 from rfl]
      have tail : ∑ i : Fin (q + 1), (-1 : R) ^ (j + 1 + (i.succ : ℕ)) •
            (cube (face (n := j + 1 + q + 1) (Fin.natAdd (j + 1) i.succ) false
                (H.S (q + 1) u hu).cube) -
              cube (face (n := j + 1 + q + 1) (Fin.natAdd (j + 1) i.succ) true
                (H.S (q + 1) u hu).cube)) =
          -∑ i : Fin (q + 1), (-1 : R) ^ (j + 1 + (i : ℕ)) •
            (cube (H.S q _ (hu.face_high i false)).cube -
              cube (H.S q _ (hu.face_high i true)).cube : NChains R E (j + 1 + q + 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [H.compat q u hu i false, H.compat q u hu i true, Fin.val_succ,
          show j + 1 + ((i : ℕ) + 1) = j + 1 + i + 1 from rfl, pow_succ, mul_neg_one, neg_smul]
      rw [tail]
      abel
    rw [e]
    exact low_faces_mem (q := q + 1) (good_S H (q + 1) u hu)
  have := Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h1 h4) h2) h3
  convert this using 1
  module

def baseChain (q : ℕ) : NChains R B k →ₗ[R] (BaseIndex p x k →₀ NChains R E q) :=
  NChains.lift (fun v => open Classical in
    if h : IsBased (p x) v ∧ ¬Degenerate v then
      Finsupp.single ⟨v, h⟩ (cube (ContinuousMap.const (Fin q → unitInterval) x))
    else 0) fun v hv => by
      rw [dite_eq_right]
      exact fun h => h.2 hv

theorem phi_zero_eq {j : ℕ} {c : NChains R E (j + 1 + 0)}
    (hc : c ∈ filtChains p x R (j + 1) (j + 1 + 0)) :
    phi (p := p) (x := x) (k := j + 1) 0 c =
      baseChain (p := p) (x := x) (k := j + 1) 0 (pushChains p (j + 1 + 0) c) := by
  refine filtChains_induction (M := LinearMap.eqLocus
    (phi (p := p) (x := x) (k := j + 1) 0)
    (baseChain (p := p) (x := x) (k := j + 1) 0 ∘ₗ pushChains p (j + 1 + 0)))
    (fun u hu => ?_) hc
  change phi (p := p) (x := x) (k := j + 1) 0 (cube u) =
    baseChain (p := p) (x := x) (k := j + 1) 0 (pushChains p (j + 1 + 0) (cube u))
  have e : p.comp u = baseCube p (j + 1) 0 u := by
    refine ContinuousMap.ext fun a => ?_
    change p (u a) = p (u (Fin.append a 0))
    have : Fin.append a (0 : Fin 0 → unitInterval) = a :=
      funext fun i => append_apply_of_lt a 0 i i.isLt
    rw [this]
  have ef : fibCube (j + 1) 0 u = ContinuousMap.const _ x := by
    refine ContinuousMap.ext fun y => ?_
    have : Fin.append (0 : Fin (j + 1) → unitInterval) y = vertexPoint fun _ => false :=
      funext fun i => append_apply_of_lt 0 y i i.isLt
    change u (Fin.append 0 y) = x
    rw [this]
    exact hu.1 _
  rw [phi_cube, phiCube, pushChains_cube, baseChain]
  change _ = NChains.lift _ _ (cube (p.comp u : Cube B (j + 1)))
  rw [NChains.lift_cube, e]
  by_cases hd : Degenerate (baseCube p (j + 1) 0 u)
  · rw [dite_eq_right (fun h => h.2 hd), dite_eq_right (fun h => h.2 hd)]
  · rw [dite_eq_left ⟨hu, hd⟩, dite_eq_left ⟨hu.isBased_baseCube, hd⟩, ef]

theorem phi_fiberValued {j q : ℕ} {c : NChains R E (j + 1 + q)}
    (hc : c ∈ filtChains p x R (j + 1) (j + 1 + q)) :
    FiberValued (phi (p := p) (x := x) (k := j + 1) q c) := by
  intro v
  refine filtChains_induction (M := (fiberChains p x R q).comap
    (Finsupp.lapply v ∘ₗ phi (p := p) (x := x) (k := j + 1) q)) (fun u hu => ?_) hc
  change (phi (p := p) (x := x) (k := j + 1) q (cube u)) v ∈ fiberChains p x R q
  rw [phi_cube, phiCube]
  split_ifs with h
  · classical
    rw [Finsupp.single_apply]
    split_ifs
    · exact cube_mem_fiberChains hu.isFib_fibCube
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

def FibreAcyclicity (R : Type) [CommRing R] (p : C(E, B)) (x : E) (N : ℕ) : Prop :=
  ∀ q < N, ∀ c ∈ fiberChains p x R (q + 1), boundary R E q c = 0 →
    ∃ d ∈ fiberChains p x R (q + 2), boundary R E (q + 1) d = c

theorem exists_fiberValued_boundary {N : ℕ} (hF : FibreAcyclicity R p x N) {q : ℕ} (hq : q < N)
    {c : BaseIndex p x k →₀ NChains R E (q + 1)} (hc : FiberValued c)
    (h0 : baseBoundary q c = 0) :
    ∃ w : BaseIndex p x k →₀ NChains R E (q + 2), FiberValued w ∧ baseBoundary (q + 1) w = c := by
  have h : ∀ v, ∃ d ∈ fiberChains p x R (q + 2), boundary R E (q + 1) d = c v := by
    intro v
    refine hF q hq (c v) (hc v) ?_
    have := DFunLike.congr_fun h0 v
    rwa [baseBoundary, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply] at this
  classical
  choose d d1 d2 using h
  refine ⟨Finsupp.onFinset c.support (fun v => if c v = 0 then 0 else d v) fun v hv => ?_,
    fun v => ?_, Finsupp.ext fun v => ?_⟩
  · rw [Finsupp.mem_support_iff]
    intro h
    exact hv (ite_eq_left h)
  · rw [Finsupp.onFinset_apply]
    split_ifs
    · exact Submodule.zero_mem _
    · exact d1 v
  · rw [baseBoundary, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      Finsupp.onFinset_apply]
    split_ifs with h
    · rw [map_zero, h]
    · exact d2 v

theorem filtration_step_zero (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) {j : ℕ}
    {z : NChains R E (j + 1 + 0)} (hz : z ∈ filtChains p x R (j + 1) (j + 1 + 0))
    (hpz : pushChains p (j + 1 + 0) z = 0) :
    ∃ y ∈ filtChains p x R (j + 1) (j + 1 + 0 + 1),
      z - boundary R E (j + 1 + 0) y ∈ filtChains p x R j (j + 1 + 0) := by
  obtain ⟨L⟩ := exists_lifting (p := p) (x := x) hp hpath (j + 1)
  obtain ⟨H⟩ := exists_homotopies hp L
  refine ⟨(-1 : R) ^ (j + 1) • homotopy H 0 z, Submodule.smul_mem _ _ (homotopy_mem H hz), ?_⟩
  have h := homotopy_identity_zero H hz
  rw [phi_zero_eq hz, hpz, map_zero, map_zero, sub_zero] at h
  have := Submodule.smul_mem _ ((-1 : R) ^ (j + 1)) h
  rw [smul_sub, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at this
  rw [map_smul]
  have neg := Submodule.neg_mem _ this
  rwa [neg_sub] at neg

theorem filtration_step_succ (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x)
    {N : ℕ} (hF : FibreAcyclicity R p x N) {j q : ℕ} (hq : q < N) {z : NChains R E (j + 1 + q + 1)}
    (hz : z ∈ filtChains p x R (j + 1) (j + 1 + q + 1))
    (hd : boundary R E (j + 1 + q) z = 0) :
    ∃ y ∈ filtChains p x R (j + 1) (j + 1 + q + 2),
      z - boundary R E (j + 1 + q + 1) y ∈ filtChains p x R j (j + 1 + q + 1) := by
  obtain ⟨L⟩ := exists_lifting (p := p) (x := x) hp hpath (j + 1)
  obtain ⟨H⟩ := exists_homotopies hp L
  have hφ := phi_fiberValued (q := q + 1) hz
  have hcycle : baseBoundary q (phi (p := p) (x := x) (k := j + 1) (q + 1) z) = 0 := by
    have h := phi_boundary (j := j) (q := q) hz
    rw [hd, map_zero] at h
    exact ((isUnit_one.neg.pow _).smul_eq_zero).mp h.symm
  obtain ⟨w, hw, ew⟩ := exists_fiberValued_boundary hF hq hφ hcycle
  have h1 := homotopy_identity_succ H hz
  rw [hd, map_zero, add_zero] at h1
  have h2 := boundary_psi (q := q + 1) L hw
  rw [ew] at h2
  refine ⟨(-1 : R) ^ (j + 1) • (homotopy H (q + 1) z + psi L (q + 2) w),
    Submodule.smul_mem _ _ (Submodule.add_mem _ (homotopy_mem (q := q + 1) H hz)
      (psi_mem_filtChains (q := q + 2) L hw)), ?_⟩
  have h3 := Submodule.smul_mem _ ((-1 : R) ^ (j + 1)) (Submodule.add_mem _ h1 h2)
  have sq : (-1 : R) ^ (j + 1) * (-1) ^ (j + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have neg := Submodule.neg_mem _ h3
  convert neg using 1
  rw [map_smul, map_add]
  simp only [smul_add, smul_sub, smul_smul, sq, one_smul]
  abel

end Novikov.Serre
