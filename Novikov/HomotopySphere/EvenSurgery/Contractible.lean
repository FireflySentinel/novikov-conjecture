module

public import Novikov.HomotopySphere.EvenSurgery.Commutativity
public import Novikov.HomotopySphere.EvenSurgery.Hurewicz
public import Novikov.HomotopySphere.EvenSurgery.Kronecker
public import Novikov.HomotopySphere.OddSurgery.Finiteness
public import Novikov.LefschetzDuality.Statements
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup OAI.Analysis
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open LefschetzDuality (compactCochains compactCocycles compactCoboundaries compactClass
  coboundary IsCollaredManifold IsFundamentalChain FundamentalFamily)
open SmoothCobordism (closedModel CompactManifold BoundaryParametrization)

universe u

def latticeSimplex (N : ℕ) (δ : ℝ) (v : Fin N → ℤ) (π : Equiv.Perm (Fin N)) :
    C(Simplex N, Fin N → ℝ) :=
  ⟨fun t i => δ * (v i + ∑ j : Fin (N + 1),
      if (π.symm i : ℕ) < (j : ℕ) then t.1 j else 0), by
    refine continuous_pi fun i => continuous_const.mul (continuous_const.add
      (continuous_finsetSum _ fun j _ => ?_))
    split
    · exact (continuous_apply j).comp continuous_subtype_val
    · exact continuous_const⟩

def latticeVertex {N : ℕ} (v : Fin N → ℤ) (π : Equiv.Perm (Fin N)) (j : Fin (N + 1)) :
    Fin N → ℤ :=
  fun i => v i + if (π.symm i : ℕ) < (j : ℕ) then 1 else 0

theorem strictMono_sum_latticeVertex {N : ℕ} (v : Fin N → ℤ) (π : Equiv.Perm (Fin N)) :
    StrictMono fun j => ∑ i, latticeVertex v π j i := by
  intro a b hab
  have hab' : (a : ℕ) < b := hab
  have hb : (b : ℕ) < N + 1 := b.2
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨π ⟨a, by omega⟩, Finset.mem_univ _, ?_⟩
  · unfold latticeVertex
    split_ifs <;> omega
  · have h₁ : (π.symm (π ⟨(a : ℕ), by omega⟩) : ℕ) = a := by rw [π.symm_apply_apply]
    unfold latticeVertex
    rw [h₁, ite_eq_right (lt_irrefl _), ite_eq_left hab']
    omega

theorem latticeSimplex_apply (N : ℕ) (δ : ℝ) (v : Fin N → ℤ) (π : Equiv.Perm (Fin N))
    (t : Simplex N) (i : Fin N) :
    latticeSimplex N δ v π t i = δ * ∑ j, t.1 j * latticeVertex v π j i := by
  change δ * (v i + ∑ j : Fin (N + 1), if (π.symm i : ℕ) < (j : ℕ) then t.1 j else 0) = _
  congr 1
  have h : ∀ j : Fin (N + 1), t.1 j * (latticeVertex v π j i : ℝ) =
      t.1 j * v i + if (π.symm i : ℕ) < (j : ℕ) then t.1 j else 0 := fun j => by
    unfold latticeVertex
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, ← Finset.sum_mul,
    show ∑ j, t.1 j = 1 from t.2.2, one_mul]

theorem exists_latticeSimplex_support {N : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (v : Fin N → ℤ)
    (π : Equiv.Perm (Fin N)) (t : Simplex N) (z : Fin N → ℤ) :
    (∃ j, 0 < t.1 j ∧ latticeVertex v π j = z) ↔
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ z = fun i => ⌊latticeSimplex N δ v π t i / δ + θ⌋ := by
  set T : Fin (N + 1) → ℝ := fun j => ∑ l ∈ Finset.Iic j, t.1 l with hT
  have hsum : ∑ l, t.1 l = 1 := t.2.2
  have hTmono : Monotone T := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.2 hab) fun l _ _ => t.2.1 l
  have hTlast : T (Fin.last N) = 1 := by
    change ∑ l ∈ Finset.Iic (Fin.last N), t.1 l = 1
    rw [show Finset.Iic (Fin.last N) = Finset.univ from by
      ext l
      simp [Fin.le_last], hsum]
  have hTsplit : ∀ j, T j = (∑ l ∈ Finset.Iio j, t.1 l) + t.1 j := fun j => by
    change ∑ l ∈ Finset.Iic j, t.1 l = _
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp), add_comm]
  have hfloor : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∀ j, θ < T j → (∀ l < j, T l ≤ θ) →
      (fun i => ⌊latticeSimplex N δ v π t i / δ + θ⌋) = latticeVertex v π j := by
    intro θ h0 h1 j hj hlt
    funext i
    set r : Fin (N + 1) := ⟨(π.symm i : ℕ), Nat.lt_succ_of_lt (π.symm i).2⟩ with hr
    have hy : latticeSimplex N δ v π t i / δ = v i + (1 - T r) := by
      change δ * (v i + ∑ l : Fin (N + 1), if (π.symm i : ℕ) < (l : ℕ) then t.1 l else 0) / δ = _
      rw [mul_div_cancel_left₀ _ hδ]
      congr 1
      have h := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun l : Fin (N + 1) => (π.symm i : ℕ) < (l : ℕ)) t.1
      rw [← Finset.sum_filter, hsum] at *
      have e : Finset.univ.filter (fun l : Fin (N + 1) => ¬(π.symm i : ℕ) < (l : ℕ)) =
          Finset.Iic r := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_Iic]
        rfl
      rw [e] at h
      change _ = 1 - ∑ l ∈ Finset.Iic r, t.1 l
      linarith
    have hy0 : 0 ≤ 1 - T r := by
      have := hTmono (Fin.le_last r)
      rw [hTlast] at this
      linarith
    have hy1 : 1 - T r ≤ 1 := by
      have : 0 ≤ T r := Finset.sum_nonneg fun l _ => t.2.1 l
      linarith
    have hiff : T r ≤ θ ↔ (π.symm i : ℕ) < (j : ℕ) := by
      refine ⟨fun h => ?_, fun h => hlt r h⟩
      by_contra hc
      have : j ≤ r := not_lt.1 hc
      exact absurd (hj.trans_le (hTmono this)) (not_lt.2 h)
    rw [hy, add_assoc, Int.floor_intCast_add]
    unfold latticeVertex
    congr 1
    split_ifs with h
    · have := hiff.2 h
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    · have : θ < T r := not_le.1 fun hc => h (hiff.1 hc)
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hpart : T j = (∑ l ∈ Finset.Iio j, t.1 l) + t.1 j := hTsplit j
    have h0 : 0 ≤ ∑ l ∈ Finset.Iio j, t.1 l := Finset.sum_nonneg fun l _ => t.2.1 l
    have h1 : T j ≤ 1 := hTlast ▸ hTmono (Fin.le_last j)
    refine ⟨∑ l ∈ Finset.Iio j, t.1 l, h0, by linarith, ?_⟩
    refine (hfloor _ h0 (by linarith) j (by linarith) fun l hl => ?_).symm
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun a ha => Finset.mem_Iio.2 ((Finset.mem_Iic.1 ha).trans_lt hl)) fun a _ _ => t.2.1 a
  · rintro ⟨θ, h0, h1, rfl⟩
    have hne : (Finset.univ.filter fun j => θ < T j).Nonempty :=
      ⟨Fin.last N, Finset.mem_filter.2 ⟨Finset.mem_univ _, hTlast.symm ▸ h1⟩⟩
    set j := (Finset.univ.filter fun j => θ < T j).min' hne with hjdef
    have hj : θ < T j := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    have hlt : ∀ l < j, T l ≤ θ := fun l hl => not_lt.1 fun hc =>
      absurd (Finset.min'_le _ l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)) (not_le.2 hl)
    refine ⟨j, ?_, (hfloor θ h0 h1 j hj hlt).symm⟩
    have hpart := hTsplit j
    have h2 : ∑ l ∈ Finset.Iio j, t.1 l ≤ θ := by
      rcases (Finset.Iio j).eq_empty_or_nonempty with h | h
      · rw [h, Finset.sum_empty]
        exact h0
      · have hm := Finset.max'_mem _ h
        have e : Finset.Iio j = Finset.Iic ((Finset.Iio j).max' h) := by
          ext a
          refine ⟨fun ha => Finset.mem_Iic.2 (Finset.le_max' _ a ha), fun ha => ?_⟩
          exact Finset.mem_Iio.2 ((Finset.mem_Iic.1 ha).trans_lt (Finset.mem_Iio.1 hm))
        rw [e]
        exact hlt _ (Finset.mem_Iio.1 hm)
    linarith

def faceMap {m n : ℕ} (ι : Fin (m + 1) → Fin (n + 1)) : C(Simplex m, Simplex n) :=
  ⟨FunctionSimplex.stdSimplex.map ι, FunctionSimplex.stdSimplex.continuous_map _⟩

theorem sum_faceMap {m n : ℕ} (ι : Fin (m + 1) → Fin (n + 1)) (r : Simplex m)
    (f : Fin (n + 1) → ℝ) : ∑ j, (faceMap ι r).1 j * f j = ∑ k, r.1 k * f (ι k) := by
  change ∑ j, FunOnFinite.linearMap ℝ ℝ ι r.1 j * f j = _
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ ι (fun k => r.1 k * f (ι k))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.1 hk).2]

theorem homotopy_faceMap {Y : Type} [TopologicalSpace Y] {y : Y} {p : ℕ → Prop} {N : ℕ}
    (t : Hurewicz.SimplexHomotopies y p N) (d : ℕ) :
    ∀ (m : ℕ) (ι : Fin (m + 1) → Fin (m + d + 1)), StrictMono ι → m + d ≤ N →
      ∀ (G : SingularSimplex Y (m + d)) (u : I) (r : Simplex m),
        t.homotopy (m + d) G (u, faceMap ι r) = t.homotopy m (G.comp (faceMap ι)) (u, r) := by
  induction d with
  | zero =>
    intro m ι hι _ G u r
    have hid : ι = id := funext fun k => hι.eq_id ▸ rfl
    have hf : faceMap ι = ContinuousMap.id (Simplex m) := by
      subst hid
      ext1 r
      refine Subtype.ext ?_
      change FunOnFinite.linearMap ℝ ℝ id r.1 = r.1
      rw [FunOnFinite.linearMap_id]
      rfl
    rw [hf]
    rfl
  | succ d ih =>
    intro m ι hι hN G u r
    obtain ⟨j, hj⟩ : ∃ j : Fin (m + d + 1 + 1), ∀ k, ι k ≠ j := by
      by_contra! hc
      have h := Fintype.card_le_of_surjective ι hc
      simp only [Fintype.card_fin] at h
      omega
    choose ι' hι' using fun k => Fin.exists_succAbove_eq (hj k)
    have hmono : StrictMono ι' := fun a b hab =>
      (Fin.strictMono_succAbove j).lt_iff_lt.1 (by rw [hι', hι']; exact hι hab)
    have hcomp : faceMap ι = (facet j).comp (faceMap ι') := by
      ext1 x
      refine Subtype.ext ?_
      change FunOnFinite.linearMap ℝ ℝ ι x.1 =
        FunOnFinite.linearMap ℝ ℝ j.succAbove (FunOnFinite.linearMap ℝ ℝ ι' x.1)
      rw [show ι = j.succAbove ∘ ι' from funext fun k => (hι' k).symm, FunOnFinite.linearMap_comp]
      rfl
    rw [hcomp]
    exact (t.on_facet (m + d) hN G u (faceMap ι' r) j).trans
      (ih m ι' hmono (by omega) (G.comp (facet j)) u r)

theorem nullhomotopic_comp_of_vanishes {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {Y : Type} [TopologicalSpace Y] (y : Y) (hv : ∀ i, Hurewicz.Vanishes y i) {N : ℕ}
    (W : Set (Fin N → ℝ)) (hW : IsOpen W) (f : C(Z, W)) (g : C(W, Y)) :
    (g.comp f).Nullhomotopic := by
  classical
  set K : Set (Fin N → ℝ) := range fun z => (f z).1 with hK
  have hKc : IsCompact K := isCompact_range (continuous_subtype_val.comp f.continuous)
  have hKW : K ⊆ W := by
    rintro _ ⟨z, rfl⟩
    exact (f z).2
  obtain ⟨δ, hδ, hsub⟩ := hKc.exists_cthickening_subset_open hW hKW
  have hnear : ∀ (v : Fin N → ℤ) (π : Equiv.Perm (Fin N)) (s : Simplex N) (x : Fin N → ℝ),
      x ∈ K → (∀ i, δ * v i ≤ x i ∧ x i ≤ δ * (v i + 1)) → latticeSimplex N δ v π s ∈ W := by
    intro v π s x hx hbox
    refine hsub (mem_cthickening_of_dist_le _ x δ K hx ?_)
    refine (dist_pi_le_iff hδ.le).2 fun i => ?_
    have h₀ : 0 ≤ ∑ j : Fin (N + 1), if (π.symm i : ℕ) < (j : ℕ) then s.1 j else 0 :=
      Finset.sum_nonneg fun j _ => by
        split
        · exact s.2.1 j
        · exact le_rfl
    have h₁ : (∑ j : Fin (N + 1), if (π.symm i : ℕ) < (j : ℕ) then s.1 j else 0) ≤ 1 := by
      refine (Finset.sum_le_sum fun j _ => ?_).trans_eq s.2.2
      split
      · exact le_rfl
      · exact s.2.1 j
    have hb := hbox i
    change dist (δ * (v i + _)) (x i) ≤ δ
    rw [Real.dist_eq, abs_le]
    constructor
    · have := mul_nonneg hδ.le h₀
      nlinarith [hb.1, hb.2]
    · have := mul_le_mul_of_nonneg_left h₁ hδ.le
      nlinarith [hb.1, hb.2]
  set F : Set ((Fin N → ℤ) × Equiv.Perm (Fin N)) :=
    {a | ∃ x ∈ K, ∀ i, δ * a.1 i ≤ x i ∧ x i ≤ δ * (a.1 i + 1)} with hF
  have hFfin : F.Finite := by
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
    have hbox : (univ.pi fun _ : Fin N => Icc (-(⌈R / δ⌉ + 1)) (⌈R / δ⌉ + 1)).Finite :=
      Set.Finite.pi fun _ => finite_Icc _ _
    refine (hbox.prod (finite_univ (α := Equiv.Perm (Fin N)))).subset ?_
    rintro ⟨v, π⟩ ⟨x, hx, h⟩
    refine ⟨fun i _ => ?_, mem_univ _⟩
    have hxi : |x i| ≤ R := by
      have := mem_closedBall_zero_iff.1 (hR hx)
      exact (norm_le_pi_norm x i).trans this
    rw [abs_le] at hxi
    have hc : R ≤ ⌈R / δ⌉ * δ := (div_le_iff₀ hδ).1 (Int.le_ceil _)
    have h₁ : (v i : ℝ) ≤ ⌈R / δ⌉ :=
      le_of_mul_le_mul_left (by linarith [(h i).1]) hδ
    have h₂ : -(⌈R / δ⌉ : ℝ) ≤ v i + 1 :=
      le_of_mul_le_mul_left (by linarith [(h i).2]) hδ
    have h₁' : v i ≤ ⌈R / δ⌉ := by exact_mod_cast h₁
    have h₂' : -⌈R / δ⌉ ≤ v i + 1 := by exact_mod_cast h₂
    exact ⟨by change -(⌈R / δ⌉ + 1) ≤ v i; omega, by change v i ≤ ⌈R / δ⌉ + 1; omega⟩
  have := hFfin.fintype
  let : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  obtain ⟨t⟩ := Hurewicz.SimplexHomotopies.exists_of_vanishes (x := y) (p := fun _ => True)
    (n := N) (fun i _ _ => hv i) (fun _ _ _ => trivial)
  have hmemW : ∀ (a : F) (s : Simplex N), latticeSimplex N δ a.1.1 a.1.2 s ∈ W := fun a s => by
    obtain ⟨x, hx, h⟩ := a.2
    exact hnear _ _ s x hx h
  let G (a : F) : SingularSimplex Y N :=
    g.comp ⟨fun s => ⟨latticeSimplex N δ a.1.1 a.1.2 s, hmemW a s⟩,
      (latticeSimplex N δ a.1.1 a.1.2).continuous.subtype_mk _⟩
  have compatible : ∀ (a b : F) (s s' : Simplex N) (u : I),
      latticeSimplex N δ a.1.1 a.1.2 s = latticeSimplex N δ b.1.1 b.1.2 s' →
      t.homotopy N (G a) (u, s) = t.homotopy N (G b) (u, s') := by
    intro a b s s' u heq
    set S := Finset.univ.filter fun j => 0 < s.1 j with hS
    set S' := Finset.univ.filter fun j => 0 < s'.1 j with hS'
    set w := latticeVertex a.1.1 a.1.2 with hw
    set w' := latticeVertex b.1.1 b.1.2 with hw'
    have himage : S.image w = S'.image w' := by
      ext z
      simp only [Finset.mem_image, hS, hS', Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hw, hw', exists_latticeSimplex_support hδ.ne', exists_latticeSimplex_support hδ.ne',
        heq]
    have inj : ∀ (v : Fin N → ℤ) (π : Equiv.Perm (Fin N)), Injective (latticeVertex v π) :=
      fun v π a b h => (strictMono_sum_latticeVertex v π).injective (by rw [h])
    have hcard : S'.card = S.card := by
      rw [← Finset.card_image_of_injective S (inj _ _),
        ← Finset.card_image_of_injective S' (inj _ _), himage]
    have hSne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : ∑ j, s.1 j = 0 := Finset.sum_eq_zero fun j _ => by
        refine le_antisymm (not_lt.1 fun hj => ?_) (s.2.1 j)
        have : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
        rw [h] at this
        exact Finset.notMem_empty _ this
      exact zero_ne_one (h0.symm.trans s.2.2)
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by
      have := hSne.card_pos
      omega⟩
    have hm' : S'.card = m + 1 := hcard.trans hm
    set ι := S.orderEmbOfFin hm with hι
    set ι' := S'.orderEmbOfFin hm' with hι'
    have hsame : (fun k => w (ι k)) = fun k => w' (ι' k) := by
      set φ : (Fin N → ℤ) → ℤ := fun z => ∑ i, z i with hφ
      have m₁ : StrictMono fun k => φ (w (ι k)) :=
        (strictMono_sum_latticeVertex _ _).comp ι.strictMono
      have m₂ : StrictMono fun k => φ (w' (ι' k)) :=
        (strictMono_sum_latticeVertex _ _).comp ι'.strictMono
      have r₁ : Finset.univ.image (fun k => w (ι k)) = S.image w := by
        rw [show (fun k => w (ι k)) = w ∘ ι from rfl, ← Finset.image_image, hι,
          Finset.image_orderEmbOfFin_univ]
      have r₂ : Finset.univ.image (fun k => w' (ι' k)) = S'.image w' := by
        rw [show (fun k => w' (ι' k)) = w' ∘ ι' from rfl, ← Finset.image_image, hι',
          Finset.image_orderEmbOfFin_univ]
      have rr : range (fun k => φ (w (ι k))) = range fun k => φ (w' (ι' k)) := by
        have e := congrArg (fun T => (T.image φ : Set ℤ)) (r₁.trans (himage.trans r₂.symm))
        simpa only [Finset.coe_image, Finset.coe_univ, image_univ, ← range_comp,
          Function.comp_def] using e
      have es : (fun k => φ (w (ι k))) = fun k => φ (w' (ι' k)) := (m₁.range_inj_of_wellFoundedLT m₂).1 rr
      funext k
      have hmem : w (ι k) ∈ S'.image w' := by
        rw [← himage]
        exact Finset.mem_image_of_mem _ (S.orderEmbOfFin_mem hm k)
      rw [← r₂] at hmem
      obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hmem
      have : l = k := m₂.injective (by
        rw [show φ (w' (ι' l)) = φ (w (ι k)) from congrArg φ hl]
        exact congrFun es k)
      rw [← hl, this]
    have face : ∀ (s : Simplex N) (S : Finset (Fin (N + 1))) (hS : S.card = m + 1),
        (∀ j, j ∈ S ↔ 0 < s.1 j) →
        ∃ r : Simplex m, faceMap (S.orderEmbOfFin hS) r = s ∧
          ∀ k, r.1 k = s.1 (S.orderEmbOfFin hS k) := by
      intro s S hS hmemS
      set ι := S.orderEmbOfFin hS with hι
      have hsupp : ∀ j ∉ range ι, s.1 j = 0 := fun j hj => by
        rw [hι, Finset.range_orderEmbOfFin] at hj
        exact le_antisymm (not_lt.1 fun h => hj ((hmemS j).2 h)) (s.2.1 j)
      have htot : ∑ k, s.1 (ι k) = 1 := by
        rw [← s.2.2]
        have e : S = Finset.univ.image ι := by rw [hι, Finset.image_orderEmbOfFin_univ]
        rw [← Finset.sum_image (f := s.1) (s := Finset.univ) (g := ι)
          fun a _ b _ h => ι.injective h, ← e]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hsupp j ?_
        rwa [hι, Finset.range_orderEmbOfFin]
      let r : Simplex m := ⟨fun k => s.1 (ι k), fun k => s.2.1 _, htot⟩
      refine ⟨r, Subtype.ext (funext fun j => ?_), fun k => rfl⟩
      change FunOnFinite.linearMap ℝ ℝ ι r.1 j = s.1 j
      rw [FunOnFinite.linearMap_apply_apply]
      by_cases hj : j ∈ range ι
      · obtain ⟨k, rfl⟩ := hj
        rw [show Finset.univ.filter (fun x => ι x = ι k) = {k} from by
          ext x
          simp [ι.injective.eq_iff], Finset.sum_singleton]
      · rw [hsupp j hj]
        exact Finset.sum_eq_zero fun k hk => absurd ⟨k, (Finset.mem_filter.1 hk).2⟩ hj
    obtain ⟨r, hr, hrv⟩ := face s S hm fun j => by simp [hS]
    obtain ⟨r', hr', hrv'⟩ := face s' S' hm' fun j => by simp [hS']
    rw [← hι] at hr hrv
    rw [← hι'] at hr' hrv'
    have hcoord : ∀ (i : Fin N), ∑ k, r.1 k * (w (ι k) i : ℝ) = ∑ k, r'.1 k * (w (ι k) i : ℝ) := by
      intro i
      have h := congrFun heq i
      rw [latticeSimplex_apply, latticeSimplex_apply, ← hw, ← hw', ← hr, ← hr', sum_faceMap,
        sum_faceMap] at h
      have h' := mul_left_cancel₀ hδ.ne' h
      refine h'.trans (Finset.sum_congr rfl fun k _ => ?_)
      rw [show w (ι k) = w' (ι' k) from congrFun hsame k]
    have hrr : r = r' := by
      refine Subtype.ext (funext fun k₀ => ?_)
      have tail : ∀ k₁ : Fin (m + 1), ∑ k ∈ Finset.Ici k₁, r.1 k = ∑ k ∈ Finset.Ici k₁, r'.1 k := by
        intro k₁
        by_cases h0 : k₁ = 0
        · rw [h0, show Finset.Ici (0 : Fin (m + 1)) = Finset.univ from by
            ext x
            simp]
          exact r.2.2.trans r'.2.2.symm
        · have hpos : 0 < (k₁ : ℕ) := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
          set k₂ : Fin (m + 1) := ⟨k₁ - 1, by omega⟩ with hk₂
          have hlt : ι k₂ < ι k₁ := ι.strictMono (show k₂ < k₁ from by
            change (k₁ : ℕ) - 1 < k₁
            omega)
          have hjN : (ι k₂ : ℕ) < N := by
            have h₁ : (ι k₂ : ℕ) < ι k₁ := hlt
            have h₂ := (ι k₁).2
            omega
          set i := a.1.2 ⟨ι k₂, hjN⟩ with hi
          have hval : ∀ k, (w (ι k) i : ℝ) = a.1.1 i + if k₁ ≤ k then 1 else 0 := by
            intro k
            have e : (a.1.2.symm i : ℕ) = ι k₂ := by rw [hi, a.1.2.symm_apply_apply]
            have iff : (a.1.2.symm i : ℕ) < (ι k : ℕ) ↔ k₁ ≤ k := by
              rw [e]
              change ι k₂ < ι k ↔ _
              rw [ι.strictMono.lt_iff_lt]
              change (k₁ : ℕ) - 1 < k ↔ (k₁ : ℕ) ≤ k
              omega
            rw [hw]
            unfold latticeVertex
            simp only [iff]
            split_ifs <;> push_cast <;> ring
          have h := hcoord i
          simp only [hval, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_ite, mul_one,
            mul_zero] at h
          rw [show ∑ k, r.1 k = 1 from r.2.2, show ∑ k, r'.1 k = 1 from r'.2.2, one_mul,
            ← Finset.sum_filter, ← Finset.sum_filter] at h
          have e : Finset.univ.filter (fun k => k₁ ≤ k) = Finset.Ici k₁ := by
            ext x
            simp
          rw [e] at h
          exact add_left_cancel h
      have split : ∀ q : Fin (m + 1) → ℝ,
          q k₀ = ∑ k ∈ Finset.Ici k₀, q k - ∑ k ∈ Finset.Ioi k₀, q k := fun q => by
        rw [← Finset.Ioi_insert, Finset.sum_insert (by simp), add_sub_cancel_right]
      have hI : ∑ k ∈ Finset.Ioi k₀, r.1 k = ∑ k ∈ Finset.Ioi k₀, r'.1 k := by
        by_cases hlast : (k₀ : ℕ) = m
        · rw [show Finset.Ioi k₀ = ∅ from Finset.eq_empty_of_forall_notMem fun x hx => by
            have h₁ : k₀ < x := Finset.mem_Ioi.1 hx
            rw [Fin.lt_def] at h₁
            have h₂ := x.2
            omega, Finset.sum_empty, Finset.sum_empty]
        · set k₃ : Fin (m + 1) := ⟨k₀ + 1, by
            have := k₀.2
            omega⟩ with hk₃
          have e : Finset.Ioi k₀ = Finset.Ici k₃ := by
            ext x
            rw [Finset.mem_Ioi, Finset.mem_Ici]
            change (k₀ : ℕ) < x ↔ (k₀ : ℕ) + 1 ≤ x
            omega
          rw [e]
          exact tail k₃
      rw [split r.1, split r'.1, tail k₀, hI]
    have hGG : (G a).comp (faceMap ι) = (G b).comp (faceMap ι') := by
      ext1 q
      refine congrArg g (Subtype.ext (funext fun i => ?_))
      change latticeSimplex N δ a.1.1 a.1.2 (faceMap ι q) i =
        latticeSimplex N δ b.1.1 b.1.2 (faceMap ι' q) i
      rw [latticeSimplex_apply, latticeSimplex_apply, sum_faceMap, sum_faceMap, ← hw, ← hw']
      congr 1
      exact Finset.sum_congr rfl fun k _ => by
        rw [show w (ι k) = w' (ι' k) from congrFun hsame k]
    have hmN : m ≤ N := by
      have := Finset.card_le_univ S
      rw [Fintype.card_fin, hm] at this
      omega
    obtain ⟨d, hd⟩ : ∃ d, N = m + d := ⟨N - m, by omega⟩
    have key : ∀ (c : F) (κ : Fin (m + 1) → Fin (N + 1)), StrictMono κ → ∀ q : Simplex m,
        t.homotopy N (G c) (u, faceMap κ q) = t.homotopy m ((G c).comp (faceMap κ)) (u, q) := by
      intro c κ hκ q
      have main : ∀ (M : ℕ), M = m + d → ∀ (ht : Hurewicz.SimplexHomotopies y (fun _ => True) M)
          (H : SingularSimplex Y M) (κ : Fin (m + 1) → Fin (M + 1)), StrictMono κ →
          ht.homotopy M H (u, faceMap κ q) = ht.homotopy m (H.comp (faceMap κ)) (u, q) := by
        rintro M rfl ht H κ hκ
        exact homotopy_faceMap ht d m κ hκ le_rfl H u q
      exact main N hd t (G c) κ hκ
    rw [← hr, ← hr', ← hrr, key a ι ι.strictMono, key b ι' ι'.strictMono, hGG]
  let Φ : F × (I × Simplex N) → I × (Fin N → ℝ) := fun q =>
    (q.2.1, latticeSimplex N δ q.1.1.1 q.1.1.2 q.2.2)
  have hΦ : Continuous Φ := by
    refine continuous_prod_of_discrete_left.2 fun a => ?_
    exact continuous_fst.prodMk ((latticeSimplex N δ a.1.1 a.1.2).continuous.comp continuous_snd)
  let Ψ : C(F × (I × Simplex N), range Φ) := ⟨rangeFactorization Φ, hΦ.subtype_mk _⟩
  have hΨ : IsQuotientMap Ψ :=
    Ψ.continuous.isClosedMap.isQuotientMap Ψ.continuous rangeFactorization_surjective
  let H₀ : C(F × (I × Simplex N), Y) :=
    ⟨fun q => t.homotopy N (G q.1) q.2, continuous_prod_of_discrete_left.2 fun a =>
      (t.homotopy N (G a)).continuous⟩
  have hfac : FactorsThrough H₀ Ψ := by
    rintro ⟨a, u, s⟩ ⟨b, u', s'⟩ h
    have h' := congrArg Subtype.val h
    obtain ⟨rfl, hx⟩ := Prod.ext_iff.1 h'
    exact compatible a b s s' u hx
  set H := hΨ.lift H₀ hfac with hH
  have hHΦ : ∀ q, H (Ψ q) = H₀ q := fun q => DFunLike.congr_fun (hΨ.lift_comp H₀ hfac) q
  have hcover : ∀ (u : I) (z : Z), ∃ (a : F) (s : Simplex N),
      latticeSimplex N δ a.1.1 a.1.2 s = (f z).1 := by
    intro u z
    set x := (f z).1 with hx
    set v : Fin N → ℤ := fun i => ⌊x i / δ⌋ with hv'
    set yy : Fin N → ℝ := fun i => x i / δ - v i with hyy
    have hy0 : ∀ i, 0 ≤ yy i := fun i => sub_nonneg.2 (Int.floor_le _)
    have hy1 : ∀ i, yy i < 1 := fun i => by
      have := Int.lt_floor_add_one (x i / δ)
      simp only [hyy, hv']
      linarith
    have hxv : ∀ i, x i = δ * (v i + yy i) := fun i => by
      simp only [hyy]
      rw [add_sub_cancel, mul_div_cancel₀ _ hδ.ne']
    set π : Equiv.Perm (Fin N) := Tuple.sort fun i => -yy i with hπ
    have hanti : Antitone (yy ∘ π) := fun a b hab => by
      have := Tuple.monotone_sort (fun i => -yy i) hab
      simpa [hπ] using this
    set z' : ℕ → ℝ := fun j => if j = 0 then 1 else if h : j - 1 < N then yy (π ⟨j - 1, h⟩) else 0
      with hz'
    have hstep : ∀ j ≤ N, z' (j + 1) ≤ z' j := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp only [hz', Nat.reduceAdd, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self]
        split_ifs with h
        · exact (hy1 _).le
        · exact zero_le_one
      · have h₀ : j ≠ 0 := hjpos.ne'
        have h₁ : j - 1 < N := by omega
        simp only [hz', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, h₀, h₁,
          Nat.add_sub_cancel, ↓reduceDIte]
        split_ifs with h
        · exact hanti (show (⟨j - 1, h₁⟩ : Fin N) ≤ ⟨j, h⟩ from
            Fin.le_def.2 (Nat.sub_le j 1))
        · exact hy0 _
    have hzend : z' (N + 1) = 0 := by
      simp only [hz', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, lt_irrefl, ↓reduceDIte]
    have tele : ∀ a ≤ N + 1, ∑ j ∈ Finset.Ico a (N + 1), (z' j - z' (j + 1)) = z' a := by
      intro a ha
      rw [Finset.sum_Ico_eq_sum_range]
      have h := Finset.sum_range_sub' (fun k => z' (a + k)) (N + 1 - a)
      simp only [add_zero] at h
      rw [show a + (N + 1 - a) = N + 1 by omega, hzend, sub_zero] at h
      exact h
    have htot : ∑ j : Fin (N + 1), (z' j - z' ((j : ℕ) + 1)) = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => z' j - z' (j + 1)), Finset.range_eq_Ico,
        tele 0 (Nat.zero_le _)]
      simp [hz']
    let s : Simplex N := ⟨fun j => z' j - z' ((j : ℕ) + 1), fun j =>
      sub_nonneg.2 (hstep _ (Nat.lt_succ_iff.1 j.2)), htot⟩
    have hbox : ∀ i, δ * v i ≤ x i ∧ x i ≤ δ * (v i + 1) := fun i => by
      rw [hxv i]
      exact ⟨mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hy0 i)) hδ.le,
        mul_le_mul_of_nonneg_left (by linarith [hy1 i]) hδ.le⟩
    have hmem : (v, π) ∈ F := ⟨x, ⟨z, rfl⟩, hbox⟩
    refine ⟨⟨(v, π), hmem⟩, s, funext fun i => ?_⟩
    change δ * (v i + ∑ j : Fin (N + 1),
      if (π.symm i : ℕ) < (j : ℕ) then z' j - z' ((j : ℕ) + 1) else 0) = x i
    rw [hxv i]
    congr 2
    rw [Fin.sum_univ_eq_sum_range
      (fun j => if (π.symm i : ℕ) < j then z' j - z' (j + 1) else 0), ← Finset.sum_filter]
    have e : (Finset.range (N + 1)).filter (fun j => (π.symm i : ℕ) < j) =
        Finset.Ico ((π.symm i : ℕ) + 1) (N + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    have hr := (π.symm i).2
    rw [e, tele _ (by omega)]
    simp only [hz', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      hr, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
  have hrange : ∀ (q : I × Z), (q.1, (f q.2).1) ∈ range Φ := fun q => by
    obtain ⟨a, s, h⟩ := hcover q.1 q.2
    exact ⟨(a, q.1, s), Prod.ext rfl h⟩
  let ρ : C(I × Z, range Φ) := ⟨fun q => ⟨(q.1, (f q.2).1), hrange q⟩,
    (continuous_fst.prodMk (continuous_subtype_val.comp (f.continuous.comp
      continuous_snd))).subtype_mk _⟩
  refine ⟨y, ⟨⟨H.comp ρ, fun w => ?_, fun w => ?_⟩⟩⟩
  · obtain ⟨a, s, h⟩ := hcover 0 w
    have e : ρ (0, w) = Ψ (a, 0, s) := Subtype.ext (Prod.ext rfl h.symm)
    change H (ρ (0, w)) = g (f w)
    rw [e, hHΦ]
    change t.homotopy N (G a) (0, s) = g (f w)
    rw [t.at_zero N le_rfl]
    exact congrArg g (Subtype.ext h)
  · obtain ⟨a, s, h⟩ := hcover 1 w
    have e : ρ (1, w) = Ψ (a, 1, s) := Subtype.ext (Prod.ext rfl h.symm)
    change H (ρ (1, w)) = y
    rw [e, hHΦ]
    exact t.at_one N le_rfl trivial (G a) s

theorem contractibleSpace_of_homology {n : ℕ} {B : CompactManifold.{u} (closedModel n)}
    {V : CompactManifold.{u} (manifoldModel (n + 1))} [Nonempty B]
    (β : BoundaryParametrization B V) [SimplyConnectedSpace V]
    (h : ∀ i, 0 < i → Subsingleton (Homology ℤ V i)) : ContractibleSpace V := by
  obtain ⟨N, l, f, g, hl, hgf⟩ := OddSurgery.exists_homotopy_retract_of_balls β
  have := small_of_secondCountable V
  let Y := Shrink.{0} V
  let : TopologicalSpace Y := TopologicalSpace.induced (equivShrink V).symm inferInstance
  let e : Y ≃ₜ V := (equivShrink V).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : SimplyConnectedSpace Y := e.toHomotopyEquiv.simplyConnectedSpace
  have hH : ∀ i, 0 < i → Subsingleton (Homology ℤ Y i) := fun i h0 => by
    have := h i h0
    have hinj : Injective (Homology.map ℤ (e : C(Y, V)) i) :=
      injective_homology_of_homeomorph e.symm i
    exact ⟨fun a b => hinj (Subsingleton.elim _ _)⟩
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have hv : ∀ i, Hurewicz.Vanishes y i := fun i =>
    vanishes_of_homology_lt y (i + 1) (fun j h0 _ => hH j h0) i i.lt_succ_self
  let c : (Fin N → ℝ) ≃ₜ ULift.{u} (EuclideanSpace ℝ (Fin N)) :=
    (PiLp.homeomorph 2 fun _ : Fin N => ℝ).symm.trans Homeomorph.ulift.symm
  have hUo : IsOpen (⋃ s ∈ l, s) :=
    isOpen_iUnion fun s => isOpen_iUnion fun hs => (hl s hs).1
  let cW : (c ⁻¹' (⋃ s ∈ l, s) : Set (Fin N → ℝ)) ≃ₜ
      (⋃ s ∈ l, s : Set (ULift.{u} (EuclideanSpace ℝ (Fin N)))) := c.sets rfl
  let f' : C(V, (c ⁻¹' (⋃ s ∈ l, s) : Set (Fin N → ℝ))) :=
    ⟨fun x => cW.symm (f x), cW.symm.continuous.comp f.continuous⟩
  let g' : C((c ⁻¹' (⋃ s ∈ l, s) : Set (Fin N → ℝ)), Y) :=
    ⟨fun w => e.symm (g (cW w)), e.symm.continuous.comp (g.continuous.comp cW.continuous)⟩
  have hnull := nullhomotopic_comp_of_vanishes y hv _ (hUo.preimage c.continuous) f' g'
  have heq : g'.comp f' = (e.symm : C(V, Y)).comp (g.comp f) :=
    ContinuousMap.ext fun x =>
      show e.symm (g (cW (cW.symm (f x)))) = e.symm (g (f x)) by rw [cW.apply_symm_apply]
  rw [heq] at hnull
  have h₁ := hnull.comp_right (e : C(Y, V))
  have h₂ : (e : C(Y, V)).comp ((e.symm : C(V, Y)).comp (g.comp f)) = g.comp f :=
    ContinuousMap.ext fun x => e.apply_symm_apply _
  rw [h₂] at h₁
  obtain ⟨x₀, hx₀⟩ := h₁
  exact (contractible_iff_id_nullhomotopic V).2 ⟨x₀, hgf.symm.trans hx₀⟩

attribute [local instance] LefschetzDuality.trivialDeck

local instance (X : Type*) [TopologicalSpace X] : ContinuousConstSMul PUnit.{1} X :=
  ⟨fun _ => continuous_id⟩

theorem subsingleton_homology_above {V : Type u} [TopologicalSpace V] [T2Space V]
    [CompactSpace V] (A : Set V) {n : ℕ} (hA : IsClosed A)
    [ChartedSpace (Fin (n + 1) → ℝ) (Aᶜ : Set V)] {z : Chains ℤ V (n + 1)}
    (hz : IsFundamentalChain A n z) (r : C(V, V)) (hr : (ContinuousMap.id V).Homotopic r)
    (hmaps : ∀ x, r x ∉ A) (p : ℕ) (hp : n + 1 < p) : Subsingleton (Homology ℤ V p) := by
  let μ : FundamentalFamily A n :=
    { chain := fun _ _ => z
      boundary_mem := fun _ _ => Submodule.mem_sup_left hz.boundary_mem
      sub_mem := fun _ _ _ _ _ => by
        rw [sub_self]
        exact Submodule.zero_mem _
      isLocalGenerator := fun _ _ x _ hx => hz.isLocalGenerator x hx }
  have hf := LefschetzDuality.restrictCover_covering (LefschetzDuality.trivialDeck_covering (X := V))
    Aᶜ
  have hd : LefschetzDuality.Dual ℤ hf (LefschetzDuality.interiorFamily μ hA) univ :=
    LefschetzDuality.dual_univ
  set E := LefschetzDuality.invariantPart (LefschetzDuality.trivialDeck_covering (X := V)) Aᶜ
  let r' : C(V, E) := ⟨fun x => ⟨r x, hmaps x⟩, r.continuous.subtype_mk _⟩
  let j : C(E, V) := ⟨Subtype.val, continuous_subtype_val⟩
  have hE : Subsingleton (Homology ℤ E p) := by
    refine ((singularComplex ℤ E).subsingleton_homology_iff p).2 fun c hc => ?_
    cases p with
    | zero => omega
    | succ q =>
      obtain ⟨w, -, hw⟩ := hd.vanHo (q + 1) hp c (by
        rw [preimage_univ]
        exact mem_supportedIn_univ _) hc
      exact ⟨w, hw.symm⟩
  have hjr : j.comp r' = r := ContinuousMap.ext fun _ => rfl
  refine subsingleton_of_forall_eq 0 fun a => ?_
  have h₁ : Homology.map ℤ r p a = a := by
    rw [← Homology.map_eq_of_homotopic ℤ hr, Homology.map_id, LinearMap.id_apply]
  rw [← h₁, ← hjr, Homology.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (Homology.map ℤ r' p a) 0, map_zero]

theorem mem_compactCoboundaries_of_relative {V : Type u} [TopologicalSpace V] [CompactSpace V]
    [PathConnectedSpace V] (A : Set V) [PathConnectedSpace A] {n q : ℕ} (hq : q < n)
    (hA : ∀ i, 0 < i → i < n → Subsingleton (Homology ℤ A i))
    (hV : ∀ i, 0 < i → i ≤ q → Subsingleton (Homology ℤ V i))
    (φ : compactCocycles ℤ A q) : φ.1 ∈ compactCoboundaries ℤ A q := by
  have hφ : coboundary ℤ q φ.1 = 0 := LinearMap.mem_ker.1 φ.2.2
  have hφA : ∀ c ∈ supportedIn ℤ A q, φ.1 c = 0 := φ.2.1.1
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  have : Subsingleton (Simplex 0) :=
    inferInstanceAs (Subsingleton (↥(FunctionSimplex.stdSimplex ℝ (Fin 1))))
  have point : ∀ sg : SingularSimplex V 0, sg = ContinuousMap.const (Simplex 0) (sg (vertex 0)) :=
    fun sg => ContinuousMap.ext fun t => congrArg sg (Subsingleton.elim _ _)
  have const_mem : ∀ a : A,
      generator (R := ℤ) (ContinuousMap.const (Simplex 0) (a : V)) ∈ supportedIn ℤ A 0 := by
    intro a
    rw [show ContinuousMap.const (Simplex 0) (a : V) =
      (Chains.inclusion A).comp (ContinuousMap.const (Simplex 0) a) from rfl, ← push_generator]
    exact push_inclusion_mem ℤ A _
  have compactly : ∀ (m : ℕ) (χ : LefschetzDuality.Cochain ℤ V m),
      (∀ c ∈ supportedIn ℤ A m, χ c = 0) → χ ∈ compactCochains ℤ A m := fun m χ hχ =>
    ⟨hχ, univ, isCompact_univ, fun c hc => by
      rw [compl_univ, supportedIn_empty_eq_bot, Submodule.mem_bot] at hc
      rw [hc, map_zero]⟩
  cases q with
  | zero =>
    change φ.1 ∈ (⊥ : Submodule ℤ _)
    rw [Submodule.mem_bot]
    refine Chains.hom_ext fun sg => ?_
    have h₁ : φ.1 (Chains.boundary ℤ 0 (generator (pathSimplex
        (PathConnectedSpace.somePath (a₀ : V) (sg (vertex 0)))))) = 0 :=
      LinearMap.congr_fun hφ _
    rw [boundary_pathSimplex, map_sub, ← point, hφA _ (const_mem a₀), sub_zero] at h₁
    rw [h₁, LinearMap.zero_apply]
  | succ j =>
    obtain ⟨e, he⟩ := exists_kroneckerEquiv (R := ℤ) (X := V) j projective_homology_zero
      fun i h0 hi => hV i h0 (by omega)
    have := hV (j + 1) j.succ_pos le_rfl
    let φ₀ : compactCocycles ℤ (∅ : Set V) (j + 1) :=
      ⟨φ.1, by rw [compactCochains_empty]; exact Submodule.mem_top, φ.2.2⟩
    have h0 : compactClass ℤ φ₀ = 0 := by
      refine e.injective ?_
      rw [map_zero]
      refine LinearMap.ext fun x => ?_
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    obtain ⟨ψ, -, hψ⟩ : φ.1 ∈ (compactCochains ℤ (∅ : Set V) j).map (coboundary ℤ j) :=
      (Submodule.Quotient.mk_eq_zero ((compactCoboundaries ℤ (∅ : Set V) (j + 1)).comap
        (compactCocycles ℤ (∅ : Set V) (j + 1)).subtype)).1 h0
    have hψA : ∀ c ∈ supportedIn ℤ A (j + 1), ψ (Chains.boundary ℤ j c) = 0 := fun c hc => by
      change coboundary ℤ j ψ c = 0
      rw [hψ]
      exact hφA c hc
    change φ.1 ∈ (compactCochains ℤ A j).map (coboundary ℤ j)
    cases j with
    | zero =>
      let a : Chains ℤ V 0 := generator (ContinuousMap.const (Simplex 0) (a₀ : V))
      let χ : LefschetzDuality.Cochain ℤ V 0 := ψ - ψ a • augment ℤ
      have haug : coboundary ℤ 0 (augment ℤ (X := V)) = 0 :=
        LinearMap.ext fun c => augment_boundary ℤ c
      refine ⟨χ, compactly 0 χ fun c hc => ?_, ?_⟩
      · rw [← range_push_inclusion] at hc
        obtain ⟨d, rfl⟩ := hc
        refine LinearMap.congr_fun (show χ.comp (push ℤ (Chains.inclusion A) 0) = 0 from
          Chains.hom_ext fun sg => ?_) d
        set b : A := sg (vertex 0) with hb
        have hsg : (Chains.inclusion A).comp sg = ContinuousMap.const (Simplex 0) (b : V) :=
          ContinuousMap.ext fun t => congrArg (fun s => (sg s : V)) (Subsingleton.elim _ _)
        have path := hψA (generator (pathSimplex ((PathConnectedSpace.somePath a₀ b).map
          continuous_subtype_val))) (by
          rw [show pathSimplex ((PathConnectedSpace.somePath a₀ b).map continuous_subtype_val) =
            (Chains.inclusion A).comp (pathSimplex (PathConnectedSpace.somePath a₀ b)) from rfl,
            ← push_generator]
          exact push_inclusion_mem ℤ A _)
        rw [boundary_pathSimplex, map_sub, sub_eq_zero] at path
        rw [LinearMap.comp_apply, push_generator, hsg, LinearMap.zero_apply]
        change ψ (generator _) - ψ a * augment ℤ (generator _) = 0
        rw [augment_generator, mul_one, path, sub_self]
      · change coboundary ℤ 0 (ψ - ψ a • augment ℤ) = φ.1
        rw [map_sub, map_smul, haug, smul_zero, sub_zero, hψ]
    | succ i =>
      obtain ⟨χ, hχ⟩ := exists_cochain_eq_coboundary_on A i projective_homology_zero
        (fun m h0 hm => hA m h0 (by omega)) ψ hψA
      refine ⟨ψ - coboundary ℤ i χ, compactly _ _ fun c hc => ?_, ?_⟩
      · change ψ c - coboundary ℤ i χ c = 0
        rw [hχ c hc, sub_self]
      · rw [map_sub, coboundary_coboundary, sub_zero, hψ]

theorem subsingleton_homology_of_lt_degree {n : ℕ} {B : CompactManifold.{u} (closedModel n)}
    {V : CompactManifold.{u} (manifoldModel (n + 1))} [Nonempty B] [PathConnectedSpace V]
    (A : Set V) [PathConnectedSpace A] (hcol : IsCollaredManifold n A) {z : Chains ℤ V (n + 1)}
    (hz : IsFundamentalChain A n z) (β : BoundaryParametrization B V) {k : ℕ} (hk : k + k = n + 1)
    (hA : ∀ i, 0 < i → i < n → Subsingleton (Homology ℤ A i))
    (hV : ∀ i, 0 < i → i < k → Subsingleton (Homology ℤ V i)) (hAβ : A = range β.toFun)
    (p : ℕ) (hp : k < p) : Subsingleton (Homology ℤ V p) := by
  rcases le_or_gt p (n + 1) with h' | h'
  · obtain ⟨q, hq⟩ : ∃ q, p + q = n + 1 := ⟨n + 1 - p, by omega⟩
    obtain ⟨D, -⟩ := LefschetzDuality.exists_lefschetzDuality_relative ℤ hcol hz p q hq
    have hsub : Subsingleton (LefschetzDuality.CompactCohomology ℤ A q) := by
      refine subsingleton_of_forall_eq 0 fun a => ?_
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      exact (Submodule.Quotient.mk_eq_zero _).2
        (mem_compactCoboundaries_of_relative A (by omega : q < n) hA
          (fun i h0 hi => hV i h0 (by omega)) φ)
    exact ⟨fun a b => D.symm.injective (Subsingleton.elim _ _)⟩
  · have hAc : IsClosed A := hAβ ▸
      (isCompact_range β.isSmoothEmbedding.isEmbedding.continuous).isClosed
    obtain ⟨r, hr, hmaps⟩ := OddSurgery.exists_push_into_interior β
    obtain ⟨cs⟩ := hcol.interiorCharts
    exact subsingleton_homology_above A hAc hz r hr (fun x => hAβ ▸ hmaps x) p h'

theorem subsingleton_homology_of_middle {n : ℕ} {B : CompactManifold.{u} (closedModel n)}
    {V : CompactManifold.{u} (manifoldModel (n + 1))} [Nonempty B] [PathConnectedSpace V]
    (A : Set V) [PathConnectedSpace A] (hcol : IsCollaredManifold n A) {z : Chains ℤ V (n + 1)}
    (hz : IsFundamentalChain A n z) (β : BoundaryParametrization B V) {k : ℕ} (hk : k + k = n + 1)
    (hA : ∀ i, 0 < i → i < n → Subsingleton (Homology ℤ A i))
    (hV : ∀ i, 0 < i → i ≤ k → Subsingleton (Homology ℤ V i)) (hAβ : A = range β.toFun)
    (p : ℕ) (hp : 0 < p) : Subsingleton (Homology ℤ V p) := by
  rcases le_or_gt p k with h | h
  · exact hV p hp h
  · exact subsingleton_homology_of_lt_degree A hcol hz β hk hA (fun i h0 hi => hV i h0 hi.le) hAβ
      p h

end Novikov.HomotopySphere.EvenSurgery
