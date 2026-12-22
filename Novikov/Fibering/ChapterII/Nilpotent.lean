module

public import Novikov.Fibering.Splitting

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.Fibering.Splitting

universe u

variable {k : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 1))} {f : C(M, Circle)}
  {B : CompactManifold.{u} (closedModel k)} {β : BoundaryParametrization B M}
  {C : CircleCover f} (S : Splitting β C)

def heightLE (a : ℝ) : Set C.total := {x | S.height x ≤ a}

theorem height_tinv_smul (x : C.total) : S.height (C.tinv • x) = S.height x - 2 * Real.pi := by
  rw [S.height_smul, C.degree_tinv]
  simp
  ring

theorem push_tinv_mem (a : ℝ) (n : ℕ) {c : Chains ℤ C.total n}
    (hc : c ∈ supportedIn ℤ (S.heightLE a) n) :
    push ℤ (translate C.group C.tinv) n c ∈ supportedIn ℤ (S.heightLE (a - 2 * Real.pi)) n := by
  refine supported_le (M := (supportedIn ℤ (S.heightLE (a - 2 * Real.pi)) n).comap
    (push ℤ (translate C.group C.tinv) n)) (fun σ hσ => ?_) hc
  have h : push ℤ (translate C.group C.tinv) n (generator σ) =
      generator ((translate C.group C.tinv).comp σ) := by simp [push]
  rw [Submodule.mem_comap, h]
  refine generator_mem_supported fun t => ?_
  change S.height (C.tinv • σ t) ≤ a - 2 * Real.pi
  rw [S.height_tinv_smul]
  exact sub_le_sub_right (hσ t) _

theorem exists_mem_supportedIn_heightLE (n : ℕ) (c : Chains ℤ C.total n) :
    ∃ a : ℝ, c ∈ supportedIn ℤ (S.heightLE a) n := by
  have h (σ : SingularSimplex C.total n) : ∃ a : ℝ, ∀ t, S.height (σ t) ≤ a := by
    obtain ⟨a, ha⟩ := (isCompact_range (S.height.continuous.comp σ.continuous)).bddAbove
    exact ⟨a, fun t => ha ⟨t, rfl⟩⟩
  choose a ha using h
  obtain ⟨b, hb⟩ := (c.support.image a).bddAbove
  refine ⟨b, fun σ hσ t => (ha σ t).trans (hb ?_)⟩
  exact Finset.mem_image_of_mem a hσ

theorem exists_iterate_phi_apply_eq_zero (i : ℕ) (x : S.HBelow i) :
    ∃ m, (S.phi i)^[m] x = 0 := by
  let D := Relative.complex ℤ S.below
  let T : ChainMap D D :=
    Relative.inducedMap ℤ S.below S.below (translate C.group C.tinv) S.mapsTo_below
  obtain ⟨z, hz, hzx⟩ := D.exists_representative i x
  obtain ⟨c, hc⟩ : ∃ c : Chains ℤ C.total i,
      Submodule.mkQ (supportedIn ℤ S.below i) c = (z : Chains ℤ C.total i ⧸ supportedIn ℤ S.below i) :=
    Submodule.mkQ_surjective _ _
  obtain ⟨a, ha⟩ := S.exists_mem_supportedIn_heightLE i c
  obtain ⟨m, hm⟩ := exists_nat_ge (a / (2 * Real.pi))
  refine ⟨m, ?_⟩
  have hcyc (l : ℕ) : (T.f i)^[l] z ∈ D.cycles i := by
    induction l with
    | zero => exact hz
    | succ l ih =>
      rw [iterate_succ_apply']
      exact T.maps_cycles ih
  have hclass (l : ℕ) : (S.phi i)^[l] x = D.cycleClass ((T.f i)^[l] z) (hcyc l) := by
    induction l with
    | zero => exact hzx.symm
    | succ l ih =>
      rw [iterate_succ_apply', ih]
      change T.homologyMap i (D.cycleClass _ (hcyc l)) = _
      rw [T.homologyMap_cycleClass]
      congr 1
      exact (iterate_succ_apply' (T.f i) l z).symm
  have hmk (l : ℕ) : (T.f i)^[l] z =
      Submodule.mkQ _ ((push ℤ (translate C.group C.tinv) i)^[l] c) := by
    induction l with
    | zero => exact hc.symm
    | succ l ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      rfl
  have hsupp (l : ℕ) : (push ℤ (translate C.group C.tinv) i)^[l] c ∈
      supportedIn ℤ (S.heightLE (a - 2 * Real.pi * l)) i := by
    induction l with
    | zero => simpa using ha
    | succ l ih =>
      rw [iterate_succ_apply',
        show a - 2 * Real.pi * ((l + 1 : ℕ) : ℝ) = a - 2 * Real.pi * l - 2 * Real.pi by
          push_cast
          ring]
      exact S.push_tinv_mem _ _ ih
  have hle : S.heightLE (a - 2 * Real.pi * m) ⊆ S.below := by
    intro y hy
    have hm' : a ≤ 2 * Real.pi * m := by
      rw [div_le_iff₀ Real.two_pi_pos] at hm
      linarith
    exact le_trans (α := ℝ) hy (by linarith)
  have hzero : (T.f i)^[m] z = 0 := by
    rw [hmk]
    exact (Submodule.Quotient.mk_eq_zero _).2 (supportedComplex_mono hle i (hsupp m))
  rw [hclass]
  simp only [hzero]
  exact D.cycleClass_zero i _

theorem exists_iterate_phi_eq_zero_of_finite (i : ℕ) [Module.Finite C.Ring (S.HBelow i)] :
    ∃ m, ∀ x : S.HBelow i, (S.phi i)^[m] x = 0 := by
  have hzero (l : ℕ) : (S.phi i)^[l] 0 = 0 := iterate_fixed (map_zero _) l
  have hadd (l : ℕ) (x y : S.HBelow i) :
      (S.phi i)^[l] (x + y) = (S.phi i)^[l] x + (S.phi i)^[l] y :=
    iterate_map_add (S.phi i).toAddMonoidHom l x y
  have hsmul (l : ℕ) (r : C.Ring) (x : S.HBelow i) :
      (S.phi i)^[l] (r • x) = (C.twist C.tinv)^[l] r • (S.phi i)^[l] x := by
    induction l generalizing r x with
    | zero => rfl
    | succ l ih =>
      rw [iterate_succ_apply, iterate_succ_apply, iterate_succ_apply, (S.phi i).map_smulₛₗ, ih]
  have hmono {l l' : ℕ} (h : l ≤ l') (x : S.HBelow i) (hx : (S.phi i)^[l] x = 0) :
      (S.phi i)^[l'] x = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [iterate_add_apply, hx, hzero]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := C.Ring) (M := S.HBelow i)
  choose m hm using S.exists_iterate_phi_apply_eq_zero i
  refine ⟨s.sup m, fun x => ?_⟩
  have hx : x ∈ Submodule.span C.Ring (s : Set (S.HBelow i)) := by
    rw [hs]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact hmono (Finset.le_sup hy) y (hm y)
  | zero => exact hzero _
  | add y z _ _ hy hz => rw [hadd, hy, hz, add_zero]
  | smul r y _ hy => rw [hsmul, hy, smul_zero]

end Novikov.Fibering.Splitting
