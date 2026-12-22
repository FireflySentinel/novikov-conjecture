module

public import Novikov.WallSurgery.Odd.HandleTrace
public import Novikov.WallSurgery.Odd.ProductSurgery
public import Novikov.WallSurgery.Odd.LevelConnected
public import Novikov.SmoothCobordism.MorseExistence.GradientField
public import Novikov.WallSurgery.Odd.Transfer
public import Novikov.WallSurgery.Normal.BelowMiddle.Homotopy
public import Novikov.WallSurgery.Normal.Compose
public import Novikov.WallSurgery.Realization.Reverse
public import Novikov.SmoothCobordism.Level.Manifold
public import Novikov.SmoothCobordism.Rearrange.Values
public import Novikov.SmoothCobordism.Slide.Ordered

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)
open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  SurgeryTube Surgery)

universe u v

section Levels

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k : ℕ}
  {P Q : NormalMap.{u} ξ (2 * k + 1)} {B : CompactManifold.{u} (closedModel (2 * k))}
  {c : RelativeCobordism P.manifold Q.manifold B}

theorem isConnectedMap_of_range_eq_level (g : c.MorseFunction)
    (η : g.GradientLikeField) (hind : ∀ l, l ≠ k + 1 → η.criticalOfIndex l = ∅) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hreg : ∀ p ∈ g.criticalPoints, g p ≠ a) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M] (j : C(M, c.total))
    (hj : Manifold.IsSmoothEmbedding (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ j)
    (hr : range j = g ⁻¹' {a}) : IsConnectedMap k j :=
  isConnectedMap_of_level η hind ha hreg j hj.isEmbedding hr

end Levels

section HandleSurgeries

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_isMiddleSurgery_of_criticalPoints_eq_empty
    (P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (hQ : IsConnectedMap k Q.map) {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold Q.manifold B}
    (G : NormalBordism P.toNormalMap Q.toNormalMap c) (f : c.MorseFunction)
    (hf : f.criticalPoints = ∅) :
    ∃ R : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z,
      IsMiddleSurgery P R ∧ IsMiddleSurgery Q R := by
  obtain ⟨η⟩ := f.nonempty_gradientLikeField
  exact exists_isMiddleSurgery_of_isProduct P Q hP hQ G (η.isProduct_of_criticalPoints_eq_empty hf)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem eqvGen_isMiddleSurgery_of_middle_handles (hk : 2 ≤ k)
    (P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (hQ : IsConnectedMap k Q.map) {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold Q.manifold B}
    (G : NormalBordism P.toNormalMap Q.toNormalMap c)
    (hG : IsConnectedMap (k + 1) G.map) (f : c.MorseFunction) (η : f.GradientLikeField)
    (hη : η.IsOrdered) (hind : ∀ l, l ≠ k + 1 → η.criticalOfIndex l = ∅) :
    Relation.EqvGen IsMiddleSurgery P Q := by
  classical
  have : Fintype f.criticalPoints := η.finite_criticalPoints.fintype
  set n := Fintype.card f.criticalPoints with hn
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · have hempty : f.criticalPoints = ∅ :=
      Set.isEmpty_coe_sort.1 (Fintype.card_eq_zero_iff.1 hn0)
    obtain ⟨R, hPR, hQR⟩ :=
      exists_isMiddleSurgery_of_criticalPoints_eq_empty P Q hP hQ G f hempty
    exact .trans _ _ _ (.rel _ _ hPR) (.symm _ _ (.rel _ _ hQR))
  have hD : (0 : ℝ) < (2 * n + 2 : ℕ) := by positivity
  have hidx : ∀ p (hp : p ∈ f.criticalPoints), η.index p hp = k + 1 := fun p hp => by
    by_contra h
    exact (hind _ h ▸ ⟨hp, rfl⟩ : p ∈ (∅ : Set c.total))
  set e := Fintype.equivFin f.criticalPoints with he
  set a : c.total → ℝ := fun p => if h : p ∈ f.criticalPoints then
    (2 * (e ⟨p, h⟩ : ℕ) + 2 : ℕ) / (2 * n + 2 : ℕ) else 0 with ha
  have hav : ∀ p (h : p ∈ f.criticalPoints),
      a p = (2 * (e ⟨p, h⟩ : ℕ) + 2 : ℕ) / (2 * n + 2 : ℕ) := fun p h => dite_eq_left h
  obtain ⟨g, η', hc, -, hcrit, hv, -⟩ := η.exists_values_fixing a
    (fun p hp => by
      rw [hav p hp]
      have h : (e ⟨p, hp⟩ : ℕ) < n := (e ⟨p, hp⟩).isLt
      refine ⟨div_pos (by positivity) hD, (div_lt_one hD).2 ?_⟩
      exact_mod_cast (by omega : 2 * (e ⟨p, hp⟩ : ℕ) + 2 < 2 * n + 2))
    (fun p hp q hq hne h => by
      have hlt := hη _ _ p q ⟨hp, hidx p hp⟩ ⟨hq, hidx q hq⟩ hne h
      exact absurd hlt (lt_irrefl _))
  have hind' : ∀ l, l ≠ k + 1 → η'.criticalOfIndex l = ∅ := fun l hl =>
    (hcrit l).trans (hind l hl)
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℕ, ∀ i, τ i =
      if i = 0 then 0 else if i = n then 2 * n + 2 else 2 * i + 1 := ⟨_, fun _ => rfl⟩
  have hτ0 : τ 0 = 0 := by rw [hτ, ite_eq_left rfl]
  have hτn : τ n = 2 * n + 2 := by rw [hτ, ite_eq_right (by omega), ite_eq_left rfl]
  have hτm : ∀ i, 0 < i → i < n → τ i = 2 * i + 1 := fun i h₁ h₂ => by
    rw [hτ, ite_eq_right (by omega), ite_eq_right (by omega)]
  set t : ℕ → ℝ := fun i => (τ i : ℝ) / (2 * n + 2 : ℕ) with ht
  have hval : ∀ p (hp : p ∈ g.criticalPoints),
      g p = (2 * (e ⟨p, hc ▸ hp⟩ : ℕ) + 2 : ℕ) / (2 * n + 2 : ℕ) := fun p hp =>
    (hv p (hc ▸ hp)).trans (hav p (hc ▸ hp))
  have hlt : ∀ m m' : ℕ, (m : ℝ) / (2 * n + 2 : ℕ) < (m' : ℝ) / (2 * n + 2 : ℕ) ↔ m < m' :=
    fun m m' => by rw [div_lt_div_iff_of_pos_right hD, Nat.cast_lt]
  have hreg : ∀ i ≤ n, ∀ p ∈ g.criticalPoints, g p ≠ t i := by
    intro i hi p hp h
    rw [hval p hp] at h
    have h' := Nat.cast_injective (R := ℝ) ((div_left_inj' hD.ne').1 h)
    have hm : (e ⟨p, hc ▸ hp⟩ : ℕ) < n := (e _).isLt
    rcases Nat.eq_zero_or_pos i with rfl | h₀
    · omega
    rcases hi.lt_or_eq with h₁ | rfl
    · have := hτm i h₀ h₁
      omega
    · omega
  have hstep : ∀ i < n, ∀ R R' : NormalMap.{u} ξ (2 * k + 1),
      IsLevelNormalMap G g (t i) R → IsLevelNormalMap G g (t (i + 1)) R' →
      ∃ (T : SurgeryTube R.manifold (k + 1) k) (s : Surgery T R'.manifold)
        (B' : CompactManifold.{u} (closedModel (2 * k)))
        (c' : RelativeCobordism R.manifold R'.manifold B') (_ : SurgeryTrace T s c'),
          Nonempty (NormalBordism R R' c') := by
    intro i hi R R' hR hR'
    have hτi : τ i ≤ 2 * i + 1 ∧ 2 * i ≤ τ i := by
      rcases Nat.eq_zero_or_pos i with rfl | h₀
      · omega
      · have := hτm i h₀ hi
        omega
    have hτs : τ (i + 1) = 2 * i + 3 ∨ τ (i + 1) = 2 * n + 2 ∧ i + 1 = n := by
      rcases (show i + 1 ≤ n from hi).lt_or_eq with h₁ | h₁
      · have := hτm (i + 1) (by omega) h₁
        omega
      · exact Or.inr ⟨h₁ ▸ hτn, h₁⟩
    have hmem : ∀ m < n, ((2 * m + 2 : ℕ) : ℝ) / (2 * n + 2 : ℕ) ∈ Ioo (t i) (t (i + 1)) ↔
        m = i := by
      intro m hm
      rw [mem_Ioo, hlt, hlt]
      omega
    have hτb : τ (i + 1) ≤ 2 * n + 2 := by omega
    have htb : t (i + 1) ≤ 1 := (div_le_one hD).2 (by exact_mod_cast hτb)
    refine exists_surgery_of_isLevelNormalMap G g η' hind'
      (div_nonneg (Nat.cast_nonneg _) hD.le) htb (hreg i hi.le) (hreg (i + 1) hi) ?_ hR hR'
    set p := e.symm ⟨i, hi⟩ with hp
    have hpg : (p : c.total) ∈ g.criticalPoints := hc.symm ▸ p.2
    have hep : (e ⟨p.1, p.2⟩ : ℕ) = i := by
      rw [Subtype.coe_eta, hp, e.apply_symm_apply]
    refine ⟨p.1, ⟨hpg, ?_⟩, fun q hq => ?_⟩
    · rw [hval _ hpg]
      exact (hmem _ (e _).isLt).2 hep
    · have h := hq.2
      rw [hval q hq.1] at h
      have h' := (hmem _ (e _).isLt).1 h
      have h'' : e ⟨q, hc ▸ hq.1⟩ = ⟨i, hi⟩ := Fin.ext h'
      exact congrArg Subtype.val (e.eq_symm_apply.2 h'')
  have hsurg : ∀ (R R' : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z),
      IsConnectedMap k R.map → IsConnectedMap k R'.map →
      (∃ (T : SurgeryTube R.manifold (k + 1) k) (s : Surgery T R'.manifold)
        (B' : CompactManifold.{u} (closedModel (2 * k)))
        (c' : RelativeCobordism R.manifold R'.manifold B') (_ : SurgeryTrace T s c'),
          Nonempty (NormalBordism R.toNormalMap R'.toNormalMap c')) →
      IsMiddleSurgery R R' := fun _ _ hR hR' h => ⟨hR, hR', h⟩
  have hPP : NormalBordant P.toNormalMap P.toNormalMap := by
    have h : NormalBordant P.toNormalMap Q.toNormalMap := ⟨B, c, ⟨G⟩⟩
    exact h.trans h.symm
  have h0 : t 0 = 0 := by simp [ht, hτ0]
  have hchain : ∀ i < n, ∃ R : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z,
      IsLevelNormalMap G g (t i) R.toNormalMap ∧ IsConnectedMap k R.map ∧
      NormalBordant P.toNormalMap R.toNormalMap ∧ Relation.EqvGen IsMiddleSurgery P R := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨P, h0 ▸ isLevelNormalMap_lower G g, hP, hPP, .refl _⟩
    | succ i ih =>
      intro hi
      obtain ⟨R, hR, hRc, hPR, hE⟩ := ih (by omega)
      have hτv := hτm (i + 1) (by omega) hi
      have hti : t (i + 1) ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by exact_mod_cast (by omega : 0 < τ (i + 1))) hD,
          (div_lt_one hD).2 (by exact_mod_cast (by omega : τ (i + 1) < 2 * n + 2))⟩
      obtain ⟨R', hR'⟩ := exists_isLevelNormalMap hk G g η' hti (hreg (i + 1) hi.le)
      have hs := hstep i (by omega) _ _ hR hR'
      have hbR : NormalBordant R.toNormalMap R' := by
        obtain ⟨T, s, B', c', tr, hG'⟩ := hs
        exact ⟨B', c', hG'⟩
      have hPR' : NormalBordant P.toNormalMap R' := hPR.trans hbR
      obtain ⟨d', hd'⟩ := nonempty_degreeOneData_of_normalBordant P.toNormalMap R' hPR'
        P.degreeOne P.isFramingOrientation
      have hR'c : IsConnectedMap k R'.map := by
        obtain ⟨j, -, hj, hrange, hmap, -⟩ := hR'
        have hjc : Continuous j := hj.isEmbedding.continuous
        have hcon := isConnectedMap_of_range_eq_level g η' hind' hti (hreg (i + 1) hi.le)
          ⟨j, hjc⟩ hj hrange
        have heq : R'.map = G.map.comp ⟨j, hjc⟩ := ContinuousMap.ext hmap
        rw [heq]
        exact isConnectedMap_comp hcon fun q hq => hG q (by omega)
      let S : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z :=
        { toNormalMap := R', degreeOne := d', isFramingOrientation := hd' }
      exact ⟨S, hR', hR'c, hPR', .trans _ _ _ hE (.rel _ _ (hsurg R S hRc hR'c hs))⟩
  obtain ⟨R, hR, hRc, -, hE⟩ := hchain (n - 1) (by omega)
  have hlast : t (n - 1 + 1) = 1 := by
    have h : τ (n - 1 + 1) = 2 * n + 2 := by rw [Nat.sub_add_cancel hnpos, hτn]
    simp only [ht, h]
    exact div_self hD.ne'
  have hs := hstep (n - 1) (by omega) _ Q.toNormalMap hR
    (hlast ▸ isLevelNormalMap_upper G g)
  exact .trans _ _ _ hE (.rel _ _ (hsurg R Q hRc hQ hs))

end HandleSurgeries

end Novikov.WallSurgery.Odd
