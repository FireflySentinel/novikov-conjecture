module

public import Novikov.WallSurgery.Odd.LagrangianEvenNumberKernel

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.HomotopySphere.EvenSurgery (supportedIn_empty_eq_bot)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair sphereClass
  deckAction)
open Novikov.SmoothCobordism

universe u v

section Radial

variable {k : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {ι : Type} [Finite ι]
  (g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), M))

def coreRadialFactor (t : I) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  ((1 - (t : ℝ)) + (t : ℝ) * ‖v‖⁻¹) • v

theorem radialFactor_of_norm {t : I} {v : EuclideanSpace ℝ (Fin (k + 1))} (h : ‖v‖ = 1) :
    coreRadialFactor t v = v := by
  have e : (1 - (t : ℝ)) + (t : ℝ) * ‖v‖⁻¹ = 1 := by
    rw [h, inv_one, mul_one, sub_add_cancel]
  rw [coreRadialFactor, e, one_smul]

theorem norm_radialFactor_one {v : EuclideanSpace ℝ (Fin (k + 1))} (h : v ≠ 0) :
    ‖coreRadialFactor 1 v‖ = 1 := by
  have e : coreRadialFactor 1 v = ‖v‖⁻¹ • v := by
    rw [coreRadialFactor, Set.Icc.coe_one, sub_self, zero_add, one_mul]
  rw [e, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem radialFactor_zero (v : EuclideanSpace ℝ (Fin (k + 1))) : coreRadialFactor 0 v = v := by
  rw [coreRadialFactor, Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul]

def tubeCores : Set M := ⋃ i, range fun a : HandleSphere (k + 1) => g i (a, 0)

def openCoreTubes : Set M := ⋃ i, g i '' (univ ×ˢ ball 0 1)

open Classical in
def coreRadialMap (p : I × ↥(tubeCores g)ᶜ) : M :=
  if h : ∃ q : ι × HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)),
      ‖q.2.2‖ < 1 ∧ g q.1 q.2 = p.2.1 then
    g h.choose.1 (h.choose.2.1, coreRadialFactor p.1 h.choose.2.2)
  else p.2.1

variable (hg : ∀ i, IsOpenEmbedding (g i))
  (hd : Pairwise fun i j => Disjoint (range (g i)) (range (g j)))

omit [T2Space M] [Finite ι] in
include hg hd in
theorem tube_eq_iff {i j : ι} {a b : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))}
    (h : g i a = g j b) : i = j ∧ a = b := by
  have hij : i = j := by
    by_contra hne
    exact disjoint_left.1 (hd hne) (mem_range_self a) ⟨b, h.symm⟩
  subst hij
  exact ⟨rfl, (hg i).injective h⟩

omit [T2Space M] [Finite ι] in
include hg hd in
theorem radialMap_tube (t : I) (i : ι) (a : HandleSphere (k + 1))
    (v : EuclideanSpace ℝ (Fin (k + 1))) (hv : ‖v‖ ≤ 1) (h : g i (a, v) ∈ (tubeCores g)ᶜ) :
    coreRadialMap g (t, ⟨g i (a, v), h⟩) = g i (a, coreRadialFactor t v) := by
  unfold coreRadialMap
  split_ifs with hx
  · obtain ⟨-, e⟩ := hx.choose_spec
    obtain ⟨e₁, e₂⟩ := tube_eq_iff g hg hd e
    rw [e₁, e₂]
  · have h1 : ‖v‖ = 1 := le_antisymm hv (not_lt.1 fun hlt => hx ⟨(i, a, v), hlt, rfl⟩)
    change g i (a, v) = _
    rw [radialFactor_of_norm h1]

omit [T2Space M] [Finite ι] in
theorem radialMap_of_notMem (t : I) (x : ↥(tubeCores g)ᶜ) (hx : x.1 ∉ openCoreTubes g) :
    coreRadialMap g (t, x) = x.1 := by
  unfold coreRadialMap
  refine dite_eq_right fun ⟨⟨i, a, v⟩, hv, e⟩ => hx ?_
  exact mem_iUnion.2 ⟨i, (a, v), ⟨mem_univ _, mem_ball_zero_iff.2 hv⟩, e⟩

omit [T2Space M] [Finite ι] in
theorem tube_snd_ne_zero {i : ι} {a : HandleSphere (k + 1)}
    {v : EuclideanSpace ℝ (Fin (k + 1))} (h : g i (a, v) ∈ (tubeCores g)ᶜ) : v ≠ 0 :=
  fun hv => h (mem_iUnion.2 ⟨i, a, by rw [hv]⟩)

include hg hd in
theorem continuous_radialMap : Continuous (coreRadialMap g) := by
  let S : Option ι → Set (I × ↥(tubeCores g)ᶜ) := fun o => o.elim
    {p | p.2.1 ∉ openCoreTubes g} fun i => {p | p.2.1 ∈ g i '' (univ ×ˢ closedBall 0 1)}
  have hcover : ⋃ o, S o = univ := eq_univ_of_forall fun p => by
    by_cases h : p.2.1 ∈ openCoreTubes g
    · obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨some i, q, ⟨hq.1, ball_subset_closedBall hq.2⟩, e⟩
    · exact mem_iUnion.2 ⟨none, h⟩
  have hval : Continuous fun p : I × ↥(tubeCores g)ᶜ => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have hclosed : ∀ o, IsClosed (S o) := by
    rintro (_ | i)
    · have ho : IsOpen (openCoreTubes g) :=
        isOpen_iUnion fun i => (hg i).isOpenMap _ (isOpen_univ.prod isOpen_ball)
      exact ho.isClosed_compl.preimage hval
    · exact (((isCompact_univ.prod (isCompact_closedBall _ _)).image
        (g i).continuous).isClosed).preimage hval
  refine (locallyFinite_of_finite S).continuous hcover hclosed fun o => ?_
  rcases o with _ | i
  · refine hval.continuousOn.congr fun p hp => ?_
    exact radialMap_of_notMem g p.1 p.2 hp
  rw [continuousOn_iff_continuous_domRestrict]
  let e := (hg i).isEmbedding.toHomeomorph
  have hmem : ∀ p : S (some i), p.1.2.1 ∈ range (g i) := fun p => image_subset_range _ _ p.2
  let c : S (some i) → HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) :=
    fun p => e.symm ⟨p.1.2.1, hmem p⟩
  have hc : Continuous c := e.symm.continuous.comp
    ((hval.comp continuous_subtype_val).subtype_mk _)
  have hgc : ∀ p, g i (c p) = p.1.2.1 := fun p =>
    congrArg Subtype.val (e.apply_symm_apply ⟨p.1.2.1, hmem p⟩)
  have hn : ∀ p, ‖(c p).2‖ ≤ 1 := fun p => by
    obtain ⟨q, hq, h⟩ := p.2
    have e₁ : q = c p := (hg i).injective (h.trans (hgc p).symm)
    rw [← e₁]
    exact mem_closedBall_zero_iff.1 hq.2
  have hne : ∀ p, (c p).2 ≠ 0 := fun p => by
    refine tube_snd_ne_zero g (i := i) (a := (c p).1) ?_
    rw [show g i ((c p).1, (c p).2) = p.1.2.1 from hgc p]
    exact p.1.2.2
  have heq : (S (some i)).domRestrict (coreRadialMap g) =
      fun p => g i ((c p).1, coreRadialFactor p.1.1 (c p).2) := by
    funext p
    have h : g i ((c p).1, (c p).2) ∈ (tubeCores g)ᶜ := by
      rw [show g i ((c p).1, (c p).2) = p.1.2.1 from hgc p]
      exact p.1.2.2
    have e₂ : p.1 = (p.1.1, ⟨g i ((c p).1, (c p).2), h⟩) :=
      Prod.ext rfl (Subtype.ext (hgc p).symm)
    change coreRadialMap g p.1 = _
    conv_lhs => rw [e₂]
    exact radialMap_tube g hg hd _ i _ _ (hn p) h
  rw [heq]
  have hc₂ : Continuous fun p => (c p).2 := continuous_snd.comp hc
  have ht : Continuous fun p : S (some i) => (p.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  refine (g i).continuous.comp ((continuous_fst.comp hc).prodMk ?_)
  exact ((continuous_const.sub ht).add (ht.mul
    (hc₂.norm.inv₀ fun p => norm_ne_zero_iff.2 (hne p)))).smul hc₂

omit [T2Space M] [Finite ι] in
include hg hd in
theorem radialMap_zero (x : ↥(tubeCores g)ᶜ) : coreRadialMap g (0, x) = x.1 := by
  by_cases hx : x.1 ∈ openCoreTubes g
  · obtain ⟨i, ⟨a, v⟩, ⟨-, hv⟩, e⟩ := mem_iUnion.1 hx
    have h : g i (a, v) ∈ (tubeCores g)ᶜ := e ▸ x.2
    have ex : x = ⟨g i (a, v), h⟩ := Subtype.ext e.symm
    rw [ex, radialMap_tube g hg hd _ i a v (mem_ball_zero_iff.1 hv).le h, radialFactor_zero]
  · exact radialMap_of_notMem g 0 x hx

omit [T2Space M] [Finite ι] in
include hg hd in
theorem radialMap_one_notMem (x : ↥(tubeCores g)ᶜ) : coreRadialMap g (1, x) ∉ openCoreTubes g := by
  by_cases hx : x.1 ∈ openCoreTubes g
  · obtain ⟨i, ⟨a, v⟩, ⟨-, hv⟩, e⟩ := mem_iUnion.1 hx
    have h : g i (a, v) ∈ (tubeCores g)ᶜ := e ▸ x.2
    have ex : x = ⟨g i (a, v), h⟩ := Subtype.ext e.symm
    rw [ex, radialMap_tube g hg hd _ i a v (mem_ball_zero_iff.1 hv).le h]
    intro hm
    obtain ⟨j, q, hq, e'⟩ := mem_iUnion.1 hm
    obtain ⟨-, rfl⟩ := tube_eq_iff g hg hd e'
    have h1 := mem_ball_zero_iff.1 hq.2
    rw [norm_radialFactor_one (tube_snd_ne_zero g h)] at h1
    exact lt_irrefl _ h1
  · rw [radialMap_of_notMem g 1 x hx]
    exact hx

end Radial

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]
  [DecidableEq ι]

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

local notation "π" => Multiplicative (Fin d → ℤ)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem exists_complementPush (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f)
    (T : HandleTrace.{u} P.map ξ (baseTube f)) :
    ∃ q : C(Cover U (offMap P.map (coreUnion f)), Cover U T.map),
      (∀ (g : π) c, q (g • c) = g • q c) ∧
      (∀ c, ∃ p : Cover U P.map, p.1.1 ∉ openCoreTubes (baseTube f) ∧ q c = collarLift T (p, 1)) ∧
      ∀ (c : Cover U (offMap P.map (coreUnion f))) (p : Cover U P.map),
        c.1.1.1 = p.1.1 → c.1.2 = p.1.2 → p.1.1 ∉ openCoreTubes (baseTube f) →
          q c = collarLift T (p, 1) := by
  have hg : ∀ i, IsOpenEmbedding (baseTube f i) := fun i =>
    (hf.framed i).isSmoothOpenEmbedding.isOpenEmbedding
  have hd : Pairwise fun i j => Disjoint (range (baseTube f i)) (range (baseTube f j)) :=
    hf.disjoint
  have hp := U.isQuotientCoveringMap.isCoveringMap
  let E := Cover U (offMap P.map (coreUnion f))
  have hpt : ∀ c : E, c.1.1.1 ∈ (tubeCores (baseTube f) : Set P.manifold)ᶜ := fun c => c.1.1.2
  let x : C(E, ↥(tubeCores (baseTube f) : Set P.manifold)ᶜ) :=
    ⟨fun c => ⟨c.1.1.1, hpt c⟩,
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _⟩
  let R : C(I × E, P.manifold) :=
    ⟨fun p => coreRadialMap (baseTube f) (p.1, x p.2),
      (continuous_radialMap (baseTube f) hg hd).comp
        (continuous_fst.prodMk (x.continuous.comp continuous_snd))⟩
  let H : C(I × E, Y) := P.map.comp R
  let e₀ : C(E, U.space) := ⟨fun c => c.1.2, continuous_snd.comp continuous_subtype_val⟩
  have H0 : ∀ c, H (0, c) = U.proj (e₀ c) := fun c => by
    change P.map (coreRadialMap (baseTube f) (0, x c)) = U.proj c.1.2
    rw [radialMap_zero (baseTube f) hg hd]
    exact c.2
  let Γ := hp.liftHomotopy H e₀ H0
  have hΓ : ∀ t c, U.proj (Γ (t, c)) = P.map (coreRadialMap (baseTube f) (t, x c)) := fun t c =>
    congrFun (hp.liftHomotopy_lifts H e₀ H0) (t, c)
  have hΓ0 : ∀ c, Γ (0, c) = c.1.2 := fun c => hp.liftHomotopy_zero H e₀ H0 c
  let ρ : C(E, Cover U P.map) :=
    ⟨fun c => ⟨(coreRadialMap (baseTube f) (1, x c), Γ (1, c)), (hΓ 1 c).symm⟩,
      Continuous.subtype_mk
        (((continuous_radialMap (baseTube f) hg hd).comp
          (continuous_const.prodMk x.continuous)).prodMk
          (Γ.continuous.comp (continuous_const.prodMk continuous_id))) _⟩
  have hρsmul : ∀ (g : π) c, ρ (g • c) = g • ρ c := by
    intro g c
    refine Subtype.ext (Prod.ext rfl ?_)
    change Γ (1, g • c) = g • Γ (1, c)
    have h : (fun t => Γ (t, g • c)) = fun t => g • Γ (t, c) := by
      refine hp.eq_of_comp_eq (Γ.continuous.comp (continuous_id.prodMk continuous_const))
        ((continuous_const_smul g).comp
          (Γ.continuous.comp (continuous_id.prodMk continuous_const)))
        (funext fun t => ?_) 0 ?_
      · change U.proj (Γ (t, g • c)) = U.proj (g • Γ (t, c))
        rw [U.proj_smul, hΓ, hΓ]
        rfl
      · rw [hΓ0, hΓ0]
        rfl
    exact congrFun h 1
  let q : C(E, Cover U T.map) := (collarLift T).comp (ρ.prodMk (ContinuousMap.const E 1))
  refine ⟨q, fun g c => ?_, fun c => ?_, fun c p h₁ h₂ hn => ?_⟩
  · change collarLift T (ρ (g • c), 1) = g • collarLift T (ρ c, 1)
    rw [hρsmul, collarLift_smul]
  · exact ⟨ρ c, radialMap_one_notMem (baseTube f) hg hd (x c), rfl⟩
  · have hxn : (x c).1 ∉ openCoreTubes (baseTube f) := by
      change c.1.1.1 ∉ openCoreTubes (baseTube f)
      rw [h₁]
      exact hn
    have hconst : ∀ t, coreRadialMap (baseTube f) (t, x c) = c.1.1.1 := fun t =>
      radialMap_of_notMem (baseTube f) t (x c) hxn
    have hΓc : (fun t => Γ (t, c)) = fun _ => c.1.2 := by
      refine hp.eq_of_comp_eq (Γ.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const (funext fun t => ?_) 0 (hΓ0 c)
      change U.proj (Γ (t, c)) = U.proj c.1.2
      rw [hΓ, hconst]
      exact c.2
    have e : ρ c = p := by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change coreRadialMap (baseTube f) (1, x c) = p.1.1
        rw [hconst, h₁]
      · change Γ (1, c) = p.1.2
        rw [show Γ (1, c) = c.1.2 from congrFun hΓc 1, h₂]
    change collarLift T (ρ c, 1) = collarLift T (p, 1)
    rw [e]

end Novikov.WallSurgery.Odd
