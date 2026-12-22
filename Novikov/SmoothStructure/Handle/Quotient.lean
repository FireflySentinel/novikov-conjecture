module

public import Novikov.SmoothStructure.Product.Calculus
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.DiffStructure

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type*}
  [TopologicalSpace M] [TopologicalSpace N]

theorem smooth_id_self (σ : DiffStructure I M) : σ.Smooth σ id := by
  let _ := σ.chartedSpace
  exact contMDiff_id

theorem smooth_const_fun (σ : DiffStructure I M) (τ : DiffStructure J N) (y : N) :
    σ.Smooth τ fun _ => y := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  exact contMDiff_const

theorem smooth_of_locally {σ : DiffStructure I M} {τ : DiffStructure J N} {f : M → N}
    (h : ∀ x, ∃ s, IsOpen s ∧ x ∈ s ∧ σ.SmoothOn τ f s) : σ.Smooth τ f := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  intro x
  obtain ⟨s, hs, hx, h⟩ := h x
  have h' : ContMDiffOn I J ∞ f s := h
  exact h'.contMDiffAt (hs.mem_nhds hx)

theorem SmoothOn.congr_fun {σ : DiffStructure I M} {τ : DiffStructure J N} {f g : M → N}
    {s : Set M} (h : σ.SmoothOn τ f s) (e : EqOn g f s) : σ.SmoothOn τ g s := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  have h' : ContMDiffOn I J ∞ f s := h
  exact h'.congr e

theorem Smooth.comp_smoothOn {K : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
    {σ : DiffStructure I M} {τ : DiffStructure J N} {ρ : DiffStructure K P} {g : N → P}
    {f : M → N} {s : Set M} (hg : τ.Smooth ρ g) (hf : σ.SmoothOn τ f s) :
    σ.SmoothOn ρ (g ∘ f) s := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  let _ := ρ.chartedSpace
  exact ContMDiff.comp_contMDiffOn (I' := J) hg hf

theorem SmoothOn.comp_of_mapsTo {K : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
    {σ : DiffStructure I M} {τ : DiffStructure J N} {ρ : DiffStructure K P} {g : N → P}
    {f : M → N} {s : Set M} {t : Set N} (hg : τ.SmoothOn ρ g t) (hf : σ.SmoothOn τ f s)
    (h : MapsTo f s t) : σ.SmoothOn ρ (g ∘ f) s := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  let _ := ρ.chartedSpace
  exact ContMDiffOn.comp (I' := J) hg hf h

theorem Smooth.congr_fun {σ : DiffStructure I M} {τ : DiffStructure J N} {f g : M → N}
    (h : σ.Smooth τ f) (e : ∀ x, g x = f x) : σ.Smooth τ g :=
  (funext e : g = f) ▸ h

theorem smoothOn_id_of_restrict_eq {σ τ : DiffStructure I M} {U : Opens M}
    (h : σ.restrict U = τ.restrict U) : σ.SmoothOn τ id U := by
  rcases isEmpty_or_nonempty U with he | _
  · intro x hx
    exact (he.false ⟨x, hx⟩).elim
  have h1 := σ.smoothOn_invFun_comap U.isOpen.isOpenEmbedding_subtypeVal
  have h2 := τ.smooth_comap U.isOpen.isOpenEmbedding_subtypeVal
  change σ.SmoothOn (σ.restrict U) (invFun Subtype.val) (range Subtype.val) at h1
  change (τ.restrict U).Smooth τ Subtype.val at h2
  rw [← h] at h2
  rw [Subtype.range_coe] at h1
  refine (Smooth.comp_smoothOn h2 h1).congr_fun fun x hx => ?_
  exact (invFun_eq (f := (Subtype.val : U → M)) ⟨⟨x, hx⟩, rfl⟩).symm

theorem restrict_eq_of_smoothOn_id {σ τ : DiffStructure I M} {U : Opens M}
    (h1 : σ.SmoothOn τ id U) (h2 : τ.SmoothOn σ id U) : σ.restrict U = τ.restrict U := by
  rcases isEmpty_or_nonempty U with he | _
  · exact Subsingleton.elim _ _
  have key : ∀ α β : DiffStructure I M, α.SmoothOn β id U →
      (α.restrict U).Smooth (β.restrict U) id := by
    intro α β h
    have a : (α.restrict U).Smooth β (id ∘ Subtype.val) :=
      Smooth.compOn h U.isOpen (α.smooth_comap U.isOpen.isOpenEmbedding_subtypeVal) fun x => x.2
    have b := β.smoothOn_invFun_comap U.isOpen.isOpenEmbedding_subtypeVal
    rw [Subtype.range_coe] at b
    have c := Smooth.compOn b U.isOpen a fun x => x.2
    exact Smooth.congr_fun c fun x => (leftInverse_invFun Subtype.val_injective x).symm
  exact eq_of_smooth_id (key σ τ h1) (key τ σ h2)

end Novikov.DiffStructure

namespace Novikov.EndCobordism

open DiffStructure

structure Shift (Z : Type*) [TopologicalSpace Z] extends Z ≃ₜ Z where
  height : Z → ℝ
  continuous_height : Continuous height
  lower : ∀ z, height z + 1 < height (toHomeomorph z)
  upper : ∀ z, height (toHomeomorph z) < height z + 7
  proper : ∀ a b : ℝ, IsCompact (height ⁻¹' Icc a b)

namespace Shift

variable {Z : Type*} [TopologicalSpace Z] (S : Shift Z)

def pow (n : ℤ) : Equiv.Perm Z := S.toHomeomorph.toEquiv ^ n

theorem pow_zero_apply (z : Z) : S.pow 0 z = z := rfl

theorem pow_add_apply (m n : ℤ) (z : Z) : S.pow (m + n) z = S.pow m (S.pow n z) := by
  simp only [pow, zpow_add, Equiv.Perm.mul_apply]

theorem pow_one_apply (z : Z) : S.pow 1 z = S.toHomeomorph z := by
  simp [pow]

theorem pow_neg_one_apply (z : Z) : S.pow (-1) z = S.toHomeomorph.symm z := by
  simp only [pow, zpow_neg_one]
  rfl

theorem pow_pow_neg (n : ℤ) (z : Z) : S.pow n (S.pow (-n) z) = z := by
  rw [← pow_add_apply, add_neg_cancel, pow_zero_apply]

theorem pow_induction {P : (Z → Z) → Prop} (h0 : P id) (h1 : P S.toHomeomorph)
    (h2 : P S.toHomeomorph.symm) (hc : ∀ f g, P f → P g → P (f ∘ g)) (n : ℤ) :
    P (S.pow n) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have e : ⇑(S.pow ((n : ℤ) + 1)) = S.toHomeomorph ∘ S.pow n := by
      funext z
      rw [add_comm, pow_add_apply, pow_one_apply]
      rfl
    rw [e]
    exact hc _ _ h1 ih
  | pred n ih =>
    have e : ⇑(S.pow (-(n : ℤ) - 1)) = S.toHomeomorph.symm ∘ S.pow (-(n : ℤ)) := by
      funext z
      rw [sub_eq_neg_add, pow_add_apply, pow_neg_one_apply]
      rfl
    rw [e]
    exact hc _ _ h2 ih

theorem continuous_pow (n : ℤ) : Continuous (S.pow n) :=
  S.pow_induction (P := fun f => Continuous f) continuous_id S.toHomeomorph.continuous
    S.toHomeomorph.symm.continuous (fun _ _ hf hg => hf.comp hg) n

theorem height_pow_nat (n : ℕ) (z : Z) : S.height z + n ≤ S.height (S.pow n z) := by
  induction n with
  | zero => simp [pow_zero_apply]
  | succ n ih =>
    have h := S.lower (S.pow n z)
    have e : S.pow ((n : ℤ) + 1) z = S.toHomeomorph (S.pow n z) := by
      rw [add_comm, pow_add_apply, pow_one_apply]
    push_cast
    rw [e]
    linarith

theorem abs_le_height_pow (n : ℤ) (z : Z) :
    |(n : ℝ)| ≤ |S.height (S.pow n z) - S.height z| := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · have := S.height_pow_nat k z
    push_cast
    rw [Nat.abs_cast]
    exact le_trans (by linarith) (le_abs_self _)
  · have := S.height_pow_nat k (S.pow (-(k : ℤ)) z)
    rw [pow_pow_neg] at this
    push_cast
    rw [abs_neg, Nat.abs_cast]
    exact le_trans (by linarith) (neg_le_abs _)

theorem eq_zero_of_height_lt {n : ℤ} {z : Z} (h : |S.height (S.pow n z) - S.height z| < 1) :
    n = 0 := by
  have h1 := (S.abs_le_height_pow n z).trans_lt h
  have h2 : |n| < 1 := by exact_mod_cast h1
  exact Int.abs_lt_one_iff.1 h2

@[implicit_reducible]
def setoid : Setoid Z := Equiv.Perm.SameCycle.setoid S.toHomeomorph.toEquiv

def Space : Type _ := Quotient S.setoid

instance : TopologicalSpace S.Space := inferInstanceAs (TopologicalSpace (Quotient S.setoid))

def proj (z : Z) : S.Space := Quotient.mk S.setoid z

theorem proj_eq_iff {a b : Z} : S.proj a = S.proj b ↔ ∃ n : ℤ, S.pow n a = b :=
  Quotient.eq (r := S.setoid)

theorem proj_pow (n : ℤ) (z : Z) : S.proj (S.pow n z) = S.proj z :=
  ((S.proj_eq_iff).2 ⟨n, rfl⟩).symm

theorem surjective_proj : Surjective S.proj := Quotient.mk_surjective

theorem continuous_proj : Continuous S.proj := continuous_quotient_mk'

theorem isQuotientMap_proj : IsQuotientMap S.proj := isQuotientMap_quotient_mk'

theorem preimage_image_proj (U : Set Z) : S.proj ⁻¹' (S.proj '' U) = ⋃ n : ℤ, S.pow n ⁻¹' U := by
  ext z
  simp only [mem_preimage, mem_image, mem_iUnion]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨n, hn⟩ := S.proj_eq_iff.1 h.symm
    exact ⟨n, hn ▸ hw⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, hn, S.proj_pow n z⟩

theorem isOpenMap_proj : IsOpenMap S.proj := fun U hU => by
  rw [← S.isQuotientMap_proj.isOpen_preimage, preimage_image_proj]
  exact isOpen_iUnion fun n => hU.preimage (S.continuous_pow n)

theorem isOpenQuotientMap_proj : IsOpenQuotientMap S.proj :=
  ⟨S.surjective_proj, S.continuous_proj, S.isOpenMap_proj⟩

theorem t2Space [T2Space Z] : T2Space S.Space := by
  rw [t2Space_iff_of_isOpenQuotientMap S.isOpenQuotientMap_proj]
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
  obtain ⟨a, b⟩ := p
  set N : ℤ := ⌈|S.height b - S.height a|⌉ + 2 with hN
  have c : Continuous fun q : Z × Z => S.height q.2 - S.height q.1 :=
    (S.continuous_height.comp continuous_snd).sub (S.continuous_height.comp continuous_fst)
  have h1 : ∀ᶠ q in 𝓝 (a, b), |S.height q.2 - S.height q.1| < |S.height b - S.height a| + 1 :=
    (isOpen_lt c.abs continuous_const).mem_nhds (lt_add_one |S.height b - S.height a|)
  have h2 : ∀ᶠ q in 𝓝 (a, b), ∀ n ∈ Finset.Icc (-N) N, S.pow n q.1 ≠ q.2 := by
    refine (Finset.eventually_all _).2 fun n _ => ?_
    have : IsOpen {q : Z × Z | S.pow n q.1 ≠ q.2} :=
      (isClosed_eq ((S.continuous_pow n).comp continuous_fst) continuous_snd).isOpen_compl
    exact this.mem_nhds fun h => hp (S.proj_eq_iff.2 ⟨n, h⟩)
  filter_upwards [h1, h2] with q q1 q2
  intro h
  obtain ⟨n, hn⟩ := S.proj_eq_iff.1 h
  refine q2 n (Finset.mem_Icc.2 (abs_le.1 ?_)) hn
  have := S.abs_le_height_pow n q.1
  rw [hn] at this
  have h3 := Int.le_ceil |S.height b - S.height a|
  have h4 : ((|n| : ℤ) : ℝ) ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith
  exact_mod_cast h4

theorem secondCountable [SecondCountableTopology Z] : SecondCountableTopology S.Space :=
  S.isOpenQuotientMap_proj.secondCountableTopology

theorem exists_height_pow_mem (z : Z) : ∃ n : ℤ, S.height (S.pow n z) ∈ Icc (0 : ℝ) 7 := by
  obtain ⟨a, ha⟩ := exists_nat_ge (-S.height z)
  obtain ⟨b, hb⟩ := exists_nat_ge (S.height z)
  have ex : ∃ n : ℤ, 0 ≤ S.height (S.pow n z) :=
    ⟨a, le_trans (by linarith) (S.height_pow_nat a z)⟩
  have bd : ∃ c : ℤ, ∀ n : ℤ, 0 ≤ S.height (S.pow n z) → c ≤ n := by
    refine ⟨-(b + 1), fun n hn => not_lt.1 fun h => ?_⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have h1 := S.height_pow_nat k (S.pow n z)
    have e : S.pow (k : ℤ) (S.pow n z) = z := by
      rw [hk, pow_pow_neg]
    rw [e] at h1
    have h2 : (b : ℝ) + 1 < k := by exact_mod_cast (show (b : ℤ) + 1 < k by omega)
    linarith
  obtain ⟨n, hn, hmin⟩ := Int.exists_least_of_bdd bd ex
  refine ⟨n, hn, ?_⟩
  have h1 : S.height (S.pow (n - 1) z) < 0 := not_le.1 fun h => by
    have := hmin _ h
    omega
  have h2 := S.upper (S.pow (n - 1) z)
  have e : S.toHomeomorph (S.pow (n - 1) z) = S.pow n z := by
    rw [← pow_one_apply, ← pow_add_apply]
    congr 2
    ring
  rw [e] at h2
  linarith

theorem compactSpace : CompactSpace S.Space := by
  refine ⟨?_⟩
  have h := (S.proper 0 7).image S.continuous_proj
  have e : S.proj '' (S.height ⁻¹' Icc 0 7) = univ := by
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨z, rfl⟩ := S.surjective_proj q
    obtain ⟨n, hn⟩ := S.exists_height_pow_mem z
    exact ⟨_, hn, S.proj_pow n z⟩
  rwa [e] at h

def window (z : Z) : Set Z := S.height ⁻¹' Ioo (S.height z - 1 / 2) (S.height z + 1 / 2)

theorem isOpen_window (z : Z) : IsOpen (S.window z) := isOpen_Ioo.preimage S.continuous_height

theorem mem_window (z : Z) : z ∈ S.window z := ⟨by linarith, by linarith⟩

theorem injOn_window (z : Z) : InjOn S.proj (S.window z) := by
  intro a ha b hb h
  obtain ⟨n, hn⟩ := S.proj_eq_iff.1 h
  have : n = 0 := by
    refine S.eq_zero_of_height_lt (z := a) ?_
    rw [hn]
    exact abs_lt.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
  rw [this, pow_zero_apply] at hn
  exact hn

def localSection (z : Z) : OpenPartialHomeomorph Z S.Space :=
  haveI : Nonempty Z := ⟨z⟩
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((S.injOn_window z).toPartialEquiv S.proj (S.window z)) S.continuous_proj.continuousOn
    (S.isOpenMap_proj.domRestrict (S.isOpen_window z)) (S.isOpen_window z)

theorem proj_localSection_symm {z : Z} {q : S.Space} (h : q ∈ (S.localSection z).target) :
    S.proj ((S.localSection z).symm q) = q :=
  (S.localSection z).right_inv h

theorem localSection_symm_proj {z a : Z} (h : a ∈ S.window z) :
    (S.localSection z).symm (S.proj a) = a :=
  (S.localSection z).left_inv h

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} (σ : DiffStructure I Z) (hs : σ.Smooth σ S.toHomeomorph)
  (hs' : σ.Smooth σ S.toHomeomorph.symm)

include hs hs'

theorem smooth_pow (n : ℤ) : σ.Smooth σ (S.pow n) :=
  S.pow_induction (P := fun f => σ.Smooth σ f) σ.smooth_id_self hs hs'
    (fun _ _ hf hg => hf.comp hg) n

theorem smoothOn_transition (z w : Z) :
    σ.SmoothOn σ (fun a => (S.localSection w).symm (S.proj a))
      (S.window z ∩ S.proj ⁻¹' (S.localSection w).target) := by
  intro a ha
  have key : S.proj ((S.localSection w).symm (S.proj a)) = S.proj a :=
    S.proj_localSection_symm ha.2
  obtain ⟨n, hn⟩ := S.proj_eq_iff.1 key.symm
  have o : IsOpen (S.proj ⁻¹' (S.localSection w).target) :=
    (S.localSection w).open_target.preimage S.continuous_proj
  have mem : S.pow n a ∈ S.window w := by
    rw [hn]
    exact (S.localSection w).map_target ha.2
  have ev : (fun b => (S.localSection w).symm (S.proj b)) =ᶠ[𝓝 a] S.pow n := by
    filter_upwards [(S.isOpen_window w).preimage (S.continuous_pow n) |>.mem_nhds mem] with b hb
    rw [← S.proj_pow n b]
    exact S.localSection_symm_proj hb
  have sm := S.smooth_pow σ hs hs' n
  let _ := σ.chartedSpace
  have sm' : ContMDiff I I ∞ (S.pow n) := sm
  exact (sm'.contMDiffAt.congr_of_eventuallyEq ev).contMDiffWithinAt

@[implicit_reducible]
def chartedSpace [Nonempty Z] : ChartedSpace H S.Space where
  atlas := {e | ∃ (z : Z) (c : OpenPartialHomeomorph Z H), c ∈ σ.atlas ∧
    e = (S.localSection z).symm.trans c}
  chartAt q := (S.localSection (surjective_proj S q).choose).symm.trans
    (σ.cover (surjective_proj S q).choose).choose
  mem_chart_source q := by
    have h := (surjective_proj S q).choose_spec
    set z := (surjective_proj S q).choose
    have h1 : q ∈ (S.localSection z).target := ⟨z, S.mem_window z, h⟩
    refine ⟨h1, ?_⟩
    have : (S.localSection z).symm q = z := by
      conv_lhs => rw [← h]
      exact S.localSection_symm_proj (S.mem_window z)
    change (S.localSection z).symm q ∈ (σ.cover z).choose.source
    rw [this]
    exact (σ.cover z).choose_spec.2
  chart_mem_atlas q := ⟨_, _, (σ.cover _).choose_spec.1, rfl⟩

theorem hasGroupoid [Nonempty Z] :
    letI := S.chartedSpace σ
    HasGroupoid S.Space (contDiffGroupoid ∞ I) := by
  let _ := S.chartedSpace σ
  refine ⟨?_⟩
  rintro _ _ ⟨z, c, hc, rfl⟩ ⟨w, d, hd, rfl⟩
  have key : ∀ (z w : Z) (c d : OpenPartialHomeomorph Z H), c ∈ σ.atlas → d ∈ σ.atlas →
      ContDiffOn ℝ ∞ (I ∘ (((S.localSection z).symm.trans c).symm.trans
          ((S.localSection w).symm.trans d)) ∘ I.symm)
        (I.symm ⁻¹' (((S.localSection z).symm.trans c).symm.trans
          ((S.localSection w).symm.trans d)).source ∩ range I) := by
    intro z w c d hc hd
    have o : IsOpen (S.window z ∩ S.proj ⁻¹' (S.localSection w).target) :=
      (S.isOpen_window z).inter ((S.localSection w).open_target.preimage S.continuous_proj)
    have h := ((σ.smoothOn_iff σ _ _ o).1 (S.smoothOn_transition σ hs hs' z w)).2 c hc d hd
    refine h.mono ?_
    rintro x ⟨hx, hr⟩
    refine ⟨?_, hr⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    exact ⟨h1, ⟨h2, h3⟩, h4⟩
  exact ⟨key z w c d hc hd, key w z d c hd hc⟩

def smoothStructure [Nonempty Z] : DiffStructure I S.Space :=
  letI := S.chartedSpace σ
  haveI := S.hasGroupoid σ hs hs'
  haveI := IsManifold.mk' I ∞ S.Space
  ofChartedSpace I S.Space

theorem mem_atlas_smoothStructure [Nonempty Z] (z : Z) {c : OpenPartialHomeomorph Z H}
    (hc : c ∈ σ.atlas) :
    (S.localSection z).symm.trans c ∈ (S.smoothStructure σ hs hs').atlas := by
  let _ := S.chartedSpace σ
  have := S.hasGroupoid σ hs hs'
  have := IsManifold.mk' I ∞ S.Space
  exact IsManifold.subset_maximalAtlas (I := I) (n := ∞) ⟨z, c, hc, rfl⟩

theorem smooth_proj [Nonempty Z] : σ.Smooth (S.smoothStructure σ hs hs') S.proj := by
  refine smooth_of_charts fun x => ?_
  obtain ⟨c, hc, hx⟩ := σ.cover x
  have h1 : (S.localSection x).symm (S.proj x) = x := S.localSection_symm_proj (S.mem_window x)
  refine ⟨c, hc, _, S.mem_atlas_smoothStructure σ hs hs' x hc, id, hx, contMDiffAt_id, ?_, ?_⟩
  · refine ⟨c.map_source hx, ?_⟩
    change c.symm (c x) ∈ S.window x
    rw [c.left_inv hx]
    exact S.mem_window x
  · filter_upwards [c.open_source.mem_nhds hx] with y hy
    change S.proj y = S.proj (c.symm (c y))
    rw [c.left_inv hy]

theorem smoothOn_section [Nonempty Z] (z : Z) :
    (S.smoothStructure σ hs hs').SmoothOn σ (S.localSection z).symm (S.localSection z).target := by
  intro q hq
  set τ := S.smoothStructure σ hs hs' with hτ
  set a := (S.localSection z).symm q with ha
  obtain ⟨c, hc, hac⟩ := σ.cover a
  have m := S.mem_atlas_smoothStructure σ hs hs' z hc
  have qm : q ∈ ((S.localSection z).symm.trans c).source := ⟨hq, hac⟩
  have sm : τ.SmoothOn σ (S.localSection z).symm ((S.localSection z).symm.trans c).source := by
    refine (τ.smoothOn_iff σ _ _ ((S.localSection z).symm.trans c).open_source).2
      ⟨(S.localSection z).continuousOn_symm.mono fun y hy => hy.1, fun e he e' he' => ?_⟩
    have o : IsOpen ((S.localSection z).symm.trans c).source :=
      ((S.localSection z).symm.trans c).open_source
    have t : ContDiffOn ℝ ∞ (I ∘ (e.symm.trans ((S.localSection z).symm.trans c)) ∘ I.symm)
        (I.symm ⁻¹' (e.symm.trans ((S.localSection z).symm.trans c)).source ∩ range I) := by
      have g := (contDiffGroupoid ∞ I)
      let _ := τ.chartedSpace
      exact (τ.compatible e he _ m).1
    have u : ContDiffOn ℝ ∞ (I ∘ (c.symm.trans e') ∘ I.symm)
        (I.symm ⁻¹' (c.symm.trans e').source ∩ range I) := (σ.compatible c hc e' he').1
    refine (u.comp (t.mono ?_) ?_).congr ?_
    · rintro y ⟨⟨h1, h2, -⟩, hr⟩
      exact ⟨⟨h1, h2⟩, hr⟩
    · rintro y ⟨⟨h1, h2, h3⟩, hr⟩
      have h4 : (S.localSection z).symm (e.symm (I.symm y)) ∈ c.source := h2.2
      refine ⟨?_, mem_range_self _⟩
      change I.symm (I (c ((S.localSection z).symm (e.symm (I.symm y))))) ∈ (c.symm.trans e').source
      rw [I.left_inv]
      refine ⟨c.map_source h4, ?_⟩
      change c.symm (c ((S.localSection z).symm (e.symm (I.symm y)))) ∈ e'.source
      rw [c.left_inv h4]
      exact h3
    · rintro y ⟨⟨h1, h2, h3⟩, hr⟩
      have h4 : (S.localSection z).symm (e.symm (I.symm y)) ∈ c.source := h2.2
      change I (e' ((S.localSection z).symm (e.symm (I.symm y))))
        = I (e' (c.symm (I.symm (I (c ((S.localSection z).symm (e.symm (I.symm y))))))))
      rw [I.left_inv, c.left_inv h4]
  let _ := τ.chartedSpace
  let _ := σ.chartedSpace
  have sm' : ContMDiffOn I I ∞ (S.localSection z).symm
      ((S.localSection z).symm.trans c).source := sm
  exact (sm'.contMDiffAt (((S.localSection z).symm.trans c).open_source.mem_nhds qm)
    ).contMDiffWithinAt

end Smooth

end Shift

end Novikov.EndCobordism
