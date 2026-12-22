module

public import Novikov.WallSurgery.Tori.Signature.SurgeryChains
public import Novikov.WallSurgery.Tori.Signature.BoxSum
public import Novikov.WallSurgery.Tori.Signature.CompactQuotient
public import Novikov.WallSurgery.Tori.Tools

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori.SurgeryTrace

open SmoothCobordism (closedModel)
open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

local instance instHausdorffSheet {d : ℕ} (M : ClosedOrientedManifold.{0} d) : T2Space M.space :=
  M.hausdorff

local instance instCompactSheet {d : ℕ} (M : ClosedOrientedManifold.{0} d) :
    CompactSpace M.space := M.compact

local instance instSecondCountableSheet {d : ℕ} (M : ClosedOrientedManifold.{0} d) :
    SecondCountableTopology M.space := M.secondCountable

theorem cylDim (m : ℕ) : 1 + (m + 1) = (m + 1) + 1 := by omega

abbrev Cyl (M : Type) := (Fin 1 → ℝ) × M

scoped instance {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (m + 1) → ℝ) M] :
    ChartedSpace (Fin (m + 1 + 1) → ℝ) (Cyl M) :=
  productChartedSpace (cylDim m) (X := Fin 1 → ℝ) (Y := M)

scoped instance {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (m + 1) → ℝ) M]
    [IsManifold (closedModel (m + 1)) ∞ M] : IsManifold (closedModel (m + 1 + 1)) ∞ (Cyl M) :=
  productChartedSpace_isManifold (cylDim m) (X := Fin 1 → ℝ) (Y := M)

section Cylinder

variable {m : ℕ} {M : Type}

def cylMk (h : ℝ) (x : M) : Cyl M := (fun _ => h, x)

def cylHeight (p : Cyl M) : ℝ := p.1 0

def cylBase (p : Cyl M) : M := p.2

theorem cylMk_eta (p : Cyl M) : cylMk (cylHeight p) (cylBase p) = p := by
  refine Prod.ext (funext fun i => ?_) rfl
  rw [Subsingleton.elim i 0]
  rfl

variable [TopologicalSpace M]

theorem continuous_cylHeight : Continuous (cylHeight : Cyl M → ℝ) :=
  (continuous_apply 0).comp (continuous_fst (X := Fin 1 → ℝ) (Y := M))

theorem continuous_cylBase : Continuous (cylBase : Cyl M → M) :=
  continuous_snd (X := Fin 1 → ℝ) (Y := M)

theorem continuous_cylMk : Continuous fun p : ℝ × M => (cylMk p.1 p.2 : Cyl M) :=
  (continuous_pi fun _ => continuous_fst).prodMk continuous_snd

variable [ChartedSpace (Fin (m + 1) → ℝ) M] [IsManifold (closedModel (m + 1)) ∞ M]

theorem contMDiff_cylBase :
    ContMDiff (closedModel (m + 1 + 1)) (closedModel (m + 1)) ∞ (cylBase : Cyl M → M) :=
  contMDiff_snd.comp (contMDiff_sideProd (cylDim m))

theorem contMDiff_cylHeight :
    ContMDiff (closedModel (m + 1 + 1)) 𝓘(ℝ, ℝ) ∞ (cylHeight : Cyl M → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contMDiff.comp
    (contMDiff_fst.comp (contMDiff_sideProd (cylDim m)))

omit [IsManifold (closedModel (m + 1)) ∞ M] in
theorem contMDiffAt_cylMk {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    {f : X → ℝ} {g : X → M} {x : X} (hf : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ f x)
    (hg : ContMDiffAt J (closedModel (m + 1)) ∞ g x) :
    ContMDiffAt J (closedModel (m + 1 + 1)) ∞ (fun y => (cylMk (f y) (g y) : Cyl M)) x :=
  (contMDiff_sideMk (cylDim m)).contMDiffAt.comp x
    ((contMDiffAt_pi_module_iff.2 fun _ => hf).prodMk hg)

end Cylinder

structure Trace (m r q : ℕ) where
  sheet : Bool → ClosedOrientedManifold.{0} (m + 1)
  smooth : ∀ b, IsSmoothAtlas (sheet b)
  box : ∀ b, C(Torus r × EuclideanSpace ℝ (Fin q), (sheet b).space)
  box_open : ∀ b, IsOpenEmbedding (box b)
  box_smooth : ∀ b, IsLocalDiffeomorph (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q)))
    (closedModel (m + 1)) ∞ fun t : (Fin r → ℝ) × EuclideanSpace ℝ (Fin q) =>
      box b (torusMk t.1, t.2)

namespace Trace

variable {m r q : ℕ} (T : Trace m r q)

abbrev Source := Σ b, (T.sheet b).space × I

def Rel (p p' : T.Source) : Prop :=
  p = p' ∨ p'.1 = (!p.1) ∧ ∃ z : Torus r × EuclideanSpace ℝ (Fin q), ‖z.2‖ ≤ 1 ∧
    p = ⟨p.1, T.box p.1 z, 1⟩ ∧ p' = ⟨p'.1, T.box p'.1 z, 1⟩

theorem box_eq_of_point {b : Bool} {z z' : Torus r × EuclideanSpace ℝ (Fin q)} {h h' : I}
    (e : (⟨b, T.box b z, h⟩ : T.Source) = ⟨b, T.box b z', h'⟩) : z = z' :=
  (T.box_open b).injective (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj e).2))

theorem equivalence : Equivalence T.Rel where
  refl _ := Or.inl rfl
  symm := by
    rintro p p' (rfl | ⟨hb, z, hz, h₁, h₂⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨by rw [hb, Bool.not_not], z, hz, h₂, h₁⟩
  trans := by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, w⟩ (h | ⟨hb, z, hz, h₁, h₂⟩) h'
    · rwa [h]
    rcases h' with h' | ⟨hc, z', -, h₃, h₄⟩
    · rw [← h']
      exact Or.inr ⟨hb, z, hz, h₁, h₂⟩
    change b = !a at hb
    change c = !b at hc
    obtain rfl : c = a := by rw [hc, hb, Bool.not_not]
    obtain rfl := T.box_eq_of_point (h₂.symm.trans h₃)
    exact Or.inl (h₁.trans h₄.symm)

def setoid : Setoid T.Source := ⟨T.Rel, T.equivalence⟩

abbrev Total := Quotient T.setoid

theorem isClosed_rel : IsClosed {p : T.Source × T.Source | T.setoid p.1 p.2} := by
  have e : {p : T.Source × T.Source | T.setoid p.1 p.2} = diagonal T.Source ∪
      ⋃ b : Bool, (fun z : Torus r × EuclideanSpace ℝ (Fin q) =>
        ((⟨b, T.box b z, 1⟩ : T.Source), (⟨!b, T.box (!b) z, 1⟩ : T.Source))) ''
          (univ ×ˢ closedBall 0 1) := by
    ext ⟨p, p'⟩
    constructor
    · rintro (h | ⟨hb, z, hz, h₁, h₂⟩)
      · exact Or.inl h
      · refine Or.inr (mem_iUnion.2 ⟨p.1, z, ⟨mem_univ _, mem_closedBall_zero_iff.2 hz⟩, ?_⟩)
        refine Prod.ext h₁.symm (Eq.trans ?_ h₂.symm)
        change p'.1 = (!p.1) at hb
        rw [hb]
    · rintro (h | h)
      · exact Or.inl h
      · obtain ⟨b, z, ⟨-, hz⟩, h⟩ := mem_iUnion.1 h
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        exact Or.inr ⟨rfl, z, mem_closedBall_zero_iff.1 hz, rfl, rfl⟩
  rw [e]
  refine isClosed_diagonal.union (isClosed_iUnion_of_finite fun b => ?_)
  refine ((isCompact_univ.prod (isCompact_closedBall _ _)).image ?_).isClosed
  exact (continuous_sigmaMk.comp ((T.box b).continuous.prodMk continuous_const)).prodMk
    (continuous_sigmaMk.comp ((T.box (!b)).continuous.prodMk continuous_const))

instance : CompactSpace T.Total := Quotient.compactSpace

instance : T2Space T.Total := CollarPinch.t2Space_quotient T.setoid T.isClosed_rel

instance : SecondCountableTopology T.Total :=
  CollarPinch.secondCountableTopology_quotient T.setoid T.isClosed_rel

def pt (b : Bool) (x : (T.sheet b).space) (h : ℝ) : T.Total :=
  Quotient.mk T.setoid ⟨b, x, projIcc 0 1 zero_le_one h⟩

theorem pt_coe (b : Bool) (x : (T.sheet b).space) (h : I) :
    T.pt b x h = Quotient.mk T.setoid ⟨b, x, h⟩ := by
  rw [pt, projIcc_val]

theorem continuous_pt (b : Bool) :
    Continuous fun p : (T.sheet b).space × ℝ => T.pt b p.1 p.2 := by
  have inclusion : Continuous (@Sigma.mk Bool (fun b => (T.sheet b).space × I) b) :=
    continuous_sigmaMk
  exact continuous_quotient_mk'.comp
    (inclusion.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))

theorem isOpen_total {U : Set T.Total}
    (h : ∀ b, IsOpen {p : (T.sheet b).space × I | T.pt b p.1 p.2 ∈ U}) : IsOpen U := by
  refine isQuotientMap_quotient_mk'.isOpen_preimage.1 (isOpen_sigma_iff.2 fun b => ?_)
  have e : Sigma.mk b ⁻¹' (Quotient.mk T.setoid ⁻¹' U) =
      {p : (T.sheet b).space × I | T.pt b p.1 p.2 ∈ U} := by
    ext ⟨x, t⟩
    change _ ↔ T.pt b x t ∈ U
    rw [T.pt_coe]
    rfl
  exact e ▸ h b

theorem pt_eq_iff {b b' : Bool} {x : (T.sheet b).space} {y : (T.sheet b').space} {h k : ℝ}
    (hh : h ∈ Icc (0 : ℝ) 1) (hk : k ∈ Icc (0 : ℝ) 1) :
    T.pt b x h = T.pt b' y k ↔
      (⟨b, x, ⟨h, hh⟩⟩ : T.Source) = ⟨b', y, ⟨k, hk⟩⟩ ∨
        b' = (!b) ∧ h = 1 ∧ k = 1 ∧ ∃ z : Torus r × EuclideanSpace ℝ (Fin q), ‖z.2‖ ≤ 1 ∧
          x = T.box b z ∧ y = T.box b' z := by
  rw [pt, pt, projIcc_of_mem zero_le_one hh, projIcc_of_mem zero_le_one hk]
  refine Quotient.eq.trans (or_congr_right ?_)
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨z, hz, h₁, h₂⟩
    have e₁ := eq_of_heq (Sigma.mk.inj h₁).2
    have e₂ := eq_of_heq (Sigma.mk.inj h₂).2
    exact ⟨congrArg (fun p : (T.sheet b).space × I => (p.2 : ℝ)) e₁,
      congrArg (fun p : (T.sheet b').space × I => (p.2 : ℝ)) e₂, z, hz,
      congrArg Prod.fst e₁, congrArg Prod.fst e₂⟩
  · rintro ⟨rfl, rfl, z, hz, rfl, rfl⟩
    exact ⟨z, hz, rfl, rfl⟩

theorem pt_eq_same {b : Bool} {x y : (T.sheet b).space} {h k : ℝ}
    (hh : h ∈ Icc (0 : ℝ) 1) (hk : k ∈ Icc (0 : ℝ) 1) :
    T.pt b x h = T.pt b y k ↔ x = y ∧ h = k := by
  rw [T.pt_eq_iff hh hk]
  constructor
  · rintro (e | ⟨e, -⟩)
    · have e' := eq_of_heq (Sigma.mk.inj e).2
      exact ⟨congrArg Prod.fst e', congrArg (fun p : (T.sheet b).space × I => (p.2 : ℝ)) e'⟩
    · exact absurd e (Bool.not_ne_self b).symm
  · rintro ⟨rfl, rfl⟩
    exact Or.inl rfl

theorem pt_eq_other {b c : Bool} (hc : c ≠ b) {x : (T.sheet b).space} {y : (T.sheet c).space}
    {h k : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (hk : k ∈ Icc (0 : ℝ) 1) :
    T.pt b x h = T.pt c y k ↔ h = 1 ∧ k = 1 ∧
      ∃ z : Torus r × EuclideanSpace ℝ (Fin q), ‖z.2‖ ≤ 1 ∧ x = T.box b z ∧ y = T.box c z := by
  rw [T.pt_eq_iff hh hk]
  constructor
  · rintro (e | ⟨-, e⟩)
    · exact absurd (Sigma.mk.inj e).1.symm hc
    · exact e
  · exact fun e => Or.inr ⟨Bool.eq_not_of_ne hc, e⟩

def lift {S : Type} [TopologicalSpace S] (a : ∀ b, C((T.sheet b).space, S))
    (ha : ∀ b z, ‖z.2‖ ≤ 1 → a b (T.box b z) = a (!b) (T.box (!b) z)) : C(T.Total, S) :=
  ⟨Quotient.lift (fun p : T.Source => a p.1 p.2.1) (by
    rintro p p' (h | ⟨hb, z, hz, h₁, h₂⟩)
    · rw [h]
    · obtain ⟨b, u⟩ := p
      obtain ⟨c, v⟩ := p'
      change c = !b at hb
      subst hb
      have e₁ := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h₁).2)
      have e₂ := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h₂).2)
      change a b u.1 = a (!b) v.1
      change u.1 = _ at e₁
      change v.1 = _ at e₂
      rw [e₁, e₂]
      exact ha b z hz),
    continuous_quot_lift _ (continuous_sigma fun b => (a b).continuous.comp continuous_fst)⟩

def core (b : Bool) : Set (T.sheet b).space := openBox (T.sheet b) (T.box b) 1

theorem box_mem_openBox {b : Bool} {z : Torus r × EuclideanSpace ℝ (Fin q)} {ρ : ℝ} :
    T.box b z ∈ openBox (T.sheet b) (T.box b) ρ ↔ ‖z.2‖ < ρ := by
  constructor
  · rintro ⟨w, ⟨-, hw⟩, e⟩
    rw [← (T.box_open b).injective e]
    exact mem_ball_zero_iff.1 hw
  · exact fun h => ⟨z, ⟨mem_univ _, mem_ball_zero_iff.2 h⟩, rfl⟩

theorem isOpen_core (b : Bool) : IsOpen (T.core b) :=
  (T.box_open b).isOpenMap _ (isOpen_univ.prod isOpen_ball)

theorem core_subset_range (b : Bool) : T.core b ⊆ range (T.box b) := image_subset_range _ _

def transfer (b c : Bool) (x : (T.sheet b).space) : (T.sheet c).space :=
  T.box c (invFun (T.box b) x)

theorem transfer_box (b c : Bool) (z : Torus r × EuclideanSpace ℝ (Fin q)) :
    T.transfer b c (T.box b z) = T.box c z := by
  rw [transfer, leftInverse_invFun (T.box_open b).injective z]

theorem transfer_mem_core {b c : Bool} {x : (T.sheet b).space} (hx : x ∈ T.core b) :
    T.transfer b c x ∈ T.core c := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [T.transfer_box]
  exact ⟨z, hz, rfl⟩

theorem transfer_transfer {b c : Bool} {x : (T.sheet b).space} (hx : x ∈ T.core b) :
    T.transfer c b (T.transfer b c x) = x := by
  obtain ⟨z, -, rfl⟩ := hx
  rw [T.transfer_box, T.transfer_box]

theorem pt_transfer {b c : Bool} (hc : c ≠ b) {x : (T.sheet b).space} (hx : x ∈ T.core b) :
    T.pt c (T.transfer b c x) 1 = T.pt b x 1 := by
  obtain ⟨z, ⟨-, hz⟩, rfl⟩ := hx
  rw [T.transfer_box]
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  exact (T.pt_eq_other hc.symm one one).2
    ⟨rfl, rfl, z, (mem_ball_zero_iff.1 hz).le, rfl, rfl⟩

theorem exists_torusLift (x : Torus r) : ∃ t : Fin r → ℝ, torusMk t = x := by
  choose t ht using fun i => QuotientAddGroup.mk_surjective (x i)
  exact ⟨t, funext ht⟩

theorem isLocalDiffeomorphAt_transfer (b c : Bool) {x : (T.sheet b).space}
    (hx : x ∈ range (T.box b)) :
    IsLocalDiffeomorphAt (closedModel (m + 1)) (closedModel (m + 1)) ∞ (T.transfer b c) x := by
  obtain ⟨⟨s, w⟩, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := exists_torusLift s
  have hb := T.box_smooth b (t, w)
  set Λ := hb.localInverse with hΛ
  have value : Λ (T.box b (torusMk t, w)) = (t, w) :=
    hb.localInverse_left_inv hb.localInverse_mem_target
  have first := hb.localInverse_isLocalDiffeomorphAt
  have second := T.box_smooth c (Λ (T.box b (torusMk t, w)))
  refine isLocalDiffeomorphAt_congr (IsLocalDiffeomorphAt.comp (K := closedModel (m + 1))
    (P := (T.sheet c).space) first second) ?_
  have near : ∀ᶠ y in 𝓝 (T.box b (torusMk t, w)),
      T.box b (torusMk (Λ y).1, (Λ y).2) = y := hb.localInverse_eventuallyEq_right
  filter_upwards [near] with y hy
  change T.transfer b c y = T.box c (torusMk (Λ y).1, (Λ y).2)
  conv_lhs => rw [← hy]
  exact T.transfer_box _ _ _

theorem continuousOn_transfer (b c : Bool) : ContinuousOn (T.transfer b c) (range (T.box b)) :=
  fun _ hx => (T.isLocalDiffeomorphAt_transfer b c hx).contMDiffAt.continuousAt.continuousWithinAt

def boundary : Set T.Total :=
  {z | ∃ b x, z = T.pt b x 0} ∪ {z | ∃ b x, x ∉ T.core b ∧ z = T.pt b x 1}

def piece (b : Bool) : Opens (Cyl (T.sheet b).space) :=
  ⟨{p | 0 < cylHeight p ∧ (cylHeight p < 1 ∨ cylBase p ∈ T.core b ∧ cylHeight p < 2)},
    (isOpen_lt continuous_const continuous_cylHeight).inter
      ((isOpen_lt continuous_cylHeight continuous_const).union
        (((T.isOpen_core b).preimage continuous_cylBase).inter
          (isOpen_lt continuous_cylHeight continuous_const)))⟩

def collapse (b : Bool) (p : Cyl (T.sheet b).space) : T.Total :=
  if cylHeight p ≤ 1 then T.pt b (cylBase p) (cylHeight p)
  else T.pt (!b) (T.transfer b (!b) (cylBase p)) (2 - cylHeight p)

theorem collapse_of_le {b : Bool} {p : Cyl (T.sheet b).space} (h : cylHeight p ≤ 1) :
    T.collapse b p = T.pt b (cylBase p) (cylHeight p) := ite_eq_left h

theorem collapse_of_lt {b : Bool} {p : Cyl (T.sheet b).space} (h : 1 < cylHeight p) :
    T.collapse b p = T.pt (!b) (T.transfer b (!b) (cylBase p)) (2 - cylHeight p) :=
  ite_eq_right (not_le.2 h)

theorem mem_core_of_lt {b : Bool} {p : Cyl (T.sheet b).space} (hp : p ∈ T.piece b)
    (h : 1 ≤ cylHeight p) : cylBase p ∈ T.core b := by
  rcases hp.2 with h' | h'
  · exact absurd h' (not_lt.2 h)
  · exact h'.1

theorem lt_two {b : Bool} {p : Cyl (T.sheet b).space} (hp : p ∈ T.piece b) : cylHeight p < 2 := by
  rcases hp.2 with h | h
  · exact h.trans one_lt_two
  · exact h.2

theorem height_mem {b : Bool} {p : Cyl (T.sheet b).space} (hp : p ∈ T.piece b)
    (h : cylHeight p ≤ 1) : cylHeight p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, h⟩

theorem height_mem' {b : Bool} {p : Cyl (T.sheet b).space} (hp : p ∈ T.piece b)
    (h : 1 < cylHeight p) : 2 - cylHeight p ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [T.lt_two hp], by linarith⟩

theorem collapse_notMem_boundary {b : Bool} {p : Cyl (T.sheet b).space} (hp : p ∈ T.piece b) :
    T.collapse b p ∉ T.boundary := by
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have pos := hp.1
  have level (c : Bool) (y : (T.sheet c).space) (b' : Bool) (x : (T.sheet b').space) (h k : ℝ)
      (hh : h ∈ Icc (0 : ℝ) 1) (hk : k ∈ Icc (0 : ℝ) 1) (e : T.pt b' x h = T.pt c y k) :
      h = k := by
    rcases (T.pt_eq_iff hh hk).1 e with e | ⟨-, e₁, e₂, -⟩
    · obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      exact congrArg (fun p : (T.sheet b').space × I => (p.2 : ℝ)) (eq_of_heq e)
    · rw [e₁, e₂]
  rintro (⟨c, y, e⟩ | ⟨c, y, hy, e⟩)
  · rcases le_or_gt (cylHeight p) 1 with h | h
    · rw [T.collapse_of_le h] at e
      exact pos.ne' (level c y _ _ _ _ (T.height_mem hp h) zero e)
    · rw [T.collapse_of_lt h] at e
      have := level c y _ _ _ _ (T.height_mem' hp h) zero e
      linarith [T.lt_two hp]
  · rcases le_or_gt (cylHeight p) 1 with h | h
    · rw [T.collapse_of_le h] at e
      have e₁ := level c y _ _ _ _ (T.height_mem hp h) one e
      have mem := T.mem_core_of_lt hp e₁.ge
      rcases (T.pt_eq_iff (T.height_mem hp h) one).1 e with e' | ⟨-, -, -, z, -, hx, hy'⟩
      · obtain ⟨rfl, e'⟩ := Sigma.mk.inj e'
        have : cylBase p = y :=
          congrArg (fun p : (T.sheet b).space × I => p.1) (eq_of_heq e')
        exact hy (this ▸ mem)
      · rw [hx] at mem
        refine hy ?_
        rw [hy']
        exact T.box_mem_openBox.2 (T.box_mem_openBox.1 mem)
    · rw [T.collapse_of_lt h] at e
      have := level c y _ _ _ _ (T.height_mem' hp h) one e
      linarith

theorem collapse_eq_same {b : Bool} {p p' : Cyl (T.sheet b).space} (hp : p ∈ T.piece b)
    (hp' : p' ∈ T.piece b) (e : T.collapse b p = T.collapse b p') : p = p' := by
  suffices h : cylBase p = cylBase p' ∧ cylHeight p = cylHeight p' by
    rw [← cylMk_eta p, ← cylMk_eta p', h.1, h.2]
  have nb : (!b) ≠ b := Bool.not_ne_self b
  rcases le_or_gt (cylHeight p) 1 with h | h <;> rcases le_or_gt (cylHeight p') 1 with h' | h'
  · rw [T.collapse_of_le h, T.collapse_of_le h'] at e
    exact (T.pt_eq_same (T.height_mem hp h) (T.height_mem hp' h')).1 e
  · rw [T.collapse_of_le h, T.collapse_of_lt h'] at e
    have := ((T.pt_eq_other nb (T.height_mem hp h) (T.height_mem' hp' h')).1 e).2.1
    linarith
  · rw [T.collapse_of_lt h, T.collapse_of_le h'] at e
    have := ((T.pt_eq_other nb (T.height_mem hp' h') (T.height_mem' hp h)).1 e.symm).2.1
    linarith
  · rw [T.collapse_of_lt h, T.collapse_of_lt h'] at e
    have e' := (T.pt_eq_same (T.height_mem' hp h) (T.height_mem' hp' h')).1 e
    refine ⟨?_, by linarith [e'.2]⟩
    rw [← T.transfer_transfer (c := !b) (T.mem_core_of_lt hp h.le), e'.1,
      T.transfer_transfer (T.mem_core_of_lt hp' h'.le)]

def swap (b c : Bool) (p : Cyl (T.sheet b).space) : Cyl (T.sheet c).space :=
  cylMk (2 - cylHeight p) (T.transfer b c (cylBase p))

theorem swap_mem_piece {b c : Bool} {p : Cyl (T.sheet b).space} (hp : p ∈ T.piece b)
    (h : cylBase p ∈ T.core b) : T.swap b c p ∈ T.piece c := by
  refine ⟨show 0 < 2 - cylHeight p by linarith [T.lt_two hp], Or.inr ⟨T.transfer_mem_core h, ?_⟩⟩
  change 2 - cylHeight p < 2
  linarith [hp.1]

theorem eq_swap_of_collapse_eq {b c : Bool} (hc : c = !b) {p : Cyl (T.sheet b).space}
    {p' : Cyl (T.sheet c).space} (hp : p ∈ T.piece b) (hp' : p' ∈ T.piece c)
    (e : T.collapse b p = T.collapse c p') : cylBase p ∈ T.core b ∧ p' = T.swap b c p := by
  suffices h : cylBase p ∈ T.core b ∧ cylBase p' = T.transfer b c (cylBase p) ∧
      cylHeight p' = 2 - cylHeight p by
    refine ⟨h.1, ?_⟩
    rw [swap, ← cylMk_eta p', h.2.1, h.2.2]
  have cb : c ≠ b := hc ▸ Bool.not_ne_self b
  have bc : (!c) = b := by rw [hc, Bool.not_not]
  rcases le_or_gt (cylHeight p) 1 with h | h <;> rcases le_or_gt (cylHeight p') 1 with h' | h'
  · rw [T.collapse_of_le h, T.collapse_of_le h'] at e
    obtain ⟨h₁, h₂, z, -, hx, hy⟩ :=
      (T.pt_eq_other cb (T.height_mem hp h) (T.height_mem hp' h')).1 e
    have mem := T.mem_core_of_lt hp h₁.ge
    refine ⟨mem, ?_, by rw [h₁, h₂]; norm_num⟩
    rw [hx, hy, T.transfer_box]
  · have mem' := T.mem_core_of_lt hp' h'.le
    have e' : T.pt b (cylBase p) (cylHeight p) =
        T.pt b (T.transfer c b (cylBase p')) (2 - cylHeight p') := by
      rw [T.collapse_of_le h, T.collapse_of_lt h'] at e
      subst hc
      cases b <;> exact e
    have e'' := (T.pt_eq_same (T.height_mem hp h) (T.height_mem' hp' h')).1 e'
    have mem : cylBase p ∈ T.core b := e''.1 ▸ T.transfer_mem_core mem'
    refine ⟨mem, ?_, by linarith [e''.2]⟩
    rw [e''.1, T.transfer_transfer mem']
  · have mem := T.mem_core_of_lt hp h.le
    have e' : T.pt c (T.transfer b c (cylBase p)) (2 - cylHeight p) =
        T.pt c (cylBase p') (cylHeight p') := by
      rw [T.collapse_of_lt h, T.collapse_of_le h'] at e
      subst hc
      exact e
    have e'' := (T.pt_eq_same (T.height_mem' hp h) (T.height_mem hp' h')).1 e'
    exact ⟨mem, e''.1.symm, e''.2.symm⟩
  · have e' : T.pt c (T.transfer b c (cylBase p)) (2 - cylHeight p) =
        T.pt b (T.transfer c b (cylBase p')) (2 - cylHeight p') := by
      rw [T.collapse_of_lt h, T.collapse_of_lt h'] at e
      subst hc
      cases b <;> exact e
    have := ((T.pt_eq_other cb.symm (T.height_mem' hp h) (T.height_mem' hp' h')).1 e').1
    linarith

theorem collapse_swap {b c : Bool} (hc : c = !b) {p : Cyl (T.sheet b).space}
    (hp : p ∈ T.piece b) (h : cylBase p ∈ T.core b) :
    T.collapse c (T.swap b c p) = T.collapse b p := by
  have cb : c ≠ b := hc ▸ Bool.not_ne_self b
  have height : cylHeight (T.swap b c p) = 2 - cylHeight p := rfl
  have base : cylBase (T.swap b c p) = T.transfer b c (cylBase p) := rfl
  have bc : (!c) = b := by rw [hc, Bool.not_not]
  rcases lt_trichotomy (cylHeight p) 1 with h' | h' | h'
  · rw [T.collapse_of_le h'.le, T.collapse_of_lt (by rw [height]; linarith), height, base]
    have e : T.pt b (T.transfer c b (T.transfer b c (cylBase p))) (2 - (2 - cylHeight p)) =
        T.pt b (cylBase p) (cylHeight p) := by
      rw [T.transfer_transfer h, sub_sub_cancel]
    subst hc
    cases b <;> exact e
  · rw [T.collapse_of_le h'.le, T.collapse_of_le (by rw [height]; linarith), height, base, h',
      show (2 : ℝ) - 1 = 1 by norm_num]
    exact T.pt_transfer cb h
  · rw [T.collapse_of_lt h', T.collapse_of_le (by rw [height]; linarith), height, base]
    subst hc
    rfl

theorem continuousOn_collapse (b : Bool) : ContinuousOn (T.collapse b) (T.piece b) := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have low : Continuous fun v : Cyl (T.sheet b).space =>
      T.pt b (cylBase v) (cylHeight v) :=
    (T.continuous_pt b).comp (continuous_cylBase.prodMk continuous_cylHeight)
  rcases lt_or_ge (cylHeight p) 1 with h | h
  · refine low.continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_cylHeight continuous_const).mem_nhds h] with v hv
    exact (T.collapse_of_le (le_of_lt hv)).symm
  have mem := T.mem_core_of_lt hp h
  set O : Set (Cyl (T.sheet b).space) := cylBase ⁻¹' T.core b with hO
  have Oo : IsOpen O := (T.isOpen_core b).preimage continuous_cylBase
  refine ContinuousOn.continuousAt (s := O) ?_ (Oo.mem_nhds mem)
  have high : ContinuousOn (fun v : Cyl (T.sheet b).space =>
      T.pt (!b) (T.transfer b (!b) (cylBase v)) (2 - cylHeight v)) O :=
    (T.continuous_pt (!b)).comp_continuousOn
      (((T.continuousOn_transfer b (!b)).comp continuous_cylBase.continuousOn
        fun v hv => T.core_subset_range b hv).prodMk
        (continuous_const.sub continuous_cylHeight).continuousOn)
  refine ContinuousOn.if' (fun v hv => ?_) (fun v hv => ?_) (low.continuousOn) (high.mono
    inter_subset_left)
  all_goals
    have e : cylHeight v = 1 := frontier_le_subset_eq continuous_cylHeight continuous_const hv.2
    have glue : T.pt (!b) (T.transfer b (!b) (cylBase v)) (2 - cylHeight v) =
        T.pt b (cylBase v) (cylHeight v) := by
      rw [e, show (2 : ℝ) - 1 = 1 by norm_num]
      exact T.pt_transfer (Bool.not_ne_self b) hv.1
  · rw [ite_eq_left (le_of_eq e)]
    exact tendsto_nhdsWithin_of_tendsto_nhds low.continuousAt
  · rw [ite_eq_left (le_of_eq e), ← glue]
    exact (high.continuousWithinAt hv.1).mono inter_subset_left

theorem isOpen_image_collapse (b : Bool) {O : Set (Cyl (T.sheet b).space)} (hO : IsOpen O)
    (sub : O ⊆ T.piece b) : IsOpen (T.collapse b '' O) := by
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine T.isOpen_total fun c => ?_
  rcases Bool.eq_or_eq_not c b with rfl | hc
  · have e : {p : (T.sheet c).space × I | T.pt c p.1 p.2 ∈ T.collapse c '' O} =
        (fun p : (T.sheet c).space × I => (cylMk p.2 p.1 : Cyl (T.sheet c).space)) ⁻¹' O := by
      ext ⟨x, t⟩
      constructor
      · rintro ⟨v, hv, e⟩
        have nc : (!c) ≠ c := Bool.not_ne_self c
        rcases le_or_gt (cylHeight v) 1 with h | h
        · rw [T.collapse_of_le h] at e
          obtain ⟨h₁, h₂⟩ := (T.pt_eq_same (T.height_mem (sub hv) h) t.2).1 e
          change cylMk (t : ℝ) x ∈ O
          have h₃ : cylBase v = x := h₁
          rwa [← h₃, ← h₂, cylMk_eta]
        · rw [T.collapse_of_lt h] at e
          have := ((T.pt_eq_other nc t.2 (T.height_mem' (sub hv) h)).1 e.symm).2.1
          linarith
      · exact fun h => ⟨_, h, T.collapse_of_le (p := cylMk (t : ℝ) x) t.2.2⟩
    rw [e]
    exact hO.preimage (continuous_cylMk.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))
  · have bc : (!c) = b := by rw [hc, Bool.not_not]
    have cb : c ≠ b := hc ▸ Bool.not_ne_self b
    set F : (T.sheet c).space × I → Cyl (T.sheet b).space :=
      fun p => cylMk (2 - (p.2 : ℝ)) (T.transfer c b p.1) with hF
    have e : {p : (T.sheet c).space × I | T.pt c p.1 p.2 ∈ T.collapse b '' O} =
        (Prod.fst ⁻¹' T.core c) ∩ F ⁻¹' O := by
      ext ⟨y, t⟩
      constructor
      · rintro ⟨v, hv, e⟩
        rcases le_or_gt (cylHeight v) 1 with h | h
        · rw [T.collapse_of_le h] at e
          obtain ⟨h₁, h₂, z, -, hx, hy⟩ :=
            (T.pt_eq_other cb (T.height_mem (sub hv) h) t.2).1 e
          have mem := T.mem_core_of_lt (sub hv) h₁.ge
          rw [hx] at mem
          replace hy : y = T.box c z := hy
          have zc : y ∈ T.core c := by
            rw [hy]
            exact T.box_mem_openBox.2 (T.box_mem_openBox.1 mem)
          refine ⟨zc, ?_⟩
          change cylMk (2 - (t : ℝ)) (T.transfer c b y) ∈ O
          rwa [hy, T.transfer_box, ← hx, show (2 : ℝ) - (t : ℝ) = cylHeight v by
            rw [h₁, h₂]; norm_num, cylMk_eta]
        · have mem := T.mem_core_of_lt (sub hv) h.le
          have e' : T.pt c (T.transfer b c (cylBase v)) (2 - cylHeight v) = T.pt c y t := by
            rw [T.collapse_of_lt h] at e
            subst hc
            exact e
          obtain ⟨h₁, h₂⟩ := (T.pt_eq_same (T.height_mem' (sub hv) h) t.2).1 e'
          refine ⟨h₁ ▸ T.transfer_mem_core mem, ?_⟩
          change cylMk (2 - (t : ℝ)) (T.transfer c b y) ∈ O
          rwa [← h₁, ← h₂, T.transfer_transfer mem, sub_sub_cancel, cylMk_eta]
      · rintro ⟨hy, h⟩
        refine ⟨_, h, ?_⟩
        change y ∈ T.core c at hy
        have height : cylHeight (F (y, t)) = 2 - (t : ℝ) := rfl
        have base : cylBase (F (y, t)) = T.transfer c b y := rfl
        change T.collapse b (F (y, t)) = T.pt c y t
        rcases lt_or_eq_of_le t.2.2 with ht | ht
        · rw [T.collapse_of_lt (by rw [height]; linarith), height, base, sub_sub_cancel]
          have e : T.pt c (T.transfer b c (T.transfer c b y)) t = T.pt c y t := by
            rw [T.transfer_transfer hy]
          subst hc
          exact e
        · rw [T.collapse_of_le (by rw [height, ht]; norm_num), height, base, ht,
            show (2 : ℝ) - 1 = 1 by norm_num]
          exact T.pt_transfer cb.symm hy
    rw [e]
    have cont : ContinuousOn F (Prod.fst ⁻¹' T.core c) :=
      continuous_cylMk.comp_continuousOn
        ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).continuousOn.prodMk
          ((T.continuousOn_transfer c b).comp continuous_fst.continuousOn
            fun p hp => T.core_subset_range c hp))
    exact cont.isOpen_inter_preimage ((T.isOpen_core c).preimage continuous_fst) hO

theorem exists_collapse_eq {z : T.Total} (hz : z ∉ T.boundary) :
    ∃ b, ∃ p ∈ T.piece b, T.collapse b p = z := by
  obtain ⟨⟨b, x, t⟩, rfl⟩ := Quotient.mk_surjective z
  have e : (Quotient.mk T.setoid ⟨b, x, t⟩ : T.Total) = T.pt b x t := (T.pt_coe b x t).symm
  have t0 : 0 < (t : ℝ) := by
    refine t.2.1.lt_of_ne fun h => hz (Or.inl ⟨b, x, ?_⟩)
    rw [e, ← h]
  have mem : (cylMk (t : ℝ) x : Cyl (T.sheet b).space) ∈ T.piece b := by
    refine ⟨t0, ?_⟩
    rcases lt_or_eq_of_le t.2.2 with h | h
    · exact Or.inl h
    refine Or.inr ⟨by_contra fun hx => hz (Or.inr ⟨b, x, hx, ?_⟩), ?_⟩
    · rw [e, h]
    · change (t : ℝ) < 2
      rw [h]
      exact one_lt_two
  exact ⟨b, _, mem, (T.collapse_of_le (p := cylMk (t : ℝ) x) t.2.2).trans e.symm⟩

end Trace

end Novikov.WallSurgery.Tori.SurgeryTrace
