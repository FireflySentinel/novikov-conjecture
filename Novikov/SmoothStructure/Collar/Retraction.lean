module

public import Novikov.HomotopySphere.Collar
public import Novikov.Microbundle.Coloring
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Geometry.Manifold.Algebra.Structures

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.Collaring

open Novikov.HomotopySphere
open SmoothCobordism (closedModel)

theorem eventuallyEq_symm_of_eqOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {e e' : OpenPartialHomeomorph X Y} (he : EqOn f e e.source)
    (he' : EqOn f e' e'.source) {y : Y} (hy : y ∈ e.target) (hy' : y ∈ e'.target)
    (h : e.symm y = e'.symm y) : e.symm =ᶠ[𝓝 y] e'.symm := by
  have m : e'.symm y ∈ e.source := h ▸ e.map_target hy
  have c : ∀ᶠ z in 𝓝 y, e'.symm z ∈ e.source :=
    (e'.continuousAt_symm hy').preimage_mem_nhds (e.open_source.mem_nhds m)
  filter_upwards [c, e'.open_target.mem_nhds hy'] with z hz hz'
  have s := e'.map_target hz'
  have : e (e'.symm z) = z := by
    rw [← he hz, he' s, e'.right_inv hz']
  conv_lhs => rw [← this]
  exact e.left_inv hz

theorem exists_isOpenEmbedding_nhds {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {f : X → Y} {A : Set X} (hA : IsEmbedding (A.domRestrict f))
    (loc : ∀ a ∈ A, ∃ e : OpenPartialHomeomorph X Y, a ∈ e.source ∧ EqOn f e e.source) :
    ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ IsOpenEmbedding (V.domRestrict f) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨∅, isOpen_empty, fun a _ => (hX.false a).elim, ?_⟩
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_of_const fun a _ => (hX.false a.1).elim) (fun a _ _ => (hX.false a.1).elim)
      fun s _ => by
        rw [show s = ∅ from eq_empty_of_forall_notMem fun a _ => hX.false a.1, image_empty]
        exact isOpen_empty
  choose e ae fe using fun a : A => loc a.1 a.2
  have data : ∀ a : A, ∃ O : Set Y, IsOpen O ∧ f a.1 ∈ O ∧ O ⊆ (e a).target ∧
      ∀ b : A, f b.1 ∈ O → b.1 ∈ (e a).source := by
    intro a
    obtain ⟨G, Go, hG⟩ := hA.isInducing.isOpen_iff.1
      ((e a).open_source.preimage (continuous_subtype_val (p := (· ∈ A))))
    have mem : ∀ b : A, f b.1 ∈ G ↔ b.1 ∈ (e a).source := fun b => Set.ext_iff.1 hG b
    refine ⟨G ∩ (e a).target, Go.inter (e a).open_target, ⟨(mem a).2 (ae a), ?_⟩,
      inter_subset_right, fun b hb => (mem b).1 hb.1⟩
    rw [fe a (ae a)]
    exact (e a).map_source (ae a)
  choose O Oo fO Ot OA using data
  set Ω : Set Y := ⋃ a, O a with hΩ
  have Ωo : IsOpen Ω := isOpen_iUnion Oo
  obtain ⟨P, Po, Pc, Plf, PO⟩ := precise_refinement
    (fun a : A => (Subtype.val ⁻¹' O a : Set Ω)) (fun a => (Oo a).preimage continuous_subtype_val)
    (eq_univ_of_forall fun y => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 y.2
      exact mem_iUnion.2 ⟨a, ha⟩)
  obtain ⟨F, Fc, Fcl, FP⟩ := exists_iUnion_eq_closed_subset Po (fun y => Plf.point_finite y) Pc
  have Flf : LocallyFinite F := Plf.subset FP
  have FO : ∀ a, ∀ y ∈ F a, y.1 ∈ O a := fun a y hy => PO a (FP a hy)
  set G : Set Ω := {y | ∀ a b, y ∈ F a → y ∈ F b → (e a).symm y.1 = (e b).symm y.1} with hG
  have nbr : ∀ y : Ω, ∀ᶠ z in 𝓝 y, ∀ a, z ∈ F a → y ∈ F a := by
    intro y
    obtain ⟨N, hN, fin⟩ := Flf y
    set Z : Set Ω := ⋃ a ∈ {a | (F a ∩ N).Nonempty ∧ y ∉ F a}, F a with hZ
    have Zc : IsClosed Z :=
      (fin.subset fun a (h : (F a ∩ N).Nonempty ∧ y ∉ F a) => h.1).isClosed_biUnion
        fun a _ => Fcl a
    have yZ : y ∉ Z := fun h => by
      obtain ⟨a, ha, hy⟩ := mem_iUnion₂.1 h
      exact ha.2 hy
    filter_upwards [hN, Zc.isOpen_compl.mem_nhds yZ] with z zN zZ a za
    by_contra h
    exact zZ (mem_iUnion₂.2 ⟨a, ⟨⟨z, za, zN⟩, h⟩, za⟩)
  have pf : ∀ y : Ω, {a | y ∈ F a}.Finite := fun y => Flf.point_finite y
  have agree : ∀ y : Ω, ∀ a b : A, y ∈ F a → y ∈ F b → (e a).symm y.1 = (e b).symm y.1 →
      ∀ᶠ z in 𝓝 y, (e a).symm z.1 = (e b).symm z.1 := by
    intro y a b ha hb h
    exact continuous_subtype_val.continuousAt.eventually
      (eventuallyEq_symm_of_eqOn (fe a) (fe b) (Ot a (FO a y ha)) (Ot b (FO b y hb)) h)
  have AG : ∀ a : A, ∀ y : Ω, y.1 = f a.1 → y ∈ interior G := by
    intro a₀ y hy
    refine mem_interior_iff_mem_nhds.2 ?_
    have val : ∀ a, y ∈ F a → (e a).symm y.1 = a₀.1 := by
      intro a ha
      have m : a₀.1 ∈ (e a).source := OA a a₀ (hy ▸ FO a y ha)
      rw [hy, fe a m]
      exact (e a).left_inv m
    have all : ∀ᶠ z in 𝓝 y, ∀ a ∈ {a | y ∈ F a}, ∀ b ∈ {a | y ∈ F a},
        (e a).symm z.1 = (e b).symm z.1 := by
      refine (pf y).eventually_all.2 fun a ha => (pf y).eventually_all.2 fun b hb => ?_
      exact agree y a b ha hb ((val a ha).trans (val b hb).symm)
    filter_upwards [all, nbr y] with z h1 h2 a b za zb
    exact h1 a (h2 a za) b (h2 b zb)
  have cov : ∀ y : Ω, ∃ a, y ∈ F a := fun y => mem_iUnion.1 (Fc.symm ▸ mem_univ y)
  choose idx hidx using cov
  set s : Y → X := fun y =>
    if h : y ∈ Ω then (e (idx ⟨y, h⟩)).symm y else Classical.choice hX with hs
  set W : Set Y := Subtype.val '' interior G with hW
  have Wo : IsOpen W := Ωo.isOpenMap_subtype_val _ isOpen_interior
  have WΩ : W ⊆ Ω := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have sv : ∀ y : Ω, s y.1 = (e (idx y)).symm y.1 := fun y => dite_eq_left y.2
  have loc_s : ∀ w ∈ W, ∃ a : A, w ∈ (e a).target ∧ s w = (e a).symm w ∧
      ∀ᶠ z in 𝓝 w, s z = (e a).symm z := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨idx y, Ot _ (FO _ y (hidx y)), sv y, ?_⟩
    have all : ∀ᶠ z in 𝓝 y, ∀ a ∈ {a | y ∈ F a}, (e a).symm z.1 = (e (idx y)).symm z.1 := by
      refine (pf y).eventually_all.2 fun a ha => ?_
      exact agree y a (idx y) ha (hidx y) (interior_subset hy a (idx y) ha (hidx y))
    have ev : ∀ᶠ z in 𝓝 y, s z.1 = (e (idx y)).symm z.1 := by
      filter_upwards [all, nbr y] with z h1 h2
      rw [sv z]
      exact h1 _ (h2 _ (hidx z))
    rw [← Ωo.isOpenEmbedding_subtypeVal.map_nhds_eq y]
    exact eventually_map.2 ev
  have fs : ∀ w ∈ W, f (s w) = w := by
    intro w hw
    obtain ⟨a, ht, hsw, -⟩ := loc_s w hw
    rw [hsw, fe a ((e a).map_target ht), (e a).right_inv ht]
  set V : Set X := s '' W with hV
  have img : ∀ w ∈ W, ∃ a : A, ∃ N : Set X, IsOpen N ∧ s w ∈ N ∧ N ⊆ V ∧ N ⊆ (e a).source := by
    intro w hw
    obtain ⟨a, ht, hsw, ev⟩ := loc_s w hw
    obtain ⟨N, hN, No, wN⟩ := _root_.eventually_nhds_iff.1
      (ev.and ((Wo.eventually_mem hw).and ((e a).open_target.eventually_mem ht)))
    have Nt : N ⊆ (e a).target := fun z hz => (hN z hz).2.2
    refine ⟨a, (e a).symm '' N, (e a).isOpen_image_symm_of_subset_target No Nt,
      hsw ▸ mem_image_of_mem _ wN, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [← (hN z hz).1]
      exact mem_image_of_mem s (hN z hz).2.1
    · rintro _ ⟨z, hz, rfl⟩
      exact (e a).map_target (Nt hz)
  have Vo : IsOpen V := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, N, No, wN, NV, -⟩ := img w hw
    exact mem_of_superset (No.mem_nhds wN) NV
  have fc : ContinuousOn f V := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, N, No, wN, -, Ns⟩ := img w hw
    have c : ContinuousAt (e a) (s w) := (e a).continuousAt (Ns wN)
    refine (c.congr ?_).continuousWithinAt
    filter_upwards [No.mem_nhds wN] with z hz
    exact (fe a (Ns hz)).symm
  have sc : ContinuousOn s W := by
    intro w hw
    obtain ⟨a, ht, -, ev⟩ := loc_s w hw
    exact (((e a).continuousAt_symm ht).congr (ev.mono fun _ h => h.symm)).continuousWithinAt
  let H : OpenPartialHomeomorph X Y :=
    { toFun := f
      invFun := s
      source := V
      target := W
      map_source' := by
        rintro _ ⟨w, hw, rfl⟩
        rwa [fs w hw]
      map_target' := fun w hw => mem_image_of_mem s hw
      left_inv' := by
        rintro _ ⟨w, hw, rfl⟩
        rw [fs w hw]
      right_inv' := fs
      open_source := Vo
      open_target := Wo
      continuousOn_toFun := fc
      continuousOn_invFun := sc }
  refine ⟨V, Vo, fun a ha => ?_, H.isOpenEmbedding_restrict⟩
  have faΩ : f a ∈ Ω := mem_iUnion.2 ⟨⟨a, ha⟩, fO ⟨a, ha⟩⟩
  have faW : f a ∈ W := ⟨⟨f a, faΩ⟩, AG ⟨a, ha⟩ _ rfl, rfl⟩
  refine ⟨f a, faW, ?_⟩
  have m := hidx ⟨f a, faΩ⟩
  have am : a ∈ (e (idx ⟨f a, faΩ⟩)).source := OA _ ⟨a, ha⟩ (FO _ _ m)
  exact (sv ⟨f a, faΩ⟩).trans ((congrArg (e _).symm (fe _ am)).trans ((e _).left_inv am))

variable {n : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (Fin n → ℝ) B]
  [IsManifold (closedModel n) ∞ B]

theorem exists_embedding_with_local_inverses [T2Space B] [SecondCountableTopology B] :
    ∃ (q : ℕ) (e : B → EuclideanSpace ℝ (Fin q)),
      ContMDiff (closedModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞ e ∧
      ∀ x : B, ∃ (O : Set (EuclideanSpace ℝ (Fin q))) (ψ : EuclideanSpace ℝ (Fin q) → B),
        IsOpen O ∧ e x ∈ O ∧ ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (closedModel n) ∞ ψ O ∧
          ∀ y, e y ∈ O → ψ (e y) = y := by
  classical
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace (Fin n → ℝ) B
  have : MetrizableSpace B := TopologicalSpace.metrizableSpace_of_t3_secondCountable B
  obtain ⟨N, J, P, Po, Ps, Pd, Pc⟩ := exists_manifold_coloring (j := (id : (Fin n → ℝ) → _))
    IsEmbedding.id B (fun x : B => (chartAt (Fin n → ℝ) x).source)
    (fun x => (chartAt (Fin n → ℝ) x).open_source)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩)
  set Q : Fin N → Set B := fun c => ⋃ a, P c a with hQ
  have Qo : ∀ c, IsOpen (Q c) := fun c => isOpen_iUnion (Po c)
  obtain ⟨lam, hlam⟩ := SmoothPartitionOfUnity.exists_isSubordinate (closedModel n)
    (s := (univ : Set B)) isClosed_univ Q Qo (by rw [hQ]; exact Pc.ge)
  have count : ∀ c, ∃ ν : {a : J // (P c a).Nonempty} → ℕ, Injective ν := by
    intro c
    have : Countable {a : J // (P c a).Nonempty} := by
      have d : {a : J | (P c a).Nonempty}.PairwiseDisjoint (P c) := fun a _ a' _ h => Pd c a a' h
      exact (d.countable_of_isOpen (fun a _ => Po c a) fun a ha => ha).to_subtype
    exact exists_injective_nat _
  choose ν νi using count
  have base : ∀ c (a : {a : J // (P c a).Nonempty}), ∃ x : B, P c a.1 ⊆
      (chartAt (Fin n → ℝ) x).source := fun c a => (Ps c a.1 a.2).2
  choose o os using base
  set φ : (c : Fin N) → {a : J // (P c a).Nonempty} → OpenPartialHomeomorph B (Fin n → ℝ) :=
    fun c a => chartAt (Fin n → ℝ) (o c a) with hφ
  have ex : ∀ c y, y ∈ Q c → ∃ a : {a : J // (P c a).Nonempty}, y ∈ P c a.1 := fun c y hy => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hy
    exact ⟨⟨a, y, ha⟩, ha⟩
  set g : Fin N → B → ℝ × (Fin n → ℝ) × ℝ := fun c y =>
    if h : y ∈ Q c then
      (lam c y, lam c y • φ c (ex c y h).choose y, lam c y * ν c (ex c y h).choose)
    else 0 with hg
  have gv : ∀ c (a : {a : J // (P c a).Nonempty}) y, y ∈ P c a.1 →
      g c y = (lam c y, lam c y • φ c a y, lam c y * ν c a) := by
    intro c a y hy
    have h : y ∈ Q c := mem_iUnion.2 ⟨a.1, hy⟩
    have u : (ex c y h).choose = a := by
      refine Subtype.ext (by_contra fun ne => ?_)
      exact disjoint_left.1 (Pd c _ _ ne) (ex c y h).choose_spec hy
    simp only [hg, dite_eq_left h, u]
  have gs : ∀ c, ContMDiff (closedModel n) 𝓘(ℝ, ℝ × (Fin n → ℝ) × ℝ) ∞ (g c) := by
    intro c y
    by_cases hy : y ∈ Q c
    · obtain ⟨a, ha⟩ := ex c y hy
      have l : ContMDiffAt (closedModel n) 𝓘(ℝ, ℝ) ∞ (lam c) y := (lam c).contMDiff y
      have ch : ContMDiffAt (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ (φ c a) y :=
        (contMDiffOn_chart (I := closedModel n) (x := o c a)).contMDiffAt
          ((chartAt (Fin n → ℝ) (o c a)).open_source.mem_nhds (os c a ha))
      have s : ContMDiffAt (closedModel n) 𝓘(ℝ, ℝ × (Fin n → ℝ) × ℝ) ∞
          (fun z => (lam c z, lam c z • φ c a z, lam c z * ν c a)) y :=
        l.prodMk_space ((l.smul ch).prodMk_space
          (l.mul (contMDiffAt_const (c := (ν c a : ℝ)))))
      refine s.congr_of_eventuallyEq ?_
      filter_upwards [(Po c a.1).mem_nhds ha] with z hz
      exact gv c a z hz
    · have t : y ∉ tsupport (lam c) := fun h => hy (hlam c h)
      refine (contMDiffAt_const (c := (0 : ℝ × (Fin n → ℝ) × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 t] with z hz
      have z0 : lam c z = 0 := hz
      change (if h : z ∈ Q c then _ else (0 : ℝ × (Fin n → ℝ) × ℝ)) = 0
      split_ifs with h
      · rw [z0, zero_smul, zero_mul]
        rfl
      · rfl
  let L := toEuclidean (E := Fin N → ℝ × (Fin n → ℝ) × ℝ)
  refine ⟨_, fun y => L fun c => g c y,
    L.contDiff.contMDiff.comp (contMDiff_pi_module_iff.2 gs), fun x => ?_⟩
  obtain ⟨c, hc⟩ := lam.exists_pos_of_mem (mem_univ x)
  have xQ : x ∈ Q c := hlam c (subset_tsupport _ hc.ne')
  obtain ⟨a, ha⟩ := ex c x xQ
  set t : EuclideanSpace ℝ (Fin (Module.finrank ℝ (Fin N → ℝ × (Fin n → ℝ) × ℝ))) →
      ℝ × (Fin n → ℝ) × ℝ := fun v => L.symm v c with ht
  have ts : ContDiff ℝ ∞ t := (contDiff_apply ℝ (fun _ => ℝ × (Fin n → ℝ) × ℝ) c).comp
    L.symm.contDiff
  set O₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (Fin N → ℝ × (Fin n → ℝ) × ℝ)))) :=
    {v | lam c x / 2 < (t v).1} with hO₀
  have O₀o : IsOpen O₀ := isOpen_lt continuous_const (continuous_fst.comp ts.continuous)
  have ne : ∀ v ∈ O₀, (t v).1 ≠ 0 := fun v hv => ((half_pos hc).trans hv).ne'
  have c1 : ContDiffOn ℝ ∞ (fun v => (t v).1⁻¹) O₀ :=
    (contDiff_fst.comp ts).contDiffOn.inv ne
  have cr : ContDiffOn ℝ ∞ (fun v => (t v).1⁻¹ * (t v).2.2) O₀ :=
    c1.mul (contDiff_snd.comp (contDiff_snd.comp ts)).contDiffOn
  have cu : ContDiffOn ℝ ∞ (fun v => (t v).1⁻¹ • (t v).2.1) O₀ :=
    c1.smul (contDiff_fst.comp (contDiff_snd.comp ts)).contDiffOn
  set O₁ := O₀ ∩ (fun v => (t v).1⁻¹ * (t v).2.2) ⁻¹' Metric.ball (ν c a : ℝ) (1 / 2) with hO₁
  have O₁o : IsOpen O₁ := cr.continuousOn.isOpen_inter_preimage O₀o Metric.isOpen_ball
  set O := O₁ ∩ (fun v => (t v).1⁻¹ • (t v).2.1) ⁻¹' (φ c a).target with hO
  have Oo : IsOpen O := (cu.continuousOn.mono inter_subset_left).isOpen_inter_preimage O₁o
    (φ c a).open_target
  have te : ∀ y, t (L fun c => g c y) = g c y := fun y => by
    simp only [ht, L.symm_apply_apply]
  have key : ∀ y ∈ P c a.1, (g c y).1 ≠ 0 →
      (g c y).1⁻¹ * (g c y).2.2 = ν c a ∧ (g c y).1⁻¹ • (g c y).2.1 = φ c a y := by
    intro y hy h
    rw [gv c a y hy] at h ⊢
    exact ⟨inv_mul_cancel_left₀ h _, inv_smul_smul₀ h _⟩
  refine ⟨O, fun v => (φ c a).symm ((t v).1⁻¹ • (t v).2.1), Oo, ?_, ?_, fun y hy => ?_⟩
  · have g1 : (g c x).1 = lam c x := by rw [gv c a x ha]
    have k := key x ha (g1 ▸ hc.ne')
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change lam c x / 2 < (t (L fun c => g c x)).1
      rw [te, g1]
      exact half_lt_self hc
    · rw [mem_preimage, te, k.1]
      exact Metric.mem_ball_self one_half_pos
    · rw [mem_preimage, te, k.2]
      exact (φ c a).map_source (os c a ha)
  · exact (contMDiffOn_chart_symm (I := closedModel n) (x := o c a)).comp
      (cu.mono fun v hv => hv.1.1).contMDiffOn fun v hv => hv.2
  · have pos : (g c y).1 ≠ 0 := by
      rw [← te y]
      exact ne _ hy.1.1
    have yQ : y ∈ Q c := by
      by_contra h
      exact pos (by simp only [hg, dite_eq_right h, Prod.fst_zero])
    obtain ⟨a', ha'⟩ := ex c y yQ
    have same : a' = a := by
      have d := hy.1.2
      rw [mem_preimage, te] at d
      rw [gv c a' y ha'] at d pos
      rw [show (lam c y)⁻¹ * (lam c y * ν c a') = ν c a' from inv_mul_cancel_left₀ pos _,
        Metric.mem_ball, Nat.dist_cast_real] at d
      refine νi c (by_contra fun h => ?_)
      exact absurd d (not_lt.2 ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans (Nat.pairwise_one_le_dist h)))
    subst same
    change (φ c a').symm ((t (L fun c => g c y)).1⁻¹ • (t (L fun c => g c y)).2.1) = y
    rw [te, (key y ha' pos).2]
    exact (φ c a').left_inv (os c a' ha')

theorem exists_retraction_of_local_inverses [Nonempty B] {q : ℕ}
    {e : B → EuclideanSpace ℝ (Fin q)}
    (he : ContMDiff (closedModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞ e)
    (inv : ∀ x : B, ∃ (O : Set (EuclideanSpace ℝ (Fin q))) (ψ : EuclideanSpace ℝ (Fin q) → B),
      IsOpen O ∧ e x ∈ O ∧ ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (closedModel n) ∞ ψ O ∧
        ∀ y, e y ∈ O → ψ (e y) = y) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin q))) (r : EuclideanSpace ℝ (Fin q) → B), IsOpen W ∧
      range e ⊆ W ∧ ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (closedModel n) ∞ r W ∧
        ∀ x, r (e x) = x := by
  classical
  have emb : IsEmbedding e := by
    refine ⟨⟨TopologicalSpace.ext_nhds fun x => ?_⟩, fun x y h => ?_⟩
    swap
    · obtain ⟨O, ψ, -, hx, -, hψ⟩ := inv x
      rw [← hψ x hx, h, hψ y (h ▸ hx)]
    obtain ⟨O, ψ, Oo, hx, ψs, hψ⟩ := inv x
    rw [nhds_induced]
    refine le_antisymm (he.continuous.tendsto x).le_comap ?_
    have t : Tendsto ψ (𝓝 (e x)) (𝓝 x) := by
      have := (ψs.continuousOn.continuousAt (Oo.mem_nhds hx)).tendsto
      rwa [hψ x hx] at this
    refine (t.comp tendsto_comap).congr' ?_
    filter_upwards [preimage_mem_comap (Oo.mem_nhds hx)] with y hy
    exact hψ y hy
  set D : B → (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin q) := fun x =>
    mfderiv (closedModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) e x with hD
  set E : Type _ := {p : B × EuclideanSpace ℝ (Fin q) // ∀ t : Fin n → ℝ, ⟪D p.1 t, p.2⟫ = 0}
    with hE
  set F : E → EuclideanSpace ℝ (Fin q) := fun p => e p.1.1 + p.1.2 with hF
  set Z : Set E := {p | p.1.2 = 0} with hZ
  have zmem : ∀ x : B, ∀ t : Fin n → ℝ, ⟪D x t, (0 : EuclideanSpace ℝ (Fin q))⟫ = 0 :=
    fun _ _ => inner_zero_right _
  set z : B → E := fun x => ⟨(x, 0), zmem x⟩ with hz
  have zc : Continuous z := (continuous_id.prodMk continuous_const).subtype_mk _
  have Fz : ∀ x, F (z x) = e x := fun x => add_zero _
  have zZ : ∀ p ∈ Z, z p.1.1 = p := fun p (hp : p.1.2 = 0) =>
    Subtype.ext (Prod.ext rfl hp.symm)
  have FZ : IsEmbedding (Z.domRestrict F) := by
    let h : Z ≃ₜ B :=
      { toFun := fun p => p.1.1.1
        invFun := fun x => ⟨z x, rfl⟩
        left_inv := fun p => Subtype.ext (zZ p.1 p.2)
        right_inv := fun x => rfl
        continuous_toFun := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
        continuous_invFun := zc.subtype_mk _ }
    have c : Z.domRestrict F = e ∘ h := by
      funext p
      change e p.1.1.1 + p.1.1.2 = e p.1.1.1
      rw [show p.1.1.2 = 0 from p.2, add_zero]
    rw [c]
    exact emb.comp h.isEmbedding
  have loc : ∀ x : B, ∃ ξ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin q)),
      z x ∈ ξ.source ∧ EqOn F ξ ξ.source ∧
        ∀ y ∈ ξ.target, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (closedModel n) ∞
          (fun w => (ξ.symm w).1.1) y := by
    intro x
    set φ := chartAt (Fin n → ℝ) x with hφ
    set f : (Fin n → ℝ) → EuclideanSpace ℝ (Fin q) := e ∘ φ.symm with hf
    have fs : ContDiffOn ℝ ∞ f φ.target :=
      contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn
        (contMDiffOn_chart_symm (I := closedModel n) (x := x)))
    have fat : ∀ u ∈ φ.target, ContDiffAt ℝ ∞ f u := fun u hu =>
      fs.contDiffAt (φ.open_target.mem_nhds hu)
    have Jinj : ∀ u ∈ φ.target, Injective (fderiv ℝ f u) := by
      intro u hu
      obtain ⟨O, ψ, Oo, hx, ψs, hψ⟩ := inv (φ.symm u)
      set χ := chartAt (Fin n → ℝ) (φ.symm u) with hχ
      set k : EuclideanSpace ℝ (Fin q) → (Fin n → ℝ) := χ ∘ ψ with hk
      have kd : DifferentiableAt ℝ k (f u) := by
        have a : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (closedModel n) ∞ ψ (f u) :=
          ψs.contMDiffAt (Oo.mem_nhds hx)
        have b : ContMDiffAt (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ χ (ψ (f u)) := by
          have e1 : ψ (f u) = φ.symm u := hψ _ hx
          rw [e1]
          exact (contMDiffOn_chart (I := closedModel n) (x := φ.symm u)).contMDiffAt
            (χ.open_source.mem_nhds (mem_chart_source _ _))
        exact (contMDiffAt_iff_contDiffAt.1 (b.comp _ a)).differentiableAt (by simp)
      set τ : (Fin n → ℝ) → (Fin n → ℝ) := χ ∘ φ.symm with hτ
      have cu : φ.symm u ∈ χ.source := mem_chart_source _ _
      have eq : k ∘ f =ᶠ[𝓝 u] τ := by
        have a : ∀ᶠ v in 𝓝 u, f v ∈ O := (fat u hu).continuousAt.preimage_mem_nhds
          (Oo.mem_nhds hx)
        filter_upwards [a] with v hv
        change χ (ψ (e (φ.symm v))) = χ (φ.symm v)
        rw [hψ _ hv]
      set σ : (Fin n → ℝ) → (Fin n → ℝ) := φ ∘ χ.symm with hσ
      have τd : DifferentiableAt ℝ τ u := by
        have a := (contMDiffOn_chart_symm (I := closedModel n) (n := ∞) (x := x)).contMDiffAt
          (φ.open_target.mem_nhds hu)
        have b := (contMDiffOn_chart (I := closedModel n) (n := ∞)
          (x := φ.symm u)).contMDiffAt (χ.open_source.mem_nhds cu)
        exact (contMDiffAt_iff_contDiffAt.1 (b.comp _ a)).differentiableAt (by simp)
      have σd : DifferentiableAt ℝ σ (τ u) := by
        have m : τ u ∈ χ.target := χ.map_source cu
        have a := (contMDiffOn_chart_symm (I := closedModel n) (n := ∞)
          (x := φ.symm u)).contMDiffAt (χ.open_target.mem_nhds m)
        have b : ContMDiffAt (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ φ (χ.symm (τ u)) := by
          have e1 : χ.symm (τ u) = φ.symm u := χ.left_inv cu
          rw [e1]
          exact (contMDiffOn_chart (I := closedModel n) (x := x)).contMDiffAt
            (φ.open_source.mem_nhds (φ.map_target hu))
        exact (contMDiffAt_iff_contDiffAt.1 (b.comp _ a)).differentiableAt (by simp)
      have στ : σ ∘ τ =ᶠ[𝓝 u] id := by
        have a : ∀ᶠ v in 𝓝 u, φ.symm v ∈ χ.source :=
          (φ.continuousAt_symm hu).preimage_mem_nhds (χ.open_source.mem_nhds cu)
        filter_upwards [a, φ.open_target.mem_nhds hu] with v hv hv'
        change φ (χ.symm (χ (φ.symm v))) = v
        rw [χ.left_inv hv, φ.right_inv hv']
      have d1 : (fderiv ℝ σ (τ u)).comp (fderiv ℝ τ u) = ContinuousLinearMap.id ℝ _ := by
        rw [← fderiv_comp u σd τd, στ.fderiv_eq, fderiv_id]
      have d2 : (fderiv ℝ k (f u)).comp (fderiv ℝ f u) = fderiv ℝ τ u := by
        rw [← fderiv_comp u kd ((fat u hu).differentiableAt (by simp)), eq.fderiv_eq]
      intro a b hab
      have h : fderiv ℝ τ u a = fderiv ℝ τ u b := by
        rw [← d2]
        exact congrArg (fderiv ℝ k (f u)) hab
      have := congrArg (fderiv ℝ σ (τ u)) h
      change ((fderiv ℝ σ (τ u)).comp (fderiv ℝ τ u)) a =
        ((fderiv ℝ σ (τ u)).comp (fderiv ℝ τ u)) b at this
      rwa [d1] at this
    have normal : ∀ y ∈ φ.source, ∀ w : EuclideanSpace ℝ (Fin q),
        (∀ t, ⟪D y t, w⟫ = 0) ↔ ∀ t, ⟪fderiv ℝ f (φ y) t, w⟫ = 0 := by
      intro y hy w
      have u := φ.map_source hy
      have md : MDifferentiableAt (closedModel n) (closedModel n) φ y :=
        ((contMDiffOn_chart (I := closedModel n) (n := ∞) (x := x)).contMDiffAt
          (φ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
      have md' : MDifferentiableAt (closedModel n) (closedModel n) φ.symm (φ y) :=
        ((contMDiffOn_chart_symm (I := closedModel n) (n := ∞) (x := x)).contMDiffAt
          (φ.open_target.mem_nhds u)).mdifferentiableAt (by simp)
      have ed : ∀ y', MDifferentiableAt (closedModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) e y' :=
        fun y' => (he y').mdifferentiableAt (by simp)
      have c1 : ∀ t, ∃ s, D y t = fderiv ℝ f (φ y) s := by
        intro t
        have g : f ∘ φ =ᶠ[𝓝 y] e := by
          filter_upwards [φ.open_source.mem_nhds hy] with v hv
          change e (φ.symm (φ v)) = e v
          rw [φ.left_inv hv]
        have fd : MDifferentiableAt (closedModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) f (φ y) :=
          ((fat _ u).differentiableAt (by simp)).mdifferentiableAt
        have c := mfderiv_comp y fd md
        rw [g.mfderiv_eq, mfderiv_eq_fderiv] at c
        exact ⟨_, DFunLike.congr_fun c t⟩
      have c2 : ∀ s, ∃ t, fderiv ℝ f (φ y) s = D y t := by
        intro s
        have fd : MDifferentiableAt (closedModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) e
            (φ.symm (φ y)) := ed _
        have c := mfderiv_comp (φ y) fd md'
        rw [show e ∘ φ.symm = f from rfl, mfderiv_eq_fderiv] at c
        have k := DFunLike.congr_fun c s
        rw [φ.left_inv hy] at k
        exact ⟨_, k⟩
      refine ⟨fun h s => ?_, fun h t => ?_⟩
      · obtain ⟨t, ht⟩ := c2 s
        rw [ht]
        exact h t
      · obtain ⟨s, hs⟩ := c1 t
        rw [hs]
        exact h s
    set b : Fin n → (Fin n → ℝ) := fun i => Pi.single i 1 with hb
    set Φ : EuclideanSpace ℝ (Fin q) × (Fin n → ℝ) → EuclideanSpace ℝ (Fin q) × (Fin n → ℝ) :=
      fun p => (p.1, fun i => ⟪fderiv ℝ f p.2 (b i), p.1 - f p.2⟫) with hΦ
    have orth : ∀ u (w : EuclideanSpace ℝ (Fin q)),
        (∀ i, ⟪fderiv ℝ f u (b i), w⟫ = 0) ↔ ∀ s, ⟪fderiv ℝ f u s, w⟫ = 0 := by
      intro u w
      refine ⟨fun h s => ?_, fun h i => h _⟩
      have es : s = ∑ i, s i • b i := by
        funext j
        simp [hb, Finset.sum_apply, Pi.single_apply]
      rw [es, map_sum, sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, inner_smul_left, h i, mul_zero]
    set S₀ : Set (EuclideanSpace ℝ (Fin q) × (Fin n → ℝ)) := Prod.snd ⁻¹' φ.target with hS₀
    have S₀o : IsOpen S₀ := φ.open_target.preimage continuous_snd
    have J1 : ∀ i, ContDiffOn ℝ ∞ (fun u => fderiv ℝ f u (b i)) φ.target := fun i =>
      (fs.fderiv_of_isOpen φ.open_target (by simp)).clm_apply contDiffOn_const
    have Φs : ContDiffOn ℝ ∞ Φ S₀ := by
      refine contDiffOn_fst.prodMk (contDiffOn_pi.2 fun i => ?_)
      exact ((J1 i).comp contDiffOn_snd fun _ h => h).inner ℝ
        (contDiffOn_fst.sub (fs.comp contDiffOn_snd fun _ h => h))
    have Φat : ∀ p ∈ S₀, ContDiffAt ℝ ∞ Φ p := fun p hp => Φs.contDiffAt (S₀o.mem_nhds hp)
    set u₀ := φ x with hu₀
    have u₀t : u₀ ∈ φ.target := φ.map_source (mem_chart_source _ x)
    set p₀ : EuclideanSpace ℝ (Fin q) × (Fin n → ℝ) := (f u₀, u₀) with hp₀
    have inj : Injective (fderiv ℝ Φ p₀) := by
      refine (injective_iff_map_eq_zero _).2 fun d hd => ?_
      have pd : p₀ ∈ S₀ := u₀t
      have Φd := (Φat p₀ pd).differentiableAt (by simp)
      have d1 : d.1 = 0 := by
        have c := fderiv_comp p₀ (differentiableAt_fst
          (p := Φ p₀) (𝕜 := ℝ)) Φd
        rw [show Prod.fst ∘ Φ = Prod.fst from rfl, fderiv_fst, fderiv_fst] at c
        have k := DFunLike.congr_fun c d
        change d.1 = (fderiv ℝ Φ p₀ d).1 at k
        rw [k, hd, Prod.fst_zero]
      have key : ∀ i, ⟪fderiv ℝ f u₀ (b i), fderiv ℝ f u₀ d.2⟫ = 0 := by
        intro i
        set a : EuclideanSpace ℝ (Fin q) × (Fin n → ℝ) → EuclideanSpace ℝ (Fin q) :=
          fun p => fderiv ℝ f p.2 (b i) with ha
        set c : EuclideanSpace ℝ (Fin q) × (Fin n → ℝ) → EuclideanSpace ℝ (Fin q) :=
          fun p => p.1 - f p.2 with hc
        have J1d : DifferentiableAt ℝ (fun u => fderiv ℝ f u (b i)) p₀.2 :=
          ((J1 i).contDiffAt (φ.open_target.mem_nhds u₀t)).differentiableAt (by simp)
        have fdd : DifferentiableAt ℝ f p₀.2 := (fat u₀ u₀t).differentiableAt (by simp)
        have ad : DifferentiableAt ℝ a p₀ := J1d.comp p₀ differentiableAt_snd
        have fd : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin q) × (Fin n → ℝ) => f p.2) p₀ :=
          fdd.comp p₀ differentiableAt_snd
        have cd : DifferentiableAt ℝ c p₀ := differentiableAt_fst.sub fd
        have c0 : c p₀ = 0 := sub_self _
        have cf : fderiv ℝ c p₀ d = d.1 - fderiv ℝ f u₀ d.2 := by
          have e1 : fderiv ℝ c p₀ = ContinuousLinearMap.fst ℝ _ _ -
              (fderiv ℝ f u₀).comp (ContinuousLinearMap.snd ℝ _ _) := by
            have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin q) × (Fin n → ℝ) => f p.2)
                ((fderiv ℝ f u₀).comp (ContinuousLinearMap.snd ℝ _ _)) p₀ :=
              HasFDerivAt.comp (g := f) p₀ fdd.hasFDerivAt hasFDerivAt_snd
            exact (hasFDerivAt_fst.sub h1).fderiv
          rw [e1]
          rfl
        have comp : fderiv ℝ (fun p => ⟪a p, c p⟫) p₀ d = 0 := by
          have e1 : (fun p => ⟪a p, c p⟫) = (fun w : Fin n → ℝ => w i) ∘ Prod.snd ∘ Φ := rfl
          have l : (fun w : Fin n → ℝ => w i) ∘ Prod.snd ∘ Φ =
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
                (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin q)) (Fin n → ℝ))) ∘ Φ := rfl
          rw [e1, l, fderiv_comp p₀ (ContinuousLinearMap.differentiableAt _) Φd,
            ContinuousLinearMap.fderiv]
          change (fderiv ℝ Φ p₀ d).2 i = 0
          rw [hd]
          rfl
        rw [fderiv_inner_apply ℝ ad cd, c0, inner_zero_right, add_zero, cf, d1, zero_sub,
          inner_neg_right, neg_eq_zero] at comp
        exact comp
      have d2 : fderiv ℝ f u₀ d.2 = 0 :=
        inner_self_eq_zero.1 ((orth u₀ _).1 key d.2)
      have d3 : d.2 = 0 := Jinj u₀ u₀t (d2.trans (map_zero _).symm)
      exact Prod.ext d1 d3
    set f' : (EuclideanSpace ℝ (Fin q) × (Fin n → ℝ)) ≃L[ℝ]
        (EuclideanSpace ℝ (Fin q) × (Fin n → ℝ)) :=
      (LinearEquiv.ofInjectiveEndo (fderiv ℝ Φ p₀).toLinearMap inj).toContinuousLinearEquiv
      with hf'
    have f'c : (f' : _ →L[ℝ] _) = fderiv ℝ Φ p₀ := by
      ext d <;> rfl
    have hd : HasFDerivAt Φ (f' : _ →L[ℝ] _) p₀ := by
      rw [f'c]
      exact ((Φat p₀ u₀t).differentiableAt (by simp)).hasFDerivAt
    have np : (∞ : ℕ∞ω) ≠ 0 := by simp
    set χ := (Φat p₀ u₀t).toOpenPartialHomeomorph Φ hd np with hχ
    have χv : ∀ p, χ p = Φ p := fun _ => rfl
    set R : Set ((EuclideanSpace ℝ (Fin q) × (Fin n → ℝ)) →L[ℝ]
        (EuclideanSpace ℝ (Fin q) × (Fin n → ℝ))) :=
      range ((↑) : ((EuclideanSpace ℝ (Fin q) × (Fin n → ℝ)) ≃L[ℝ]
        (EuclideanSpace ℝ (Fin q) × (Fin n → ℝ))) → _) with hR
    set S : Set (EuclideanSpace ℝ (Fin q) × (Fin n → ℝ)) :=
      χ.source ∩ (S₀ ∩ fderiv ℝ Φ ⁻¹' R) with hS
    have So : IsOpen S := χ.open_source.inter
      ((Φs.continuousOn_fderiv_of_isOpen S₀o (by simp)).isOpen_inter_preimage S₀o
        ContinuousLinearEquiv.isOpen)
    have p₀S : p₀ ∈ S :=
      ⟨(Φat p₀ u₀t).mem_toOpenPartialHomeomorph_source hd np, u₀t, f', f'c⟩
    set T : Set (EuclideanSpace ℝ (Fin q)) :=
      (fun y => (y, (0 : Fin n → ℝ))) ⁻¹' (χ.target ∩ χ.symm ⁻¹' S) with hT
    have To : IsOpen T := (χ.isOpen_inter_preimage_symm So).preimage
      (continuous_id.prodMk continuous_const)
    have sol : ∀ y ∈ T, (χ.symm (y, 0)).1 = y ∧ (χ.symm (y, 0)).2 ∈ φ.target ∧
        ∀ t, ⟪D (φ.symm (χ.symm (y, 0)).2) t, y - f (χ.symm (y, 0)).2⟫ = 0 := by
      intro y hy
      set p := χ.symm (y, 0) with hp
      have pS : p ∈ S := hy.2
      have Φp : Φ p = (y, 0) := χ.right_inv hy.1
      have p1 : p.1 = y := (congrArg Prod.fst Φp :)
      have pt : p.2 ∈ φ.target := pS.2.1
      refine ⟨p1, pt, (normal _ (φ.map_target pt) _).2 ?_⟩
      rw [φ.right_inv pt]
      refine (orth _ _).1 fun i => ?_
      rw [← p1]
      exact congrFun (congrArg Prod.snd Φp) i
    have val : ∀ p : E, p.1.1 ∈ φ.source → (F p, φ p.1.1) ∈ S →
        (F p, (0 : Fin n → ℝ)) ∈ χ.target ∧ χ.symm (F p, 0) = (F p, φ p.1.1) := by
      intro p hp hpS
      have sub : F p - f (φ p.1.1) = p.1.2 := by
        change e p.1.1 + p.1.2 - e (φ.symm (φ p.1.1)) = p.1.2
        rw [φ.left_inv hp, add_sub_cancel_left]
      have Φp : χ (F p, φ p.1.1) = (F p, 0) := by
        refine Prod.ext rfl (funext fun i => ?_)
        change ⟪fderiv ℝ f (φ p.1.1) (b i), F p - f (φ p.1.1)⟫ = 0
        rw [sub]
        exact (normal _ hp _).1 p.2 (b i)
      exact ⟨Φp ▸ χ.map_source hpS.1, Φp ▸ χ.left_inv hpS.1⟩
    set inv' : EuclideanSpace ℝ (Fin q) → E := fun y =>
      if h : y ∈ T then ⟨(φ.symm (χ.symm (y, 0)).2, y - f (χ.symm (y, 0)).2), (sol y h).2.2⟩
      else z x with hinv
    have inv1 : ∀ y ∈ T, (inv' y).1 =
        (φ.symm (χ.symm (y, 0)).2, y - f (χ.symm (y, 0)).2) := fun y hy => by
      simp only [hinv, dite_eq_left hy]
    have Finv : ∀ y ∈ T, F (inv' y) = y := fun y hy => by
      change e (inv' y).1.1 + (inv' y).1.2 = y
      rw [inv1 y hy]
      exact add_sub_cancel _ _
    have uc : ContinuousOn (fun y => (χ.symm (y, 0)).2) T :=
      continuous_snd.comp_continuousOn (χ.continuousOn_symm.comp
        (continuous_id.prodMk continuous_const).continuousOn fun y hy => hy.1)
    set V : Set E := {p | p.1.1 ∈ φ.source ∧ (F p, φ p.1.1) ∈ S} with hV
    have p1c : Continuous fun p : E => p.1.1 := continuous_fst.comp continuous_subtype_val
    have Fc : Continuous F := (he.continuous.comp p1c).add
      (continuous_snd.comp continuous_subtype_val)
    have Vo : IsOpen V := by
      have c : ContinuousOn (fun p : E => (F p, φ p.1.1)) ((fun p : E => p.1.1) ⁻¹' φ.source) :=
        Fc.continuousOn.prodMk (φ.continuousOn.comp p1c.continuousOn fun _ h => h)
      exact c.isOpen_inter_preimage (φ.open_source.preimage p1c) So
    let ξ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin q)) :=
      { toFun := F
        invFun := inv'
        source := V
        target := T
        map_source' := fun p hp => by
          have k := val p hp.1 hp.2
          exact ⟨k.1, show χ.symm (F p, 0) ∈ S from k.2.symm ▸ hp.2⟩
        map_target' := fun y hy => by
          have s := sol y hy
          have m : (inv' y).1.1 ∈ φ.source := by
            rw [inv1 y hy]
            exact φ.map_target s.2.1
          refine ⟨m, ?_⟩
          have e2 : (F (inv' y), φ (inv' y).1.1) = χ.symm (y, 0) := by
            rw [Finv y hy, inv1 y hy]
            exact Prod.ext s.1.symm (φ.right_inv s.2.1)
          rw [e2]
          exact hy.2
        left_inv' := fun p hp => by
          have k := val p hp.1 hp.2
          have m : F p ∈ T := ⟨k.1, show χ.symm (F p, 0) ∈ S from k.2.symm ▸ hp.2⟩
          refine Subtype.ext ?_
          rw [inv1 _ m, k.2]
          refine Prod.ext (φ.left_inv hp.1) ?_
          change e p.1.1 + p.1.2 - e (φ.symm (φ p.1.1)) = p.1.2
          rw [φ.left_inv hp.1, add_sub_cancel_left]
        right_inv' := Finv
        open_source := Vo
        open_target := To
        continuousOn_toFun := Fc.continuousOn
        continuousOn_invFun := by
          refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
          have a : ContinuousOn (fun y => φ.symm (χ.symm (y, 0)).2) T :=
            φ.continuousOn_symm.comp uc fun y hy => (sol y hy).2.1
          have c : ContinuousOn (fun y => y - f (χ.symm (y, 0)).2) T :=
            continuousOn_id.sub (fs.continuousOn.comp uc fun y hy => (sol y hy).2.1)
          exact (a.prodMk c).congr inv1 }
    have zs : z x ∈ ξ.source := by
      refine ⟨mem_chart_source _ x, ?_⟩
      have e2 : (F (z x), φ (z x).1.1) = p₀ := by
        rw [Fz]
        refine Prod.ext ?_ rfl
        change e x = e (φ.symm (φ x))
        rw [φ.left_inv (mem_chart_source _ x)]
      rw [e2]
      exact p₀S
    refine ⟨ξ, zs, fun _ _ => rfl, fun y hy => ?_⟩
    have s := sol y hy
    have χs : ContDiffAt ℝ ∞ χ.symm (y, 0) := by
      obtain ⟨g, hg⟩ := hy.2.2.2
      refine χ.contDiffAt_symm hy.1 (f₀' := g) ?_ (Φat _ hy.2.2.1)
      rw [hg]
      exact ((Φat _ hy.2.2.1).differentiableAt (by simp)).hasFDerivAt
    have a : ContDiffAt ℝ ∞ (fun w => (χ.symm (w, 0)).2) y :=
      contDiffAt_snd.comp y (χs.comp y (contDiffAt_id.prodMk contDiffAt_const))
    have c := ((contMDiffOn_chart_symm (I := closedModel n) (n := ∞) (x := x)).contMDiffAt
      (φ.open_target.mem_nhds s.2.1)).comp y a.contMDiffAt
    refine c.congr_of_eventuallyEq ?_
    filter_upwards [To.mem_nhds hy] with w hw
    change (inv' w).1.1 = φ.symm (χ.symm (w, 0)).2
    rw [inv1 w hw]
  choose ξ ξz ξF ξs using loc
  obtain ⟨V, Vo, ZV, Ve⟩ := exists_isOpenEmbedding_nhds (f := F) (A := Z) FZ fun p hp =>
    ⟨ξ p.1.1, by
      conv => arg 2; rw [← zZ p hp]
      exact ξz _, ξF _⟩
  set V' := V ∩ ⋃ x, (ξ x).source with hV'
  have V'o : IsOpen V' := Vo.inter (isOpen_iUnion fun x => (ξ x).open_source)
  have zV : ∀ x, z x ∈ V' := fun x => ⟨ZV rfl, mem_iUnion.2 ⟨x, ξz x⟩⟩
  have Finj : InjOn F V' := (injOn_iff_injective.2 Ve.injective).mono inter_subset_left
  have FV : IsOpen (F '' V') := by
    have : F '' V' = V.domRestrict F '' (Subtype.val ⁻¹' V') := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, hp.1⟩, hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.1, hp, rfl⟩
    rw [this]
    exact Ve.isOpenMap _ (V'o.preimage continuous_subtype_val)
  have : Nonempty E := ⟨z (Classical.arbitrary B)⟩
  set s := invFunOn F V' with hs
  have sF : ∀ p ∈ V', s (F p) = p := fun p hp => Finj.leftInvOn_invFunOn hp
  refine ⟨F '' V', fun y => (s y).1.1, FV, ?_, ?_, fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨z x, zV x, Fz x⟩
  · rintro y ⟨p, hp, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    obtain ⟨x, hx⟩ := mem_iUnion.1 hp.2
    have pt : F p ∈ (ξ x).target := by
      rw [ξF x hx]
      exact (ξ x).map_source hx
    have back : (ξ x).symm (F p) = p := by
      rw [ξF x hx]
      exact (ξ x).left_inv hx
    refine (ξs x _ pt).congr_of_eventuallyEq ?_
    have a : ∀ᶠ w in 𝓝 (F p), (ξ x).symm w ∈ V' :=
      ((ξ x).continuousAt_symm pt).preimage_mem_nhds (V'o.mem_nhds (back.symm ▸ hp))
    filter_upwards [a, (ξ x).open_target.mem_nhds pt] with w hw hwt
    have Fw : F ((ξ x).symm w) = w := by
      rw [ξF x ((ξ x).map_target hwt), (ξ x).right_inv hwt]
    conv_lhs => rw [← Fw]
    rw [sF _ hw]
  · change (s (e x)).1.1 = x
    rw [← Fz, sF _ (zV x)]

theorem exists_retraction_near_embedding {W : Type*} [TopologicalSpace W] [T2Space W]
    [SigmaCompactSpace W] [ChartedSpace (ManifoldHalfSpace (n + 1)) W]
    [IsManifold (manifoldModel (n + 1)) ∞ W] [T2Space B] [SecondCountableTopology B] [Nonempty B]
    {i : B → W} (hi : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ i)
    (hclosed : IsClosed (range i)) :
    ∃ (Ω : Set W) (r : W → B), IsOpen Ω ∧ range i ⊆ Ω ∧
      ContMDiffOn (manifoldModel (n + 1)) (closedModel n) ∞ r Ω ∧ ∀ x, r (i x) = x := by
  obtain ⟨q, e, he, hinv⟩ := exists_embedding_with_local_inverses (n := n) (B := B)
  obtain ⟨U, ρ, hU, heU, hρ, hρe⟩ := exists_retraction_of_local_inverses he hinv
  have hinj : Injective i := hi.isEmbedding.injective
  set t : W → Set (EuclideanSpace ℝ (Fin q)) := fun w => {a | ∀ x, i x = w → a = e x} with ht
  have hconv : ∀ w, Convex ℝ (t w) := fun w => by
    by_cases hw : w ∈ range i
    · obtain ⟨x, rfl⟩ := hw
      have : t (i x) = {e x} := by
        ext a
        refine ⟨fun h => h x rfl, fun h y hy => ?_⟩
        rw [hinj hy]
        exact h
      rw [this]
      exact convex_singleton _
    · have : t w = univ := eq_univ_of_forall fun a x hx => absurd ⟨x, hx⟩ hw
      rw [this]
      exact convex_univ
  have hloc : ∀ w : W, ∃ O ∈ 𝓝 w, ∃ g : W → EuclideanSpace ℝ (Fin q),
      ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞ g O ∧
        ∀ y ∈ O, g y ∈ t y := fun w => by
    by_cases hw : w ∈ range i
    · obtain ⟨x, rfl⟩ := hw
      obtain ⟨O, τ, hO, hxO, hτ, hτi⟩ := exists_local_extension hi x
      refine ⟨O, hO.mem_nhds hxO, e ∘ τ, he.comp_contMDiffOn hτ, fun y hy z hz => ?_⟩
      subst hz
      rw [comp_apply, hτi z hy]
    · exact ⟨(range i)ᶜ, hclosed.isOpen_compl.mem_nhds hw, fun _ => 0, contMDiffOn_const,
        fun y hy x hx => absurd ⟨x, hx⟩ hy⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := manifoldModel (n + 1)) (n := (⊤ : ℕ∞)) hconv hloc
  have hgi : ∀ x, g (i x) = e x := fun x => hg (i x) x rfl
  refine ⟨g ⁻¹' U, ρ ∘ g, hU.preimage g.contMDiff.continuous, ?_,
    hρ.comp g.contMDiff.contMDiffOn fun _ hw => hw, fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [mem_preimage, hgi]
    exact heU (mem_range_self x)
  · rw [comp_apply, hgi, hρe]

end Novikov.Collaring
