module

public import OAI.Topology.VanKampen.Descent
public import Novikov.SmoothCobordism.Slide.Sphere
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.Subpath
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module unitInterval
open OAI.Topology.VanKampen

namespace Novikov.SmoothCobordism.LevelGroup

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def Reflects (g : C(X, Y)) : Prop :=
  ∀ (x : X) (p : Path x x), (p.map g.continuous).Homotopic (Path.refl (g x)) →
    p.Homotopic (Path.refl x)

theorem Reflects.comp {g : C(Y, Z)} {f : C(X, Y)} (hg : Reflects g) (hf : Reflects f) :
    Reflects (g.comp f) := fun x p h => hf x p (hg (f x) (p.map f.continuous) h)

theorem reflects_of_isInducing_of_comp {g : C(Y, Z)} {f : C(X, Y)} (h : Reflects (g.comp f)) :
    Reflects f := fun x p hp => h x p (hp.map g)

theorem reflects_of_leftInverse {f : C(X, Y)} {g : C(Y, X)} (h : ∀ x, g (f x) = x) :
    Reflects f := by
  refine reflects_of_isInducing_of_comp (g := g) ?_
  have e : g.comp f = ContinuousMap.id X := ContinuousMap.ext h
  rw [e]
  intro x p hp
  simpa using hp

theorem reflects_homeomorph (e : X ≃ₜ Y) : Reflects (e : C(X, Y)) :=
  reflects_of_leftInverse (g := (e.symm : C(Y, X))) e.symm_apply_apply

theorem Reflects.of_homotopy {f g : C(X, Y)} (hf : Reflects f) (H : ContinuousMap.Homotopy f g) :
    Reflects g := by
  intro x p hp
  refine hf x p (Path.Homotopic.Quotient.eq.mp ?_)
  have h := Path.Homotopic.map_trans_evalAt H p
  have hq := Path.Homotopic.Quotient.eq.mpr h
  have hg := Path.Homotopic.Quotient.eq.mpr hp
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hg,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] at hq
  have := congrArg (fun q => q.trans (Path.Homotopic.Quotient.mk (H.evalAt x)).symm) hq
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.mk_refl] using this

theorem Reflects.injective {f : C(X, Y)} (h : Reflects f) (x : X) :
    Injective (FundamentalGroup.map f x) := by
  refine (injective_iff_map_eq_one _).mpr fun p hp => ?_
  obtain ⟨ℓ, hℓ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p)
  have hpℓ : p = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) := by rw [hℓ]
  rw [hpℓ] at hp ⊢
  have hnull : (ℓ.map f.continuous).Homotopic (Path.refl (f x)) := by
    refine Path.Homotopic.Quotient.exact ?_
    rw [Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_refl]
    exact congrArg FundamentalGroup.toPath hp
  have h' := Path.Homotopic.Quotient.eq.mpr (h x ℓ hnull)
  rw [Path.Homotopic.Quotient.mk_refl] at h'
  exact congrArg FundamentalGroup.fromPath h'

def IsSliceAt (S : Set X) (x : X) : Prop :=
  ∀ N ∈ 𝓝 x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ IsSimplyConnected U ∧
    IsPathConnected (U \ S)

def IsThinAt (S : Set X) (x : X) : Prop :=
  ∀ N ∈ 𝓝 x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ IsSimplyConnected U ∧
    IsSimplyConnected (U \ S)

theorem IsThinAt.isSliceAt {S : Set X} {x : X} (h : IsThinAt S x) : IsSliceAt S x := by
  intro N hN
  obtain ⟨U, hUo, hxU, hUN, hU, hUS⟩ := h N hN
  exact ⟨U, hUo, hxU, hUN, hU, hUS.isPathConnected⟩

theorem IsSliceAt.image {f : X → Y} (hf : IsOpenEmbedding f) {S : Set Y} {x : X}
    (h : IsSliceAt (f ⁻¹' S) x) : IsSliceAt S (f x) := by
  intro N hN
  obtain ⟨U, hUo, hxU, hUN, hU, hUS⟩ := h _ (hf.continuous.continuousAt.preimage_mem_nhds hN)
  refine ⟨f '' U, hf.isOpenMap U hUo, mem_image_of_mem _ hxU, image_subset_iff.mpr hUN,
    hf.isEmbedding.isSimplyConnected_image.mpr hU, ?_⟩
  rw [← image_sdiff_preimage]
  exact hUS.image hf.continuous

theorem IsThinAt.image {f : X → Y} (hf : IsOpenEmbedding f) {S : Set Y} {x : X}
    (h : IsThinAt (f ⁻¹' S) x) : IsThinAt S (f x) := by
  intro N hN
  obtain ⟨U, hUo, hxU, hUN, hU, hUS⟩ := h _ (hf.continuous.continuousAt.preimage_mem_nhds hN)
  refine ⟨f '' U, hf.isOpenMap U hUo, mem_image_of_mem _ hxU, image_subset_iff.mpr hUN,
    hf.isEmbedding.isSimplyConnected_image.mpr hU, ?_⟩
  rw [← image_sdiff_preimage]
  exact hf.isEmbedding.isSimplyConnected_image.mpr hUS

theorem IsThinAt.preimage {f : X → Y} (hf : IsOpenEmbedding f) {S : Set Y} {x : X}
    (h : IsThinAt S (f x)) : IsThinAt (f ⁻¹' S) x := by
  intro N hN
  obtain ⟨U, hUo, hxU, hUN, hU, hUS⟩ := h (f '' N) (hf.isOpenMap.image_mem_nhds hN)
  have hr : U ⊆ range f := hUN.trans (image_subset_range _ _)
  have e : f '' (f ⁻¹' U) = U := image_preimage_eq_of_subset hr
  refine ⟨f ⁻¹' U, hUo.preimage hf.continuous, hxU, ?_, ?_, ?_⟩
  · refine (preimage_mono hUN).trans ?_
    rw [preimage_image_eq _ hf.injective]
  · rw [← e] at hU
    exact hf.isEmbedding.isSimplyConnected_image.mp hU
  · refine hf.isEmbedding.isSimplyConnected_image.mp ?_
    rwa [image_sdiff_preimage, e]

theorem simplyConnectedSpace_prod [SimplyConnectedSpace X] [SimplyConnectedSpace Y] :
    SimplyConnectedSpace (X × Y) := by
  refine simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance, fun p q => ?_⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (p.map continuous_fst) (q.map continuous_fst)
  obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic (p.map continuous_snd) (q.map continuous_snd)
  exact ⟨Path.Homotopic.prodHomotopy H K⟩

theorem isSimplyConnected_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty) : IsSimplyConnected s :=
  have := hs.contractibleSpace hne
  show SimplyConnectedSpace s from inferInstance

theorem isThinAt_and_isSliceAt_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    (3 ≤ finrank ℝ F → IsThinAt {z : E × F | z.2 = 0} 0) ∧
      (2 ≤ finrank ℝ F → IsSliceAt {z : E × F | z.2 = 0} 0) := by
  have key : ∀ N ∈ 𝓝 (0 : E × F), ∃ r > (0 : ℝ),
      ball (0 : E) r ×ˢ ball (0 : F) r ⊆ N ∧
      IsSimplyConnected (ball (0 : E) r ×ˢ ball (0 : F) r) ∧
      ∃ g : E × F → E × F, IsEmbedding g ∧
        ball (0 : E) r ×ˢ ball (0 : F) r \ {z : E × F | z.2 = 0} = g '' (univ ×ˢ {0}ᶜ) := by
    intro N hN
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hN
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · rwa [ball_prod_same]
    · rw [ball_prod_same]
      exact isSimplyConnected_of_convex (convex_ball _ _) ⟨0, mem_ball_self hr⟩
    · set a := OpenPartialHomeomorph.univBall (0 : E) r with ha
      set b := OpenPartialHomeomorph.univBall (0 : F) r with hb
      have hau : a.source = univ := OpenPartialHomeomorph.univBall_source _ _
      have hbu : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
      have hat : a.target = ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
      have hbt : b.target = ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
      have hb0 : b 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
      have hae : IsOpenEmbedding a := a.isOpenEmbedding hau
      have hbe : IsOpenEmbedding b := b.isOpenEmbedding hbu
      refine ⟨Prod.map a b, (hae.prodMap hbe).isEmbedding, ?_⟩
      have h1 : a '' univ = ball 0 r := by
        rw [← hau, a.image_source_eq_target, hat]
      have h2 : b '' {0}ᶜ = ball 0 r \ {0} := by
        rw [compl_eq_univ_sdiff, image_sdiff hbe.injective, image_singleton, hb0, ← hbu,
          b.image_source_eq_target, hbt]
      rw [prodMap_image_prod, h1, h2]
      ext z
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hpunct : 3 ≤ finrank ℝ F → SimplyConnectedSpace ({0}ᶜ : Set F) := by
    intro h
    have : PathConnectedSpace (sphere (0 : F) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
        (by rw [← finrank_eq_rank]; exact_mod_cast (show 1 < finrank ℝ F by omega)) 0
        zero_le_one)
    have := Slide.simplyConnectedSpace_sphere (E := F) h
    have : ContractibleSpace (Ioi (0 : ℝ)) :=
      (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, mem_Ioi.mpr one_pos⟩
    have := simplyConnectedSpace_prod (X := sphere (0 : F) 1) (Y := Ioi (0 : ℝ))
    exact (homeomorphUnitSphereProd F).toHomotopyEquiv.simplyConnectedSpace
  have hset : ∀ s : Set F, (univ ×ˢ s : Set (E × F)) = Prod.snd ⁻¹' s := fun s => univ_prod
  constructor
  · intro h N hN
    obtain ⟨r, hr, hsub, hsc, g, hg, e⟩ := key N hN
    refine ⟨ball (0 : E) r ×ˢ ball (0 : F) r, isOpen_ball.prod isOpen_ball,
      ⟨mem_ball_self hr, mem_ball_self hr⟩, hsub, hsc, ?_⟩
    rw [e]
    refine hg.isSimplyConnected_image.mpr ?_
    have := hpunct h
    have := simplyConnectedSpace_prod (X := E) (Y := ({0}ᶜ : Set F))
    have e' : ((univ ×ˢ {0}ᶜ : Set (E × F))) ≃ₜ E × ({0}ᶜ : Set F) :=
      (Homeomorph.Set.prod univ {0}ᶜ).trans ((Homeomorph.Set.univ E).prodCongr (.refl _))
    exact e'.toHomotopyEquiv.simplyConnectedSpace
  · intro h N hN
    obtain ⟨r, hr, hsub, hsc, g, hg, e⟩ := key N hN
    refine ⟨ball (0 : E) r ×ˢ ball (0 : F) r, isOpen_ball.prod isOpen_ball,
      ⟨mem_ball_self hr, mem_ball_self hr⟩, hsub, hsc, ?_⟩
    rw [e]
    refine (isPathConnected_univ.prod ?_).image hg.continuous
    refine isPathConnected_compl_singleton_of_one_lt_rank ?_ 0
    rw [← finrank_eq_rank]
    exact_mod_cast h

theorem homotopic_of_isSimplyConnected {U : Set X} (hU : IsSimplyConnected U) {x y : X}
    (p q : Path x y) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) : p.Homotopic q :=
  have := hU.simplyConnectedSpace
  (SimplyConnectedSpace.paths_homotopic (restrictPath p U hp) (restrictPath q U hq)).map
    (inclusion U)

theorem exists_path_disjoint {S : Set X} (hS : IsClosed S) (h : ∀ x ∈ S, IsSliceAt S x)
    {x y : X} (p : Path x y) (hx : x ∉ S) (hy : y ∉ S) :
    ∃ r : Path x y, (∀ u, r u ∉ S) ∧ r.Homotopic p := by
  classical
  choose U hUo hxU _ hUsc hUpc using fun s : S => h s s.2 univ univ_mem
  set W : Option S → Set X := fun i => i.elim Sᶜ U with hW
  have hWo : ∀ i, IsOpen (W i) := by
    rintro (_ | s)
    exacts [hS.isOpen_compl, hUo s]
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, htc⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun i => (hWo i).preimage p.continuous)
      (fun u _ => mem_iUnion.mpr (by
        by_cases hu : p u ∈ S
        · exact ⟨some ⟨p u, hu⟩, hxU ⟨p u, hu⟩⟩
        · exact ⟨none, hu⟩))
  choose i hi using htc
  have hpt0 : p (t 0) = x := by rw [ht0, p.source]
  have hptN : p (t N) = y := by rw [hN N le_rfl, p.target]
  have hmem : ∀ n, p (t n) ∈ W (i n) := fun n => hi n (left_mem_Icc.mpr (htm n.le_succ))
  have hmem' : ∀ n, p (t n) ∈ W (i (n - 1)) := by
    rintro (_ | n)
    · exact hmem 0
    · exact hi n (right_mem_Icc.mpr (htm n.le_succ))
  have hz : ∀ n, ∃ z ∉ S, ∃ δ : Path (p (t n)) z,
      (∀ u, δ u ∈ W (i n) ∩ W (i (n - 1))) ∧ (p (t n) ∉ S → ∀ u, δ u = p (t n)) := by
    intro n
    by_cases hn : p (t n) ∈ S
    · obtain ⟨O, -, hO, hOW, hOsc, hOS⟩ := h _ hn (W (i n) ∩ W (i (n - 1)))
        (inter_mem ((hWo _).mem_nhds (hmem n)) ((hWo _).mem_nhds (hmem' n)))
      obtain ⟨z, hzO, hzS⟩ := hOS.nonempty
      have j := hOsc.isPathConnected.joinedIn _ hO _ hzO
      exact ⟨z, hzS, j.somePath, fun u => hOW (j.somePath_mem u), fun h' => absurd hn h'⟩
    · exact ⟨_, hn, Path.refl _, fun _ => ⟨hmem n, hmem' n⟩, fun _ _ => rfl⟩
  choose z hzS δ hδ hδ' using hz
  have hρ : ∀ n, ∃ ρ : Path (z n) (z (n + 1)), (∀ u, ρ u ∉ S) ∧
      ρ.Homotopic ((δ n).symm.trans ((p.subpath (t n) (t (n + 1))).trans (δ (n + 1)))) := by
    intro n
    set τ := (δ n).symm.trans ((p.subpath (t n) (t (n + 1))).trans (δ (n + 1))) with hτ
    have hpiece : range (p.subpath (t n) (t (n + 1))) ⊆ W (i n) := by
      rw [Path.range_subpath_of_le _ _ _ (htm n.le_succ)]
      exact image_subset_iff.mpr (hi n)
    have hτW : ∀ Q : Set X, (∀ u, δ n u ∈ Q) → range (p.subpath (t n) (t (n + 1))) ⊆ Q →
        (∀ u, δ (n + 1) u ∈ Q) → range τ ⊆ Q := by
      intro Q h1 h2 h3
      rw [hτ, Path.trans_range, Path.trans_range, Path.symm_range]
      exact union_subset (range_subset_iff.mpr h1) (union_subset h2 (range_subset_iff.mpr h3))
    have h1 : ∀ u, δ n u ∈ W (i n) := fun u => (hδ n u).1
    have h2 : ∀ u, δ (n + 1) u ∈ W (i n) := fun u => (hδ (n + 1) u).2
    have hW' := hτW _ h1 hpiece h2
    rcases hin : i n with _ | s
    · rw [hin] at hW'
      exact ⟨τ, fun u => hW' (mem_range_self u), Path.Homotopic.refl _⟩
    · rw [hin] at hW'
      have hzU : ∀ u, τ u ∈ U s := fun u => hW' (mem_range_self u)
      have j := (hUpc s).joinedIn (z n) ⟨by simpa using hzU 0, hzS n⟩ (z (n + 1))
        ⟨by simpa using hzU 1, hzS (n + 1)⟩
      refine ⟨j.somePath, fun u => (j.somePath_mem u).2, ?_⟩
      exact homotopic_of_isSimplyConnected (hUsc s) _ _ (fun u => (j.somePath_mem u).1) hzU
  choose ρ hρS hρh using hρ
  have key : ∀ n, ∃ r : Path (p 0) (z n), (∀ u, r u ∉ S) ∧
      Path.Homotopic.Quotient.mk r =
        Path.Homotopic.Quotient.mk ((p.subpath 0 (t n)).trans (δ n)) := by
    intro n
    induction n with
    | zero =>
      have h0 : p (t 0) ∉ S := by rwa [hpt0]
      have hc : ∀ u, δ 0 u = x := fun u => (hδ' 0 h0 u).trans hpt0
      have hzx : z 0 = p 0 := by
        have := hc 1
        rw [Path.target] at this
        rw [this, p.source]
      refine ⟨(Path.refl (p 0)).cast rfl hzx, fun u => ?_, ?_⟩
      · change p 0 ∉ S
        rwa [p.source]
      congr 1
      ext u
      have h1 : ∀ v, p.subpath 0 (t 0) v = p 0 := by
        intro v
        change p (Set.Icc.convexComb 0 (t 0) v) = p 0
        rw [ht0]
        congr 1
        ext
        simp
      change p 0 = ((p.subpath 0 (t 0)).trans (δ 0)) u
      rw [Path.trans_apply]
      split_ifs
      exacts [(h1 _).symm, ((hc _).trans p.source.symm).symm]
    | succ n ih =>
      obtain ⟨r, hr, e⟩ := ih
      refine ⟨r.trans (ρ n), fun u => ?_, ?_⟩
      · have : range (r.trans (ρ n)) ⊆ Sᶜ := by
          rw [Path.trans_range]
          exact union_subset (range_subset_iff.mpr hr) (range_subset_iff.mpr (hρS n))
        exact this (mem_range_self u)
      · have hs := Path.Homotopic.Quotient.eq.mpr
          (Path.Homotopic.subpath_trans_subpath p 0 (t n) (t (n + 1)))
        have hq := Path.Homotopic.Quotient.eq.mpr (hρh n)
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at e hq hs ⊢
        rw [e, hq, ← hs]
        simp only [Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (δ n)),
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  obtain ⟨r, hr, e⟩ := key N
  have hyN : p (t N) ∉ S := by rwa [hptN]
  have hc : ∀ u, δ N u = y := fun u => (hδ' N hyN u).trans hptN
  have hzy : z N = y := by
    have := hc 1
    rwa [Path.target] at this
  refine ⟨r.cast p.source.symm hzy.symm, fun u => hr u, ?_⟩
  have h1 : Path.Homotopic r ((p.subpath 0 (t N)).trans (δ N)) := Path.Homotopic.Quotient.eq.mp e
  have h2 : ∀ (b : I) (hb : b = 1) (z' : X) (d : Path (p b) z') (hd : ∀ u, d u = y)
      (r : Path (p 0) z') (hz' : z' = y), Path.Homotopic r ((p.subpath 0 b).trans d) →
      (r.cast p.source.symm hz'.symm).Homotopic p := by
    rintro b rfl z' d hd r rfl h
    have hd' : d = (Path.refl (p 1)).cast rfl (by rw [p.target]) := by
      ext u
      exact (hd u).trans p.target.symm
    rw [hd', Path.subpath_zero_one] at h
    refine Path.Homotopic.Quotient.eq.mp ?_
    rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.eq.mpr h,
      ← Path.Homotopic.Quotient.mk_cast]
    have e' : ((p.cast (x' := p 0) (y' := p 1) p.source p.target).trans
          ((Path.refl (p 1)).cast (x' := p 1) (y' := z') rfl p.target.symm)).cast
          p.source.symm rfl = p.trans (Path.refl z') := by
      ext u
      change ((p.cast p.source p.target).trans
        ((Path.refl (p 1)).cast rfl p.target.symm)) u = (p.trans (Path.refl z')) u
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      exacts [rfl, p.target]
    rw [e']
    exact Path.Homotopic.Quotient.eq.mpr ⟨(Path.Homotopy.transRefl p)⟩
  exact h2 (t N) (hN N le_rfl) _ (δ N) hc r hzy h1

theorem quotient_symm_trans {x y z : X} (a : Path.Homotopic.Quotient x y)
    (b : Path.Homotopic.Quotient y z) : (a.trans b).symm = b.symm.trans a.symm := by
  induction a using Path.Homotopic.Quotient.ind
  induction b using Path.Homotopic.Quotient.ind
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm]

theorem homotopic_of_isSimplyConnected_diff {S Q : Set X} (hQ : IsSimplyConnected (Q \ S))
    {a b : (Sᶜ : Set X)} (p q : Path a b) (hp : ∀ t, (p t).1 ∈ Q) (hq : ∀ t, (q t).1 ∈ Q) :
    p.Homotopic q := by
  refine homotopic_of_isSimplyConnected (U := Subtype.val ⁻¹' Q) ?_ p q hp hq
  refine IsEmbedding.subtypeVal.isSimplyConnected_image.mp ?_
  rwa [Subtype.image_preimage_coe, inter_comm, ← sdiff_eq]

theorem exists_path_diff {S Q : Set X} (hQ : IsPathConnected (Q \ S)) {a b : (Sᶜ : Set X)}
    (ha : a.1 ∈ Q) (hb : b.1 ∈ Q) : ∃ p : Path a b, ∀ t, (p t).1 ∈ Q := by
  have j := hQ.joinedIn a.1 ⟨ha, a.2⟩ b.1 ⟨hb, b.2⟩
  exact ⟨⟨⟨fun t => ⟨j.somePath t, (j.somePath_mem t).2⟩,
      j.somePath.continuous.subtype_mk _⟩, Subtype.ext j.somePath.source,
      Subtype.ext j.somePath.target⟩, fun t => (j.somePath_mem t).1⟩

theorem reflects_of_isThinAt {S : Set X} (hS : IsClosed S) (h : ∀ x ∈ S, IsThinAt S x)
    [PathConnectedSpace (Sᶜ : Set X)] :
    Reflects (⟨Subtype.val, continuous_subtype_val⟩ : C((Sᶜ : Set X), X)) := by
  classical
  intro v p hp
  choose Y hYo hxY _ hYsc hYS using fun s : S => h s s.2 univ univ_mem
  have hbase : ∀ s : S, ∃ z : (Sᶜ : Set X), z.1 ∈ Y s := fun s => by
    obtain ⟨z, hz, hzS⟩ := (hYS s).isPathConnected.nonempty
    exact ⟨⟨z, hzS⟩, hz⟩
  choose y hy using hbase
  set T0 : Transport (Sᶜ : Set X) (Loops (Sᶜ : Set X) v) :=
    Transport.ofLoops (MonoidHom.id _) with hT0
  let c (z : (Sᶜ : Set X)) : Arrow v z := Transport.chosenPath v z
  have huniq : ∀ (s : S) {a b : (Sᶜ : Set X)} (q r : Path a b), (∀ t, (q t).1 ∈ Y s) →
      (∀ t, (r t).1 ∈ Y s) → Path.Homotopic.Quotient.mk q = Path.Homotopic.Quotient.mk r :=
    fun s a b q r hq hr => Path.Homotopic.Quotient.eq.mpr
      (homotopic_of_isSimplyConnected_diff (hYS s) q r hq hr)
  have hjoin : ∀ (s : S) (a b : (Sᶜ : Set X)), a.1 ∈ Y s → b.1 ∈ Y s →
      ∃ q : Path a b, ∀ t, (q t).1 ∈ Y s :=
    fun s a b ha hb => exists_path_diff (hYS s).isPathConnected ha hb
  let ε (s : S) (w : (Sᶜ : Set X)) : Arrow w (y s) :=
    if hw : w.1 ∈ Y s then
      Path.Homotopic.Quotient.mk (hjoin s w (y s) hw (hy s)).choose
    else (c w).symm.trans (c (y s))
  have hε : ∀ (s : S) {a b : (Sᶜ : Set X)} (q : Path a b), (∀ t, (q t).1 ∈ Y s) →
      ε s a = (Path.Homotopic.Quotient.mk q).trans (ε s b) := by
    intro s a b q hq
    have ha : a.1 ∈ Y s := by simpa using hq 0
    have hb : b.1 ∈ Y s := by simpa using hq 1
    simp only [ε, dite_eq_left ha, dite_eq_left hb]
    rw [← Path.Homotopic.Quotient.mk_trans]
    refine huniq s _ _ (hjoin s a (y s) ha (hy s)).choose_spec fun t => ?_
    rw [Path.trans_apply]
    split_ifs
    exacts [hq _, (hjoin s b (y s) hb (hy s)).choose_spec _]
  let K (x : X) (w : (Sᶜ : Set X)) : Arrow v w :=
    if hx : x ∈ S then
      if hw : w.1 ∈ Y ⟨x, hx⟩ then
        (c (y ⟨x, hx⟩)).trans
          (Path.Homotopic.Quotient.mk (hjoin ⟨x, hx⟩ (y ⟨x, hx⟩) w (hy _) hw).choose)
      else c w
    else c w
  let Near (x : X) (O : Set X) (w : (Sᶜ : Set X)) : Prop :=
    (x ∈ S ∧ ∃ W : Set X, x ∈ W ∧ W ⊆ O ∧ (∀ hx : x ∈ S, W ⊆ Y ⟨x, hx⟩) ∧ IsOpen W ∧
      IsSimplyConnected W ∧ IsPathConnected (W \ S) ∧ w.1 ∈ W) ∨ (x ∉ S ∧ w.1 = x ∧ x ∈ O)
  have hNear : ∀ (x : X) (O : Set X), IsOpen O → x ∈ O → ∃ w, Near x O w := by
    intro x O hO hxO
    by_cases hx : x ∈ S
    · obtain ⟨W, hWo, hxW, hWN, hW, hWS⟩ := h x hx (O ∩ Y ⟨x, hx⟩)
        (inter_mem (hO.mem_nhds hxO) ((hYo _).mem_nhds (hxY ⟨x, hx⟩)))
      obtain ⟨z, hz, hzS⟩ := hWS.isPathConnected.nonempty
      exact ⟨⟨z, hzS⟩, Or.inl ⟨hx, W, hxW, fun _ h' => (hWN h').1, fun _ _ h' => (hWN h').2, hWo,
        hW, hWS.isPathConnected, hz⟩⟩
    · exact ⟨⟨x, hx⟩, Or.inr ⟨hx, rfl, hxO⟩⟩
  have hmono : ∀ x O O' w, O ⊆ O' → Near x O w → Near x O' w := by
    rintro x O O' w hO (⟨hx, W, h1, h2, h3⟩ | ⟨hx, h1, h2⟩)
    exacts [Or.inl ⟨hx, W, h1, h2.trans hO, h3⟩, Or.inr ⟨hx, h1, hO h2⟩]
  have hmem : ∀ x O w, Near x O w → w.1 ∈ O := by
    rintro x O w (⟨-, W, -, h2, -, -, -, -, h3⟩ | ⟨-, h1, h2⟩)
    exacts [h2 h3, h1 ▸ h2]
  have hind : ∀ (s : S) (x : X) (w w' : (Sᶜ : Set X)), Near x (Y s) w → Near x (Y s) w' →
      (K x w).trans (ε s w) = (K x w').trans (ε s w') := by
    intro s x w w' hw hw'
    by_cases hx : x ∈ S
    swap
    · rcases hw with ⟨h', -⟩ | ⟨-, e, -⟩
      · exact absurd h' hx
      rcases hw' with ⟨h', -⟩ | ⟨-, e', -⟩
      · exact absurd h' hx
      obtain rfl : w = w' := Subtype.ext (e.trans e'.symm)
      rfl
    rcases hw with ⟨-, W, hxW, hWs, hWY, hWo, hW, hWS, hwW⟩ | ⟨h', -⟩
    swap
    · exact absurd hx h'
    rcases hw' with ⟨-, W', hxW', hWs', hWY', hWo', hW', hWS', hwW'⟩ | ⟨h', -⟩
    swap
    · exact absurd hx h'
    have key : ∀ (W : Set X), W ⊆ Y s → W ⊆ Y ⟨x, hx⟩ → IsPathConnected (W \ S) →
        ∀ a b : (Sᶜ : Set X), a.1 ∈ W → b.1 ∈ W →
          (K x a).trans (ε s a) = (K x b).trans (ε s b) := by
      intro W h1 h2 h3 a b ha hb
      obtain ⟨τ, hτ⟩ := exists_path_diff h3 ha hb
      have hK : K x b = (K x a).trans (Path.Homotopic.Quotient.mk τ) := by
        simp only [K, dite_eq_left hx, dite_eq_left (h2 ha), dite_eq_left (h2 hb)]
        rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
        refine congrArg _ (huniq ⟨x, hx⟩ _ _
          (hjoin ⟨x, hx⟩ _ b (hy _) (h2 hb)).choose_spec fun t => ?_)
        rw [Path.trans_apply]
        split_ifs
        exacts [(hjoin ⟨x, hx⟩ _ a (hy _) (h2 ha)).choose_spec _, h2 (hτ _)]
      rw [hK, hε s τ fun t => h1 (hτ t), Path.Homotopic.Quotient.trans_assoc]
    obtain ⟨W'', -, hx'', hWN, -, hWS''⟩ := h x hx (W ∩ W')
      (inter_mem (hWo.mem_nhds hxW) (hWo'.mem_nhds hxW'))
    obtain ⟨z, hz, hzS⟩ := hWS''.isPathConnected.nonempty
    exact (key W hWs (hWY hx) hWS w ⟨z, hzS⟩ hwW (hWN hz).1).trans
      (key W' hWs' (hWY' hx) hWS' ⟨z, hzS⟩ w' (hWN hz).2 hwW')
  have hex : ∀ (s : S) (x : Y s), ∃ w, Near x.1 (Y s) w := fun s x => hNear _ _ (hYo s) x.2
  let g (s : S) (x : Y s) : Arrow v (y s) :=
    (K x.1 (hex s x).choose).trans (ε s (hex s x).choose)
  have hg : ∀ (s : S) (x : Y s) (w), Near x.1 (Y s) w → g s x = (K x.1 w).trans (ε s w) :=
    fun s x w hw => hind s x.1 _ w (hex s x).choose_spec hw
  let T1 (s : S) : Transport (Y s) (Loops (Sᶜ : Set X) v) :=
    { val := fun {a b} _ => toLoop ((g s a).trans (g s b).symm)
      val_id := fun a => by simp
      val_trans := fun _ _ => by
        rw [← toLoop_trans]
        simp }
  let U : Option S → Set X := fun i => i.elim Sᶜ Y
  let T : ∀ i, Transport (U i) (Loops (Sᶜ : Set X) v)
    | none => T0
    | some s => T1 s
  have h0s : ∀ (s : S) {a b : (Sᶜ : Set X)} {a' b' : Y s} (q : Path a b) (r : Path a' b'),
      (∀ t, (q t).1 = (r t).1) → T0.path q = (T1 s).path r := by
    intro s a b a' b' q r e
    have hq : ∀ t, (q t).1 ∈ Y s := fun t => e t ▸ (r t).2
    have ea : a'.1 = a.1 := by simpa using (e 0).symm
    have eb : b'.1 = b.1 := by simpa using (e 1).symm
    have hga : ∀ (a : (Sᶜ : Set X)) (a' : Y s), a'.1 = a.1 → g s a' = (c a).trans (ε s a) := by
      intro a a' ea
      have hn : Near a'.1 (Y s) a := Or.inr ⟨ea ▸ a.2, ea.symm, a'.2⟩
      rw [hg s a' a hn]
      have : K a'.1 a = c a := dite_eq_right (ea ▸ a.2)
      rw [this]
    change toLoop ((c a).trans ((Path.Homotopic.Quotient.mk q).trans (c b).symm)) =
      toLoop ((g s a').trans (g s b').symm)
    rw [hga a a' ea, hga b b' eb, hε s q hq, quotient_symm_trans]
    congr 1
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (ε s b), Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  have hss : ∀ (s t : S) {a b : Y s} {a' b' : Y t} (q : Path a b) (r : Path a' b'),
      (∀ u, (q u).1 = (r u).1) → (T1 s).path q = (T1 t).path r := by
    intro s t a b a' b' q r e
    have ea : a'.1 = a.1 := by simpa using (e 0).symm
    have eb : b'.1 = b.1 := by simpa using (e 1).symm
    set O := Y s ∩ Y t with hO
    have hOo : IsOpen O := (hYo s).inter (hYo t)
    have haO : a.1 ∈ O := ⟨a.2, ea ▸ a'.2⟩
    have hbO : b.1 ∈ O := ⟨b.2, eb ▸ b'.2⟩
    obtain ⟨w, hw⟩ := hNear a.1 O hOo haO
    obtain ⟨w', hw'⟩ := hNear b.1 O hOo hbO
    have hab : JoinedIn O a.1 b.1 := by
      refine ⟨q.map continuous_subtype_val, fun u => ⟨(q u).2, ?_⟩⟩
      change (q u).1 ∈ Y t
      rw [e u]
      exact (r u).2
    have hjw : ∀ x z, Near x O z → JoinedIn O x z.1 := by
      rintro x z (⟨-, W, h1, h2, -, -, hW, -, h3⟩ | ⟨-, h1, h2⟩)
      · exact (hW.isPathConnected.joinedIn _ h1 _ h3).mono h2
      · rw [h1]
        exact JoinedIn.refl h2
    have j : JoinedIn O w.1 w'.1 := ((hjw _ _ hw).symm.trans hab).trans (hjw _ _ hw')
    have hslice : ∀ z ∈ (Subtype.val ⁻¹' S : Set O),
        IsSliceAt (Subtype.val ⁻¹' S : Set O) z := fun z hz =>
      (IsThinAt.preimage hOo.isOpenEmbedding_subtypeVal (h z.1 hz)).isSliceAt
    obtain ⟨ρ, hρS, -⟩ := exists_path_disjoint (hS.preimage continuous_subtype_val) hslice
      (restrictPath j.somePath O j.somePath_mem) w.2 w'.2
    let ρ' : Path w w' :=
      { toFun := fun u => ⟨(ρ u).1, hρS u⟩
        continuous_toFun := (continuous_subtype_val.comp ρ.continuous).subtype_mk _
        source' := Subtype.ext (congrArg (fun z : O => z.1) ρ.source)
        target' := Subtype.ext (congrArg (fun z : O => z.1) ρ.target) }
    have main : ∀ (r : S), O ⊆ Y r → ∀ (x x' : Y r), x.1 = a.1 → x'.1 = b.1 →
        (g r x).trans (g r x').symm =
          (K a.1 w).trans ((Path.Homotopic.Quotient.mk ρ').trans (K b.1 w').symm) := by
      intro r hr x x' ex ex'
      rw [hg r x w (ex ▸ hmono _ _ _ _ hr hw), hg r x' w' (ex' ▸ hmono _ _ _ _ hr hw'), ex, ex',
        hε r ρ' fun u => hr (ρ u).2, quotient_symm_trans]
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (ε r w'), Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans]
    change toLoop ((g s a).trans (g s b).symm) = toLoop ((g t a').trans (g t b').symm)
    rw [main s inter_subset_left a b rfl rfl, main t inter_subset_right a' b' ea eb]
  have agree : AgreeOnOverlaps T := by
    rintro (_ | s) (_ | t) a b a' b' q r e
    · obtain rfl : a = a' := Subtype.ext (by simpa using e 0)
      obtain rfl : b = b' := Subtype.ext (by simpa using e 1)
      obtain rfl : q = r := Path.ext (funext fun u => Subtype.ext (e u))
      rfl
    · exact h0s t q r e
    · exact (h0s s r q fun u => (e u).symm).symm
    · exact hss s t q r e
  have w : DescentData T :=
    { isOpen := by
        rintro (_ | s)
        exacts [hS.isOpen_compl, hYo s]
      cover := fun x => by
        by_cases hx : x ∈ S
        exacts [⟨some ⟨x, hx⟩, hxY ⟨x, hx⟩⟩, ⟨none, hx⟩]
      agree := agree }
  set p' : Path v.1 v.1 := p.map continuous_subtype_val with hp'
  have h1 : w.integrate p' = 1 := by
    rw [w.integrate_homotopic p' (Path.refl _) hp, w.integrate_refl]
  have h2 : w.integrate p' = T0.path p := by
    have m : MapsTo p'.toContinuousMap (Icc 0 1) (U none) := fun u _ => (p u).2
    refine (w.increment_in_piece p'.toContinuousMap zero_le_one none m).trans ?_
    refine T0.path_congr fun u => Subtype.ext ?_
    change (p (segment 0 1 u)).1 = (p u).1
    rw [segment_apply, Set.Icc.convexComb_zero_one]
  have h3 : T0.path p = toLoop (Path.Homotopic.Quotient.mk p) := by
    change toLoop ((Transport.chosenPath v v).trans
      ((Path.Homotopic.Quotient.mk p).trans (Transport.chosenPath v v).symm)) = _
    simp
  rw [h2, h3] at h1
  refine Path.Homotopic.Quotient.eq.mp ?_
  rw [Path.Homotopic.Quotient.mk_refl]
  exact congrArg ofLoop h1

end Novikov.SmoothCobordism.LevelGroup
