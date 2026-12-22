module

public import Novikov.StableSmoothing.Smoothing
public import Novikov.SmoothStructure.ProductTheorem.Unique

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix
open scoped Manifold ContDiff

namespace Novikov.StableSmoothing

open DiffStructure Novikov.Cap

section Products

variable {E H E' H' E'' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

theorem smoothOn_mono {σ : DiffStructure I M} {τ : DiffStructure J N} {f : M → N} {s t : Set M}
    (h : σ.SmoothOn τ f s) (hs : t ⊆ s) : σ.SmoothOn τ f t := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  exact ContMDiffOn.mono h hs

theorem smoothOn_of_locally {σ : DiffStructure I M} {τ : DiffStructure J N} {f : M → N} {s : Set M}
    (h : ∀ x ∈ s, ∃ t, IsOpen t ∧ x ∈ t ∧ σ.SmoothOn τ f t) : σ.SmoothOn τ f s := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  intro x hx
  obtain ⟨t,ht,hxt,h⟩ := h x hx
  exact (ContMDiffOn.contMDiffAt h (ht.mem_nhds hxt)).contMDiffWithinAt

theorem smoothOn_congr {σ : DiffStructure I M} {τ : DiffStructure J N} {f g : M → N} {s : Set M}
    (h : σ.SmoothOn τ f s) (e : EqOn g f s) : σ.SmoothOn τ g s := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  exact ContMDiffOn.congr h e

theorem smoothOn_prodMap_id {σ : DiffStructure I M} {τ : DiffStructure J N} (ρ : DiffStructure K P)
    {g : M → N} {s : Set M} (hs : IsOpen s) (h : σ.SmoothOn τ g s) :
    (σ.prod ρ).SmoothOn (τ.prod ρ) (Prod.map g id) (s ×ˢ univ) := by
  have hv : IsOpenEmbedding (Subtype.val : (⟨s ×ˢ univ,hs.prod isOpen_univ⟩ : Opens (M × P)) → M × P) :=
    (hs.prod isOpen_univ).isOpenEmbedding_subtypeVal
  refine (smoothOn_iff_restrict _ _ _ ⟨s ×ˢ univ,hs.prod isOpen_univ⟩).2 (Smooth.prodMk ?_ ?_)
  · exact Smooth.compOn h hs ((smooth_fst σ ρ).comp ((σ.prod ρ).smooth_comap hv)) fun x => x.2.1
  · exact (smooth_snd σ ρ).comp ((σ.prod ρ).smooth_comap hv)

theorem comapLocal_comap_of_commute (τ : DiffStructure I N) {L : M → M} {L' : N → N}
    (hL : IsLocalHomeomorph L) (hL' : IsLocalHomeomorph L') {h : M → N} (hh : IsOpenEmbedding h)
    (hc : h ∘ L = L' ∘ h) (hτ : τ.comapLocal L' hL' = τ) :
    (τ.comap h hh).comapLocal L hL = τ.comap h hh := by
  refine eq_of_locally_restrict _ _ fun x => ?_
  obtain ⟨W,hx,hW⟩ := exists_open_embedding_restrict hL x
  refine ⟨W,hx,?_⟩
  have hv : IsOpenEmbedding (Subtype.val : W → M) := W.isOpen.isOpenEmbedding_subtypeVal
  have h1 : IsOpenEmbedding (h ∘ (L ∘ (Subtype.val : W → M))) := hh.comp hW
  have e : h ∘ (L ∘ (Subtype.val : W → M)) = L' ∘ (h ∘ (Subtype.val : W → M)) :=
    congrArg (· ∘ (Subtype.val : W → M)) hc
  have h2 : IsOpenEmbedding (L' ∘ (h ∘ (Subtype.val : W → M))) := e ▸ h1
  rw [restrict_comapLocal _ hL W hW,comap_comp,DiffStructure.restrict,comap_comp]
  have h3 := comap_comapLocal τ hL' (hh.comp hv) h2
  rw [hτ] at h3
  rw [h3]
  congr 1

variable {V W V' W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup W']
  [NormedSpace ℝ W']

theorem smoothOn_prod_standard {f : V × W → V' × W'} {s : Set (V × W)} (hs : IsOpen s)
    (h : ContDiffOn ℝ ∞ f s) :
    ((standardStructure V).prod (standardStructure W)).SmoothOn
      ((standardStructure V').prod (standardStructure W')) f s := by
  have h1 := (smoothOn_standardStructure_iff hs).mpr h
  have h2 := Smooth.compOn h1 hs
    (smooth_standardStructure_prod_id.comp
      (((standardStructure V).prod (standardStructure W)).smooth_comap
        hs.isOpenEmbedding_subtypeVal)) fun x => x.2
  exact (smoothOn_iff_restrict _ _ _ ⟨s,hs⟩).2 (smooth_standardStructure_id_prod.comp h2)

theorem contDiffOn_of_smoothOn_prod {f : V × W → V' × W'} {s : Set (V × W)} (hs : IsOpen s)
    (h : ((standardStructure V).prod (standardStructure W)).SmoothOn
      ((standardStructure V').prod (standardStructure W')) f s) : ContDiffOn ℝ ∞ f s := by
  refine (smoothOn_standardStructure_iff hs).mp ?_
  have h2 := Smooth.compOn h hs
    (smooth_standardStructure_id_prod.comp
      ((standardStructure (V × W)).smooth_comap hs.isOpenEmbedding_subtypeVal)) fun x => x.2
  exact (smoothOn_iff_restrict _ _ _ ⟨s,hs⟩).2 (smooth_standardStructure_prod_id.comp h2)

end Products

theorem norm_le_norm_diskCoordinates {k : ℕ} (p : Fin k → ℝ) : ‖p‖ ≤ ‖diskCoordinates k p‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le (diskCoordinates k p) i

theorem exists_smoothing_fiber {k d : ℕ} (N : GermNormalForm k d) :
    ∃ f : (Fin k → ℝ) × (Fin d → ℝ) → (Fin d → ℝ),
      IsOpenEmbedding (fun z : (Fin k → ℝ) × (Fin d → ℝ) => (z.1,f z)) ∧
      Represents (FiberGerm.changeBase (diskCoordinates k) N.rescale.germ)⁻¹ f ∧
      ContDiffOn ℝ ∞ (fun z : (Fin k → ℝ) × (Fin d → ℝ) => (z.1,f z))
        {z | 3/4 < ‖diskCoordinates k z.1‖} ∧
      ContDiffOn ℝ ∞ (invFun fun z : (Fin k → ℝ) × (Fin d → ℝ) => (z.1,f z))
        ((fun z : (Fin k → ℝ) × (Fin d → ℝ) => (z.1,f z)) ''
          {z | 3/4 < ‖diskCoordinates k z.1‖}) := by
  obtain ⟨e,he⟩ := Quotient.mk_surjective (FiberGerm.changeBase (diskCoordinates k) N.rescale.germ)
  have heg : FiberGerm.mk e = FiberGerm.changeBase (diskCoordinates k) N.rescale.germ := he
  let A (p : Fin k → ℝ) : SquareMatrix d := N.matrix ((2:ℝ) • diskCoordinates k p)
  let C : Set (Fin k → ℝ) := {p | 3/4 ≤ ‖diskCoordinates k p‖}
  have hC : IsClosed C := isClosed_le continuous_const (continuous_norm.comp (diskCoordinates k).continuous)
  have h2 (p : Fin k → ℝ) (hp : 1/2 < ‖diskCoordinates k p‖) :
      1 < ‖(2:ℝ) • diskCoordinates k p‖ := by
    rw [norm_smul,Real.norm_two]
    linarith
  have hC2 (p) (hp : p ∈ C) : 1 < ‖(2:ℝ) • diskCoordinates k p‖ :=
    h2 p (lt_of_lt_of_le (by norm_num) hp)
  have hA : ContDiffOn ℝ ∞ A C := by
    have hl : ContDiff ℝ ∞ fun p : Fin k → ℝ => (2:ℝ) • diskCoordinates k p :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).symm.contDiff.const_smul (2:ℝ)
    exact N.smooth.comp hl.contDiffOn fun p hp => lt_trans (by norm_num) (hC2 p hp)
  have hO : ∀ p ∈ C, Matrix.of (A p) ∈ Matrix.orthogonalGroup (Fin d) ℝ := fun p hp =>
    N.orthogonal _ (hC2 p hp).le
  have hgerm : ∀ p ∈ C, ∀ᶠ z in 𝓝 (p,(0 : Fin d → ℝ)),
      e.coordinates z = (z.1,Matrix.of (A z.1) *ᵥ z.2) := by
    intro p hp
    let O : Set (Fin k → ℝ) := {p | 1/2 < ‖diskCoordinates k p‖}
    have hOo : IsOpen O := isOpen_lt continuous_const (continuous_norm.comp (diskCoordinates k).continuous)
    let ι : C(O,Fin k → ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
    let g : C(O,exteriorDisk k) := ⟨fun q => ⟨(2:ℝ) • diskCoordinates k q.1,(h2 q.1 q.2).le⟩,
      (((diskCoordinates k).continuous.comp continuous_subtype_val).const_smul (2:ℝ)).subtype_mk _⟩
    have hA' : Continuous fun q : O => A q.1 :=
      N.smooth.continuousOn.comp_continuous
        (((diskCoordinates k).continuous.comp continuous_subtype_val).const_smul (2:ℝ))
        fun q => lt_trans (show (1/2:ℝ) < 1 by norm_num) (h2 q.1 q.2)
    let B : C(O,SquareMatrix d) := ⟨fun q => A q.1,hA'⟩
    have hB (q : O) : Matrix.of (B q) ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
      N.orthogonal _ (h2 q.1 q.2).le
    have hgB : FiberGerm.changeBase ι (FiberGerm.changeBase (diskCoordinates k) N.rescale.germ) =
        matrixGerm B hB := by
      have e2 : (scaleDisk k 2).comp ((diskCoordinates k).comp ι) =
          (⟨Subtype.val,continuous_subtype_val⟩ : C(exteriorDisk k,DiskSpace k)).comp g := rfl
      change FiberGerm.changeBase ι (FiberGerm.changeBase (diskCoordinates k)
        (FiberGerm.changeBase (scaleDisk k 2) N.germ)) = _
      rw [changeBase_changeBase,changeBase_changeBase,e2,← changeBase_changeBase,N.germ_eq,
        matrixGerm_eq_linGerm,changeBase_linGerm,matrixGerm_eq_linGerm]
      exact linGerm_congr _ _ fun _ => rfl
    rw [← heg,matrixGerm_eq_linGerm] at hgB
    have h3 : Represents (FiberGerm.changeBase ι (FiberGerm.mk e))
        fun z => (e.coordinates (z.1.1,z.2)).2 :=
      Represents.changeBase (g := FiberGerm.mk e) (Ψ := fun z => (e.coordinates z).2)
        ⟨e,rfl,fun p => by
          filter_upwards [e.coordinates.open_source.mem_nhds (e.zero_mem p)] with z hz
          exact Prod.ext (e.projection_eq z hz) rfl⟩ ι
    rw [hgB] at h3
    have hp' : 1/2 < ‖diskCoordinates k p‖ := lt_of_lt_of_le (by norm_num) hp
    have h4 := h3.eventuallyEq (represents_linGerm B _) ⟨p,hp'⟩
    have hv : IsOpenEmbedding (Prod.map (Subtype.val : O → Fin k → ℝ) (id : (Fin d → ℝ) → _)) :=
      hOo.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    have h5 : ∀ᶠ z in 𝓝 (p,(0 : Fin d → ℝ)), (e.coordinates z).2 = Matrix.of (A z.1) *ᵥ z.2 := by
      have h6 := hv.map_nhds_eq ((⟨p,hp'⟩ : O),(0 : Fin d → ℝ))
      change _ = 𝓝 (p,0) at h6
      rw [← h6,eventually_map]
      exact h4
    filter_upwards [h5,e.coordinates.open_source.mem_nhds (e.zero_mem p)] with z hz hz'
    exact Prod.ext (e.projection_eq z hz') hz
  obtain ⟨h,hh,hfst,hnear,hrestr⟩ := exists_globalStructure (standardStructure (Fin k → ℝ)) e C hC A
    (contMDiffOn_standardStructure_chartedSpace isOpen_interior (hA.mono interior_subset)) hO hgerm
  let f (z : (Fin k → ℝ) × (Fin d → ℝ)) : Fin d → ℝ := (h z).2
  have e1 : (fun z : (Fin k → ℝ) × (Fin d → ℝ) => (z.1,f z)) = h :=
    funext fun z => Prod.ext (hfst z).symm rfl
  have hf : IsOpenEmbedding (fun z : (Fin k → ℝ) × (Fin d → ℝ) => (z.1,f z)) := e1 ▸ hh
  refine ⟨f,hf,?_,?_⟩
  · rw [← heg]
    refine ⟨e⁻¹,rfl,fun p => ?_⟩
    filter_upwards [hnear p] with z hz
    change e.coordinates.symm z = (z.1,f z)
    rw [← hz]
    exact congrFun e1.symm z
  rw [e1]
  let E1 : Set ((Fin k → ℝ) × (Fin d → ℝ)) := {z | 3/4 < ‖diskCoordinates k z.1‖}
  have hE1 : IsOpen E1 := isOpen_lt continuous_const
    (continuous_norm.comp ((diskCoordinates k).continuous.comp continuous_fst))
  have hsub : ∀ z ∈ (⟨E1,hE1⟩ : Opens _), z.1 ∈ interior C := by
    intro z hz
    refine interior_maximal (fun p (hp : 3/4 < ‖diskCoordinates k p‖) => hp.le)
      (isOpen_lt continuous_const (continuous_norm.comp (diskCoordinates k).continuous)) ?_
    exact hz
  have hr := hrestr ⟨E1,hE1⟩ hsub
  let τ := (standardStructure (Fin k → ℝ)).prod (standardStructure (Fin d → ℝ))
  change (τ.comap h hh).restrict ⟨E1,hE1⟩ = τ.restrict ⟨E1,hE1⟩ at hr
  refine ⟨contDiffOn_of_smoothOn_prod hE1 (smoothOn_comp ((τ.smooth_comap hh).smoothOn univ)
    (smoothOn_id_of_restrict_eq hr.symm) (mapsTo_univ _ _)),?_⟩
  refine contDiffOn_of_smoothOn_prod (hh.isOpenMap _ hE1) ?_
  have h3 : τ.SmoothOn (τ.comap h hh) (invFun h) (h '' E1) :=
    smoothOn_mono (τ.smoothOn_invFun_comap hh) (image_subset_range _ _)
  have h4 : (τ.comap h hh).SmoothOn τ id E1 := smoothOn_id_of_restrict_eq hr
  have hm : MapsTo (invFun h) (h '' E1) E1 := by
    rintro _ ⟨z,hz,rfl⟩
    rwa [leftInverse_invFun hh.injective z]
  exact smoothOn_comp h4 h3 hm

theorem surjective_baseProjection (k n : ℕ) : Surjective (baseProjection k n) := by
  intro x
  choose t ht using fun i => QuotientAddGroup.mk_surjective (x.2 i)
  exact ⟨(x.1,t),Prod.ext rfl (funext ht)⟩

theorem nonempty_torusSmoothing {k n d m : ℕ} (hd : 1 ≤ d) (hm : 4 ≤ m) (h : k + n = m+1)
    (N : GermNormalForm k d) : Nonempty (TorusSmoothing N n) := by
  obtain ⟨f,hf,hrep,hfs,hfi⟩ := exists_smoothing_fiber N
  let eq : TorusCover k n ≃L[ℝ] (Fin (m+1) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_fin_fun,
      Module.finrank_fin_fun,h])
  let _ := baseCharts (k := k) (n := n) eq
  have := isManifold_baseCharts (k := k) (n := n) eq
  let σM := baseStructure (k := k) (n := n) eq
  let V := Fin d → ℝ
  let std := standardTorusStructure k n
  let euc := standardStructure V
  let M := TorusBase k n
  let pr : C(Fin k → ℝ,DiskSpace k) := diskCoordinates k
  let H (q : M × V) : M × V := (q.1,f (q.1.1,q.2))
  have hH : IsOpenEmbedding H := by
    let e : (M × V) ≃ₜ ((Fin k → ℝ) × V) × UnitAddTorus (Fin n) :=
      { toFun := fun x => ((x.1.1,x.2),x.1.2)
        invFun := fun y => ((y.1.1,y.2),y.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
          (continuous_snd.comp continuous_fst)
        continuous_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
          (continuous_snd.comp continuous_fst) }
    have h : H = e.symm ∘ Prod.map (fun z : (Fin k → ℝ) × V => (z.1,f z)) id ∘ e := rfl
    rw [h]
    exact e.symm.isOpenEmbedding.comp ((hf.prodMap IsOpenEmbedding.id).comp e.isOpenEmbedding)
  let Sig : DiffStructure ((manifoldModel (m+1)).prod 𝓘(ℝ, V)) (M × V) := (σM.prod euc).comap H hH
  let U : Opens M := ⟨{q | 3/4 < ‖pr q.1‖},isOpen_lt continuous_const
    (continuous_norm.comp (pr.continuous.comp continuous_fst))⟩
  let hcov : TorusCover k n × V → TorusCover k n × V := coverEmbedding f
  have hhc : IsOpenEmbedding hcov := isOpenEmbedding_coverEmbedding hf
  let E1 : Set ((Fin k → ℝ) × V) := {z | 3/4 < ‖pr z.1‖}
  have hE1 : IsOpen E1 := isOpen_lt continuous_const
    (continuous_norm.comp (pr.continuous.comp continuous_fst))
  have hE1' : IsOpen ((fun z : (Fin k → ℝ) × V => (z.1,f z)) '' E1) := hf.isOpenMap _ hE1
  let πh : TorusCover k n × V → M × V := Prod.map (baseProjection k n) id
  have hπ : IsLocalHomeomorph (baseProjection k n) := isLocalHomeomorph_baseProjection k n
  have hπh : IsLocalHomeomorph πh := isLocalHomeomorph_prodMap_id hπ V
  have πs : std.Smooth σM (baseProjection k n) := smooth_baseProjection eq
  have πhs : (std.prod euc).Smooth (σM.prod euc) πh :=
    Smooth.prodMk (πs.comp (smooth_fst _ _)) (smooth_snd _ _)
  have covs : (std.prod euc).SmoothOn (std.prod euc) hcov {x | 3/4 < ‖pr x.1.1‖} := by
    have ho : IsOpen {x : TorusCover k n × V | 3/4 < ‖pr x.1.1‖} := isOpen_lt continuous_const
      (continuous_norm.comp (pr.continuous.comp (continuous_fst.comp continuous_fst)))
    refine smoothOn_prod_standard ho ?_
    have h1 : ContDiffOn ℝ ∞ (fun x : TorusCover k n × V => f (x.1.1,x.2))
        {x | 3/4 < ‖pr x.1.1‖} := by
      have hl : ContDiff ℝ ∞ fun x : TorusCover k n × V => (x.1.1,x.2) :=
        (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
      exact (contDiff_snd.comp_contDiffOn hfs).comp hl.contDiffOn fun x hx => hx
    exact contDiff_fst.contDiffOn.prodMk h1
  let hcovi : TorusCover k n × V → TorusCover k n × V := fun x =>
    (x.1,(invFun (fun z : (Fin k → ℝ) × V => (z.1,f z)) (x.1.1,x.2)).2)
  have hcovi_eq (z : TorusCover k n) (v : V) : hcovi (z,f (z.1,v)) = (z,v) := by
    have h : (invFun (fun z : (Fin k → ℝ) × V => (z.1,f z)) (z.1,f (z.1,v))).2 = v :=
      congrArg Prod.snd (leftInverse_invFun hf.injective (z.1,v))
    change (z,(invFun (fun z : (Fin k → ℝ) × V => (z.1,f z)) (z.1,f (z.1,v))).2) = (z,v)
    rw [h]
  have covis : (std.prod euc).SmoothOn (std.prod euc) hcovi
      {x | (x.1.1,x.2) ∈ (fun z : (Fin k → ℝ) × V => (z.1,f z)) '' E1} := by
    have hl : ContDiff ℝ ∞ fun x : TorusCover k n × V => (x.1.1,x.2) :=
      (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
    have ho : IsOpen {x : TorusCover k n × V |
        (x.1.1,x.2) ∈ (fun z : (Fin k → ℝ) × V => (z.1,f z)) '' E1} := hE1'.preimage hl.continuous
    refine smoothOn_prod_standard ho ?_
    exact contDiff_fst.contDiffOn.prodMk
      ((contDiff_snd.comp_contDiffOn hfi).comp hl.contDiffOn fun x hx => hx)
  have Hs : (σM.prod euc).SmoothOn (σM.prod euc) H ((U : Set M) ×ˢ univ) := by
    refine smoothOn_of_locally fun x hx => ?_
    obtain ⟨y,hy⟩ := surjective_baseProjection k n x.1
    obtain ⟨s,g,so,ys,gs,gr,-⟩ := exists_smooth_local_inverse eq y
    rw [hy] at ys
    refine ⟨(s ∩ U) ×ˢ univ,(so.inter U.isOpen).prod isOpen_univ,⟨⟨ys,hx.1⟩,mem_univ _⟩,?_⟩
    have g1 := smoothOn_prodMap_id euc so gs
    have gfst (q : M) (hq : q ∈ s) : (g q).1 = q.1 := congrArg Prod.fst (gr q hq)
    have c1 := smoothOn_comp covs (smoothOn_mono g1 (prod_mono (inter_subset_left : s ∩ U ⊆ s)
      subset_rfl)) (fun q hq => by
        change 3/4 < ‖pr (g q.1).1‖
        rw [gfst _ hq.1.1]
        exact hq.1.2)
    have c2 := smoothOn_comp (πhs.smoothOn univ) c1 (mapsTo_univ _ _)
    refine smoothOn_congr c2 fun q hq => ?_
    change H q = πh (hcov (g q.1,q.2))
    change (q.1,f (q.1.1,q.2)) = (baseProjection k n (g q.1),f ((g q.1).1,q.2))
    rw [gr _ hq.1.1,gfst _ hq.1.1]
  have Hi : (σM.prod euc).SmoothOn (σM.prod euc) (invFun H) (H '' ((U : Set M) ×ˢ univ)) := by
    refine smoothOn_of_locally fun w hw => ?_
    obtain ⟨x,hx,rfl⟩ := hw
    obtain ⟨y,hy⟩ := surjective_baseProjection k n x.1
    obtain ⟨s,g,so,ys,gs,gr,-⟩ := exists_smooth_local_inverse eq y
    rw [hy] at ys
    let T : Set (M × V) := H '' ((s ∩ U) ×ˢ univ)
    have To : IsOpen T := hH.isOpenMap _ ((so.inter U.isOpen).prod isOpen_univ)
    refine ⟨T,To,⟨x,⟨⟨ys,hx.1⟩,mem_univ _⟩,rfl⟩,?_⟩
    have g1 := smoothOn_prodMap_id euc so gs
    have gfst (q : M) (hq : q ∈ s) : (g q).1 = q.1 := congrArg Prod.fst (gr q hq)
    have c1 := smoothOn_comp covis (smoothOn_mono g1 (show T ⊆ s ×ˢ univ by
      rintro _ ⟨q,hq,rfl⟩
      exact ⟨hq.1.1,mem_univ _⟩)) (fun w hw => by
        obtain ⟨q,hq,rfl⟩ := hw
        change ((g q.1).1,f (q.1.1,q.2)) ∈ (fun z : (Fin k → ℝ) × V => (z.1,f z)) '' E1
        rw [gfst _ hq.1.1]
        exact ⟨(q.1.1,q.2),hq.1.2,rfl⟩)
    have c2 := smoothOn_comp (πhs.smoothOn univ) c1 (mapsTo_univ _ _)
    refine smoothOn_congr c2 fun w hw => ?_
    obtain ⟨q,hq,rfl⟩ := hw
    rw [leftInverse_invFun hH.injective q]
    change q = πh (hcovi (g q.1,f (q.1.1,q.2)))
    have e := hcovi_eq (g q.1) q.2
    rw [gfst _ hq.1.1] at e
    rw [e]
    exact Prod.ext (gr _ hq.1.1).symm rfl
  have hrestr : Sig.restrict ⟨(U : Set M) ×ˢ univ,U.isOpen.prod isOpen_univ⟩ =
      (σM.prod euc).restrict ⟨(U : Set M) ×ˢ univ,U.isOpen.prod isOpen_univ⟩ := by
    have Uo : IsOpen ((U : Set M) ×ˢ (univ : Set V)) := U.isOpen.prod isOpen_univ
    refine restrict_eq_of_smoothOn ?_ ?_
    · have h1 : Sig.SmoothOn (σM.prod euc) H ((U : Set M) ×ˢ univ) :=
        ((σM.prod euc).smooth_comap hH).smoothOn _
      have h2 := smoothOn_comp Hi h1 (mapsTo_image _ _)
      exact smoothOn_congr h2 fun q _ => (leftInverse_invFun hH.injective q).symm
    · have h1 := (smoothOn_iff_restrict _ _ _ ⟨_,Uo⟩).1 Hs
      exact (smoothOn_iff_restrict _ _ _ ⟨_,Uo⟩).2 (smooth_into_comap (f := Subtype.val) hH h1)
  have hρ : Sig.comap (Prod.map Subtype.val id)
      (U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id) =
        (σM.restrict U).prod (euclidean d) := by
    have h1 := comap_eq_of_eq_restrict hrestr
      (U.isOpen.isOpenEmbedding_subtypeVal.prodMap (IsOpenEmbedding.id : IsOpenEmbedding (id : V → V)))
      fun w => ⟨w.1.2,mem_univ _⟩
    refine h1.trans ?_
    rw [comap_prod σM euc U.isOpen.isOpenEmbedding_subtypeVal IsOpenEmbedding.id,
      DiffStructure.comap_id]
    rfl
  have bM : (manifoldModel (m+1)).boundary M = ∅ := by
    rw [← σM.boundary_eq]
    exact boundary_baseStructure eq
  have hm' : 6 ≤ m+1 ∨ m+1 = 5 ∧ (manifoldModel (m+1)).boundary M ⊆ U := by
    rcases Nat.lt_or_ge m 5 with h5 | h5
    · exact Or.inr ⟨by omega,by rw [bM]; exact empty_subset _⟩
    · exact Or.inl (by omega)
  obtain ⟨σ',hσ'U,Γ,cΓ,rΓ⟩ := product_structure hd Sig U (σM.restrict U) hρ hm'
  let κ := halfProdEquiv m d
  obtain ⟨Γc,cc,rc⟩ := exists_concordance_changeModel κ Γ cΓ
  let _ := (Sig.changeModel κ).chartedSpace
  have bprod : (σM.prod euc).boundary = ∅ := by
    have h : (σM.prod euc).boundary = Prod.fst ⁻¹' σM.boundary := by
      have a : (σM.prod euc).boundary = ((manifoldModel (m+1)).prod 𝓘(ℝ, V)).boundary (M × V) :=
        DiffStructure.boundary_eq _
      rw [a,ModelWithCorners.boundary_of_boundaryless_right,σM.boundary_eq]
      ext p
      exact and_iff_left (mem_univ _)
    rw [h,boundary_baseStructure,preimage_empty]
  have bY : (manifoldModel (m+d+1)).boundary (M × V) = ∅ := by
    rw [← (Sig.changeModel κ).boundary_eq,boundary_changeModel,boundary_congr Sig (σM.prod euc),
      bprod]
  have hU' : IsOpen ((U : Set M) ×ˢ (univ : Set V)) := U.isOpen.prod isOpen_univ
  obtain ⟨F,F1,F0,Frel,κ1,hκ1,hκ⟩ := exists_isotopy_of_concordance (by omega : 5 ≤ m+d+1) bY Γc cc
    (C := {y : M × V | 4/5 ≤ ‖pr y.1.1‖}) (U := (U : Set M) ×ˢ univ)
    (isClosed_le continuous_const
      (continuous_norm.comp (pr.continuous.comp (continuous_fst.comp continuous_fst)))) hU'
    (fun y hy => ⟨lt_of_lt_of_le (show (3/4:ℝ) < 4/5 by norm_num) hy,mem_univ _⟩) (rc _ rΓ)
  have hκ' : (σ'.prod euc).comap κ1 κ1.isOpenEmbedding = Sig := by
    have h := congrArg (fun τ => τ.changeModel κ.symm) hκ
    simp only [changeModel_comap,changeModel_symm] at h
    exact h
  have : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  have liftX : ∀ (G0 : unitInterval × (M × V) ≃ₜ unitInterval × (M × V)),
      (∀ y, G0 (0,y) = (0,y)) →
      ∃ G : C(unitInterval × (TorusCover k n × V),TorusCover k n × V),
        (∀ x, G (0,x) = x) ∧ ∀ z, πh (G z) = (G0 (z.1,πh z.2)).2 := by
    intro G0 h0
    have hc : Continuous fun z : unitInterval × (TorusCover k n × V) => G0 (z.1,πh z.2) :=
      G0.continuous.comp (continuous_fst.prodMk (hπh.continuous.comp continuous_snd))
    let g : C(unitInterval × (TorusCover k n × V),TorusBase k n) :=
      ⟨fun z => (G0 (z.1,πh z.2)).2.1,continuous_fst.comp (continuous_snd.comp hc)⟩
    have hbase : baseProjection k n (0 : TorusCover k n) = g (0,0) := by
      change _ = (G0 (0,πh 0)).2.1
      rw [h0]
      rfl
    obtain ⟨T,T0,Tq⟩ := exists_torus_base_lift g (0,0) 0 hbase
    have T00 (x : TorusCover k n × V) : T (0,x) = x.1 := by
      have e := eq_of_torus_base_lifts (A := TorusCover k n × V) (G := fun x => T (0,x))
        (H := Prod.fst) (T.continuous.comp (continuous_const.prodMk continuous_id)) continuous_fst
        (fun x => by
          rw [Tq]
          change (G0 (0,πh x)).2.1 = _
          rw [h0]
          rfl) 0 T0
      exact congrFun e x
    refine ⟨⟨fun z => (T z,(G0 (z.1,πh z.2)).2.2),
      T.continuous.prodMk (continuous_snd.comp (continuous_snd.comp hc))⟩,fun x => ?_,
      fun z => Prod.ext (Tq z) rfl⟩
    refine Prod.ext (T00 x) ?_
    change (G0 (0,πh x)).2.2 = x.2
    rw [h0]
    rfl
  have uniqX : ∀ G K : unitInterval → TorusCover k n × V, Continuous G → Continuous K →
      (∀ t, πh (G t) = πh (K t)) → G 0 = K 0 → G = K := by
    intro G K hG hK e e0
    have h1 := eq_of_torus_base_lifts (continuous_fst.comp hG) (continuous_fst.comp hK)
      (fun t => congrArg Prod.fst (e t)) 0 (congrArg Prod.fst e0)
    funext t
    have h2 : (G t).2 = (K t).2 := (congrArg Prod.snd (e t) :)
    exact Prod.ext (congrFun h1 t) h2
  obtain ⟨F',F'1,F'0,F'q⟩ := exists_isotopy_lift liftX uniqX F F1 F0
  have F'ext (t : unitInterval) (x : TorusCover k n × V) (hx : 4/5 ≤ ‖pr x.1.1‖) :
      F' (t,x) = (t,x) := by
    have e := uniqX (fun s => (F' (s,x)).2) (fun _ => x)
      (continuous_snd.comp (F'.continuous.comp (continuous_id.prodMk continuous_const)))
      continuous_const (fun s => by
        have h := congrArg Prod.snd (F'q (s,x))
        refine h.trans ?_
        change (F (s,πh x)).2 = πh x
        rw [Frel s (πh x) hx]) (by rw [F'0])
    exact Prod.ext (F'1 _) (congrFun e t)
  have F's (z) : (F'.symm z).1 = z.1 := by
    have h := F'1 (F'.symm z)
    rwa [F'.apply_symm_apply,eq_comm] at h
  have hF'l (x : TorusCover k n × V) : F' (1,x) = (1,(F' (1,x)).2) := Prod.ext (F'1 _) rfl
  have hF'r (x : TorusCover k n × V) : F'.symm (1,x) = (1,(F'.symm (1,x)).2) :=
    Prod.ext (F's _) rfl
  let Φ : (TorusCover k n × V) ≃ₜ (TorusCover k n × V) :=
    { toFun := fun x => (F' (1,x)).2
      invFun := fun x => (F'.symm (1,x)).2
      left_inv := fun x => by
        change (F'.symm (1,(F' (1,x)).2)).2 = x
        rw [← hF'l,F'.symm_apply_apply]
      right_inv := fun x => by
        change (F' (1,(F'.symm (1,x)).2)).2 = x
        rw [← hF'r,F'.apply_symm_apply]
      continuous_toFun := continuous_snd.comp (F'.continuous.comp
        (continuous_const.prodMk continuous_id))
      continuous_invFun := continuous_snd.comp (F'.symm.continuous.comp
        (continuous_const.prodMk continuous_id)) }
  have hΦq (x : TorusCover k n × V) : πh (Φ x) = κ1 (πh x) := by
    have h := congrArg Prod.snd (F'q (1,x))
    refine h.trans ?_
    change (F (1,πh x)).2 = κ1 (πh x)
    rw [hκ1]
  have b' : (σ'.comapLocal (baseProjection k n) hπ).boundary = ∅ := by
    rw [boundary_comapLocal,boundary_congr σ' σM,boundary_baseStructure,preimage_empty]
  obtain ⟨σx,s1,s2⟩ := exists_fullStructure eq (σ'.comapLocal (baseProjection k n) hπ) b'
  have sπ : σx.Smooth σ' (baseProjection k n) := (smooth_comapLocal σ' hπ).comp s2
  have intoσx : ∀ (α : DiffStructure 𝓘(ℝ, TorusCover k n) (TorusCover k n))
      (g : TorusCover k n → TorusCover k n), Continuous g →
      α.Smooth σ' (baseProjection k n ∘ g) → α.Smooth σx g := fun α g hg h =>
    s1.comp (smooth_into_comapLocal σ' hπ hg h)
  let Sc : DiffStructure (𝓘(ℝ, TorusCover k n).prod 𝓘(ℝ, V)) (TorusCover k n × V) :=
    (std.prod euc).comap hcov hhc
  have π1 : Sc.Smooth Sig πh := smooth_into_comap hH (πhs.comp ((std.prod euc).smooth_comap hhc))
  obtain ⟨k1,k2⟩ := smooth_of_comap_homeomorph_eq κ1 hκ'
  have e1 : Sc.Smooth (σx.prod euc) Φ := by
    have h1 : Sc.Smooth (σ'.prod euc) (πh ∘ Φ) := by
      have e : πh ∘ Φ = κ1 ∘ πh := funext hΦq
      rw [e]
      exact k1.comp π1
    have h2 := smooth_into_comapLocal (σ'.prod euc) hπh Φ.continuous h1
    rw [comapLocal_prod_map_id σ' euc hπ hπh] at h2
    exact (Smooth.prodMk (s1.comp (smooth_fst _ _)) (smooth_snd _ _)).comp h2
  have e2 : (σx.prod euc).Smooth Sc Φ.symm := by
    refine smooth_into_comap (f := Φ.symm) hhc (smooth_of_locally fun x0 => ?_)
    obtain ⟨s,g,so,ys,gs,-,gl⟩ := exists_smooth_local_inverse eq (Φ.symm x0).1
    have hev : ∀ᶠ x in 𝓝 x0, baseProjection k n (Φ.symm x).1 ∈ s ∧
        g (baseProjection k n (Φ.symm x).1) = (Φ.symm x).1 := by
      have hc : Tendsto (fun x => (Φ.symm x).1) (𝓝 x0) (𝓝 (Φ.symm x0).1) :=
        (continuous_fst.comp Φ.symm.continuous).tendsto x0
      exact hc.eventually (((hπ.continuous.tendsto _).eventually (so.mem_nhds ys)).and gl)
    obtain ⟨t,ht,ho,xt⟩ := _root_.eventually_nhds_iff.1 hev
    refine ⟨t,ho,xt,?_⟩
    have c1 : (σx.prod euc).SmoothOn (σ'.prod euc) πh t :=
      (Smooth.prodMk (sπ.comp (smooth_fst _ _)) (smooth_snd _ _)).smoothOn t
    have c2 := smoothOn_comp (k2.smoothOn univ) c1 (mapsTo_univ _ _)
    have c3 := smoothOn_comp (((σM.prod euc).smooth_comap hH).smoothOn univ) c2 (mapsTo_univ _ _)
    have g1 := smoothOn_prodMap_id euc so gs
    have key (x : TorusCover k n × V) : κ1.symm (πh x) = πh (Φ.symm x) := by
      apply κ1.injective
      rw [κ1.apply_symm_apply,← hΦq,Φ.apply_symm_apply]
    have c4 := smoothOn_comp g1 c3 (fun x hx => by
      change H (κ1.symm (πh x)) ∈ s ×ˢ univ
      rw [key x]
      exact ⟨(ht x hx).1,mem_univ _⟩)
    refine smoothOn_congr c4 fun x hx => ?_
    change hcov (Φ.symm x) = Prod.map g id (H (κ1.symm (πh x)))
    rw [key x]
    change ((Φ.symm x).1,f ((Φ.symm x).1.1,(Φ.symm x).2)) =
      (g (baseProjection k n (Φ.symm x).1),f ((Φ.symm x).1.1,(Φ.symm x).2))
    rw [(ht x hx).2]
  have comapΦ : (σx.prod euc).comap Φ Φ.isOpenEmbedding = Sc := comap_homeomorph_eq Φ e1 e2
  have Tπ (a : Fin n → ℤ) (z : TorusCover k n) :
      baseProjection k n (latticeTranslation a z) = baseProjection k n z := by
    refine Prod.ext rfl (funext fun i => ?_)
    change ((z.2 i + (a i : ℝ) : ℝ) : UnitAddCircle) = (z.2 i : UnitAddCircle)
    have h : ((a i : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨a i,by simp⟩
    rw [AddCircle.coe_add,h,add_zero]
  have periodic (a : Fin n → ℤ) :
      σx.comap (latticeTranslation a) (latticeTranslation a).isOpenEmbedding = σx := by
    refine comap_homeomorph_eq (latticeTranslation a) ?_ ?_
    · refine intoσx _ _ (latticeTranslation a).continuous ?_
      have e : baseProjection k n ∘ latticeTranslation a = baseProjection k n := funext (Tπ a)
      rw [e]
      exact sπ
    · refine intoσx _ _ (latticeTranslation a).symm.continuous ?_
      have e : baseProjection k n ∘ (latticeTranslation a).symm = baseProjection k n :=
        funext fun z => by
          have h := Tπ a ((latticeTranslation a).symm z)
          rw [Homeomorph.apply_symm_apply] at h
          exact h.symm
      rw [e]
      exact sπ
  have standard : σx.AgreeNear std {z | 1 ≤ ‖z.1‖} := by
    let Vc : Opens (TorusCover k n) := ⟨{z | 3/4 < ‖pr z.1‖},isOpen_lt continuous_const
      (continuous_norm.comp (pr.continuous.comp continuous_fst))⟩
    have hmap : MapsTo (baseProjection k n) Vc U := fun z hz => hz
    refine ⟨Vc,fun z hz => lt_of_lt_of_le (show (3/4:ℝ) < 1 by norm_num)
      (le_trans hz (norm_le_norm_diskCoordinates z.1)),restrict_eq_of_smoothOn ?_ ?_⟩
    · refine smoothOn_of_locally fun z hz => ?_
      obtain ⟨s,g,so,ys,gs,-,gl⟩ := exists_smooth_local_inverse eq z
      obtain ⟨t,ht,ho,zt⟩ := _root_.eventually_nhds_iff.1 gl
      let W : Set (TorusCover k n) := t ∩ Vc ∩ baseProjection k n ⁻¹' s
      refine ⟨W,(ho.inter Vc.isOpen).inter (so.preimage hπ.continuous),⟨⟨zt,hz⟩,ys⟩,?_⟩
      have c1 : σx.SmoothOn σ' (baseProjection k n) W := sπ.smoothOn _
      have c2 : σ'.SmoothOn σM id U := smoothOn_id_of_restrict_eq hσ'U
      have c3 := smoothOn_comp c2 c1 (fun x hx => hmap hx.1.2)
      have c4 := smoothOn_comp gs c3 (fun x hx => hx.2)
      exact smoothOn_congr c4 fun x hx => (ht x hx.1.1).symm
    · have c0 : σM.SmoothOn σ' id U := smoothOn_id_of_restrict_eq hσ'U.symm
      have c1 : std.SmoothOn σ' (baseProjection k n) Vc := smoothOn_comp c0 (πs.smoothOn _) hmap
      have c2 := smoothOn_into_comapLocal σ' hπ (g := id) Vc.isOpen continuousOn_id c1
      exact smoothOn_comp (s1.smoothOn univ) c2 (mapsTo_univ _ _)
  have invariant : IsCoveringInvariant σx := by
    intro l hl
    let L : TorusBase k n → TorusBase k n := Prod.map id (torusCovering n l)
    have hL : IsLocalHomeomorph L := by
      intro x
      obtain ⟨c,hx,hc⟩ := isLocalHomeomorph_torusCovering n hl x.2
      refine ⟨(OpenPartialHomeomorph.refl (Fin k → ℝ)).prod c,⟨mem_univ _,hx⟩,?_⟩
      funext y
      exact Prod.ext rfl (congrFun hc y.2)
    let scal := latticeScaling (k := k) (n := n) l hl
    have Lπ (z : TorusCover k n) : L (baseProjection k n z) = baseProjection k n (scal z) := by
      refine Prod.ext rfl (funext fun i => ?_)
      change l • (z.2 i : UnitAddCircle) = (((l:ℝ) * z.2 i : ℝ) : UnitAddCircle)
      rw [← nsmul_eq_mul,AddCircle.coe_nsmul]
    have scs : std.Smooth std scal :=
      smooth_standardStructure (contDiff_fst.prodMk (contDiff_snd.const_smul (l:ℝ)))
    have sci : std.Smooth std scal.symm :=
      smooth_standardStructure (contDiff_fst.prodMk (contDiff_snd.const_smul (l:ℝ)⁻¹))
    have hLs : σM.comapLocal L hL = σM := by
      refine (eq_comapLocal_of_smooth (σ := σM) (τ := σM) hL ?_ ?_).symm
      · refine smooth_of_locally fun q => ?_
        obtain ⟨z,hz⟩ := surjective_baseProjection k n q
        obtain ⟨s,g,so,ys,gs,gr,-⟩ := exists_smooth_local_inverse eq z
        rw [hz] at ys
        refine ⟨s,so,ys,?_⟩
        have c := smoothOn_comp ((πs.comp scs).smoothOn univ) gs (mapsTo_univ _ _)
        refine smoothOn_congr c fun w hw => ?_
        change L w = baseProjection k n (scal (g w))
        rw [← Lπ,gr w hw]
      · intro q
        obtain ⟨z,rfl⟩ := surjective_baseProjection k n q
        obtain ⟨s,g,so,ys,gs,-,gl⟩ := exists_smooth_local_inverse eq (scal z)
        rw [← Lπ] at ys
        refine ⟨s,fun w => baseProjection k n (scal.symm (g w)),so,ys,
          smoothOn_comp ((πs.comp sci).smoothOn univ) gs (mapsTo_univ _ _),?_⟩
        have h1 : ∀ᶠ y in 𝓝 z, g (baseProjection k n (scal y)) = scal y :=
          (scal.continuous.tendsto z).eventually gl
        rw [← hπ.map_nhds_eq z,eventually_map]
        filter_upwards [h1] with y hy
        rw [Lπ,hy,scal.symm_apply_apply]
    let Lh : M × V → M × V := Prod.map L id
    have hLh : IsLocalHomeomorph Lh := isLocalHomeomorph_prodMap_id hL V
    have τinv : (σM.prod euc).comapLocal Lh hLh = σM.prod euc := by
      rw [comapLocal_prod_map_id σM euc hL hLh,hLs]
    have Sinv : Sig.comapLocal Lh hLh = Sig :=
      comapLocal_comap_of_commute (σM.prod euc) hLh hLh hH rfl τinv
    obtain ⟨Γ',c',r'⟩ := exists_concordance_comapLocal κ Γ cΓ hLh
    have aux : ∀ (α β : DiffStructure ((manifoldModel (m+1)).prod 𝓘(ℝ, V)) (M × V))
        (Δ : α.Concordance β), Δ.IsConditioned → Δ.IsRel ((U : Set M) ×ˢ univ) → α = Sig →
        β = (σ'.comapLocal L hL).prod euc →
        ∃ Δ' : Sig.Concordance ((σ'.comapLocal L hL).prod euc), Δ'.IsConditioned ∧
          Δ'.IsRel ((U : Set M) ×ˢ univ) := by
      rintro α β Δ c r rfl rfl
      exact ⟨Δ,c,r⟩
    obtain ⟨Γ'',c'',r''⟩ := aux _ _ Γ' c' (r' _ rΓ) Sinv (comapLocal_prod_map_id σ' euc hL hLh)
    obtain ⟨Δ,cΔ,rΔ⟩ := product_structure_unique hd Sig U σ' (σ'.comapLocal L hL) Γ cΓ rΓ Γ'' c''
      r'' hm'
    obtain ⟨FM,F1M,F0M,FrelM,κM,hκ1M,hκM⟩ := exists_isotopy_of_concordance (by omega : 5 ≤ m+1) bM Δ
      cΔ (C := {q : M | 4/5 ≤ ‖pr q.1‖}) (U := (U : Set M))
      (isClosed_le continuous_const (continuous_norm.comp (pr.continuous.comp continuous_fst)))
      U.isOpen (fun q hq => lt_of_lt_of_le (show (3/4:ℝ) < 4/5 by norm_num) hq) rΔ
    have liftM : ∀ (G0 : unitInterval × M ≃ₜ unitInterval × M), (∀ y, G0 (0,y) = (0,y)) →
        ∃ G : C(unitInterval × TorusCover k n,TorusCover k n),
          (∀ x, G (0,x) = x) ∧ ∀ z, baseProjection k n (G z) = (G0 (z.1,baseProjection k n z.2)).2 := by
      intro G0 h0
      let g : C(unitInterval × TorusCover k n,TorusBase k n) :=
        ⟨fun z => (G0 (z.1,baseProjection k n z.2)).2,continuous_snd.comp
          (G0.continuous.comp (continuous_fst.prodMk (hπ.continuous.comp continuous_snd)))⟩
      have hbase : baseProjection k n (0 : TorusCover k n) = g (0,0) := by
        change _ = (G0 (0,baseProjection k n 0)).2
        rw [h0]
      obtain ⟨T,T0,Tq⟩ := exists_torus_base_lift g (0,0) 0 hbase
      have T00 := eq_of_torus_base_lifts (A := TorusCover k n) (G := fun x => T (0,x)) (H := id)
        (T.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id
        (fun x => by
          rw [Tq]
          change (G0 (0,baseProjection k n x)).2 = _
          rw [h0]
          rfl) 0 T0
      exact ⟨T,fun x => congrFun T00 x,Tq⟩
    have uniqM : ∀ G K : unitInterval → TorusCover k n, Continuous G → Continuous K →
        (∀ t, baseProjection k n (G t) = baseProjection k n (K t)) → G 0 = K 0 → G = K :=
      fun G K hG hK e e0 => eq_of_torus_base_lifts hG hK e 0 e0
    obtain ⟨G,G1,G0',Gq⟩ := exists_isotopy_lift liftM uniqM FM F1M F0M
    have Gq' (s : unitInterval) (z : TorusCover k n) :
        baseProjection k n (G (s,z)).2 = (FM (s,baseProjection k n z)).2 :=
      congrArg Prod.snd (Gq (s,z))
    have Gc (z : TorusCover k n) : Continuous fun s => (G (s,z)).2 :=
      continuous_snd.comp (G.continuous.comp (continuous_id.prodMk continuous_const))
    have G's (z) : (G.symm z).1 = z.1 := by
      have h := G1 (G.symm z)
      rwa [G.apply_symm_apply,eq_comm] at h
    have hGl (x : TorusCover k n) : G (1,x) = (1,(G (1,x)).2) := Prod.ext (G1 _) rfl
    have hGr (x : TorusCover k n) : G.symm (1,x) = (1,(G.symm (1,x)).2) := Prod.ext (G's _) rfl
    let Ψ : TorusCover k n ≃ₜ TorusCover k n :=
      { toFun := fun x => (G (1,x)).2
        invFun := fun x => (G.symm (1,x)).2
        left_inv := fun x => by
          change (G.symm (1,(G (1,x)).2)).2 = x
          rw [← hGl,G.symm_apply_apply]
        right_inv := fun x => by
          change (G (1,(G.symm (1,x)).2)).2 = x
          rw [← hGr,G.apply_symm_apply]
        continuous_toFun := continuous_snd.comp (G.continuous.comp
          (continuous_const.prodMk continuous_id))
        continuous_invFun := continuous_snd.comp (G.symm.continuous.comp
          (continuous_const.prodMk continuous_id)) }
    have Ψq (z : TorusCover k n) : baseProjection k n (Ψ z) = κM (baseProjection k n z) := by
      refine (Gq' 1 z).trans ?_
      rw [hκ1M]
    have Ψa (a : Fin n → ℤ) (z : TorusCover k n) :
        Ψ (latticeTranslation a z) = latticeTranslation a (Ψ z) := by
      have e := uniqM (fun s => (G (s,latticeTranslation a z)).2)
        (fun s => latticeTranslation a (G (s,z)).2) (Gc _)
        ((latticeTranslation a).continuous.comp (Gc z))
        (fun s => by rw [Gq',Tπ,Tπ,Gq']) (by rw [G0',G0'])
      exact congrFun e 1
    have Ψid (z : TorusCover k n) (hz : 1 ≤ ‖z.1‖) : Ψ z = z := by
      have hC : 4/5 ≤ ‖pr (baseProjection k n z).1‖ :=
        le_trans (show (4/5:ℝ) ≤ 1 by norm_num) (le_trans hz (norm_le_norm_diskCoordinates z.1))
      have e := uniqM (fun s => (G (s,z)).2) (fun _ => z) (Gc z) continuous_const
        (fun s => by rw [Gq',FrelM s _ hC]) (by rw [G0'])
      exact congrFun e 1
    refine ⟨Ψ.symm,fun a z => ?_,fun z hz => ?_,?_⟩
    · apply Ψ.injective
      rw [Ψ.apply_symm_apply,Ψa,Ψ.apply_symm_apply]
    · apply Ψ.injective
      rw [Ψ.apply_symm_apply,Ψid z hz]
    refine comap_homeomorph_eq (σ := σx.comap scal scal.isOpenEmbedding) (τ := σx) Ψ.symm ?_ ?_
    · refine intoσx _ _ Ψ.symm.continuous ?_
      have e : baseProjection k n ∘ Ψ.symm = κM.symm ∘ baseProjection k n := by
        funext z
        apply κM.injective
        change κM (baseProjection k n (Ψ.symm z)) = κM (κM.symm (baseProjection k n z))
        rw [← Ψq,Ψ.apply_symm_apply,κM.apply_symm_apply]
      rw [e]
      have a1 : (σx.comap scal scal.isOpenEmbedding).Smooth (σ'.comapLocal L hL)
          (baseProjection k n) := by
        refine smooth_into_comapLocal σ' hL hπ.continuous ?_
        have e' : L ∘ baseProjection k n = baseProjection k n ∘ scal := funext Lπ
        rw [e']
        exact sπ.comp (σx.smooth_comap scal.isOpenEmbedding)
      exact (smooth_of_comap_homeomorph_eq κM hκM).2.comp a1
    · change σx.Smooth (σx.comap scal scal.isOpenEmbedding) Ψ
      refine smooth_into_comap (f := Ψ) scal.isOpenEmbedding ?_
      refine intoσx _ _ (scal.continuous.comp Ψ.continuous) ?_
      have e : baseProjection k n ∘ (scal ∘ Ψ) = L ∘ κM ∘ baseProjection k n := by
        funext z
        change baseProjection k n (scal (Ψ z)) = L (κM (baseProjection k n z))
        rw [← Lπ,Ψq]
      rw [e]
      exact (smooth_comapLocal σ' hL).comp ((smooth_of_comap_homeomorph_eq κM hκM).1.comp sπ)
  exact ⟨⟨f,hf,hrep,σx,⟨periodic,standard⟩,invariant,F',F'1,F'0,F'ext,Φ,
    fun x => Prod.ext (F'1 _) rfl,comapΦ⟩⟩

end Novikov.StableSmoothing
