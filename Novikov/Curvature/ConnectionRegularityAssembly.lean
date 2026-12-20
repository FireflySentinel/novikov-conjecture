module

public import NovikovDefinitions.Curvature

public import Novikov.Curvature.ConnectionRegularityBounds
public import Novikov.Curvature.Compatibility
public import Novikov.Curvature.ScoreCurvatureEstimate
public import Novikov.ChartZeroFace

@[expose] public section

open Finset Set Filter Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

theorem chartAxisDirection_mem_or_zero (d : ℕ) (i : ℤ) : chartAxisDirection d i ∈ Set.range (@chartMotionDirection d) ∨ chartAxisDirection d i=0 := by
  unfold chartAxisDirection
  split_ifs with hi
  · exact Or.inl ⟨Sum.inl _,rfl⟩
  · exact Or.inr rfl

theorem motionAxisDirection_mem_or_zero (n : ℕ) (i : ℤ) : motionAxisDirection n i ∈ Set.range (@chartMotionDirection (n+1)) ∨ motionAxisDirection n i=0 := by
  unfold motionAxisDirection
  split_ifs
  · exact Or.inl ⟨Sum.inr (),rfl⟩
  · exact chartAxisDirection_mem_or_zero _ _

theorem directionalJets_bound_or_zero {d : ℕ} (l : List (Fin d→ℝ)) (f : (Fin d→ℝ)→ℝ) (v : Fin d→ℝ)
    (C : ℝ) (hC : 0≤C) (hl : ∀ x∈l,x∈Set.range (@chartMotionDirection d) ∨ x=0)
    (hb : (∀ x∈l,x∈Set.range (@chartMotionDirection d)) → |directionalJets l f v|≤C) :
    |directionalJets l f v|≤C := by
  by_cases h : (0:Fin d→ℝ)∈l
  · rw [directionalJets_zero_direction _ _ _ h,abs_zero]; exact hC
  · exact hb fun x hx => (hl x hx).resolve_right (fun e=>h (e ▸ hx))

theorem motionProjection_valid {n : ℕ} (v : Fin n→ℝ) (hv : validCutCoordinates v) (u : ℝ) (hu : 0≤u) :
    validCutCoordinates (motionProjection n (Function.update (cutCoordinates v) (n:ℤ) u)) := by
  have he (i : Fin n) : motionProjection n (Function.update (cutCoordinates v) (n:ℤ) u) i.castSucc = v i-u := by
    rw [motionProjection_apply]
    simp [show i.val≠n from i.isLt.ne,cutCoordinates_axis]
  have hlast : motionProjection n (Function.update (cutCoordinates v) (n:ℤ) u) (Fin.last n) = -u := by
    rw [motionProjection_apply]; simp
  constructor
  · intro i j
    refine Fin.lastCases ?_ (fun j=>?_) j
    · intro hij
      rw [hlast]
      refine Fin.lastCases ?_ (fun i=>?_) i
      · rw [hlast]
      · rw [he]; linarith [hv.2 i]
    · refine Fin.lastCases ?_ (fun i=>?_) i
      · intro hij
        exact False.elim ((not_le_of_gt j.isLt) (by exact_mod_cast hij))
      · intro hij
        rw [he,he]; exact sub_le_sub_right (hv.1 (by exact_mod_cast hij)) _
  · intro i
    refine Fin.lastCases ?_ (fun i=>?_) i
    · rw [hlast]; linarith
    · rw [he]; linarith [hv.2 i]

theorem localForm_interior_smooth (S : Finset ℤ) (f : LocalForm) (hf : Gr.GCD ∞ f) : Gr.GCD ∞ (fun w=>-Gr.interior S (f w)) := by
  apply Gr.GCD.neg
  simp_rw [Gr.interior_apply]
  refine Gr.GCD.sum fun i _ I=>?_ 
  simp_rw [Gr.ins_apply]
  by_cases hi : i∈I
  · simp only [hi,ite_true]; exact Gr.CD.const _
  · simp only [hi,ite_false]; exact Gr.CD.zsmul _ (hf _)

theorem formCoordinateDerivs_cutProjection_bound {d : ℕ} (f : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f)
    (hdep : ∀ w w', (∀ i∈chartAxes d,w i=w' i) → f w=f w') (v : Fin d→ℝ) (l : List ℤ) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ l' : List (Fin d→ℝ), l'.length=l.length → (∀ x∈l',x∈Set.range (@chartMotionDirection d)) →
      |directionalJets l' (fun v=>f (cutCoordinates v)) v|≤C) :
    |formCoordinateDerivs l f (cutCoordinates v)|≤C := by
  let F := fun v : Fin d→ℝ=>f (cutCoordinates v)
  have hF : ContDiff ℝ ∞ F := formCoordinateDerivs_cut_smooth [] f hf
  have he : f=fun w=>F (chartProjection d w) := by
    funext w
    apply hdep
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    let j : Fin d := ⟨i.toNat,by omega⟩
    have hj : (j.val:ℤ)=i := by dsimp [j]; omega
    rw [←hj,cutCoordinates_axis]
    rfl
  rw [he,formCoordinateDerivs_chartProjectionJets l F hF,chartProjection_cutCoordinates]
  refine directionalJets_bound_or_zero _ F v C hC ?_ ?_
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact chartAxisDirection_mem_or_zero _ _
  · intro h
    exact hbound _ (by simp) h

theorem formCoordinateDerivs_motion_bound {n : ℕ} (f : (ℤ→ℝ)→ℝ) (hf : Gr.CD ∞ f)
    (hdep : ∀ w w', (∀ i∈chartAxes (n+1),w i=w' i) → f w=f w') (v : Fin n→ℝ) (u : ℝ) (l : List ℤ) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ l' : List (Fin (n+1)→ℝ), l'.length=l.length → (∀ x∈l',x∈Set.range (@chartMotionDirection (n+1))) →
      |directionalJets l' (fun v=>f (cutCoordinates v)) (motionProjection n (Function.update (cutCoordinates v) (n:ℤ) u))|≤C) :
    |formCoordinateDerivs l (fun w=>f (moveCuts (chartAxes n) (n:ℤ) w)) (Function.update (cutCoordinates v) (n:ℤ) u)|≤C := by
  let F := fun v : Fin (n+1)→ℝ=>f (cutCoordinates v)
  have hF : ContDiff ℝ ∞ F := formCoordinateDerivs_cut_smooth [] f hf
  have he : (fun w=>f (moveCuts (chartAxes n) (n:ℤ) w)) = fun w=>F (motionProjection n w) := by
    funext w
    apply hdep
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    let j : Fin (n+1) := ⟨i.toNat,by omega⟩
    have hj : (j.val:ℤ)=i := by dsimp [j]; omega
    rw [←hj,cutCoordinates_axis]
    rfl
  rw [he,formCoordinateDerivs_motionProjectionJets n l F hF]
  refine directionalJets_bound_or_zero _ F _ C hC ?_ ?_
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact motionAxisDirection_mem_or_zero _ _
  · intro h
    exact hbound _ (by simp) h

namespace CurvatureParameters

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]

def connectionDerivativeBound (p : CurvatureParameters G) (k : ℕ) (C : ℝ) : Prop :=
  ∀ τ n labels (v : Fin n → ℝ), validCutCoordinates v →
    ∀ I (l : List ℤ), l.length = k →
      |formCoordinateDerivs l (fun w => (p.connection τ).form n labels w I) (cutCoordinates v)| ≤ C ∧
      |formCoordinateDerivs l (fun w => Gr.d ((p.connection τ).form n labels) w I) (cutCoordinates v)| ≤ C

def connectionMotionDerivativeBound (p : CurvatureParameters G) (k : ℕ) (C : ℝ) : Prop :=
  ∀ τ n labels (v : Fin n → ℝ), validCutCoordinates v →
    ∀ u : ℝ, 0 ≤ u → ∀ I (l : List ℤ), l.length = k →
      let w := Function.update (cutCoordinates v) (n : ℤ) u
      let θ := (p.connection τ).form (n+1) (Fin.snoc labels 1)
      |formCoordinateDerivs l (fun z => motionHorizontal (chartAxes n) (n : ℤ) θ z I) w| ≤ C ∧
      |formCoordinateDerivs l (fun z => motionVertical (chartAxes n) (n : ℤ) θ z I) w| ≤ C ∧
      |formCoordinateDerivs l (fun z => motionHorizontal (chartAxes n) (n : ℤ) (Gr.d θ) z I) w| ≤ C ∧
      |formCoordinateDerivs l (fun z => motionVertical (chartAxes n) (n : ℤ) (Gr.d θ) z I) w| ≤ C

theorem connectionDerivativeBound_ofPair (p : CurvatureParameters G) (k : ℕ) (C : ℝ) (hC : 0≤C)
    (hB : ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v →
      ∀ τ : Set.Icc (0:ℝ) 1, ∀ l : List (Fin d→ℝ), l.length=k → (∀ x∈l,x∈Set.range (@chartMotionDirection d)) →
      ∀ a u : Option (Fin d→ℝ), (∀ x∈a,x∈Set.range (@chartMotionDirection d)) → (∀ x∈u,x∈Set.range (@chartMotionDirection d)) →
        |directionalJets l (fun v=>p.directionalPair b v τ a u) v|≤C) :
    p.connectionDerivativeBound k (2*C) := by
  intro τ d b v hv I l hl
  let f := (p.connection τ).form d b
  have hf : Gr.GCD ∞ f := Gr.GCD.oneForm ((p.connection τ).smooth d b)
  have hd : Gr.GCD ∞ (Gr.d f) := hf.d (by simp)
  constructor
  · refine formCoordinateDerivs_cutProjection_bound (fun w=>f w I) (hf I) ?_ v l _ (by positivity) ?_
    · intro w w' hw; exact congrArg (fun x : Gr ℝ=>x I) (p.connection_finiteDependence τ d b w w' hw)
    · intro l' hlen hdir
      exact p.directionalPair_formJet_bound C hC b v τ l' (hB b v hv.1 τ l' (hlen.trans hl) hdir) I
  · refine formCoordinateDerivs_cutProjection_bound (fun w=>Gr.d f w I) (hd I) ?_ v l _ (by positivity) ?_
    · intro w w' hw; exact congrArg (fun x : Gr ℝ=>x I) (chartFiniteDependence_d (p.connection_finiteDependence τ) d b w w' hw)
    · intro l' hlen hdir
      exact p.directionalPair_curvatureJet_bound C hC b v τ l' (hB b v hv.1 τ l' (hlen.trans hl) hdir) I

theorem connectionMotionDerivativeBound_ofPair (p : CurvatureParameters G) (k : ℕ) (C : ℝ) (hC : 0≤C)
    (hB : ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v →
      ∀ τ : Set.Icc (0:ℝ) 1, ∀ l : List (Fin d→ℝ), l.length=k → (∀ x∈l,x∈Set.range (@chartMotionDirection d)) →
      ∀ a u : Option (Fin d→ℝ), (∀ x∈a,x∈Set.range (@chartMotionDirection d)) → (∀ x∈u,x∈Set.range (@chartMotionDirection d)) →
        |directionalJets l (fun v=>p.directionalPair b v τ a u) v|≤C) :
    p.connectionMotionDerivativeBound k (2*C) := by
  intro τ n labels v hv u hu I l hl
  let b : Fin (n+2)→G := Fin.snoc labels (1:G)
  let f := (p.connection τ).form (n+1) b
  let g := Gr.d f
  let w := Function.update (cutCoordinates v) (n:ℤ) u
  let z := motionProjection n w
  have hz : validCutCoordinates z := motionProjection_valid v hv u hu
  have hf : Gr.GCD ∞ f := Gr.GCD.oneForm ((p.connection τ).smooth _ b)
  have hg : Gr.GCD ∞ g := hf.d (by simp)
  have hfdep (w w' : ℤ→ℝ) (h : ∀ i∈chartAxes (n+1),w i=w' i) : f w=f w' := p.connection_finiteDependence τ _ b w w' h
  have hgdep (w w' : ℤ→ℝ) (h : ∀ i∈chartAxes (n+1),w i=w' i) : g w=g w' := chartFiniteDependence_d (p.connection_finiteDependence τ) _ b w w' h
  change |formCoordinateDerivs l (fun z=>motionHorizontal (chartAxes n) (n:ℤ) f z I) w|≤2*C ∧
    |formCoordinateDerivs l (fun z=>motionVertical (chartAxes n) (n:ℤ) f z I) w|≤2*C ∧
    |formCoordinateDerivs l (fun z=>motionHorizontal (chartAxes n) (n:ℤ) g z I) w|≤2*C ∧
    |formCoordinateDerivs l (fun z=>motionVertical (chartAxes n) (n:ℤ) g z I) w|≤2*C
  by_cases hI : (n:ℤ)∈I
  · have hhor (f : LocalForm) : (fun w=>motionHorizontal (chartAxes n) (n:ℤ) f w I) = fun _=>0 := by funext w; simp [motionHorizontal,horizontal,Gr.omitAxis_apply,hI]
    have hvert (f : LocalForm) : (fun w=>motionVertical (chartAxes n) (n:ℤ) f w I) = fun _=>0 := by funext w; simp [motionVertical,horizontal,Gr.omitAxis_apply,hI]
    simp_rw [hhor,hvert,formCoordinateDerivs_zero,abs_zero]
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  · have hhor (f : LocalForm) : (fun w=>motionHorizontal (chartAxes n) (n:ℤ) f w I) = fun w=>f (moveCuts (chartAxes n) (n:ℤ) w) I := by funext w; simp [motionHorizontal,horizontal,Gr.omitAxis_apply,hI]
    have hvert (f : LocalForm) : (fun w=>motionVertical (chartAxes n) (n:ℤ) f w I) = fun w=>-(Gr.interior (chartAxes (n+1)) (f (moveCuts (chartAxes n) (n:ℤ) w))) I := by
      funext w; simp [motionVertical,horizontal,Gr.omitAxis_apply,hI,←chartAxes_succ_insert]
    simp_rw [hhor,hvert]
    refine ⟨?_,?_,?_,?_⟩
    · refine formCoordinateDerivs_motion_bound (n:=n) (fun w=>f w I) (hf I) ?_ v u l (2*C) (by positivity) ?_
      · intro w w' h; exact congrArg (fun a : Gr ℝ=>a I) (hfdep w w' h)
      · intro l' hlen hdir
        exact p.directionalPair_formJet_bound C hC b z τ l' (hB b z hz.1 τ l' (hlen.trans hl) hdir) I
    · refine formCoordinateDerivs_motion_bound (n:=n) (fun w=>-(Gr.interior (chartAxes (n+1)) (f w)) I) ((localForm_interior_smooth _ f hf) I) ?_ v u l (2*C) (by positivity) ?_
      · intro w w' h; rw [hfdep w w' h]
      · intro l' hlen hdir
        exact p.directionalPair_motionThetaJet_bound C hC b z τ l' (hB b z hz.1 τ l' (hlen.trans hl) hdir) I
    · refine formCoordinateDerivs_motion_bound (n:=n) (fun w=>g w I) (hg I) ?_ v u l (2*C) (by positivity) ?_
      · intro w w' h; exact congrArg (fun a : Gr ℝ=>a I) (hgdep w w' h)
      · intro l' hlen hdir
        exact p.directionalPair_curvatureJet_bound C hC b z τ l' (hB b z hz.1 τ l' (hlen.trans hl) hdir) I
    · refine formCoordinateDerivs_motion_bound (n:=n) (fun w=>-(Gr.interior (chartAxes (n+1)) (g w)) I) ((localForm_interior_smooth _ g hg) I) ?_ v u l (2*C) (by positivity) ?_
      · intro w w' h; rw [hgdep w w' h]
      · intro l' hlen hdir
        exact p.directionalPair_motionCurvatureJet_bound C hC b z τ l' (hB b z hz.1 τ l' (hlen.trans hl) hdir) I

def regularConnection (p : CurvatureParameters G) (hdist : ∀ g x y : G, dist (g*x) (g*y)=dist x y)
    (hpair : ∀ k : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v →
      ∀ τ : Set.Icc (0:ℝ) 1, ∀ l : List (Fin d→ℝ), l.length=k → (∀ x∈l,x∈Set.range (@chartMotionDirection d)) →
      ∀ a u : Option (Fin d→ℝ), (∀ x∈a,x∈Set.range (@chartMotionDirection d)) → (∀ x∈u,x∈Set.range (@chartMotionDirection d)) →
        |directionalJets l (fun v=>p.directionalPair b v τ a u) v|≤C) : RegularPathConnection G where
  connection := p.connection
  flat := p.connection_flat
  invariant := p.connection_invariant hdist
  finiteAxes := p.connection_finiteAxes
  finiteDependence := p.connection_finiteDependence
  interiorSupport := ⟨-(7/8),-(1/8),by norm_num,by norm_num,by norm_num,p.connection_interiorSupport⟩
  continuousDerivs := p.connection_continuousDerivs
  uniformDerivs := by
    intro k
    obtain ⟨C,hC,hB⟩ := hpair k
    exact ⟨2*C,by positivity,p.connectionDerivativeBound_ofPair k C hC hB⟩
  uniformMotionDerivs := by
    intro k
    obtain ⟨C,hC,hB⟩ := hpair k
    exact ⟨2*C,by positivity,p.connectionMotionDerivativeBound_ofPair k C hC hB⟩

end CurvatureParameters
end
end Novikov
