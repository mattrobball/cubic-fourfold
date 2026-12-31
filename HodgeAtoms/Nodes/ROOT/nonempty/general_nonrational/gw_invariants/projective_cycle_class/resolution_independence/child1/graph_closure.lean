module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Analysis.Complex.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dominant_graph_resolution.graph_closure_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Step of the common-refinement theorem: the reduced integral projective graph closure of two
projective birational resolutions in the fiber product over `V`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.graph_closure"]
theorem resolution_graph_closure
    (k : ℕ)
    (V : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral V.left] [IsProjective V.hom]
    (hVDim : topologicalKrullDim V.left = (k : WithBot ℕ∞))
    (Y₁ Y₂ : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y₁.left] [AlgebraicGeometry.IsIntegral Y₂.left]
    [ConnectedSpace Y₁.left] [ConnectedSpace Y₂.left]
    [SmoothOfRelativeDimension k Y₁.hom] [SmoothOfRelativeDimension k Y₂.hom]
    [IsProjective Y₁.hom] [IsProjective Y₂.hom]
    (r₁ : Y₁ ⟶ V) (r₂ : Y₂ ⟶ V)
    [IsProjective r₁.left] [IsProjective r₂.left]
    (hr₁ : Scheme.BirationalOver r₁.left (𝟙 V.left))
    (hr₂ : Scheme.BirationalOver r₂.left (𝟙 V.left)) :
    ∃ (G : Over (Spec (CommRingCat.of ℂ))) (p₁ : G ⟶ Y₁) (p₂ : G ⟶ Y₂)
      (j : G ⟶ Limits.pullback r₁ r₂) (U : V.left.Opens)
      (s₁ : U.toScheme ⟶ Y₁.left) (s₂ : U.toScheme ⟶ Y₂.left)
      (q : U.toScheme ⟶ (Limits.pullback r₁ r₂).left)
      (u : U.toScheme ⟶ G.left),
      AlgebraicGeometry.IsIntegral G.left ∧ ConnectedSpace G.left ∧ IsProjective G.hom ∧
      topologicalKrullDim G.left = (k : WithBot ℕ∞) ∧
      IsProjective p₁.left ∧ Scheme.BirationalOver p₁.left (𝟙 Y₁.left) ∧
      IsProjective p₂.left ∧ Scheme.BirationalOver p₂.left (𝟙 Y₂.left) ∧
      IsClosedImmersion j.left ∧
      j ≫ Limits.pullback.fst r₁ r₂ = p₁ ∧
      j ≫ Limits.pullback.snd r₁ r₂ = p₂ ∧
      Dense (U : Set V.left) ∧
      IsOpenImmersion s₁ ∧ IsOpenImmersion s₂ ∧
      s₁ ≫ r₁.left = U.ι ∧ s₂ ≫ r₂.left = U.ι ∧
      q ≫ (Limits.pullback.fst r₁ r₂).left = s₁ ∧
      q ≫ (Limits.pullback.snd r₁ r₂).left = s₂ ∧
      IsOpenImmersion u ∧ Dense (Set.range u.base) ∧ u ≫ j.left = q ∧
      Set.range j.left.base = closure (Set.range q.base) ∧
      p₁ ≫ r₁ = p₂ ≫ r₂ := by
  classical
  let φ₁ := hr₁.partialIso r₁.left (𝟙 V.left)
  let φ₂ := hr₂.partialIso r₂.left (𝟙 V.left)
  let U₀ : V.left.Opens := φ₁.target ⊓ φ₂.target
  have hU₀ : Dense (U₀ : Set V.left) := by
    simpa [U₀] using φ₁.dense_target.inter_of_isOpen_right φ₂.dense_target φ₂.target.isOpen
  let ψ₁ := φ₁.restrictTarget U₀ hU₀ (by exact inf_le_left)
  let U : V.left.Opens := ψ₁.target
  have hU : Dense (U : Set V.left) := ψ₁.dense_target
  have hUle₂ : U ≤ φ₂.target := by
    change U₀ ≤ φ₂.target
    exact inf_le_right
  let ψ₂Raw := φ₂.restrictTarget U hU hUle₂
  have hψ₂RawTarget : ψ₂Raw.target = U := by
    change (φ₂.symm.restrictSource U hU hUle₂).source = U
    exact Scheme.PartialIso.restrictSource_source φ₂.symm U hU hUle₂
  let ψ₂ : Scheme.PartialIso Y₂.left V.left := {
    source := ψ₂Raw.source
    dense_source := ψ₂Raw.dense_source
    target := U
    dense_target := hU
    iso := ψ₂Raw.iso ≪≫ V.left.isoOfEq hψ₂RawTarget
  }
  have hψ₁Over : ψ₁.IsOver r₁.left (𝟙 V.left) := by
    exact (hr₁.partialIso_isOver r₁.left (𝟙 V.left)).restrictTarget U₀ hU₀ (by exact inf_le_left)
  have hψ₂RawOver : ψ₂Raw.IsOver r₂.left (𝟙 V.left) := by
    exact (hr₂.partialIso_isOver r₂.left (𝟙 V.left)).restrictTarget U hU hUle₂
  have hψ₂Over : ψ₂.IsOver r₂.left (𝟙 V.left) := by
    have hh : ψ₂Raw.iso.hom ≫ ψ₂Raw.target.ι = ψ₂Raw.source.ι ≫ r₂.left := by
      simpa [Scheme.PartialIso.IsOver] using hψ₂RawOver
    change (ψ₂Raw.iso.hom ≫ (V.left.isoOfEq hψ₂RawTarget).hom) ≫ U.ι =
      ψ₂Raw.source.ι ≫ r₂.left
    calc
      (ψ₂Raw.iso.hom ≫ (V.left.isoOfEq hψ₂RawTarget).hom) ≫ U.ι =
          ψ₂Raw.iso.hom ≫ ((V.left.isoOfEq hψ₂RawTarget).hom ≫ U.ι) := by rw [Category.assoc]
      _ = ψ₂Raw.iso.hom ≫ ψ₂Raw.target.ι := by rw [Scheme.isoOfEq_hom_ι]
      _ = ψ₂Raw.source.ι ≫ r₂.left := hh
  let U₁ := ψ₁.source
  let U₂ := ψ₂.source
  let s₁ : U.toScheme ⟶ Y₁.left := ψ₁.iso.inv ≫ U₁.ι
  let s₂ : U.toScheme ⟶ Y₂.left := ψ₂.iso.inv ≫ U₂.ι
  have hs₁Open : IsOpenImmersion s₁ := by
    exact IsOpenImmersion.comp ψ₁.iso.inv U₁.ι
  have hs₂Open : IsOpenImmersion s₂ := by
    exact IsOpenImmersion.comp ψ₂.iso.inv U₂.ι
  have hs₁r : s₁ ≫ r₁.left = U.ι := by
    have hh : ψ₁.iso.hom ≫ U.ι = ψ₁.source.ι ≫ r₁.left := by
      simpa [Scheme.PartialIso.IsOver] using hψ₁Over
    change (ψ₁.iso.inv ≫ ψ₁.source.ι) ≫ r₁.left = U.ι
    rw [Category.assoc, ← hh]
    simp
  have hs₂r : s₂ ≫ r₂.left = U.ι := by
    have hh : ψ₂.iso.hom ≫ U.ι = ψ₂.source.ι ≫ r₂.left := by
      simpa [Scheme.PartialIso.IsOver, ψ₂, Scheme.PartialIso.restrictTarget_target,
        Scheme.PartialIso.restrictSource_source] using hψ₂Over
    change (ψ₂.iso.inv ≫ ψ₂.source.ι) ≫ r₂.left = U.ι
    rw [Category.assoc, ← hh]
    simp
  let g : U₁.toScheme ⟶ Y₂.left := ψ₁.iso.hom ≫ ψ₂.iso.inv ≫ U₂.ι
  have hg : g ≫ r₂.left = U₁.ι ≫ r₁.left := by
    calc
      g ≫ r₂.left = ψ₁.iso.hom ≫ (s₂ ≫ r₂.left) := by
        simp [g, s₂, U₂, Category.assoc]
      _ = ψ₁.iso.hom ≫ U.ι := by rw [hs₂r]
      _ = U₁.ι ≫ r₁.left := by
        simpa [Scheme.PartialIso.IsOver] using hψ₁Over
  let γ := TauCeti.AlgebraicGeometry.opensGraph r₁.left r₂.left U₁ g hg
  haveI : IsLocallyNoetherian Y₁.left := LocallyOfFiniteType.isLocallyNoetherian Y₁.hom
  haveI : QuasiSeparated r₂.left := by infer_instance
  have hU₁QC : QuasiCompact U₁.ι := by infer_instance
  letI : QuasiCompact U₁.ι := hU₁QC
  have hγQC : QuasiCompact γ := by infer_instance
  letI : QuasiCompact γ := hγQC
  let G₀ := TauCeti.AlgebraicGeometry.graphClosure r₁.left r₂.left U₁ g hg
  haveI : Nonempty U₁.toScheme := ψ₁.dense_source.nonempty.to_subtype
  have hU₁Int : AlgebraicGeometry.IsIntegral U₁.toScheme := isIntegral_of_isOpenImmersion U₁.ι
  have hGInt : AlgebraicGeometry.IsIntegral G₀ := by
    exact AlgebraicGeometry.Scheme.Hom.isIntegral_image γ
  have hGConn : ConnectedSpace G₀ := by infer_instance
  have hGClosed : IsClosedImmersion (γ.imageι) := by infer_instance
  haveI : IsProjective (r₁.left ≫ V.hom) := by
    simpa only [← r₁.w] using (inferInstance : IsProjective Y₁.hom)
  haveI : IsProjective (r₂.left ≫ V.hom) := by
    simpa only [← r₂.w] using (inferInstance : IsProjective Y₂.hom)
  have hGProj : IsProjective
      (TauCeti.AlgebraicGeometry.graphClosureFst r₁.left r₂.left U₁ g hg ≫ r₁.left ≫ V.hom) :=
    dominantGraphClosureProjective V.hom r₁.left r₂.left U₁ g hg
  let p₁L := TauCeti.AlgebraicGeometry.graphClosureFst r₁.left r₂.left U₁ g hg
  let p₂L := TauCeti.AlgebraicGeometry.graphClosureSnd r₁.left r₂.left U₁ g hg
  let jL := γ.imageι
  have hBase : p₁L ≫ Y₁.hom = p₂L ≫ Y₂.hom := by
    calc
      p₁L ≫ Y₁.hom = p₁L ≫ r₁.left ≫ V.hom := by rw [r₁.w]
      _ = p₂L ≫ r₂.left ≫ V.hom := by
        rw [← Category.assoc, TauCeti.AlgebraicGeometry.graphClosureFst_comp, Category.assoc]
      _ = p₂L ≫ Y₂.hom := by rw [← r₂.w]
  let G : Over (Spec (CommRingCat.of ℂ)) := Over.mk (p₁L ≫ Y₁.hom)
  let p₁ : G ⟶ Y₁ := Over.homMk p₁L rfl
  let p₂ : G ⟶ Y₂ := Over.homMk p₂L hBase.symm
  have hGProj' : IsProjective G.hom := by
    simpa [G, p₁L, r₁.w, Category.assoc] using hGProj
  have hPullbackProjections := isProjective_pullback_fst r₁.left r₂.left
  have hFstProj : IsProjective (Limits.pullback.fst r₁.left r₂.left) :=
    hPullbackProjections.2 inferInstance
  have hSndProj : IsProjective (Limits.pullback.snd r₁.left r₂.left) :=
    hPullbackProjections.1 inferInstance
  have hP₁Proj : IsProjective p₁L := by
    simpa [p₁L, TauCeti.AlgebraicGeometry.graphClosureFst_def] using
      projective_closedImmersion_comp jL (Limits.pullback.fst r₁.left r₂.left) hGClosed hFstProj
  have hP₂Proj : IsProjective p₂L := by
    simpa [p₂L, TauCeti.AlgebraicGeometry.graphClosureSnd_def] using
      projective_closedImmersion_comp jL (Limits.pullback.snd r₁.left r₂.left) hGClosed hSndProj
  have hBaseV : p₁L ≫ r₁.left = p₂L ≫ r₂.left := by
    exact TauCeti.AlgebraicGeometry.graphClosureFst_comp r₁.left r₂.left U₁ g hg
  have hBaseOver : p₁ ≫ r₁ = p₂ ≫ r₂ := by
    ext
    exact hBaseV
  let UOver : Over (Spec (CommRingCat.of ℂ)) := Over.mk (U.ι ≫ V.hom)
  let s₁Over : UOver ⟶ Y₁ := Over.homMk s₁ (by
    dsimp [UOver]
    rw [← r₁.w, ← Category.assoc, hs₁r])
  let s₂Over : UOver ⟶ Y₂ := Over.homMk s₂ (by
    dsimp [UOver]
    rw [← r₂.w, ← Category.assoc, hs₂r])
  have hConeOver : s₁Over ≫ r₁ = s₂Over ≫ r₂ := by
    ext
    change s₁ ≫ r₁.left = s₂ ≫ r₂.left
    rw [hs₁r, hs₂r]
  let qOver : UOver ⟶ Limits.pullback r₁ r₂ :=
    Limits.pullback.lift s₁Over s₂Over hConeOver
  let q : U.toScheme ⟶ (Limits.pullback r₁ r₂).left := qOver.left
  let j : G ⟶ Limits.pullback r₁ r₂ := Limits.pullback.lift p₁ p₂ hBaseOver
  let u : U.toScheme ⟶ G.left :=
    ψ₁.iso.inv ≫ TauCeti.AlgebraicGeometry.toGraphClosure r₁.left r₂.left U₁ g hg
  have htoGraphOpen : IsOpenImmersion
      (TauCeti.AlgebraicGeometry.toGraphClosure r₁.left r₂.left U₁ g hg) := by infer_instance
  have huOpen : IsOpenImmersion u := by
    exact IsOpenImmersion.comp ψ₁.iso.inv _
  have hU₁Dense : Dense (U₁ : Set Y₁.left) := ψ₁.dense_source
  have hDimG : topologicalKrullDim G₀ = (k : WithBot ℕ∞) := by
    haveI : AlgebraicGeometry.IsIntegral G.left := by simpa [G] using hGInt
    haveI : IsProjective G.hom := hGProj'
    haveI : LocallyOfFiniteType G.hom := by infer_instance
    have hDimOpen :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
        G.hom (TauCeti.AlgebraicGeometry.toGraphClosure r₁.left r₂.left U₁ g hg).isOpenEmbedding
    have hDimY₁ :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (n := k) Y₁.hom
    calc
      topologicalKrullDim G₀ = topologicalKrullDim U₁.toScheme := hDimOpen.symm
      _ = topologicalKrullDim Y₁.left :=
        TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
          Y₁.hom U₁.ι.isOpenEmbedding
      _ = (k : WithBot ℕ∞) := by exact_mod_cast hDimY₁
  have hP₁Bir : Scheme.BirationalOver p₁L (𝟙 Y₁.left) := by
    have hMod : TauCeti.AlgebraicGeometry.IsModification p₁L :=
      TauCeti.AlgebraicGeometry.isModification_graphClosureFst (hg := hg) hU₁Dense
    exact hMod.birationalOver
  let e₁₂ : U₁.toScheme ≅ U₂.toScheme := ψ₁.iso ≪≫ ψ₂.iso.symm
  have he₁₂ : e₁₂.hom ≫ U₂.ι = g := by
    simp [e₁₂, g, Category.assoc]
  let t := TauCeti.AlgebraicGeometry.toGraphClosure r₁.left r₂.left U₁ g hg
  let β : Scheme.PartialIso G₀ Y₂.left := {
    source := t.opensRange
    dense_source := by
      change DenseRange t
      exact t.denseRange
    target := U₂
    dense_target := ψ₂.dense_source
    iso := t.isoOpensRange.symm ≪≫ e₁₂
  }
  have htSnd : t ≫ p₂L = g := by
    simpa [t, p₂L] using
      (TauCeti.AlgebraicGeometry.toGraphClosure_graphClosureSnd r₁.left r₂.left U₁ g hg)
  have hβOver : β.IsOver p₂L (𝟙 Y₂.left) := by
    change (t.isoOpensRange.inv ≫ e₁₂.hom) ≫ U₂.ι = t.opensRange.ι ≫ p₂L
    calc
      (t.isoOpensRange.inv ≫ e₁₂.hom) ≫ U₂.ι = t.isoOpensRange.inv ≫ g := by
        rw [Category.assoc, he₁₂]
      _ = t.isoOpensRange.inv ≫ (t ≫ p₂L) := by rw [htSnd]
      _ = t.opensRange.ι ≫ p₂L := by
        change (t.isoOpensRange.inv ≫ t) ≫ p₂L = t.opensRange.ι ≫ p₂L
        exact congrArg (fun f => f ≫ p₂L)
          (Scheme.Hom.isoOpensRange_inv_comp (f := t))
  have hP₂Bir : Scheme.BirationalOver p₂L (𝟙 Y₂.left) := ⟨β, hβOver⟩
  let ePB : (Limits.pullback r₁ r₂).left ≅ Limits.pullback r₁.left r₂.left :=
    Limits.PreservesPullback.iso (Over.forget (Spec (CommRingCat.of ℂ))) r₁ r₂
  have hjFst : j ≫ Limits.pullback.fst r₁ r₂ = p₁ :=
    Limits.pullback.lift_fst p₁ p₂ hBaseOver
  have hjSnd : j ≫ Limits.pullback.snd r₁ r₂ = p₂ :=
    Limits.pullback.lift_snd p₁ p₂ hBaseOver
  have hePBFst : ePB.hom ≫ Limits.pullback.fst r₁.left r₂.left =
      (Limits.pullback.fst r₁ r₂).left := by
    simpa [ePB] using
      (Limits.PreservesPullback.iso_hom_fst (Over.forget (Spec (CommRingCat.of ℂ))) r₁ r₂)
  have hePBSnd : ePB.hom ≫ Limits.pullback.snd r₁.left r₂.left =
      (Limits.pullback.snd r₁ r₂).left := by
    simpa [ePB] using
      (Limits.PreservesPullback.iso_hom_snd (Over.forget (Spec (CommRingCat.of ℂ))) r₁ r₂)
  have hjIso : j.left ≫ ePB.hom = jL := by
    apply Limits.pullback.hom_ext
    · calc
        (j.left ≫ ePB.hom) ≫ Limits.pullback.fst r₁.left r₂.left =
            (j ≫ Limits.pullback.fst r₁ r₂).left := by
          rw [Category.assoc, hePBFst]
          rfl
        _ = p₁.left := congrArg Over.Hom.left hjFst
        _ = jL ≫ Limits.pullback.fst r₁.left r₂.left := by
          simpa [p₁, p₁L, jL, γ, TauCeti.AlgebraicGeometry.graphClosureFst_def]
    · calc
        (j.left ≫ ePB.hom) ≫ Limits.pullback.snd r₁.left r₂.left =
            (j ≫ Limits.pullback.snd r₁ r₂).left := by
          rw [Category.assoc, hePBSnd]
          rfl
        _ = p₂.left := congrArg Over.Hom.left hjSnd
        _ = jL ≫ Limits.pullback.snd r₁.left r₂.left := by
          simpa [p₂, p₂L, jL, γ, TauCeti.AlgebraicGeometry.graphClosureSnd_def]
  have hJComp : IsClosedImmersion (j.left ≫ ePB.hom) := by
    rw [hjIso]
    exact hGClosed
  have hJClosed : IsClosedImmersion j.left := by
    letI : IsClosedImmersion (j.left ≫ ePB.hom) := hJComp
    exact IsClosedImmersion.of_comp_isClosedImmersion j.left ePB.hom
  have huP₁ : u ≫ p₁L = s₁ := by
    simp [u, p₁L, s₁, TauCeti.AlgebraicGeometry.toGraphClosure_graphClosureFst]
  have huP₂ : u ≫ p₂L = s₂ := by
    simp [u, p₂L, s₂, g, TauCeti.AlgebraicGeometry.toGraphClosure_graphClosureSnd,
      Category.assoc]
  have huOverComm : u ≫ G.hom = UOver.hom := by
    calc
      u ≫ G.hom = (u ≫ p₁L) ≫ Y₁.hom := by simp [G, Category.assoc]
      _ = s₁ ≫ Y₁.hom := by rw [huP₁]
      _ = UOver.hom := s₁Over.w
  let uOver : UOver ⟶ G := Over.homMk u huOverComm
  have huOverP₁ : uOver ≫ p₁ = s₁Over := by
    ext
    exact huP₁
  have huOverP₂ : uOver ≫ p₂ = s₂Over := by
    ext
    exact huP₂
  have hujOver : uOver ≫ j = qOver := by
    apply Limits.pullback.hom_ext
    · simp [j, qOver, huOverP₁, Category.assoc]
    · simp [j, qOver, huOverP₂, Category.assoc]
  have huj : u ≫ j.left = q := by
    change (uOver ≫ j).left = qOver.left
    exact congrArg Over.Hom.left hujOver
  have hInvSurj : Function.Surjective ψ₁.iso.inv := by
    intro x
    exact ⟨ψ₁.iso.hom x, by simp⟩
  have huDense : DenseRange u := by
    simpa [u, t] using t.denseRange.comp hInvSurj.denseRange t.continuous
  have hujMap (x : U.toScheme) : j.left (u x) = q x :=
    congrArg (fun f : U.toScheme ⟶ (Limits.pullback r₁ r₂).left => f x) huj
  have hqRange : Set.range q = j.left '' Set.range u := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨u x, ⟨x, rfl⟩, hujMap x⟩
    · rintro ⟨z, ⟨x, rfl⟩, hzy⟩
      exact ⟨x, (hujMap x).symm.trans hzy⟩
  have hRangeClosure : Set.range j.left = closure (Set.range q) := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨x, rfl⟩ := hy
      have hx : x ∈ j.left ⁻¹' closure (j.left '' Set.range u) := by
        rw [← j.left.isClosedEmbedding.closure_eq_preimage_closure_image,
          huDense.closure_range]
        simp
      rw [Set.mem_preimage] at hx
      simpa [hqRange] using hx
    · apply closure_minimal
      · rw [hqRange]
        rintro y ⟨x, hx, rfl⟩
        exact ⟨x, rfl⟩
      · exact j.left.isClosedEmbedding.isClosed_range
  refine ⟨G, p₁, p₂, j, U, s₁, s₂, q, u, ?_⟩
  refine ⟨hGInt, hGConn, hGProj', hDimG, hP₁Proj, hP₁Bir, hP₂Proj, hP₂Bir,
    ?_, ?_, ?_, hU, hs₁Open, hs₂Open, hs₁r, hs₂r, ?_, ?_, huOpen, ?_, ?_, ?_, hBaseOver⟩
  · exact hJClosed
  · exact hjFst
  · exact hjSnd
  · change (Limits.pullback.lift s₁Over s₂Over hConeOver).left ≫
      (Limits.pullback.fst r₁ r₂).left = s₁
    exact congrArg Over.Hom.left (Limits.pullback.lift_fst s₁Over s₂Over hConeOver)
  · change (Limits.pullback.lift s₁Over s₂Over hConeOver).left ≫
      (Limits.pullback.snd r₁ r₂).left = s₂
    exact congrArg Over.Hom.left (Limits.pullback.lift_snd s₁Over s₂Over hConeOver)
  · exact huDense
  · exact huj
  · exact hRangeClosure

end HodgeAtoms
