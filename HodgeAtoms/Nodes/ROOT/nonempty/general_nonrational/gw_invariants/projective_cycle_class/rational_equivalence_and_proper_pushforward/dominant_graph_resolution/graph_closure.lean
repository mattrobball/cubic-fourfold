module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.birational_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dominant_graph_resolution.graph_closure_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dominant_graph_resolution.lift_to_birational_model

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The closure of the graph of the rational map `Y_V ⇢ Y_W` induced by `q` and the
birational resolutions `r_V`, `r_W`: an integral projective `k`-fold `Γ` over `ℂ` with
dominant proper projections `π₁ : Γ ⟶ Y_V` and `π₂ : Γ ⟶ Y_W` such that
`π₂ ≫ r_W = π₁ ≫ r_V ≫ q` and `π₁` is birational over `Y_V`. -/
@[blueprint "dominant_graph_resolution.graph_closure"]
theorem dominantGraphClosure
    (k : ℕ) (V W : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral V.left] [AlgebraicGeometry.IsIntegral W.left]
    [IsProjective V.hom] [IsProjective W.hom]
    (hVDim : topologicalKrullDim V.left = (k : WithBot ℕ∞))
    (hWDim : topologicalKrullDim W.left = (k : WithBot ℕ∞))
    (q : V ⟶ W) [IsDominant q.left]
    (Y_V Y_W : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y_V.left] [AlgebraicGeometry.IsIntegral Y_W.left]
    [ConnectedSpace Y_V.left] [ConnectedSpace Y_W.left]
    [SmoothOfRelativeDimension k Y_V.hom] [SmoothOfRelativeDimension k Y_W.hom]
    [IsProjective Y_V.hom] [IsProjective Y_W.hom]
    (r_V : Y_V ⟶ V) (r_W : Y_W ⟶ W)
    (hr_V : Scheme.BirationalOver r_V.left (𝟙 V.left))
    (hr_W : Scheme.BirationalOver r_W.left (𝟙 W.left)) :
    ∃ (Γ : Over (Spec (CommRingCat.of ℂ)))
      (_ : AlgebraicGeometry.IsIntegral Γ.left) (_ : IsProjective Γ.hom)
      (hΓdim : topologicalKrullDim Γ.left = (k : WithBot ℕ∞))
      (π₁ : Γ ⟶ Y_V) (π₂ : Γ ⟶ Y_W)
      (_ : IsDominant π₁.left) (_ : IsDominant π₂.left)
      (_ : IsProper π₁.left) (_ : IsProper π₂.left),
      Scheme.BirationalOver π₁.left (𝟙 Y_V.left) ∧
      π₂ ≫ r_W = π₁ ≫ r_V ≫ q := by
  classical
  let f : Y_V.left ⟶ W.left := r_V.left ≫ q.left
  have hfd : IsDominant f := by
    haveI : IsDominant r_V.left := birational_proper_isDominant r_V.left hr_V
    dsimp [f]
    infer_instance
  letI : IsDominant f := hfd
  obtain ⟨U, hU, g, hgLift, hgDominant⟩ :=
    dominantGraphClosureLiftToBirationalModel f r_W.left hr_W
  have hfbase : f ≫ W.hom = Y_V.hom := by
    dsimp [f]
    calc
      r_V.left ≫ q.left ≫ W.hom = r_V.left ≫ (q.left ≫ W.hom) := by simp [Category.assoc]
      _ = r_V.left ≫ V.hom := by rw [Over.w q]
      _ = Y_V.hom := Over.w r_V
  haveI : IsProjective (f ≫ W.hom) := by
    rw [hfbase]
    infer_instance
  haveI : IsProjective (r_W.left ≫ W.hom) := by
    rw [Over.w r_W]
    infer_instance
  haveI : IsProper f := IsProper.of_comp (f := f) (g := W.hom)
  haveI : IsProper r_W.left := IsProper.of_comp (f := r_W.left) (g := W.hom)
  let Gscheme : Scheme :=
    TauCeti.AlgebraicGeometry.graphClosure f r_W.left U g hgLift
  let Γ : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (TauCeti.AlgebraicGeometry.graphClosureFst f r_W.left U g hgLift ≫ Y_V.hom)
  let π₁ : Γ ⟶ Y_V := Over.homMk
    (TauCeti.AlgebraicGeometry.graphClosureFst f r_W.left U g hgLift) rfl
  let π₂ : Γ ⟶ Y_W := Over.homMk
    (TauCeti.AlgebraicGeometry.graphClosureSnd f r_W.left U g hgLift) (by
      dsimp [Γ]
      calc
        TauCeti.AlgebraicGeometry.graphClosureSnd f r_W.left U g hgLift ≫ Y_W.hom =
            (TauCeti.AlgebraicGeometry.graphClosureSnd f r_W.left U g hgLift ≫ r_W.left) ≫ W.hom := by
          rw [← Over.w r_W, Category.assoc]
        _ = (TauCeti.AlgebraicGeometry.graphClosureFst f r_W.left U g hgLift ≫ f) ≫ W.hom :=
          congrArg (fun m => m ≫ W.hom)
            (TauCeti.AlgebraicGeometry.graphClosureFst_comp f r_W.left U g hgLift).symm
        _ = TauCeti.AlgebraicGeometry.graphClosureFst f r_W.left U g hgLift ≫ Y_V.hom := by
          rw [Category.assoc, hfbase])
  letI : AlgebraicGeometry.IsNoetherian Y_V.left := isNoetherian_of_isProjective Y_V
  letI : QuasiCompact U.ι := by infer_instance
  letI : QuasiSeparated r_W.left := by infer_instance
  have hUne : (U : Set Y_V.left).Nonempty := hU.nonempty
  letI : Nonempty U := TopologicalSpace.Opens.nonempty_coeSort.mpr hUne
  letI : AlgebraicGeometry.IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  letI : QuasiCompact (TauCeti.AlgebraicGeometry.opensGraph f r_W.left U g hgLift) := by
    infer_instance
  have hΓint : AlgebraicGeometry.IsIntegral Γ.left := by
    dsimp [Γ, TauCeti.AlgebraicGeometry.graphClosure]
    infer_instance
  have hΓproj : IsProjective Γ.hom := by
    dsimp [Γ]
    simpa [Category.assoc, hfbase] using
      (dominantGraphClosureProjective W.hom f r_W.left U g hgLift)
  have hMod : TauCeti.AlgebraicGeometry.IsModification π₁.left := by
    dsimp [π₁]
    exact TauCeti.AlgebraicGeometry.isModification_graphClosureFst
      (f := f) (q := r_W.left) (U := U) (g := g) (hg := hgLift) hU
  have hπ₁dom : IsDominant π₁.left := by
    letI : TauCeti.AlgebraicGeometry.IsModification π₁.left := hMod
    infer_instance
  have hπ₁prop : IsProper π₁.left := by
    letI : TauCeti.AlgebraicGeometry.IsModification π₁.left := hMod
    infer_instance
  have hπ₁bir : Scheme.BirationalOver π₁.left (𝟙 Y_V.left) := by
    letI : TauCeti.AlgebraicGeometry.IsModification π₁.left := hMod
    exact TauCeti.AlgebraicGeometry.IsModification.birationalOver π₁.left
  have hπ₂prop : IsProper π₂.left := by
    change IsProper
      (TauCeti.AlgebraicGeometry.graphClosureSnd f r_W.left U g hgLift)
    infer_instance
  have hπ₂dom : IsDominant π₂.left := by
    haveI : IsDominant
        (TauCeti.AlgebraicGeometry.toGraphClosure f r_W.left U g hgLift ≫
          TauCeti.AlgebraicGeometry.graphClosureSnd f r_W.left U g hgLift) := by
      simpa only [TauCeti.AlgebraicGeometry.toGraphClosure_graphClosureSnd] using hgDominant
    change IsDominant
      (TauCeti.AlgebraicGeometry.graphClosureSnd f r_W.left U g hgLift)
    exact IsDominant.of_comp
      (TauCeti.AlgebraicGeometry.toGraphClosure f r_W.left U g hgLift)
      (TauCeti.AlgebraicGeometry.graphClosureSnd f r_W.left U g hgLift)
  have hcommLeft : π₂.left ≫ r_W.left = π₁.left ≫ r_V.left ≫ q.left := by
    dsimp [π₁, π₂, f]
    simpa [Category.assoc] using
      (TauCeti.AlgebraicGeometry.graphClosureFst_comp
        (r_V.left ≫ q.left) r_W.left U g hgLift).symm
  have hcomm : π₂ ≫ r_W = π₁ ≫ r_V ≫ q := by
    ext
    exact hcommLeft
  have hVbirC : Scheme.BirationalOver Y_V.hom V.hom := by
    obtain ⟨e, he⟩ := hr_V
    refine ⟨e, ?_⟩
    have he' : e.iso.hom ≫ e.target.ι = e.source.ι ≫ r_V.left := by
      simpa [Scheme.PartialIso.IsOver] using he
    calc
      e.iso.hom ≫ e.target.ι ≫ V.hom =
          (e.source.ι ≫ r_V.left) ≫ V.hom := by
        simpa [Category.assoc] using congrArg (fun m => m ≫ V.hom) he'
      _ = e.source.ι ≫ Y_V.hom := by rw [Category.assoc, Over.w r_V]
  obtain ⟨dV, hYVd, hVd⟩ := birational_dimension Y_V.hom V.hom hVbirC
  have hYVdim : topologicalKrullDim Y_V.left = (k : WithBot ℕ∞) := by
    calc
      topologicalKrullDim Y_V.left = (dV : WithBot ℕ∞) := hYVd
      _ = topologicalKrullDim V.left := hVd.symm
      _ = (k : WithBot ℕ∞) := hVDim
  have hπ₁birC : Scheme.BirationalOver (π₁.left ≫ Y_V.hom) Y_V.hom := by
    obtain ⟨e, he⟩ := hπ₁bir
    refine ⟨e, ?_⟩
    have he' : e.iso.hom ≫ e.target.ι = e.source.ι ≫ π₁.left := by
      simpa [Scheme.PartialIso.IsOver] using he
    change e.iso.hom ≫ e.target.ι ≫ Y_V.hom =
      e.source.ι ≫ (π₁.left ≫ Y_V.hom)
    simpa [Category.assoc] using congrArg (fun m => m ≫ Y_V.hom) he'
  have hΓdim : topologicalKrullDim Γ.left = (k : WithBot ℕ∞) := by
    letI : AlgebraicGeometry.IsIntegral Γ.left := hΓint
    letI : IsProjective Γ.hom := hΓproj
    obtain ⟨dΓ, hΓd, hYd⟩ :=
      birational_dimension (π₁.left ≫ Y_V.hom) Y_V.hom hπ₁birC
    calc
      topologicalKrullDim Γ.left = (dΓ : WithBot ℕ∞) := hΓd
      _ = topologicalKrullDim Y_V.left := hYd.symm
      _ = (k : WithBot ℕ∞) := hYVdim
  exact ⟨Γ, hΓint, hΓproj, hΓdim, π₁, π₂, hπ₁dom, hπ₂dom,
    hπ₁prop, hπ₂prop, hπ₁bir, hcomm⟩

end HodgeAtoms
