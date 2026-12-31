module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Analysis.Complex.Basic
import Hironaka.Resolution.Standard.Algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_morphism_comp

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Step of the common-refinement theorem: resolving the integral projective graph closure
by characteristic-zero resolution of singularities. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.resolve"]
theorem resolution_of_graph_closure
    (k : ℕ)
    (Y₁ Y₂ : Over (Spec (CommRingCat.of ℂ)))
    [ConnectedSpace Y₁.left] [ConnectedSpace Y₂.left]
    [SmoothOfRelativeDimension k Y₁.hom] [SmoothOfRelativeDimension k Y₂.hom]
    [IsProjective Y₁.hom] [IsProjective Y₂.hom]
    (G : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral G.left] [IsProjective G.hom]
    (hGDim : topologicalKrullDim G.left = (k : WithBot ℕ∞))
    (p₁ : G ⟶ Y₁) (p₂ : G ⟶ Y₂)
    [IsProjective p₁.left] [IsProjective p₂.left]
    (hp₁ : Scheme.BirationalOver p₁.left (𝟙 Y₁.left))
    (hp₂ : Scheme.BirationalOver p₂.left (𝟙 Y₂.left)) :
    ∃ (W : Over (Spec (CommRingCat.of ℂ))) (s : W ⟶ G)
      (q₁ : W ⟶ Y₁) (q₂ : W ⟶ Y₂),
      AlgebraicGeometry.IsIntegral W.left ∧ ConnectedSpace W.left ∧
      SmoothOfRelativeDimension k W.hom ∧ IsProjective W.hom ∧
      topologicalKrullDim W.left = (k : WithBot ℕ∞) ∧
      IsProjective s.left ∧ Scheme.BirationalOver s.left (𝟙 G.left) ∧
      IsProjective q₁.left ∧ Scheme.BirationalOver q₁.left (𝟙 Y₁.left) ∧
      IsProjective q₂.left ∧ Scheme.BirationalOver q₂.left (𝟙 Y₂.left) ∧
      q₁ = s ≫ p₁ ∧ q₂ = s ≫ p₂ := by
  have hResolution :
      ∃ (W : Over (Spec (CommRingCat.of ℂ))) (s : W ⟶ G),
        AlgebraicGeometry.IsIntegral W.left ∧ ConnectedSpace W.left ∧
        SmoothOfRelativeDimension k W.hom ∧ IsProjective W.hom ∧
        topologicalKrullDim W.left = (k : WithBot ℕ∞) ∧
        IsProjective s.left ∧ Scheme.BirationalOver s.left (𝟙 G.left) := by
    let X : AlgebraicGeometry.AlgScheme ℂ :=
      AlgebraicGeometry.AlgScheme.ofHom G.hom inferInstance inferInstance
    haveI : AlgebraicGeometry.IsIntegral X.left := inferInstance
    haveI : IsProjective X.hom := inferInstance
    obtain ⟨S, hS⟩ := AlgebraicGeometry.exists_strong_resolution (k := ℂ) X
    rcases HodgeAtoms.hironakaResolutionResidualBridge k X hGDim S hS with
      ⟨hWIntegral, hWConnected, hWProjective, hWDim, hSBirational, hsProjective,
        hWSmooth, _, _⟩
    let W : Over (Spec (CommRingCat.of ℂ)) := Over.mk (S.composite ≫ G.hom)
    let s : W ⟶ G := Over.homMk S.composite (by rfl)
    exact ⟨W, s, hWIntegral, hWConnected, hWSmooth, hWProjective, hWDim,
      hsProjective, hSBirational⟩
  obtain ⟨W, s, hWIntegral, hWConnected, hWSmooth, hWProjective, hWDim,
    hsProjective, hsBirational⟩ := hResolution
  have hq₁Projective : IsProjective (s ≫ p₁).left := by
    exact HodgeAtoms.projectiveMorphism_comp s.left p₁.left hsProjective inferInstance
  have hq₁Birational : Scheme.BirationalOver (s ≫ p₁).left (𝟙 Y₁.left) := by
    obtain ⟨f, hf⟩ := hsBirational
    have hf' : f.IsOver (s.left ≫ p₁.left) p₁.left := by
      change f.iso.hom ≫ f.target.ι ≫ p₁.left = f.source.ι ≫ (s.left ≫ p₁.left)
      simpa [Category.assoc] using congrArg (fun g => g ≫ p₁.left) hf
    exact Scheme.BirationalOver.trans ⟨f, hf'⟩ hp₁
  have hq₂Projective : IsProjective (s ≫ p₂).left := by
    exact HodgeAtoms.projectiveMorphism_comp s.left p₂.left hsProjective inferInstance
  have hq₂Birational : Scheme.BirationalOver (s ≫ p₂).left (𝟙 Y₂.left) := by
    obtain ⟨f, hf⟩ := hsBirational
    have hf' : f.IsOver (s.left ≫ p₂.left) p₂.left := by
      change f.iso.hom ≫ f.target.ι ≫ p₂.left = f.source.ι ≫ (s.left ≫ p₂.left)
      simpa [Category.assoc] using congrArg (fun g => g ≫ p₂.left) hf
    exact Scheme.BirationalOver.trans ⟨f, hf'⟩ hp₂
  exact ⟨W, s, s ≫ p₁, s ≫ p₂, hWIntegral, hWConnected, hWSmooth,
    hWProjective, hWDim, hsProjective, hsBirational, hq₁Projective,
    hq₁Birational, hq₂Projective, hq₂Birational, rfl, rfl⟩

end HodgeAtoms
