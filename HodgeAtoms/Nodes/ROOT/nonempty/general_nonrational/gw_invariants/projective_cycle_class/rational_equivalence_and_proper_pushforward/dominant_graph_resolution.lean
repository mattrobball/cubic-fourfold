module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.FiniteFunctionFieldExtensionAlongMorphism
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dominant_graph_resolution.graph_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dominant_graph_resolution.resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dominant_graph_resolution.surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dominant_graph_resolution.degrees

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Given a dominant morphism `q : V ⟶ W` between integral projective complex varieties of the same
dimension `k` and smooth connected projective birational resolutions `r_V : Y_V ⟶ V` and
`r_W : Y_W ⟶ W`, there exists a smooth connected projective `k`-fold `Ytilde` with dominant
morphisms `p₁ : Ytilde ⟶ Y_V` and `p₂ : Ytilde ⟶ Y_W` satisfying `p₂ ≫ r_W = p₁ ≫ r_V ≫ q`,
surjective on complex points, with function-field degrees `1` and
`q.left.residueDegree (genericPoint V.left)` respectively. -/
@[blueprint "dominant_graph_resolution"]
theorem dominantGraphResolution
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
    ∃ (Ytilde : Over (Spec (CommRingCat.of ℂ)))
      (_ : AlgebraicGeometry.IsIntegral Ytilde.left) (_ : ConnectedSpace Ytilde.left)
      (_ : SmoothOfRelativeDimension k Ytilde.hom) (_ : IsProjective Ytilde.hom)
      (p₁ : Ytilde ⟶ Y_V) (p₂ : Ytilde ⟶ Y_W)
      (_ : IsDominant p₁.left) (_ : IsDominant p₂.left),
      p₂ ≫ r_W = p₁ ≫ r_V ≫ q ∧
      Function.Surjective (Point.continuousMap p₁) ∧
      Function.Surjective (Point.continuousMap p₂) ∧
      finiteFunctionFieldExtensionAlongMorphism ℂ p₁.left = some 1 ∧
      finiteFunctionFieldExtensionAlongMorphism ℂ p₂.left =
        some (q.left.residueDegree (genericPoint V.left)) := by
  obtain ⟨Γ, hΓint, hΓproj, hΓdim, π₁, π₂, hπ₁dom, hπ₂dom, hπ₁prop, hπ₂prop,
      hπ₁bir, hcommΓ⟩ :=
    dominantGraphClosure k V W hVDim hWDim q Y_V Y_W r_V r_W hr_V hr_W
  haveI : AlgebraicGeometry.IsIntegral Γ.left := hΓint
  haveI : IsProjective Γ.hom := hΓproj
  haveI : IsDominant π₁.left := hπ₁dom
  haveI : IsDominant π₂.left := hπ₂dom
  haveI : IsProper π₁.left := hπ₁prop
  haveI : IsProper π₂.left := hπ₂prop
  obtain ⟨Ytilde, hYint, hYconn, hYsmooth, hYproj, ρ, hρdom, hρprop, hρbir⟩ :=
    dominantGraphResolutionSmooth k Γ hΓdim
  haveI : AlgebraicGeometry.IsIntegral Ytilde.left := hYint
  haveI : ConnectedSpace Ytilde.left := hYconn
  haveI : SmoothOfRelativeDimension k Ytilde.hom := hYsmooth
  haveI : IsProjective Ytilde.hom := hYproj
  haveI : IsDominant ρ.left := hρdom
  haveI : IsProper ρ.left := hρprop
  let p₁ : Ytilde ⟶ Y_V :=
    Over.homMk (ρ.left ≫ π₁.left) (by rw [Category.assoc, Over.w π₁, Over.w ρ])
  let p₂ : Ytilde ⟶ Y_W :=
    Over.homMk (ρ.left ≫ π₂.left) (by rw [Category.assoc, Over.w π₂, Over.w ρ])
  have hp₁left : p₁.left = ρ.left ≫ π₁.left := rfl
  have hp₂left : p₂.left = ρ.left ≫ π₂.left := rfl
  haveI hdom1 : IsDominant p₁.left := hp₁left ▸ inferInstance
  haveI hdom2 : IsDominant p₂.left := hp₂left ▸ inferInstance
  haveI hprop1 : IsProper p₁.left := hp₁left ▸ inferInstance
  haveI hprop2 : IsProper p₂.left := hp₂left ▸ inferInstance
  have hp₁bir : Scheme.BirationalOver p₁.left (𝟙 Y_V.left) := by
    rw [hp₁left]
    obtain ⟨p, hp⟩ := hρbir
    obtain ⟨qq, hq⟩ := hπ₁bir
    refine ⟨p.trans qq, ?_⟩
    have hp' : p.IsOver (ρ.left ≫ π₁.left) π₁.left := by
      have hp0 : p.iso.hom ≫ p.target.ι ≫ 𝟙 Γ.left = p.source.ι ≫ ρ.left := hp
      have h := congrArg (· ≫ π₁.left) hp0
      simpa [Category.assoc] using h
    exact hp'.trans hq
  have hcomm : p₂ ≫ r_W = p₁ ≫ r_V ≫ q := by
    have hcomm' : (π₂ ≫ r_W).left = (π₁ ≫ r_V ≫ q).left := congrArg Over.Hom.left hcommΓ
    simp only [Over.comp_left] at hcomm'
    ext
    simp only [Over.comp_left, hp₁left, hp₂left]
    simp only [Category.assoc] at hcomm' ⊢
    rw [hcomm']
  obtain ⟨hdeg1, hdeg2⟩ :=
    dominantResolutionDegrees k V W Y_V Y_W Ytilde hVDim hWDim q r_V r_W hr_V hr_W
      p₁ p₂ hp₁bir hcomm
  exact ⟨Ytilde, hYint, hYconn, hYsmooth, hYproj, p₁, p₂, hdom1, hdom2, hcomm,
    dominantProperSurjectivePoints Ytilde Y_V p₁,
    dominantProperSurjectivePoints Ytilde Y_W p₂, hdeg1, hdeg2⟩

end HodgeAtoms
