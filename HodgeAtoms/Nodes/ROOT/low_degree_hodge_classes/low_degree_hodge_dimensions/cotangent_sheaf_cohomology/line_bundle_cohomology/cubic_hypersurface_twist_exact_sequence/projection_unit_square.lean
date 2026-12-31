module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.projection_unit_square.comparison_is_iso
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.projection_unit_square.unit_square


public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeAtoms

universe u

/-- The projection formula with coefficients in `𝒪_X` gives an isomorphism
`e : E ⊗ f_* 𝒪_X ≅ f_* f^* E` for finite locally free `E`.
From `E ⊗ 𝒪_Y`, tensoring with the comorphism and then applying `e` equals
applying the right unitor and then the pullback–pushforward adjunction unit. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.projection_unit_square"]
theorem tensorPushforwardUnit_comorphism_square {X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : Y.Modules) [E.IsLocallyFree] [E.IsFiniteType] :
    let fSharp : SheafOfModules.unit Y.ringCatSheaf ⟶
        (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) :=
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
    ∃ e : E ⊗ (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) ≅
        (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj E),
      E ◁ fSharp ≫ e.hom = (ρ_ E).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E := by
  intro fSharp
  let F := Scheme.Modules.pushforward f
  let A := (Scheme.Modules.pullback f).obj E
  let η : E ⟶ F.obj A := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E
  let comparison : E ⊗ F.obj (𝟙_ X.Modules) ⟶ F.obj A :=
    η ▷ F.obj (𝟙_ X.Modules) ≫
      Functor.LaxMonoidal.μ (Scheme.Modules.pushforward f) A (𝟙_ X.Modules) ≫
      F.map (ρ_ A).hom
  have hIso : IsIso comparison :=
    HodgeAtoms.tensorPushforwardUnit_comparison_isIso f E
  have square : E ◁ Functor.LaxMonoidal.ε (Scheme.Modules.pushforward f) ≫ comparison =
      (ρ_ E).hom ≫ η := by
    simpa only [comparison] using
      HodgeAtoms.tensorPushforwardUnit_comparison_unit_square
        (Scheme.Modules.pushforward f) η
  refine ⟨asIso comparison, ?_⟩
  change E ◁ fSharp ≫ comparison = (ρ_ E).hom ≫ η
  simpa only [Scheme.Modules.pushforward_ε] using square

end HodgeAtoms
