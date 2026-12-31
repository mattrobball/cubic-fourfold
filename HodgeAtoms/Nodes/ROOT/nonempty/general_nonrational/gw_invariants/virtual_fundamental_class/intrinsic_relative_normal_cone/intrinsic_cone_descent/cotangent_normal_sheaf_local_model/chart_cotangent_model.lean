module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_chart_differential

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The chosen cotangent sheaf pullback and conormal differential for a single relative embedding
chart, built from the canonical representability proof `hS.diagonal c.P c.toTarget`, satisfy
`IsChartCotangentDifferential`. -/
theorem chartCotangentModel
    {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)
    let hp : IsRepresentableWith (fun _ _ _ => True) c.toTarget := hS.diagonal c.P c.toTarget
    let R := ringCatSheaf (structureSheafCommRing (schemeStack c.P).toSchPseudofunctor)
    letI := derivedSheafLocallySmall.{u + 1} R
    letI loc : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} R) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} R) (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{u + 1} R)))
    let hΩ := @smoothSchemeCotangentDegreeZero S hS c.P c.toTarget hP c.smooth hp a loc
    let Ω := hΩ.choose
    let model := Classical.choice hΩ.choose_spec.2
    let hd := @conormalDifferentialOnSmoothCharts S hS c.P c.U c.toTarget hP c.smooth
      hp a loc c.i c.isClosedImmersion Ω model
    let G := (Scheme.Modules.pullback c.i).obj Ω
    let d := hd.choose
    IsChartCotangentDifferential hS a c G d :=
  ⟨rfl⟩

end HodgeAtoms.Stack
