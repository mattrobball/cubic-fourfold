module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_on_smooth_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_cotangent_degree_zero

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u


set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The chosen degree-zero cotangent model and its conormal differential. -/
@[blueprint "cotangent_chart_differential"]
structure IsChartCotangentDifferential
    {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) (V : c.U.Modules)
    (d : (@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj ⟶ V) : Prop where
  eq_model :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)
    have hp : IsRepresentableWith (fun _ _ _ => True) c.toTarget := hS.diagonal c.P c.toTarget
    let R := ringCatSheaf (structureSheafCommRing (schemeStack c.P).toSchPseudofunctor)
    letI := derivedSheafLocallySmall.{u + 1} R
    letI loc : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} R) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} R) (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{u + 1} R)))
    have hΩ := @smoothSchemeCotangentDegreeZero S hS c.P c.toTarget hP c.smooth hp a loc
    let Ω := hΩ.choose
    have model := Classical.choice hΩ.choose_spec.2
    have hd := @conormalDifferentialOnSmoothCharts S hS c.P c.U c.toTarget hP c.smooth
      hp a loc c.i c.isClosedImmersion Ω model
    have differential := hd.choose
    (⟨V, d⟩ : Σ M : c.U.Modules, (@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj ⟶ M) =
      ⟨(Scheme.Modules.pullback c.i).obj Ω, differential⟩

end HodgeAtoms.Stack
