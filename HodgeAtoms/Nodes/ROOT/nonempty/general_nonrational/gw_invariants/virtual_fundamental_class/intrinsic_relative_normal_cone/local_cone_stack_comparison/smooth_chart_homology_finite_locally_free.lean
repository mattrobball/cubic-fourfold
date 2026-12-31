module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_total_homology_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_descent_homology_finite_locally_free

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

/-- The degree-zero homology of the descended cotangent object is finite locally free
on the small etale site when the chart of the presentation is smooth. -/
@[blueprint "smooth_chart_homology_finite_locally_free"]
theorem smoothChartHomologyFiniteLocallyFree
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (_ : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (hChart : Smooth (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).chartMap) :
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))
      ((DerivedCategory.homologyFunctor _ 0).obj
        ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS)) := by
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
  let idX : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable (schemeStack P)
  let models := relativeCechAlgebraicSpaceModels hP.isAlgebraicStack idX hIdX A.source
  let diagram : SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
    strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX A.source.map)
      (fun n => (models n).1.1) (fun n => (models n).1.2)
  let R := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf diagram)
  let M := SheafOfModules.{u + 1} R
  letI := derivedSheafLocallySmall R
  letI : HasDerivedCategory.{u + 1} M :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M))
  have hK := smoothChartTotalHomologyFiniteLocallyFree A hP hS hChart
  exact smoothChartDescentHomologyFiniteLocallyFree A hP hS hK

end HodgeAtoms.Stack
