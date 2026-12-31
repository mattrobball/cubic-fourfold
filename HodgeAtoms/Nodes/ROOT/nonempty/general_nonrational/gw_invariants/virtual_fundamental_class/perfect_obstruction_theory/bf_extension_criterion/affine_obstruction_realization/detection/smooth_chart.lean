module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_descent_homology_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_total_homology_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public meta import HodgeAtoms.Blueprint.Attr

public section
open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

local notation "EtaleRing" X:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness on every compatible chart and finite local freeness after descent. -/
theorem affineObstruction_smooth_chart
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (A : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    (hSmooth : IsRepresentableWith (HoldsViaSome @Smooth) f) :
    Smooth A.chartMap ∧ SheafOfModules.isFiniteLocallyFree (EtaleRing X)
      ((DerivedCategory.homologyFunctor _ 0).obj (A.cotangentObject hX hS)) := by
  obtain ⟨r, ex, es, -, hr_etale, -⟩ :=
    A.etaleCover
  have hSnd : IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
        A.base.map) :=
    twoFibreProductSnd_isRepresentableWith f
      A.base.map
      (P := HoldsViaSome @Smooth) hSmooth
  have hcomp : IsRepresentableWith (HoldsViaSome @Smooth)
      (r.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
        A.base.map)) :=
    compositionRepresentableEtaleSmooth r
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
        A.base.map) hr_etale hSnd
  have hScheme : IsRepresentableWith (HoldsViaSome @Smooth)
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map
          A.chartMap)) :=
    isRepresentableWith_of_iso es hcomp
  have hChart := schemeMap_smooth_of_isRepresentableSmooth
    A.chartMap hScheme

  refine ⟨hChart, ?_⟩
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable X
  let models := relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source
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
  have hK := smoothChartTotalHomologyFiniteLocallyFree A hX hS hChart
  exact smoothChartDescentHomologyFiniteLocallyFree A hX hS hK

end HodgeAtoms.Stack
