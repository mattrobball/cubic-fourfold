module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_isSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_chart_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_homology_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.finite_locally_free_etale_zariski_value_small

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
set_option backward.isDefEq.respectTransparency false in
/-- The Zariski direct image of the degree-zero cotangent cohomology is a
large sheaf whose fibres are pointwise lifted from the small universe. -/
@[blueprint "smooth_scheme_direct_image_sheaf_small"]
theorem smoothSchemeDirectImageSheafSmall
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (_ : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))] :
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
    let L := A.cotangentObject hP hS
    let H := (DerivedCategory.homologyFunctor _ 0).obj L
    (∃ Z : SheafOfModules.{u + 1} P.ringCatSheaf,
      Nonempty (Z.val ≅ schemeEtaleZariskiModulePresheaf P H)) ∧
    (∀ U : P.Opens,
      ∃ S₀ : ModuleCat.{u} (P.ringCatSheaf.obj.obj (op U)),
        Nonempty ((ModuleCat.uliftFunctor.{u + 1, u}
          (P.ringCatSheaf.obj.obj (op U))).obj S₀ ≅
          (schemeEtaleZariskiModulePresheaf P H).obj (op U))) := by
  have hSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by assumption
  have hChart : Smooth
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).chartMap :=
    smoothSchemeChartSmooth hS p hP hSmooth hp a
  have hH : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))
      ((DerivedCategory.homologyFunctor _ 0).obj
        ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject
          hP hS)) :=
    smoothChartHomologyFiniteLocallyFree hS p hP hSmooth a hChart
  refine ⟨⟨⟨schemeEtaleZariskiModulePresheaf P _, schemeEtaleZariskiModulePresheaf_isSheaf _⟩,
    ⟨Iso.refl _⟩⟩, fun U => ?_⟩
  exact finiteLocallyFreeEtaleZariskiValueSmall hH U

end HodgeAtoms.Stack
