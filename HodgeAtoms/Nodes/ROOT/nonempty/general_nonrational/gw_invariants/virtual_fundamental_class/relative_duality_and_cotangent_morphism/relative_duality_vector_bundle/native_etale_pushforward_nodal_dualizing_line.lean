module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.native_etale_pushforward_single
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack

namespace HodgeAtoms

universe u

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

attribute [local instance] HasDerivedCategory.standard _root_.Child1

/-- The native-to-étale derived direct image comparison at the nodal dualizing line of a
nodal scheme chart is an isomorphism. The dualizing line is an invertible sheaf, hence
finite locally free of rank one, and a prestable family is proper, flat and locally of
finite presentation over a compact quasi-separated base, so the scheme-level comparison at a
finite locally free module placed in one degree applies. -/
theorem nativeEtaleDerivedPushforwardComparison_isIso_of_nodalDualizingLine
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S} (U : NodalSchemeChart f) :
    letI : TauCeti.AlgebraicGeometry.PrestableFamily U.family := U.prestable
    IsIso ((nativeEtaleDerivedPushforwardComparison U.family).app
      ((DerivedCategory.singleFunctor (Scheme.Modules (NodalSchemeChart.curve U)) (-1)).obj
        (schemeNodalDualizingLine (𝟙 (NodalSchemeChart.base U))
          (NodalSchemeChart.family U) (NodalSchemeChart.family U)
          (Category.comp_id (NodalSchemeChart.family U))))) := by
  letI : TauCeti.AlgebraicGeometry.PrestableFamily U.family := U.prestable
  have : CompactSpace U.base := U.baseCompact
  have : QuasiSeparatedSpace U.base := U.baseQuasiSeparated
  have : CompactSpace U.curve :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace U.family
  have : QuasiSeparatedSpace U.curve :=
    AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated U.family
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible U.curve
      (schemeNodalDualizingLine (𝟙 (NodalSchemeChart.base U))
        (NodalSchemeChart.family U) (NodalSchemeChart.family U)
        (Category.comp_id (NodalSchemeChart.family U))) :=
    schemeNodalDualizingLine_isInvertible (𝟙 _) _ _ _
  have hN : Scheme.Modules.isFiniteLocallyFree U.curve
      (schemeNodalDualizingLine (𝟙 (NodalSchemeChart.base U))
        (NodalSchemeChart.family U) (NodalSchemeChart.family U)
        (Category.comp_id (NodalSchemeChart.family U))) :=
    ⟨inferInstance, inferInstance⟩
  exact nativeEtaleDerivedPushforwardComparison_isIso_singleFunctor U.family _ hN (-1)

end HodgeAtoms
