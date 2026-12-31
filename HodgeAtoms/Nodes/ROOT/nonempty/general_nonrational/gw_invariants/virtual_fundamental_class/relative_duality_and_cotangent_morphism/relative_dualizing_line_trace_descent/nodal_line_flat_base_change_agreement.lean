module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.nodal_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "NodalComplex[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "DualizingLine[" f "]" =>
  schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

/-- For a connected nodal family over a quasi-compact quasi-separated base and a flat base
change between such bases, the derived direct-image base-change comparison of the shifted
relative dualizing line agrees with the existing étale base-change comparison. -/
@[blueprint "nodal_line_flat_base_change_agreement"]
theorem nodalLineFlatBaseChangeAgreement {S C S' C' : Scheme.{u}} (f : C ⟶ S)
    [CompactSpace S] [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f] (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
    [CompactSpace S'] [QuasiSeparatedSpace S'] [Flat g] :
    SchemeEtaleZariski.IsSchemeDerivedFlatBaseChangeComparison f g f' g' sq
      (NodalComplex[C].obj DualizingLine[f]) := by
  have : PrestableFamily f' := PrestableFamily.of_isPullback sq
  have : CompactSpace C' := (quasiCompact_iff_compactSpace f').1 inferInstance
  have : QuasiSeparatedSpace C' := quasiSeparatedSpace_of_quasiSeparated f'
  exact SchemeEtaleZariski.isSchemeDerivedFlatBaseChangeComparison_of_prestableFamily f g f' g' sq _
    ((InvertibleSheaf.toFiniteLocallyFree C).obj
      ⟨_, schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f)⟩).property (-1)

end HodgeAtoms
