module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.nodal_single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.schemeApexMate.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.schemeNodalSquareCell

public noncomputable section

open CategoryTheory AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski
open CategoryTheory.Sheaf
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "J[" T "]" =>
  HodgeAtoms.SchemeEtaleZariski.nativeZariskiDerivedLift T ⋙
    CategoryTheory.Sheaf.ringedToposTotalLeftPullback _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism T)
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- On a Cartesian square of schemes with both vertical families prestable, the nodal stack
square derived comparison is an isomorphism at the image under `J[C]` of a finite locally
free module placed in any single degree. -/
theorem nodalCartesianDerivedComparison_isIso_of_single_flf
    {C T C' T' : Scheme.{0}}
    [CompactSpace T] [QuasiSeparatedSpace T]
    [CompactSpace T'] [QuasiSeparatedSpace T']
    {q : C ⟶ T} {q' : C' ⟶ T'} {g : T' ⟶ T} {k : C' ⟶ C}
    (r_sq : IsPullback k q' q g)
    [hPre : PrestableFamily q] [hPre' : PrestableFamily q']
    (sq : Square[(schemeStack C').toSchPseudofunctor;
        schemeStackMap k, schemeStackMap q';
        schemeStackMap q, schemeStackMap g])
    (hCell : cartesianSquareCell sq = schemeNodalSquareCell r_sq)
    (n : ℤ) (W : C.Modules) (hW : Scheme.Modules.isFiniteLocallyFree C W) :
    IsIso (nodalCartesianDerivedComparison sq (DM[C]) (DM[T]) (DM[C']) (DM[T'])
      ((J[C]).obj ((DerivedCategory.singleFunctor C.Modules n).obj W))) := by
  classical
  haveI : CompactSpace C := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace q
  haveI : QuasiSeparatedSpace C := AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated q
  haveI : CompactSpace C' := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace q'
  haveI : QuasiSeparatedSpace C' := AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated q'
  rw [schemeApexMate r_sq sq hCell _]
  change IsIso (schemeFlatBaseChangeCmpCE q g q' k r_sq
    ((DerivedCategory.singleFunctor C.Modules n).obj W))
  exact schemeFlatBaseChangeCmpCE_isIso_of_prestableFamily q g q' k r_sq W hW n

end HodgeAtoms
