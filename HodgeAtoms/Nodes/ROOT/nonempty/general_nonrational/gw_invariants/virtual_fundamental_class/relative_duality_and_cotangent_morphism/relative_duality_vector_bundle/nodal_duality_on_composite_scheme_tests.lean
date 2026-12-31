module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_on_composite_scheme_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)

/-- Compatibility of nodal trace duality on the pullbacks of a nodal family along every
scheme test of a further base stack `B`. -/
@[blueprint "nodal_duality_on_composite_scheme_tests"]
def nodalDualityOnCompositeSchemeTests
    {U M B : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (p : StackInGroupoids.Hom M B) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hc : hasAffineNodalSchemeCharts π) {tr : SchemeNodalTraceFamily.{u}}
    (system : NodalTraceDescentSystem tr) : Prop :=
  let D := (system.descent π hU hM hc).data
  let H := (Shift[U]).obj D.line
  nodalTraceOnCompositeSchemeTestsWith π p hU hM hc system
    (some (fun {UT _MT} {k _m πT} sq hUT hMT hcT =>
      ∀ (V : Mod[U]) (_hV : SheafOfModules.isFiniteLocallyFree (Oet[U]) V),
        let DT := (system.descent πT hUT hMT hcT).data
        let lineComparison := shiftedLinePullback E[k, hU, hUT] D.line DT.line
          (system.lineBaseChange sq hU hM hUT hMT hc hcT).hom
        EtaleTraceDualityBaseChangeSquare sq hU hM hUT hMT
          ((Single[U]).obj V) H ((Shift[UT]).obj DT.line)
          lineComparison D.trace DT.trace))

end HodgeAtoms
