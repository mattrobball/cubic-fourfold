module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- Express trace base change in the derived tensor units, separating the
base change of the direct image from the comparison of the two lines. -/
theorem nodalTrace_tensorUnit_baseChange
    {U M V T : StackInGroupoids.{u}} {π : StackInGroupoids.Hom U M}
    {g : StackInGroupoids.Hom T M} {k : StackInGroupoids.Hom V U}
    {π' : StackInGroupoids.Hom V T}
    (sq : Square[V.toSchPseudofunctor; k, π'; π, g])
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hV : IsDeligneMumford V) (hT : IsDeligneMumford T)
    (hc : hasAffineNodalSchemeCharts π) (hc' : hasAffineNodalSchemeCharts π')
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr) :
    let D := (system.descent π hU hM hc).data
    let D' := (system.descent π' hV hT hc').data
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj D.line
    let G := dmStackDerivedPullback g hM hT
    let R := unboundedTotalDirectImage E[π',hT,hV]
    let ℓ := shiftedLinePullback E[k,hU,hV] D.line D'.line
      (system.lineBaseChange sq hU hM hV hT hc hc').hom
    let u₀ := G.map (etaleDerivedTensorUnitIso M).hom ≫
      etaleStructureSheafPullback g hM hT ≫ (etaleDerivedTensorUnitIso T).inv
    nodalCartesianDerivedComparison sq hU hM hV hT H ≫ R.map ℓ ≫
        (D'.trace ≫ (etaleDerivedTensorUnitIso T).inv) =
      G.map (D.trace ≫ (etaleDerivedTensorUnitIso M).inv) ≫ u₀ := by
  intro D D' H G R ℓ u₀
  have h := (system.traceBaseChange sq hU hM hV hT hc hc').2
  unfold nodalCartesianTraceBaseChange at h
  have e := congrArg (fun a => a ≫ (etaleDerivedTensorUnitIso T).inv) h
  simp only [Category.assoc] at e
  simp only [u₀, Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
  exact e

end HodgeAtoms.Stack
