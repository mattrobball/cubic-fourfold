module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X

/-- For an equality `p : F = G` of functors into sheaves of types, evaluating the component
`((eqToIso p).app M).hom` on a section `x` is heterogeneously equal to `x`. -/
@[blueprint "flat_scheme_degree_zero_comparison.section_map_comparison.section_eq_to_iso_transport"]
theorem sectionEqToIsoTransport
    {𝒜 : Type*} [Category 𝒜]
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {F G : 𝒜 ⥤ Sheaf J (Type (u + 1))} (p : F = G) (M : 𝒜) (U : Cᵒᵖ)
    (x : (F.obj M).obj.obj U) :
    HEq (((eqToIso p).app M).hom.hom.app U x) x := by
  subst p
  rfl

end HodgeAtoms.Stack
