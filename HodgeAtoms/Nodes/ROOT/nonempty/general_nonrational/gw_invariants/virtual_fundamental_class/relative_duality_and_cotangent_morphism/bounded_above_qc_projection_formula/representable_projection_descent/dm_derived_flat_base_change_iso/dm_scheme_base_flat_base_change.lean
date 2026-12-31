module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_scheme_of_lift_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.zariski_lift_comp_of_flat

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.flat_triangle

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- Flat base change with scheme target for a scheme-representable morphism of DM stacks. -/
@[blueprint "dm_scheme_base_flat_base_change"]
theorem dmSchemeBaseFlatBaseChange_isIso
    {X : StackInGroupoids.{u}} {S0 W : Scheme.{u}}
    (f : StackInGroupoids.Hom X (schemeStack S0))
    (k : StackInGroupoids.Hom (schemeStack W) (schemeStack S0))
    (hX : IsDeligneMumford X)
    (hS0 : IsDeligneMumford (schemeStack S0))
    (hW : IsDeligneMumford (schemeStack W))
    (hV : IsDeligneMumford (twoFibreProductStack f k))
    (hfQCSeparated : IsRepresentableWith
      (fun _ _ q => IsQuasiCompactHom q ∧ IsSeparatedHom q) f)
    (hfScheme : IsRepresentableWith (fun Z _ _ => Functor.IsRepresentable Z) f)
    (hk : Flat (yoneda.preimage
      (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj S0) k)))
    (E : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(X))))
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(X))) i).obj E).IsQuasicoherent) :
    IsIso ((dmDerivedBaseChangeComparison f k hX hS0 hW hV).app E) := by
  refine dmSchemeBaseFlatBaseChange_of_pullback_comp ?_ f k hX hS0 hW hV
    hfQCSeparated hfScheme hk E hE
  intro A B C a b
  refine SchemeEtaleZariski.zariskiULiftPullbackIso_comp_of_flat a b ?_
  exact SchemeEtaleZariski.zariskiULiftPullbackIso_comp_flat a b

end HodgeAtoms.Stack
