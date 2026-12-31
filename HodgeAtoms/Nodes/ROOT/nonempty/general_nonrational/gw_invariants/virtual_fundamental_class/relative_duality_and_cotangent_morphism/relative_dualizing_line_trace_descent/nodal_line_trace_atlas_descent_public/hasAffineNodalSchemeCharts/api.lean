module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Unfolding of `hasAffineNodalSchemeCharts` into its defining chart data. -/
theorem hasAffineNodalSchemeCharts_iff {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) :
    hasAffineNodalSchemeCharts f ↔
    ∀ (T : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack T) S) (x : T),
      ∃ (U : NodalSchemeChart f) (r : U.base ⟶ T),
        IsAffine U.base ∧ Etale r ∧ (∃ y : U.base, r y = x) ∧
        Nonempty (Cell(schemeStack U.base,S;(schemeStackMap r).vcomp a,U.toBase)) :=
  Iff.rfl

end HodgeAtoms
