module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.Bicategory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent

/-- The pullback pseudofunctor on the existing full categories of invertible sheaves. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.invertible_sheaf_pseudofunctor"]
noncomputable def invertibleSheafPseudofunctor :
    Pseudofunctor (LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) Cat := by
  let F := Pseudofunctor.comp AlgebraicGeometry.Scheme.Modules.pseudofunctor
    CategoryTheory.Bicategory.Adj.forget₁
  let P : F.ObjectProperty := {
    prop := fun X => TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.as.unop
  }
  letI : P.IsClosedUnderMapObj := ⟨by
    intro X Y M hM f
    exact @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
      Y.as.unop X.as.unop f.as.unop M hM
  ⟩
  exact P.fullsubcategory

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent
