module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.presheafOfModules_mkHom
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.presheafOfModules_mkHom

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u

/-- The component at `V` of the morphism assembled by `presheafOfModules_mkHom`, applied to
`x`, is `appFun V x`. -/
theorem presheafOfModules_mkHom_app_apply {C : Type (u + 1)} [Category.{u + 1} C]
    {R : Cᵒᵖ ⥤ RingCat.{u + 1}} (P Q : PresheafOfModules.{u + 1} R)
    (appFun : ∀ V, P.obj V → Q.obj V)
    (hadd : ∀ V x y, appFun V (x + y) = appFun V x + appFun V y)
    (hsmul : ∀ V (r : R.obj V) x, appFun V (r • x) = r • appFun V x)
    (hnat : ∀ {V W : Cᵒᵖ} (f : V ⟶ W) (x : P.obj V),
      appFun W (P.map f x) = Q.map f (appFun V x))
    (V : Cᵒᵖ) (x : P.obj V) :
    ((presheafOfModules_mkHom P Q appFun hadd hsmul hnat).app V).hom x = appFun V x := by
  rfl

end HodgeAtoms.Stack
