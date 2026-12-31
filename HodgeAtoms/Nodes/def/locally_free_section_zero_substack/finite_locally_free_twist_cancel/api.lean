module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.finite_locally_free_twist_cancel
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.finite_locally_free_twist_cancel
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.adjunction_twist_evaluation

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The cancellation morphism `(F ⊗ L) ⊗ L^∨ ⟶ F` is the associator followed by the evaluation of
`L ⊗ L^∨` and the right unitor. -/
lemma finiteLocallyFree_twistCancel_eq {T : Scheme.{u}} (F L : FiniteLocallyFreeSheaf T)
    (ev : L.obj ⊗ L.dual.obj ⟶ 𝟙_ T.Modules) (hev : ev = (ihom.ev L.obj).app (𝟙_ T.Modules)) :
    finiteLocallyFree_twistCancel F L =
      (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι F L).inv ▷ L.dual.obj ≫
        (α_ F.obj L.obj L.dual.obj).hom ≫ F.obj ◁ ev ≫ (ρ_ F.obj).hom := by
  subst hev
  refine congrArg ((Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι F L).inv ▷
    L.dual.obj ≫ ·) ?_
  exact (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight (F.obj ⊗ L.obj) L.dual.obj)).trans
    (Category.id_comp _)

end HodgeAtoms.Stack
