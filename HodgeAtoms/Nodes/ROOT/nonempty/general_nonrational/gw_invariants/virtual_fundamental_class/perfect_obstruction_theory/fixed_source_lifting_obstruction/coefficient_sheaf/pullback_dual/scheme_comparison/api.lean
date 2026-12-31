module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.scheme_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.scheme_comparison

/-!
# API for the scheme dual comparison

Unfolding equations for the definitions in `scheme_comparison.lean`, for use by proofs that
need the bodies of `schemeDualComparison` and `schemeDualEvalHom`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
  AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Unfolding equation for `schemeDualComparison`. -/
theorem schemeDualComparison_eq_def {U Y : Scheme.{u}} (gU : U ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) :
    schemeDualComparison gU E =
      ((Scheme.Modules.pullback gU).ihomComparison E.obj).app (𝟙_ Y.Modules) ≫
        (ihom ((Scheme.Modules.pullback gU).obj E.obj)).map
          (Scheme.Modules.pullbackObjUnitIso gU).hom := by rfl

/-- Unfolding equation for `schemeDualEvalHom`. -/
theorem schemeDualEvalHom_eq_def {U Y : Scheme.{u}} (gU : U ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y)
    (s : Γ((Scheme.Modules.pullback gU).obj E.dual.obj, ⊤)) :
    schemeDualEvalHom gU E s =
      (ρ_ ((Scheme.Modules.pullback gU).obj E.obj)).inv ≫
        (Scheme.Modules.pullback gU).obj E.obj ◁
          (Scheme.Modules.unitHomEquivTop
            ((ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules))).symm
            ((schemeDualComparison gU E).app ⊤ s) ≫
        (ihom.ev ((Scheme.Modules.pullback gU).obj E.obj)).app (𝟙_ U.Modules) := by rfl

end HodgeAtoms.Stack
