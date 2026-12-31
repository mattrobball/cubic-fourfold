module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective

public section

open CategoryTheory MonoidalCategory MonoidalClosed

universe v u

namespace HodgeAtoms.Stack

/-- The trace evaluation pairing `traceEvalPair` unfolds to its defining composite. -/
theorem traceEvalPair_eq {A : Type u} [Category.{v} A] [MonoidalCategory.{v} A]
    [BraidedCategory.{v} A] [MonoidalClosed.{v} A] (X H : A) :
    traceEvalPair X H =
      (β_ ((ihom X).obj (𝟙_ A) ⊗ H) X).hom ≫ (α_ X ((ihom X).obj (𝟙_ A)) H).inv ≫
        ((ihom.ev X).app (𝟙_ A) ▷ H) ≫ (λ_ H).hom := by
  unfold traceEvalPair
  rfl

end HodgeAtoms.Stack
