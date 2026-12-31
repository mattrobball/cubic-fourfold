module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.AlgebraicGeometry.Birational.Composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Birational cobordism data

This structure records the actual action, its two represented no-limit open
loci, chosen geometric quotients, and the supplied compatible isomorphism of
their actual overlap images.  The invariant functions, quotient predicates,
and induced partial isomorphism are the constructions from `HodgeAtoms.quotients`.
The two optional predicates and the marked-open predicate are separate child
definitions below.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

section
variable {K : Type} [Field K] [IsAlgClosed K]


end

/-- Relative affineness of a monoid-object action over an arbitrary base scheme:
there is an invariant affine morphism whose invariant-function comparison is an
isomorphism. No integrality, normality, or finite-type hypotheses are imposed;
results that need them state them themselves. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.relatively_affine"]
def relativelyAffine {S : Scheme.{u}} {G : Over S} [MonObj G]
    {W : Scheme.{u}} (w : W ⟶ S)
    [ModObj G (Over.mk w)] : Prop :=
  ∃ (Q : Scheme.{u}) (q : Q ⟶ S)
    (π : Over.mk w ⟶ Over.mk q),
    ∃ invariant : γ[G, Over.mk w] ≫ π =
        CartesianMonoidalCategory.snd G (Over.mk w) ≫ π,
      IsAffineHom π.left ∧
      IsIso (invariantFunctions w q _ π invariant).2.1

section



end


section


end


end HodgeAtoms
