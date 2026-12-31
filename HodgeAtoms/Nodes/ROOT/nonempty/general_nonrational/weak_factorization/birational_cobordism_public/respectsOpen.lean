module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.AlgebraicGeometry.Birational.Composition
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered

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


section
variable {K : Type} [Field K] [IsAlgClosed K]



end


section
variable {K : Type} [Field K] [IsAlgClosed K]

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.respects_open"]
def respectsOpen
    {Qminus Qplus X₁ : Scheme} [IsIntegral Qminus] [IsIntegral Qplus]
    [IsIntegral X₁] (qminus : Qminus ⟶ Spec (CommRingCat.of K))
    (x₁ : X₁ ⟶ Spec (CommRingCat.of K))
    (ψ : Qminus.PartialIso Qplus) (κ₁ : Qminus ≅ X₁)
    (_κ₁_over : κ₁.hom ≫ x₁ = qminus) (U : X₁.Opens) : Prop :=
  (U : Set X₁) ⊆ κ₁.hom '' (ψ.source : Set Qminus)

end


end HodgeAtoms
