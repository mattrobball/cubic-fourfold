module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import Mathlib.AlgebraicGeometry.Birational.Composition
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth

/-!
# Birational cobordism data

This structure records the actual action, its two represented no-limit open
loci, chosen geometric quotients, and the supplied compatible isomorphism of
their actual overlap images.  The invariant functions, quotient predicates,
and induced partial isomorphism are the constructions from `HodgeAtoms.quotients`.
The two optional predicates and the marked-open predicate are separate child
definitions below.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

section
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))


end


section
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))


@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quasi_elementary"]
def quasiElementary
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] : Prop := by
  let (_, _, _, _, _, _, _, _, _, _, precedes) :=
    (OrbitLimits.construction v normal).val
  letI := ClosedPointAction.action v
  exact ∀ F₁ F₂ : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
    ¬ precedes F₁ F₂

/-- `quasiElementary` holds exactly when the fixed-component relation
`precedes` of the orbit-limit construction has no related pair. -/
theorem quasiElementary_iff_no_precedes
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] :
    quasiElementary v normal ↔
      (let (_, _, _, _, _, _, _, _, _, _, precedes) :=
        (OrbitLimits.construction v normal).val
       letI := ClosedPointAction.action v
       ∀ F₁ F₂ : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
         ¬ precedes F₁ F₂) :=
  Iff.rfl

end


section


end


end HodgeAtoms
