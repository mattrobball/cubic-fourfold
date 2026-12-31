module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_quotient_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# Finite type (v1 global atlas) of an algebraic space quotient over a qcqs base

Compact, quasi-separated base corollary of `chartDescent_etaleQuotientFiniteType`: upgrades
`IsQuasiCompactHom Q.hom.hom ∧ HoldsViaSome @LocallyOfFiniteType Q.hom.hom` to
`dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace Q)` via
`algebraic_space_agreement_finite_type`. This is the form used by `coarseChart_descent`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Over a quasi-compact, quasi-separated scheme `S`, an algebraic space `Q` over `S` admitting a
locally finite-type étale atlas `q : U ⟶ Q` and a geometric-point-surjective morphism `π' : X ⟶ Q`
from a finite-type stack `X` over `S` is of finite type over `S` in the v1 global-atlas sense. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.chart_descent.etale_quotient_finite_type.compact_base"]
theorem chartDescent_etaleQuotientFiniteType_of_compactSpace {S : Scheme.{u}}
    [CompactSpace S] [QuasiSeparatedSpace S]
    (X : StackOver S)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (U : Over S) [LocallyOfFiniteType U.hom]
    (Q : Over (AlgSpace.ofScheme.obj S))
    (q : (Over.post AlgSpace.ofScheme).obj U ⟶ Q)
    (hqAtlas : EtaleAtlas q.left.hom)
    (π' : StackOver.Hom X (StackOver.ofAlgSpace Q))
    (hSurj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (m : Q.left.obj.obj (op (Spec (.of K)))),
      ∃ (x : StackInGroupoids.Hom (schemeStack (Spec (.of K))) X.X),
        pt Q.left.obj ((π'.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj
          ((x.app ⟨op (Spec (.of K))⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ Spec (.of K))) from
              ULift.up (Discrete.mk (𝟙 (Spec (.of K))))))) = m) :
    dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace Q) :=
  (algebraic_space_agreement_finite_type Q inferInstance inferInstance).mpr
    (chartDescent_etaleQuotientFiniteType X hFT U Q q hqAtlas π' hSurj)

end HodgeAtoms.Stack
