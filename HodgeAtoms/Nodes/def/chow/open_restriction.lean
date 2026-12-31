module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.ratequiv_restrict

/-!
# Restriction of Chow groups to an open subscheme

For a field `k` and an open immersion `j : U ⟶ X` of schemes locally of finite type over `k`, the
restriction of `n`-cycles along `j` (Tau Ceti's `Chow.cyclesRestrict`) preserves rational
equivalence (`HodgeAtoms.Chow.cyclesRestrict_mem_ratEquiv`, Stacks 02S1 for an open immersion), so
it descends to the restriction `CH_n(X) →+ CH_n(U)` of Chow groups
([Stacks, Section 42.19](https://stacks.math.columbia.edu/tag/02RX)).

Adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/FlatPullback/OpenImmersionRationalEquivalence.lean
(after `Stacks.Chow.chowGroupOpensRestrictOfIsOpenImmersion`), Apache-2.0. Modified: built on
Tau Ceti's Chow carrier.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow.ChowGroup

variable (k : Type u) [Field k] {X U : Scheme.{u}}
  [X.Over (Spec (.of k))] [U.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))]
  [IsLocallyNoetherian X] [IsLocallyNoetherian U]

/-- The restriction `CH_n(X) →+ CH_n(U)` of Chow groups along an open immersion `j : U ⟶ X` over a
field `k`: the map induced on classes by restriction of cycles `α ↦ α ∘ j`. -/
@[blueprint "def.chow.open_restriction"]
noncomputable def restrict (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (.of k))] {n : ℤ} :
    ChowGroup X n →+ ChowGroup U n :=
  ChowGroup.lift (cycleClass.comp (cyclesRestrict k j)) fun _ hα ↦
    cycleClass_eq_zero_iff.mpr (cyclesRestrict_mem_ratEquiv k j hα)

end HodgeAtoms.Chow.ChowGroup
