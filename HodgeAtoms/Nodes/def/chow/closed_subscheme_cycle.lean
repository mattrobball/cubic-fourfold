module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle

/-!
# The cycle `[Z]_n` of a closed subscheme (Stacks 02QU)

For a closed immersion `i : Z ⟶ X` into a locally Noetherian scheme and an integer `n`, the
`n`-cycle `[Z]_n = Σ m_{Z,ξ} [closure {i ξ}]` on `X`, the sum over the generic points `ξ` of the
irreducible components of `Z` of dimension `n`, with `m_{Z,ξ}` the length of the local ring
`𝒪_{Z,ξ}`. It is the pushforward along `i` (TauCeti `Chow.cyclesPushforward`) of the dimension-`n`
part of the generic-component length cycle of `Z`.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/RationalEquivalenceDefs.lean, Apache-2.0. Modified: restated
on TauCeti's Chow carrier.
-/

@[expose] public section

open AlgebraicGeometry Order CategoryTheory TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- **Stacks 02QU.** The `n`-cycle `[Z]_n` of a closed subscheme `i : Z ⟶ X` of a locally
Noetherian scheme: the pushforward along `i` of the part, at points of dimension `n`, of the
generic-component length cycle of `Z`. Its coefficient at `i ξ`, for `ξ` the generic point of an
irreducible component of `Z` of dimension `n`, is the length of `𝒪_{Z,ξ}`; all other coefficients
vanish. -/
@[blueprint "def.chow.closed_subscheme_cycle", stacks 02QU]
noncomputable def closedSubschemeCycle {X Z : Scheme.{u}} [IsLocallyNoetherian X] (i : Z ⟶ X)
    [IsClosedImmersion i] (n : ℤ) : cyclesOfDimension X n :=
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  open Classical in
  cyclesPushforward i
    ⟨{ toFun := fun z ↦
          if z ∈ pointsOfDimension Z n then
            SchemeFundamentalCyclePreparation.genericComponentLengthCycle Z z else 0
       supportWithinDomain' := Set.subset_univ _
       supportLocallyFiniteWithinDomain' := fun z _ ↦ by
        obtain ⟨t, ht, hfin⟩ :=
          (SchemeFundamentalCyclePreparation.genericComponentLengthCycle Z).supportLocallyFiniteWithinDomain
            z trivial
        refine ⟨t, ht, hfin.subset ?_⟩
        rintro x ⟨hxt, hx⟩
        refine ⟨hxt, fun h ↦ hx ?_⟩
        simp [h] },
      by
        classical
        rw [mem_cyclesOfDimension_iff]
        intro z hz
        by_contra h
        exact hz (ite_eq_right_iff.mpr fun h' ↦ absurd h' h)⟩

end HodgeAtoms.Chow
