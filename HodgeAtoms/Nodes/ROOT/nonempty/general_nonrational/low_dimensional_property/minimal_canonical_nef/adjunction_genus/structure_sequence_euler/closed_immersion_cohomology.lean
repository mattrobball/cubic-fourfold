module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic

public section

open CategoryTheory AlgebraicGeometry

universe u

/-- The canonical cohomology comparison `Hⁱ(S, i_* G) → Hⁱ(C, G)` for a closed immersion
`i : C → S` (TauCeti's `cohomologyPushforwardIso`, on the underlying abelian sheaves) is a
bijection. The conclusion holds for every module sheaf, so in particular for coherent module
sheaves, in every degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.closed_immersion_cohomology"]
theorem HodgeAtoms.closed_immersion_cohomology
    {C S : Scheme.{u}} (i : C ⟶ S) [IsClosedImmersion i] (G : C.Modules) (q : ℕ) :
    Function.Bijective
      ((TauCeti.AlgebraicGeometry.cohomologyPushforwardIso i G q).hom :
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            ((Scheme.Modules.pushforward i).obj G) q →
          TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q) :=
  ConcreteCategory.bijective_of_isIso _
