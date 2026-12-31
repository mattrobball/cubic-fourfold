module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- `HasFlatPullbackLength f V Z m` holds iff `Z` is an inverse-image component of `V`
along `f` and there is a locally Noetherian scheme with an étale surjective atlas of
the inverse image and a generic point of an irreducible component of that scheme
lying over the generic point of `Z` at which the generic component length cycle of
that scheme has value `m`. -/
theorem HasFlatPullbackLength_iff {B : Scheme.{u}} {X Y : StackOver B}
    (f : StackOver.Hom X Y) (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (m : ℚ) :
    HasFlatPullbackLength f V Z m ↔
      IsInverseImageComponent f V Z ∧
        ∃ (A : Scheme.{u}) (hA : IsLocallyNoetherian A)
          (p : (schemeStack A).toSchPseudofunctor.StrongTrans
            (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left)),
          IsRepresentableWith (HoldsViaSome @Etale) p ∧
          IsRepresentableWith (HoldsViaSome @Surjective) p ∧
          ∃ (a : A), a ∈ genericPoints A ∧
            IsSubstackGenericPointImage X.X Z.W
              (dmFiniteTypeProperStacks.pointOfScheme X.X A
                (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
                  (V.W.inclusionOver Y).left)) a) ∧
            m = ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) a : ℚ) := by
  constructor
  · intro h
    exact h
  · intro h
    exact h

end HodgeAtoms.Stack
