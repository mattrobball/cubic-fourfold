module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_cap_generator_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- First Chern operations on rational cycles depend only on the isomorphism class of the
invertible sheaf. -/
@[blueprint "first_chern_operation_iso_dms"]
theorem firstChernOperationDMStacks_iso
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (M N : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.X.toSchPseudofunctor) M]
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.X.toSchPseudofunctor) N]
    (e : M ≅ N) (m : ℤ) :
    firstChernOperationDMStacks Y hY M m = firstChernOperationDMStacks Y hY N m := by
  unfold firstChernOperationDMStacks
  congr 1
  funext w
  exact firstChernCapGenerator_iso Y hY M N e w.1 m

end HodgeAtoms.Stack
