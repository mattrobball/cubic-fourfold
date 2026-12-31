module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.linearization_lift
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.lift_linearization_general
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.descending_lift

/-! # A linearization lifts to the big flat site, and its lift descends it

The stacks are variables, so that no quotient is unfolded when the two forms of the comparison map
are compared. -/


public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Suppose that every lift of an automorphism `lin` of a pulled back module to the big flat pullback of
a bundle comes from a bundle on `Q` along `t`. Then the module descends along `t` to a bundle on `Q`,
carrying the cell of the square to `lin`. -/
theorem exists_quotientLinearization_of_lifts {S : Scheme.{u}} [CompactSpace S]
    {F Q : StackInGroupoids.{u}} (P : StackOver S) (p : StackInGroupoids.Hom P.X F)
    (t : StackInGroupoids.Hom F Q) (hF : IsDeligneMumford F) (hP : IsDeligneMumford P.X)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack P) (M : DifferentialStackModules F)
    (hM : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)) M)
    (lin : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback p hF hP).obj M)
    (cell : (p ≫ t : P.X.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ p ≫ t)
    (cart : IsTwoCartesianWithCell t t p p cell)
    (descends : ∀ (E : StackFiniteLocallyFreeModule F)
      (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
        (stackFiniteLocallyFree_toEtale E) ≅ M)
      (c : (stackFiniteLocallyFree_pullback p E).carrier ⟶
        (stackFiniteLocallyFree_pullback p E).carrier)
      (_ : IsLinearizationLift p hF hP E M ε lin c),
      ∃ (B : StackFiniteLocallyFreeModule Q)
        (e : E.carrier ≅ (stackFiniteLocallyFree_pullback t B).carrier),
        stackFiniteLocallyFree_pullbackMap p e.hom ≫
            stackModuleCellMap (W := P.X) (F := F) (Z := F) (X := Q) p t p t cell B =
          c ≫ stackFiniteLocallyFree_pullbackMap p e.hom) :
    ∃ (B : StackFiniteLocallyFreeModule Q)
      (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t B)) ≅ M),
      IsQuotientModuleLinearization t p p hF hP B M ε cell lin := by
  obtain ⟨E, ε, c, hl, hdesc⟩ := exists_descending_lift P p hF hP hft M hM lin
  obtain ⟨B, e, he⟩ := descends E ε c.hom hl
  obtain ⟨εB, hB⟩ := hdesc t B cell cart e he
  exact ⟨B, εB, hB⟩

end HodgeAtoms
