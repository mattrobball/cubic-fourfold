module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.linearization_lift
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.lift_linearization_general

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

/-- In a category, a law `a ≫ l ≫ b ≫ k ≫ v = k` for an arrow `k` holds for every arrow equal
to `k`. -/
theorem comp_law_congr {C : Type*} [Category* C] {X M M' Y : C} (a : X ⟶ M) (l : M ⟶ M')
    (b : M' ⟶ X) (v : Y ⟶ Y) {k k' : X ⟶ Y} (h : HEq k' k) (hk : a ≫ l ≫ b ≫ k ≫ v = k) :
    a ≫ l ≫ b ≫ k' ≫ v = k' := by
  cases h
  exact hk

/-- An automorphism of the pullback of a finite locally free module along a map of stacks lifts to
the big flat pullback of a bundle. A descent datum for the lift, along any map to a stack over which
the two copies of the map form a cartesian square, descends the automorphism. -/
theorem exists_descending_lift {S : Scheme.{u}} [CompactSpace S]
    {F : StackInGroupoids.{u}} (P : StackOver S) (p : StackInGroupoids.Hom P.X F)
    (hF : IsDeligneMumford F) (hP : IsDeligneMumford P.X)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack P) (M : DifferentialStackModules F)
    (hM : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)) M)
    (lin : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback p hF hP).obj M) :
    ∃ (E : StackFiniteLocallyFreeModule F)
      (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
        (stackFiniteLocallyFree_toEtale E) ≅ M)
      (c : (stackFiniteLocallyFree_pullback p E).carrier ≅
        (stackFiniteLocallyFree_pullback p E).carrier),
      IsLinearizationLift p hF hP E M ε lin c.hom ∧
      ∀ {Q : StackInGroupoids.{u}} (t : StackInGroupoids.Hom F Q)
        (D : StackFiniteLocallyFreeModule Q)
        (cell : (p ≫ t : P.X.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ p ≫ t)
        (_ : IsTwoCartesianWithCell t t p p cell)
        (e : E.carrier ≅ (stackFiniteLocallyFree_pullback t D).carrier)
        (_ : stackFiniteLocallyFree_pullbackMap p e.hom ≫
            stackModuleCellMap (W := P.X) (F := F) (Z := F) (X := Q) p t p t cell D =
          c.hom ≫ stackFiniteLocallyFree_pullbackMap p e.hom),
        ∃ εD, IsQuotientModuleLinearization t p p hF hP D M εD cell lin := by
  obtain ⟨E, ε, c, hc⟩ := exists_cartesianLift_of_finiteType P p p hF hP hft M hM lin
  refine ⟨E, ε, c, ⟨comp_law_congr _ _ _ _ ?_ hc⟩, fun t D cell cart e he =>
    quotientLinearization_of_carrierDescent t p p hF hP D E M ε lin c hc cell cart e he⟩
  have hmpr : ∀ {α β : Type _} (h : α = β) (x : β), HEq (h.mpr x) x := by
    rintro _ _ rfl x
    exact HEq.rfl
  refine HEq.trans (b := stackFiniteLocallyFree_etalePullbackComparison p hF hP E) ?_ ?_
  · with_unfolding_all exact HEq.rfl
  · exact (hmpr _ _).symm

end HodgeAtoms
