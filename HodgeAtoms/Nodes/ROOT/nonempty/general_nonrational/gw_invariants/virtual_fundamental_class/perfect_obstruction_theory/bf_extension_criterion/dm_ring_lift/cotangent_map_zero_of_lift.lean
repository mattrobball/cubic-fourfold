module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftReduction_existsUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.section_of_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.descent_zero_of_section

/-!
# If a square has a lift, the cotangent map of its base change is zero
-/

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor
set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))
set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

set_option backward.isDefEq.respectTransparency false in
/-- Let a square from `i : T ⟶ T'` to `p : X ⟶ S` have a lift, and let `t : T ⟶ X ×_S T'` be the point
it gives. Then the cotangent map of the square from `t` to the projection `X ×_S T' ⟶ T'` over the
identity of `T'` is zero. -/
@[blueprint "square_zero_cotangent_map_zero_of_lift"]
theorem dmSquareZeroCotangentMap_eq_zero_of_squareZeroLift
    {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h') (hY : IsDeligneMumford (twoFibreProductStack p h'))
    (C : RelativeDmCotangentPresentation (X := twoFibreProductStack p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (ModuleSheaves (twoFibreProductStack p h'))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]
    (hL : Nonempty (squareZeroLiftCategory i p (TestPoint g T) (TestPoint h' T')
      (squareZeroFibreComparison i p g h' γ))) :
    dmSquareZeroCotangentMap (X := twoFibreProductStack p h') (S := schemeStack T')
      hY (SchemeDM T') i (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h')
      (squareZeroBaseChangedPoint i p g h' γ).1 (Pseudofunctor.StrongTrans.id (Rep T'))
      ((squareZeroBaseChangedPoint i p g h' γ).2.2 ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap i)).symm) C B = 0 := by
  obtain ⟨y, ⟨a⟩, ⟨b⟩⟩ := exists_section_of_squareZeroLift i p g h' γ hL
  have h0 := relativeDmCotangentDescent_val_eq_zero_of_section (Y := twoFibreProductStack p h') hY i
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h') (squareZeroBaseChangedPoint i p g h' γ).1
    ((squareZeroBaseChangedPoint i p g h' γ).2.2 ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap i)).symm) y a b C B
  rw [dmSquareZeroCotangentMap_def]
  refine (congrArg (fun z => _ ≫ z ≫ _) h0).trans ?_
  rw [zero_comp, comp_zero]

end HodgeAtoms.Stack
