module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `dmSquareZeroCotangentMap`. -/
theorem dmSquareZeroCotangentMap_def
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (ModuleSheaves X)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))] :
    dmSquareZeroCotangentMap hX hS i p g h' γ A B =
      (dmStackDerivedPullback g hX (SchemeDM T)).map (dmCotangentPresentationIso hX hS p A).hom ≫
      (RelativeDmCotangentDescent (X := X) (S := S)
        (X' := schemeStack T) (S' := schemeStack T') hX (SchemeDM T) hS.isAlgebraicStack
        (SchemeDM T').isAlgebraicStack p (schemeStackMap i) g h' γ A B).val ≫
      (schemeCotangentPresentationIso i B).inv := by
  rfl

variable {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
variable {T T' : Scheme.{u}} (i : T ⟶ T')
  (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
  (g : Rep T ⟶ X.toSchPseudofunctor) (h h' : Rep T' ⟶ S.toSchPseudofunctor)
variable (γ : g ≫ p ≅ schemeStackMap i ≫ h) (γ' : g ≫ p ≅ schemeStackMap i ≫ h')
variable (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
  (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
    (schemeStackMap i))
variable [HasDerivedCategory.{u + 1} (ModuleSheaves X)]
  [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]

set_option backward.isDefEq.respectTransparency false in
/-- Changing the bottom arrow of the square by an isomorphic arrow, compatibly
with the invertible cell, does not change `dmSquareZeroCotangentMap`. -/
theorem dmSquareZeroCotangentMap_congr_bottom {β : h ≅ h'}
    (hcompat : γ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
      (schemeStackMap i) β = γ') :
    dmSquareZeroCotangentMap hX hS i p g h γ A B =
      dmSquareZeroCotangentMap hX hS i p g h' γ' A B := by
  have hv := relativeDmCotangentDescent_val_congr_bottom
    (X := X) (S := S) (X' := schemeStack T) (S' := schemeStack T')
    (f := p) (f' := schemeStackMap i) (g := g) (h := h) (e := γ)
    (A := A) (A' := B) (hX := hX) (hX' := SchemeDM T)
    (hS := hS.isAlgebraicStack) (hS' := (SchemeDM T').isAlgebraicStack)
    (h' := h') (e' := γ') (β := β) hcompat
  rw [dmSquareZeroCotangentMap_def hX hS i p g h γ A B,
    dmSquareZeroCotangentMap_def hX hS i p g h' γ' A B]
  exact congrArg (fun v => (dmStackDerivedPullback g hX (SchemeDM T)).map
      (dmCotangentPresentationIso hX hS p A).hom ≫ v ≫
        (schemeCotangentPresentationIso i B).inv) hv

end HodgeAtoms.Stack
