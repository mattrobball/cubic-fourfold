module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedCotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cone_degree_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangent_pullback_to_dm_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api

/-!
# The base-changed cotangent comparison detects maps into degrees at least -1
-/

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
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
local notation "BaseChanged" p:max h:max => twoFibreProductStack p h
set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

set_option backward.isDefEq.respectTransparency false in
/-- Let a square from `i : T ⟶ T'` to `p : X ⟶ S` be given and let `t : T ⟶ X ×_S T'` be the point it
gives. A map from the derived pullback along `t` of the cotangent complex of `X ×_S T' ⟶ T'` into an
object with homology only in degrees at least `-1` is zero if its composite with the base-change
comparison `squareZeroBaseChangedCotangent` is zero. -/
@[blueprint "square_zero_base_changed_cotangent_cancel"]
theorem eq_zero_of_squareZeroBaseChangedCotangent_comp_eq_zero
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (C : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    [HasDerivedCategory.{u + 1} (ModuleSheaves (BaseChanged p h'))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]
    {K : DerivedCategory (ModuleSheaves (schemeStack T))} (hK : K.IsGE (-1))
    (a : (dmStackDerivedPullback (squareZeroBaseChangedPoint i p g h' γ).1
        (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1 (SchemeDM T)).obj
          (dmEtaleCotangentComplex (X := BaseChanged p h') (S := schemeStack T')
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h')
            (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1 (SchemeDM T')) ⟶ K)
    (ha : (squareZeroBaseChangedCotangent hX hS i p hp g h' γ A C).2 ≫ a = 0) : a = 0 := by
  let F := dmStackDerivedPullback (squareZeroBaseChangedPoint i p g h' γ).1
    (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1 (SchemeDM T)
  have hF := dmStackDerivedPullback_isTriangulated_isLE (squareZeroBaseChangedPoint i p g h' γ).1
    (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1 (SchemeDM T)
  obtain ⟨hshift, htri⟩ := hF.1
  obtain ⟨N, φ, -, hE, hM, hk⟩ := squareZeroBaseChangedCotangent_eq_map hX hS i p hp g h' γ A C
  rw [hk] at ha
  exact eq_zero_of_map_comp_eq_zero_of_homology_epi_mono F (-2) (hF.2 (-2)) φ hE hM hK a ha

end HodgeAtoms.Stack
