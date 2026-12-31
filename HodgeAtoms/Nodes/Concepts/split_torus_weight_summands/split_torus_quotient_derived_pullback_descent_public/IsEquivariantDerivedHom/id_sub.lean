module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso

public section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

/-- The complement `𝟙 - f` of an equivariant endomorphism `f` is equivariant. -/
theorem isEquivariantDerivedHom_id_sub {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    {hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase)}
    {K : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (desc : EquivariantActionGroupoidDescent S G hX action K hProd
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _))
    (f : K ⟶ K) (hf : IsEquivariantDerivedHom hX action desc desc f) :
    IsEquivariantDerivedHom hX action desc desc (𝟙 K - f) := by
  have hp := dmStackDerivedPullback_additive
    (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd
  have ha := dmStackDerivedPullback_additive action.smul hX hProd
  rw [isEquivariantDerivedHom_iff] at hf ⊢
  rw [CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_sub,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Preadditive.sub_comp,
    Preadditive.comp_sub, hf, Category.id_comp, Category.comp_id]

end HodgeAtoms
