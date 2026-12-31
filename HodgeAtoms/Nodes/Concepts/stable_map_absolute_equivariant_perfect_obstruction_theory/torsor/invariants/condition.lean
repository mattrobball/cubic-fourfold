module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api

public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.fork

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {F : C ⥤ D} {G : D ⥤ C} {T : C ⥤ E} {H : E ⥤ C}
  (A : F ⊣ G) (B : T ⊣ H) {L U : D ⥤ E}
  (α : T ≅ F ⋙ L) (θ : F ⋙ L ≅ F ⋙ U) {M : D} (e : L.obj M ≅ U.obj M)

/-- The adjoint equalizer evaluation is invertible after the given functor. -/
def InvariantEvalIso [HasEqualizers C] {J : Type*} [Category* J] (S : D ⥤ J) : Prop :=
      let x := B.homEquiv _ _ (α.hom.app (G.obj M) ≫ L.map (A.counit.app M) ≫ e.hom)
      let y := B.homEquiv _ _ (α.hom.app (G.obj M) ≫ θ.hom.app (G.obj M) ≫ U.map (A.counit.app M))
      IsIso (S.map ((A.homEquiv (equalizer x y) M).symm (equalizer.ι x y)))
end

end HodgeAtoms
