module

public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api

/-!
# The unit law from a pullback that is the identity
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

private theorem id_heq_of_eq {C : Type*} [Category* C] {A B : C} (e : A = B) :
    HEq (𝟙 A) (𝟙 B) := by
  cases e
  rfl

/-- The map of composite pullbacks induced by a map that pulls back to the identity is the
identity. -/
private theorem dmModulePullbackHom_eq_id {T D X : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom T D) (hT : IsDeligneMumford T) (hD : IsDeligneMumford D)
    (hX : IsDeligneMumford X) (q : StackInGroupoids.Hom D X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (f : (dmModulePullback q hX hD).obj M ⟶ (dmModulePullback q hX hD).obj M)
    (h : (dmModulePullback k hD hT).map f = 𝟙 _) :
    dmModulePullbackHom k hT hD hX f = 𝟙 _ := by
  rw [dmModulePullbackHom_def, h]
  exact (congrArg ((dmModulePullbackComp k q hT hD hX).inv.app M ≫ ·) (Category.id_comp _)).trans
    (Iso.inv_hom_id_app _ _)

/-- The unit law for a linearization of a module for an action map equal to the projection, when
the corresponding automorphism of the pullback along the projection becomes the identity along the
unit section. -/
theorem twoTermUnitLaw_of_map_eq_id {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M)
    {q : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X}
    (hs : q = action.smul)
    (hq : q = groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
    (θ : (dmModulePullback q hX hProd).obj M ≅ (dmModulePullback q hX hProd).obj M)
    (hlin : HEq lin.hom θ.hom)
    (h : (dmModulePullback action.unitMap hProd hX).map θ.hom = 𝟙 _) :
    twoTermUnitLaw S G hX action hProd lin := by
  have e : action.unitMap ≫ₛ q = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor :=
    (congrArg (fun k => action.unitMap ≫ₛ k) hq).trans action.unitMap_snd
  exact twoTermUnitLaw_of_pullbackHom_heq_id hX action hProd lin
    ((dmModulePullbackHom_heq rfl hX hProd hX hq.symm hs.symm hlin).trans
      ((heq_of_eq (dmModulePullbackHom_eq_id action.unitMap hX hProd hX q θ.hom h)).trans
        (id_heq_of_eq (congrArg (fun k => (dmModulePullback k hX hX).obj M) e))))

end HodgeAtoms
