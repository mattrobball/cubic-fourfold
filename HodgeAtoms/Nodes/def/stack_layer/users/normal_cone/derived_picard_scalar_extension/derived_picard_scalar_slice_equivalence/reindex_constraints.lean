module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindex
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_mapTwo_app

/-!
# Constraints of a reindexed diagram on objects

The unit and composition isomorphisms of a diagram reindexed along a functor are those of the
diagram, up to the identification of the images of identities and composites.
-/

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u' v'

variable {B B' : Type*} [Category* B] [Category* B'] (k : B' ⥤ B)
  (F : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'})

theorem reindex_mapId_hom_app (b : B') (z : F.obj ⟨k.obj b⟩) :
    ((k.toPseudofunctor.comp F).mapId ⟨b⟩).hom.toNatTrans.app z =
      eqToHom (congrArg (fun m : k.obj b ⟶ k.obj b => (F.map m.toLoc).toFunctor.obj z)
        (k.map_id b)) ≫ (F.mapId ⟨k.obj b⟩).hom.toNatTrans.app z :=
  congrArg (· ≫ (F.mapId ⟨k.obj b⟩).hom.toNatTrans.app z)
    (grothendieckPrecomp_mapTwo_app_eq_eqToHom F
      (eqToHom (congrArg Quiver.Hom.toLoc (k.map_id b))) z)

theorem reindex_mapComp_hom_app {a b c : B'} (f : a ⟶ b) (g : b ⟶ c) (z : F.obj ⟨k.obj a⟩) :
    ((k.toPseudofunctor.comp F).mapComp f.toLoc g.toLoc).hom.toNatTrans.app z =
      eqToHom (congrArg (fun m : k.obj a ⟶ k.obj c => (F.map m.toLoc).toFunctor.obj z)
        (k.map_comp f g)) ≫
      (F.mapComp (k.map f).toLoc (k.map g).toLoc).hom.toNatTrans.app z :=
  congrArg (· ≫ (F.mapComp (k.map f).toLoc (k.map g).toLoc).hom.toNatTrans.app z)
    (grothendieckPrecomp_mapTwo_app_eq_eqToHom F
      (eqToHom (congrArg Quiver.Hom.toLoc (k.map_comp f g))) z)

theorem reindex_mapComp_inv_app {a b c : B'} (f : a ⟶ b) (g : b ⟶ c) (z : F.obj ⟨k.obj a⟩) :
    ((k.toPseudofunctor.comp F).mapComp f.toLoc g.toLoc).inv.toNatTrans.app z =
      (F.mapComp (k.map f).toLoc (k.map g).toLoc).inv.toNatTrans.app z ≫
        eqToHom (congrArg (fun m : k.obj a ⟶ k.obj c => (F.map m.toLoc).toFunctor.obj z)
          (k.map_comp f g).symm) :=
  congrArg ((F.mapComp (k.map f).toLoc (k.map g).toLoc).inv.toNatTrans.app z ≫ ·)
    (grothendieckPrecomp_mapTwo_app_eq_eqToHom F
      (eqToHom (congrArg Quiver.Hom.toLoc (k.map_comp f g).symm)) z)

end HodgeAtoms.Stack
