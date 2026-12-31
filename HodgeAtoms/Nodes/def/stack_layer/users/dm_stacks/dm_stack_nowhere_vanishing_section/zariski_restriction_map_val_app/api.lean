module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms

namespace HodgeAtoms.Stack

universe u

theorem zariskiRestriction_map_val_app
    (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (f : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    {M N : SheafOfModules.{u + 1} (structureSheaf Y)} (φ : M ⟶ N)
    (W : U.Opensᵒᵖ) (x : ((zariskiRestriction Y U f hf).obj M).val.obj W) :
    ((zariskiRestriction Y U f hf).map φ).val.app W x =
      φ.val.app (op (zariskiRestrictionObj Y U f hf W.unop)) x := by
  rfl

end HodgeAtoms.Stack