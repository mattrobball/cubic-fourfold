module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms



/-- The conormal differential of a morphism `i : F ⟶ X` of Deligne–Mumford stacks over `Y`. -/
@[blueprint "dm_conormal_differential"]
def dmConormalDifferential {F X Y : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (i : StackInGroupoids.Hom F X) (p : StackInGroupoids.Hom X Y) :
    dmConormalModule i hX hF ⟶ (dmModulePullback i hX hF).obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1 :=
  (existsUnique_isDmConormalDifferential hF hX hY i p).exists.choose


/-- The defining property of the conormal differential. -/
theorem dmConormalDifferential_spec {F X Y : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (i : StackInGroupoids.Hom F X) (p : StackInGroupoids.Hom X Y) :
    IsDmConormalDifferential hF hX hY i p (dmConormalDifferential hF hX hY i p) :=
  (existsUnique_isDmConormalDifferential hF hX hY i p).exists.choose_spec

















end HodgeAtoms
