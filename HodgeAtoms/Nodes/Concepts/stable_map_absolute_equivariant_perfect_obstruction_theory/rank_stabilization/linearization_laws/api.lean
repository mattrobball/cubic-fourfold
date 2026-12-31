module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option warn.classDefReducibility false

unseal dmModulePullback in
/-- `dmModulePullback` is monoidal. -/
noncomputable def dmModulePullback_monoidal
    {Y Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y Z)
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) :
    (dmModulePullback g hZ hY).Monoidal :=
  Sheaf.modulePullbackMonoidal
    (structureSheafCommRing Z.toSchPseudofunctor)
    (structureSheafCommRing Y.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hZ hY)

unseal dmModulePullback in
/-- The canonical identity comparison `dmModulePullbackId` is monoidal. -/
theorem dmModulePullbackId_isMonoidal
    {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z) :
    letI := dmModulePullback_monoidal (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ
    NatTrans.IsMonoidal (dmModulePullbackId hZ).hom :=
  (dmModulePullbackId_exists hZ).choose_spec.1

unseal dmModulePullback in
/-- The canonical composition comparison `dmModulePullbackComp` is monoidal. -/
theorem dmModulePullbackComp_isMonoidal
    {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W) :
    letI := dmModulePullback_monoidal g hW hZ
    letI := dmModulePullback_monoidal f hZ hY
    letI := dmModulePullback_monoidal (Pseudofunctor.StrongTrans.vcomp f g) hW hY
    NatTrans.IsMonoidal (dmModulePullbackComp f g hY hZ hW).hom :=
  (dmModulePullbackComp_exists f g hY hZ hW).choose_spec.1

/-- `dmModulePullbackCongr` respects the monoidal unit map `ε`. -/
theorem dmModulePullbackCongr_ε
    {Y Z : StackInGroupoids.{u}} {g g' : StackInGroupoids.Hom Y Z}
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) (h : g = g') :
    letI := dmModulePullback_monoidal g hZ hY
    letI := dmModulePullback_monoidal g' hZ hY
    Functor.LaxMonoidal.ε (dmModulePullback g hZ hY) ≫
      (dmModulePullbackCongr hZ hY h).hom.app (𝟙_ _) =
      Functor.LaxMonoidal.ε (dmModulePullback g' hZ hY) := by
  subst h
  rw [dmModulePullbackCongr_def, eqToIso_refl]
  simp

end HodgeAtoms
