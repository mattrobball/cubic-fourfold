module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

set_option backward.isDefEq.respectTransparency false

/-- The unit-law equation written for arbitrary stack morphisms `w : X ⟶ D` and `p, q : D ⟶ X`. -/
def LinearizationUnitBody {D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (w : StackInGroupoids.Hom X D) (p q : StackInGroupoids.Hom D X)
    (e₁ : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w ≫ₛ p)
    (e₂ : w ≫ₛ q = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback p hX hD).obj M ≅ (dmModulePullback q hX hD).obj M) : Prop :=
  (dmModulePullbackId hX).inv.app M ≫
      (dmModulePullbackCongr hX hX e₁).hom.app M ≫
      (dmModulePullbackComp w p hX hD hX).inv.app M ≫
      (dmModulePullback w hD hX).map lin.hom ≫
      (dmModulePullbackComp w q hX hD hX).hom.app M ≫
      (dmModulePullbackCongr hX hX e₂).hom.app M ≫
      (dmModulePullbackId hX).hom.app M
    = 𝟙 M

/-- Unfolding characterization of `LinearizationUnitBody`. -/
theorem LinearizationUnitBody_iff {D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (w : StackInGroupoids.Hom X D) (p q : StackInGroupoids.Hom D X)
    (e₁ : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w ≫ₛ p)
    (e₂ : w ≫ₛ q = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback p hX hD).obj M ≅ (dmModulePullback q hX hD).obj M) :
    LinearizationUnitBody hX hD w p q e₁ e₂ lin ↔
      ((dmModulePullbackId hX).inv.app M ≫
        (dmModulePullbackCongr hX hX e₁).hom.app M ≫
        (dmModulePullbackComp w p hX hD hX).inv.app M ≫
        (dmModulePullback w hD hX).map lin.hom ≫
        (dmModulePullbackComp w q hX hD hX).hom.app M ≫
        (dmModulePullbackCongr hX hX e₂).hom.app M ≫
        (dmModulePullbackId hX).hom.app M = 𝟙 M) :=
  Iff.rfl

end HodgeAtoms
