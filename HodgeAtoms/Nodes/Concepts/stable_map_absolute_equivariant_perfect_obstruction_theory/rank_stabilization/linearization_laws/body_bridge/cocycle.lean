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

/-- The left side of the cocycle equation for arbitrary stack morphisms. This is an `abbrev` so
that its formula is transparent for rewriting downstream. -/
abbrev LinearizationCocycleLeft {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (m r : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X) (c₁ : m ≫ₛ q = r ≫ₛ q)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M) :
    (dmModulePullback (m ≫ₛ a) hX hT).obj M ⟶ (dmModulePullback (r ≫ₛ q) hX hT).obj M :=
  (dmModulePullbackComp m a hT hD hX).inv.app M ≫
    (dmModulePullback m hD hT).map lin.inv ≫
    (dmModulePullbackComp m q hT hD hX).hom.app M ≫
    (dmModulePullbackCongr hX hT c₁).hom.app M

/-- The first factor of the right side of the cocycle equation for arbitrary stack morphisms.
This is an `abbrev` so that its formula is transparent for rewriting downstream. -/
abbrev LinearizationCocycleToBq {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (m b : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X) (c₂ : m ≫ₛ a = b ≫ₛ a)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M) :
    (dmModulePullback (m ≫ₛ a) hX hT).obj M ⟶ (dmModulePullback (b ≫ₛ q) hX hT).obj M :=
  (dmModulePullbackCongr hX hT c₂).hom.app M ≫
    (dmModulePullbackComp b a hT hD hX).inv.app M ≫
    (dmModulePullback b hD hT).map lin.inv ≫
    (dmModulePullbackComp b q hT hD hX).hom.app M

/-- The last factor of the right side of the cocycle equation for arbitrary stack morphisms.
This is an `abbrev` so that its formula is transparent for rewriting downstream. -/
abbrev LinearizationCocycleFromRa {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (r : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M) :
    (dmModulePullback (r ≫ₛ a) hX hT).obj M ⟶ (dmModulePullback (r ≫ₛ q) hX hT).obj M :=
  (dmModulePullbackComp r a hT hD hX).inv.app M ≫
    (dmModulePullback r hD hT).map lin.inv ≫
    (dmModulePullbackComp r q hT hD hX).hom.app M

/-- The cocycle equation written for arbitrary stack morphisms. -/
def LinearizationCocycleBody {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (m b r : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M) : Prop :=
  LinearizationCocycleLeft hX hD hT m r a q c₁ lin =
    LinearizationCocycleToBq hX hD hT m b a q c₂ lin ≫
      (dmModulePullbackCongr hX hT c₃).hom.app M ≫
      LinearizationCocycleFromRa hX hD hT r a q lin

/-- Unfolding formula for `LinearizationCocycleLeft`. -/
theorem LinearizationCocycleLeft_eq {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (m r : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X) (c₁ : m ≫ₛ q = r ≫ₛ q)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M) :
    LinearizationCocycleLeft hX hD hT m r a q c₁ lin =
      (dmModulePullbackComp m a hT hD hX).inv.app M ≫
        (dmModulePullback m hD hT).map lin.inv ≫
        (dmModulePullbackComp m q hT hD hX).hom.app M ≫
        (dmModulePullbackCongr hX hT c₁).hom.app M :=
  rfl

/-- Unfolding formula for `LinearizationCocycleToBq`. -/
theorem LinearizationCocycleToBq_eq {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (m b : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X) (c₂ : m ≫ₛ a = b ≫ₛ a)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M) :
    LinearizationCocycleToBq hX hD hT m b a q c₂ lin =
      (dmModulePullbackCongr hX hT c₂).hom.app M ≫
        (dmModulePullbackComp b a hT hD hX).inv.app M ≫
        (dmModulePullback b hD hT).map lin.inv ≫
        (dmModulePullbackComp b q hT hD hX).hom.app M :=
  rfl

/-- Unfolding formula for `LinearizationCocycleFromRa`. -/
theorem LinearizationCocycleFromRa_eq {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (r : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M) :
    LinearizationCocycleFromRa hX hD hT r a q lin =
      (dmModulePullbackComp r a hT hD hX).inv.app M ≫
        (dmModulePullback r hD hT).map lin.inv ≫
        (dmModulePullbackComp r q hT hD hX).hom.app M :=
  rfl

/-- Unfolding characterization of `LinearizationCocycleBody`. -/
theorem LinearizationCocycleBody_iff {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (m b r : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M) :
    LinearizationCocycleBody hX hD hT m b r a q c₁ c₂ c₃ lin ↔
      (LinearizationCocycleLeft hX hD hT m r a q c₁ lin =
        LinearizationCocycleToBq hX hD hT m b a q c₂ lin ≫
          (dmModulePullbackCongr hX hT c₃).hom.app M ≫
          LinearizationCocycleFromRa hX hD hT r a q lin) :=
  Iff.rfl

end HodgeAtoms
