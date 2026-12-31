module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow
import all HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Modules on a stack. -/
local notation "Mod(" X ")" =>
  SheafOfModules.{1} (structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X)))
local notation "Inv(" X "," L ")" => TauCeti.SheafOfModules.IsInvertible
  (R := structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X))) L
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- The class of a rational cycle class on a scheme is given by the comparison of cycle classes on a scheme and on
its stack. -/
theorem schemeRationalChow_eq (X : Over S₀) [LocallyOfFiniteType X.hom] (k : ℤ) :
    schemeRationalChow X k = (
  letI : X.left.Over S₀ := ⟨X.hom⟩
  letI : LocallyOfFiniteType (X.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType X.hom)
  haveI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  (LinearEquiv.baseChange ℤ ℚ _ _
    ((exists_addEquiv_chowGroup_schemeStack ℂ X.left k).choose.trans
      (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv X.hom k)).toIntLinearEquiv).symm) := by rfl

end HodgeAtoms.Stack
