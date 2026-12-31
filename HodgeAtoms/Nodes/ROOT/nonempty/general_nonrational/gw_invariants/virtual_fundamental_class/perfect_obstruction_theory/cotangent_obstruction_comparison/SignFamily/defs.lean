module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

universe u

local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Negation as an additive equivalence on an additive commutative group, selected by a Bool. -/
def boolNegEquiv (G : Type*) [AddCommGroup G] (b : Bool) : G ≃+ G where
  toFun := fun x => if b then -x else x
  invFun := fun x => if b then -x else x
  left_inv := by intro x; cases b <;> simp
  right_inv := by intro x; cases b <;> simp
  map_add' := by
    intro x y
    cases b
    · simp
    · simpa [add_comm] using neg_add x y

/-- Postcompose a family of obstruction-group equivalentences with a degreewise sign. -/
def DmObstructionGroupEquivalences.sign
    {S : Scheme.{u}} {moduli : StackOver S} {U Y' : StackInGroupoids.{u}}
    {π : StackInGroupoids.Hom U moduli.X} {F : StackInGroupoids.Hom U Y'}
    {hM : IsDeligneMumford moduli.X} {hU : IsDeligneMumford U} {hY : IsDeligneMumford Y'}
    {E : Der[moduli.X]} {A : DifferentialStackModules Y'}
    (e : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU hY E A)
    (neg : ℤ → Bool) :
    DmObstructionGroupEquivalences (moduli := moduli) π F hM hU hY E A where
  equivAt := fun T _hT g J _hJ i =>
    (e.equivAt T g J _hJ i).trans (boolNegEquiv _ (neg i))

end HodgeAtoms.Stack
