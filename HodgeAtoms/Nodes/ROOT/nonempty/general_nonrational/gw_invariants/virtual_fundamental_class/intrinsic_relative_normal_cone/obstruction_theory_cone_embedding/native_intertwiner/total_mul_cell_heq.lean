module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback.api

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (forget map ι)

namespace HodgeAtoms.Stack

/-- The cell of native multiplication data is the inclusion of the component of the native
multiplication comparison at the pair of its scalar and its inner point. -/
theorem ScalarMultiplicationAt.cell_heq_component {C : Type 1} [Category.{0} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{1}} {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
    {L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P}
    {c : (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
      (scalarProdSnd R X) (totalStackProj P)).CoGrothendieck}
    {r : R.obj (op c.base)} (N : ScalarMultiplicationAt L c r) :
    HEq N.cell ((ι (totalStack P) c.base).map
      (((nativeScalarMul L).hom.as.app ⟨op c.base⟩).toNatTrans.app
        ⟨(Discrete.mk r, c.fiber.snd.base), c.fiber, Iso.refl _⟩)) :=
  N.cell_eq.trans (heq_of_eq (congrArg (ι (totalStack P) c.base).map
    (nativeScalarMul_hom_app L ⟨op c.base⟩
      ⟨(Discrete.mk r, c.fiber.snd.base), c.fiber, Iso.refl _⟩).symm))

/-- The included components of the native multiplication comparison at equal inner points agree. -/
theorem heq_nativeScalarMul_component {C : Type 1} [Category.{0} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{1}} {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
    (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P) {b : C} (r : R.obj (op b))
    {a a' : (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
      (scalarProdSnd R X) (totalStackProj P)).obj ⟨op b⟩} (h : a = a') :
    HEq ((ι (totalStack P) b).map (((nativeScalarMul L).hom.as.app ⟨op b⟩).toNatTrans.app
        ⟨(Discrete.mk r, a.snd.base), a, Iso.refl _⟩))
      ((ι (totalStack P) b).map (((nativeScalarMul L).hom.as.app ⟨op b⟩).toNatTrans.app
        ⟨(Discrete.mk r, a'.snd.base), a', Iso.refl _⟩)) := by
  subst h
  exact HEq.rfl

end HodgeAtoms.Stack
