module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

universe u

local notation "Modules" X => DifferentialStackModules X

/-- The second projection of a thickening lift witness evaluates a point of the lifted curve at
its base morphism to the thickened test scheme. -/
theorem liftWitness_snd_eq_pi'
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (TY : Modules (schemeStack Y))
    {t : SquareZeroLiftingTest p b}
    {model : StableMapCurveModel y p q F t.T t.g}
    (w : StableMapLiftWitness y p q b F hM hU TY t model)
    (V : Scheme.{u}) (x : w.X'.obj.obj (op V)) :
    let q₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t.h'
    let wx := (w.r'.app ⟨op V⟩).toFunctor.obj (ULift.up (Discrete.mk x))
    wx.snd.down.as = w.π'.hom.app (op V) x := by
  intro q₂ wx
  let e := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.eπ' ⟨op V⟩)).app
    (ULift.up (Discrete.mk x))
  have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj t.T') e.hom
  change (Pseudofunctor.ofPresheaf.objEquiv (op V))
      (((w.r'.vcomp q₂).app ⟨op V⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
    (Pseudofunctor.ofPresheaf.objEquiv (op V))
      (((algebraicSpaceStackMap w.π').app ⟨op V⟩).toFunctor.obj
        (ULift.up (Discrete.mk x)))
  exact h

end HodgeAtoms.Stack
