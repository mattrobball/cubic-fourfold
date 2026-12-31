module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.MorphismDescent

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The change of base of a split extension, retaining both the splitting
and the augmentation, is again a split extension. -/
theorem markedLift_split_pushout {R A : CommRingCat.{u}} (f : R ⟶ A) (N : ModuleCat.{u} R) :
    letI {B : CommRingCat.{u}} (P : ModuleCat.{u} B) : Module (MulOpposite B) P :=
      Module.compHom P (RingEquiv.toOpposite B).symm.toRingHom
    letI {B : CommRingCat.{u}} (P : ModuleCat.{u} B) : IsCentralScalar B P := ⟨fun _ _ => rfl⟩
    ∃ (P : ModuleCat.{u} A) (g : CommRingCat.of (TrivSqZeroExt R N) ⟶
        CommRingCat.of (TrivSqZeroExt A P)),
      IsPushout f (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N))
        (CommRingCat.ofHom (TrivSqZeroExt.inlHom A P)) g ∧
      g ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom A A P).toRingHom =
        CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom ≫ f := by
  let : Algebra R A := f.hom.toAlgebra
  let : Module (MulOpposite R) N := Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  let good (P : ModuleCat.{u} A) [Module (MulOpposite A) P] [IsCentralScalar A P] :=
    ∃ g : CommRingCat.of (TrivSqZeroExt R N) ⟶ CommRingCat.of (TrivSqZeroExt A P),
      IsPushout f (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N))
        (CommRingCat.ofHom (TrivSqZeroExt.inlHom A P)) g ∧
      g ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom A A P).toRingHom =
        CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom ≫ f
  have transfer (P : ModuleCat.{u} A) [I : Module (MulOpposite A) P]
      [h : IsCentralScalar A P] (H : good P) :
      letI : Module (MulOpposite A) P := Module.compHom P (RingEquiv.toOpposite A).symm.toRingHom
      letI : IsCentralScalar A P := ⟨fun _ _ => rfl⟩
      good P := by
    have hi : I = Module.compHom P (RingEquiv.toOpposite A).symm.toRingHom := by
      apply Module.ext
      funext a m
      exact op_smul_eq_smul (MulOpposite.unop a) m
    subst I
    exact H
  let P := ModuleCat.of A (A ⊗[R] N)
  refine ⟨P, ?_⟩
  let I : Module (MulOpposite A) P := inferInstanceAs (Module (MulOpposite A) (A ⊗[R] N))
  have : IsCentralScalar A P := inferInstanceAs (IsCentralScalar A (A ⊗[R] N))
  apply transfer P
  let g := Stacks.AlgebraicGeometry.SectionsEqualizer.trivSqZeroExtBaseChange R A N
  refine ⟨CommRingCat.ofHom g,
    Stacks.AlgebraicGeometry.SectionsEqualizer.trivSqZeroExtBaseChange_isPushout R A N, ?_⟩
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change (g x).fst = f x.fst
  rw [show g x = _ from
    Stacks.AlgebraicGeometry.SectionsEqualizer.trivSqZeroExtBaseChange_apply R A N x]
  rfl

end HodgeAtoms.Stack
