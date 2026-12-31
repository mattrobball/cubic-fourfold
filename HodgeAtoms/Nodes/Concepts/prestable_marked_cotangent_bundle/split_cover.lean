module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.MorphismDescent
import StacksFrontier.AlgebraicGeometry.Modules.FreeSectionsBaseChange

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The split first-order thickening of an affine base, base changed along a
jointly surjective family of étale affine covers, is again split and the
resulting affine covers remain jointly surjective. -/
theorem markedLift_split_cover
    (R : CommRingCat.{u}) (N : ModuleCat.{u} R) (ι : Type u)
    (A : ι → CommRingCat.{u}) (f : ∀ i, R ⟶ A i)
    (het : ∀ i, Etale (Spec.map (f i)))
    (hcover : ∀ x : Spec R, ∃ i, ∃ y : Spec (A i), Spec.map (f i) y = x) :
    letI {B : CommRingCat.{u}} (P : ModuleCat.{u} B) : Module (MulOpposite B) P :=
      Module.compHom P (RingEquiv.toOpposite B).symm.toRingHom
    letI {B : CommRingCat.{u}} (P : ModuleCat.{u} B) : IsCentralScalar B P := ⟨fun _ _ => rfl⟩
    ∃ (P : ∀ i, ModuleCat.{u} (A i))
      (g : ∀ i, TrivSqZeroExt R N →+* TrivSqZeroExt (A i) (P i)),
      (∀ i, IsPushout (f i) (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N))
        (CommRingCat.ofHom (TrivSqZeroExt.inlHom (A i) (P i)))
        (CommRingCat.ofHom (g i))) ∧
      (∀ i v, (g i (TrivSqZeroExt.inr v)).fst = 0) ∧
      (∀ i, Etale (Spec.map (CommRingCat.ofHom (g i)))) ∧
      (∀ x, ∃ i, ∃ y, Spec.map (CommRingCat.ofHom (g i)) y = x) := by
  let alg (i : ι) : Algebra R (A i) := (f i).hom.toAlgebra
  let rightModule {B : CommRingCat.{u}} (P : ModuleCat.{u} B) : Module (MulOpposite B) P :=
    Module.compHom P (RingEquiv.toOpposite B).symm.toRingHom
  let centralScalar {B : CommRingCat.{u}} (P : ModuleCat.{u} B) : IsCentralScalar B P :=
    ⟨fun _ _ => rfl⟩
  let good (i : ι) (P : ModuleCat.{u} (A i)) [Module (MulOpposite (A i)) P]
      [IsCentralScalar (A i) P] : Prop :=
    ∃ g : TrivSqZeroExt R N →+* TrivSqZeroExt (A i) P,
      IsPushout (f i) (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N))
        (CommRingCat.ofHom (TrivSqZeroExt.inlHom (A i) P))
        (CommRingCat.ofHom g) ∧
      (∀ v, (g (TrivSqZeroExt.inr v)).fst = 0) ∧
      Etale (Spec.map (CommRingCat.ofHom g))
  have transfer (i : ι) (P : ModuleCat.{u} (A i)) [I : Module (MulOpposite (A i)) P]
      [h : IsCentralScalar (A i) P] (H : good i P) :
      letI : Module (MulOpposite (A i)) P :=
        Module.compHom P (RingEquiv.toOpposite (A i)).symm.toRingHom
      letI : IsCentralScalar (A i) P := ⟨fun _ _ => rfl⟩
      good i P := by
    have hi : I = Module.compHom P (RingEquiv.toOpposite (A i)).symm.toRingHom := by
      apply Module.ext
      funext a m
      exact op_smul_eq_smul (MulOpposite.unop a) m
    subst I
    exact H
  let P : ∀ i, ModuleCat.{u} (A i) := fun i => ModuleCat.of (A i) (A i ⊗[R] N)
  have hgood (i : ι) : good i (P i) := by
    let I : Module (MulOpposite (A i)) (P i) :=
      inferInstanceAs (Module (MulOpposite (A i)) (A i ⊗[R] N))
    have h : IsCentralScalar (A i) (P i) :=
      inferInstanceAs (IsCentralScalar (A i) (A i ⊗[R] N))
    apply transfer i (P i) (I := I) (h := h)
    let g := Stacks.AlgebraicGeometry.SectionsEqualizer.trivSqZeroExtBaseChange R (A i) N
    have hmap : CommRingCat.ofHom (algebraMap R (A i)) = f i := by
      rw [RingHom.algebraMap_toAlgebra (f i).hom, CommRingCat.ofHom_hom]
    have hpush :=
      Stacks.AlgebraicGeometry.SectionsEqualizer.trivSqZeroExtBaseChange_isPushout R (A i) N
    have hpush' : IsPushout (f i) (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N))
        (CommRingCat.ofHom (TrivSqZeroExt.inlHom (A i) (P i)))
        (CommRingCat.ofHom g) := by
      simpa only [P, g, hmap] using hpush
    refine ⟨g, hpush', ?_, ?_⟩
    · intro v
      have h := Stacks.AlgebraicGeometry.SectionsEqualizer.trivSqZeroExtBaseChange_apply
        (R := R) (S := A i) (M := N) (TrivSqZeroExt.inr v)
      change (Stacks.AlgebraicGeometry.SectionsEqualizer.trivSqZeroExtBaseChange R (A i) N
        (TrivSqZeroExt.inr v)).fst = 0
      rw [h]
      simp
    · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (AlgebraicGeometry.isPullback_SpecMap_of_isPushout (f i)
          (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N))
          (CommRingCat.ofHom (TrivSqZeroExt.inlHom (A i) (P i)))
          (CommRingCat.ofHom g) hpush')
        (het i)
  choose g hg using hgood
  refine ⟨P, g, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hg i).1
  · intro i v
    exact (hg i).2.1 v
  · intro i
    exact (hg i).2.2
  · intro x
    let z := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N)) x
    obtain ⟨i, w, hw⟩ := hcover z
    have hpb := AlgebraicGeometry.isPullback_SpecMap_of_isPushout (f i)
      (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N))
      (CommRingCat.ofHom (TrivSqZeroExt.inlHom (A i) (P i)))
      (CommRingCat.ofHom (g i))
      (hg i).1
    obtain ⟨y, _, hy⟩ := Stacks.AlgebraicGeometry.IsPullback.exists_preimage hpb w x hw
    exact ⟨i, y, hy⟩

end HodgeAtoms.Stack
