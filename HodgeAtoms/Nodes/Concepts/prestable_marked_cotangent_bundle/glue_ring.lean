module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.Algebra.Category.Ring.Adjunctions

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Gluing elements of affine rings reduces to gluing maps to the affine line. -/
theorem markedLift_glue_ring (R : CommRingCat.{u}) (ι : Type u)
    (A : ι → CommRingCat.{u}) (f : ∀ i, R ⟶ A i)
    (glue : ∀ (Z : CommRingCat.{u}) (s : ∀ i, Spec (A i) ⟶ Spec Z),
      (∀ i j (B : CommRingCat.{u}) (p : A i ⟶ B) (q : A j ⟶ B),
        f i ≫ p = f j ≫ q → Spec.map p ≫ s i = Spec.map q ≫ s j) →
      ∃! t : Spec R ⟶ Spec Z, ∀ i, Spec.map (f i) ≫ t = s i)
    (x : ∀ i, A i) (hx : ∀ i j (B : CommRingCat.{u}) (p : A i ⟶ B) (q : A j ⟶ B),
        f i ≫ p = f j ≫ q → p (x i) = q (x j)) :
    ∃! t : R, ∀ i, f i t = x i := by
  let I := PUnit.{u+1}
  let Z := CommRingCat.free.obj I
  let e (B : CommRingCat.{u}) : (Spec B ⟶ Spec Z) ≃ B :=
    Spec.homEquiv.trans ((CommRingCat.adj.homEquiv I B).trans
      { toFun := fun a => a PUnit.unit
        invFun := fun b => TypeCat.ofHom (fun _ => b)
        left_inv := by intro a; ext i; cases i; rfl
        right_inv := fun _ => rfl })
  have nat {B C : CommRingCat.{u}} (p : B ⟶ C) (t : Spec B ⟶ Spec Z) :
      e C (Spec.map p ≫ t) = p (e B t) := by
    obtain ⟨b, rfl⟩ := Spec.map_surjective t
    rw [← Spec.map_comp]
    change (CommRingCat.adj.homEquiv I C (Spec.preimage (Spec.map (b ≫ p)))) PUnit.unit =
      p ((CommRingCat.adj.homEquiv I B (Spec.preimage (Spec.map b))) PUnit.unit)
    rw [Spec.preimage_map, Spec.preimage_map, Adjunction.homEquiv_naturality_right]
    rfl
  obtain ⟨t, ht, hu⟩ := glue Z (fun i => (e (A i)).symm (x i)) (by
    intro i j B p q h
    apply (e B).injective
    rw [nat, nat, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx i j B p q h])
  refine ⟨e R t, fun i => ?_, fun y hy => ?_⟩
  · rw [← nat, ht, Equiv.apply_symm_apply]
  · have h : (e R).symm y = t := by
      apply hu
      intro i
      apply (e (A i)).injective
      rw [nat, Equiv.apply_symm_apply, hy, Equiv.apply_symm_apply]
    exact (e R).symm_apply_eq.mp h

end HodgeAtoms.Stack
