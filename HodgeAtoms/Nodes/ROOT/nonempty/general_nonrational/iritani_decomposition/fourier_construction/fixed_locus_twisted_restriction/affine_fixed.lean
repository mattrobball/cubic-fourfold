module
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.RingTheory.Smooth.FixedPointIdeal
import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.SmoothAffineGeometricallyIntegral
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocalizationAwayPolynomial

public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- In the tame affine case every invariant test map factors through
a smooth scheme on which the finite group acts trivially. -/
theorem bigJFixed_affine_fixed {S X : Scheme.{0}} [IsAffine S] [IsAffine X]
    (π : X ⟶ S) [Smooth π] {G : Type} [Group G] (σ : G →* Aut X)
    (over : ∀ g, (σ g).asIso.hom ≫ π = π) (unit : IsUnit (Nat.card G : Γ(S, ⊤))) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ X), Smooth (i ≫ π) ∧
      (∀ g, i ≫ (σ g).asIso.hom = i) ∧
      ∀ (U : Scheme.{0}) (f : U ⟶ X), (∀ g, f ≫ (σ g).asIso.hom = f) →
        ∃ t : U ⟶ Z, t ≫ i = f := by
  let R := Γ(S, ⊤)
  let A := Γ(X, ⊤)
  let := π.appTop.hom.toAlgebra
  let := Scheme.globalSectionsMulSemiringAction σ
  have : SMulCommClass G R A := by
    constructor
    intro g r x
    have he := congrArg (fun t : X ⟶ S => t.appTop r) (over g⁻¹)
    have h : (σ g⁻¹).asIso.hom.appTop (π.appTop r) = π.appTop r := by
      simpa only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply] using he
    rw [Algebra.smul_def,Algebra.smul_def]
    rw [Scheme.globalSectionsMulSemiringAction_smul_def,
      Scheme.globalSectionsMulSemiringAction_smul_def]
    change (σ g⁻¹).asIso.hom.appTop (π.appTop r * x) =
      π.appTop r * (σ g⁻¹).asIso.hom.appTop x
    rw [map_mul,h]
  let I := TauCeti.MulSemiringAction.fixedPointIdeal G A
  let B := A ⧸ I
  let q : A ⟶ CommRingCat.of B := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let i := Spec.map q ≫ X.isoSpec.inv
  have : Algebra.Smooth R A := Stacks.AlgebraicGeometry.algebraSmooth_appTop π
  have : Algebra.Smooth R B :=
    TauCeti.MulSemiringAction.smooth_quotient_fixedPointIdeal (Γ := G) (A := A) unit
  refine ⟨Spec (.of B),i,?_,?_,?_⟩
  · unfold i
    rw [Category.assoc,← Scheme.isoSpec_inv_naturality,← Category.assoc,← Spec.map_comp]
    have : Smooth (Spec.map (π.appTop ≫ q)) :=
      Stacks.AlgebraicGeometry.smooth_Spec_map_algebraMap R B
    infer_instance
  · intro g
    have eq : (σ g).asIso.hom.appTop ≫ q = q := by
      ext x
      apply Ideal.Quotient.eq.mpr
      have h := (TauCeti.MulSemiringAction.fixedPointIdeal_le_iff (Γ := G) (A := A)).mp
        (le_refl I) g⁻¹ x
      rw [Scheme.globalSectionsMulSemiringAction_smul_def,inv_inv] at h
      exact h
    unfold i
    rw [Category.assoc,← Scheme.isoSpec_inv_naturality,← Category.assoc,← Spec.map_comp,eq]
  · intro U f hf
    have ker : I ≤ RingHom.ker f.appTop.hom := by
      apply TauCeti.MulSemiringAction.fixedPointIdeal_le_iff.mpr
      intro g x
      rw [RingHom.mem_ker,map_sub,sub_eq_zero]
      rw [Scheme.globalSectionsMulSemiringAction_smul_def]
      have h := congrArg (fun t : U ⟶ X => t.appTop x) (hf g⁻¹)
      simpa only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply] using h
    let j := CommRingCat.ofHom (Ideal.Quotient.lift I f.appTop.hom ker)
    have hq : q ≫ j = f.appTop := by ext; rfl
    refine ⟨U.toSpecΓ ≫ Spec.map j,?_⟩
    unfold i
    rw [Category.assoc,← Category.assoc (Spec.map j),← Spec.map_comp,hq,
      ← Category.assoc,← Scheme.toSpecΓ_naturality,Category.assoc,Scheme.toSpecΓ_isoSpec_inv,
      Category.comp_id]
end HodgeAtoms
