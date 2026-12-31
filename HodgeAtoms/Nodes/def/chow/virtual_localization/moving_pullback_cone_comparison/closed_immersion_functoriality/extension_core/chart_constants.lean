module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.ChartMap

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Evaluation of a constant polynomial at a marked field point agrees with
evaluation of the original ambient function along the marked centre. -/
theorem coneSpecialization_chartConstants {Z P : Scheme.{0}} [IsAffine Z]
    (j : Z ⟶ P) (J : Ideal Γ(P, ⊤))
    (e : (Γ(P, ⊤) ⧸ J) ≃+* Γ(Z, ⊤)) (he : ∀ x, e (Ideal.Quotient.mk J x) = j.appTop x)
    {σ K : Type} [Field K] (a : Spec (.of K) ⟶ Spec (.of (MvPolynomial σ (Γ(P, ⊤) ⧸ J))))
    (y : Spec (.of K) ⟶ P)
    (hy : y = a ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫
      (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Z.isoSpec.inv) ≫ j) :
    ∀ x, (Spec.preimage a).hom (MvPolynomial.C (Ideal.Quotient.mk J x)) =
      (Scheme.ΓSpecIso (.of K)).hom (y.appTop x) := by
  intro x
  have hh : Z.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Z, ⊤)).inv := by
    have : IsIso Z.isoSpec.hom.appTop := by
      change IsIso Z.toSpecΓ.appTop
      rw [Scheme.toSpecΓ_appTop]
      infer_instance
    rw [← cancel_mono Z.isoSpec.hom.appTop, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
    change Scheme.Hom.appTop (𝟙 Z) = _ ≫ Z.toSpecΓ.appTop
    rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
    rfl
  have ha := Stacks.Hilbert.Chart.SpecMap_appTop_apply (Spec.preimage a)
    (MvPolynomial.C (Ideal.Quotient.mk J x))
  rw [Spec.map_preimage] at ha
  rw [hy, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    Scheme.Hom.comp_appTop, hh]
  simp only [Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  change _ = (Scheme.ΓSpecIso (.of K)).hom (a.appTop ((Scheme.ΓSpecIso _).inv
    (MvPolynomial.C (e.symm (j.appTop x)))))
  rw [← he, e.symm_apply_apply, ha]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id _).symm

end HodgeAtoms.Stack
