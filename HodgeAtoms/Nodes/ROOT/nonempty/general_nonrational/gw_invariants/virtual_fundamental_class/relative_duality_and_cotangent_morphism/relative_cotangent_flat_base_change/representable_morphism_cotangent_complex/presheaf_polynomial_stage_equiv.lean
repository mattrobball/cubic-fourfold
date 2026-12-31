module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_resolution

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack.PresheafPolynomial

universe u v w

variable {C : Type v} [Category.{w} C] {A B : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- Evaluation at one object identifies the presheaf polynomial stages with the
polynomial stages of the evaluated algebra. -/
@[blueprint "presheaf_polynomial_stage_equiv"]
def stageEquiv (φ : A ⟶ B) (V : Cᵒᵖ) :
    (n : ℕ) →
      (match n with
      | 0 => ((resolution A).obj (Under.mk φ)).right
      | k + 1 => ((resolution A).obj (Under.mk φ)).left.obj (op (SimplexCategory.mk k))).right.obj V ≃+*
      TauCeti.PolynomialResolution.stage (A.obj V)
        (@CommAlgCat.of (A.obj V) _ (B.obj V) _ (φ.app V).hom.toAlgebra) n := by
  intro n
  induction n with
  | zero => exact RingEquiv.refl _
  | succ n e =>
      cases n <;> exact (MvPolynomial.renameEquiv (A.obj V) e.toEquiv).toRingEquiv

end HodgeAtoms.Stack.PresheafPolynomial
