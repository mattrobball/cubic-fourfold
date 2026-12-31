module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.resolved_translation
public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1

/-- Pulling back a section along the identity on the base uses the
identity pullback comparison even when expressed by a pasted triangle. -/
theorem bigJFixed_unit_triangle {M W : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hW : IsDeligneMumford W)
    (τ : StackInGroupoids.Hom W M) (A : DerivedCategory.{u + 1} (DifferentialStackModules M)) :
    (dmEtaleDerivedTriangleComparison τ (Pseudofunctor.StrongTrans.id W.toSchPseudofunctor)
        τ (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) τ) hW hM hW).inv.app A =
      (dmDerivedPullbackIdentityIso W hW).inv.app ((dmStackDerivedPullback τ hM hW).obj A) := by
  obtain ⟨-, -, -, -, -, -, -, hc⟩ := dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
  rw [dmEtaleDerivedTriangleComparison_eq, hc, dmEtaleDerivedPullbackLeftUnit hM hW τ]
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Functor.rightUnitor_inv_app, Category.assoc,
    Category.id_comp]
  erw [Iso.inv_hom_id_app, Category.comp_id]
end HodgeAtoms
