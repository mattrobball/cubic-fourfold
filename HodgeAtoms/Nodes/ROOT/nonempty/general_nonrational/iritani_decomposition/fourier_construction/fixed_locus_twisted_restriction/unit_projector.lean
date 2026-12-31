module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_triangle
public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1

/-- Projecting after the identity pullback and its left unitor gives
the original projector on the restricted complex. -/
theorem Stack.bigJFixed_unit_projector {M W : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hW : IsDeligneMumford W)
    (τ : StackInGroupoids.Hom W M) (A : DerivedCategory.{u + 1} (DifferentialStackModules M))
    {B : DerivedCategory.{u + 1} (DifferentialStackModules W)}
    (P : Retract B ((dmStackDerivedPullback τ hM hW).obj A)) :
    let J := dmStackDerivedPullback (Pseudofunctor.StrongTrans.id W.toSchPseudofunctor) hW hW
    let e := dmEtaleDerivedTriangleComparison τ (Pseudofunctor.StrongTrans.id W.toSchPseudofunctor)
      τ (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) τ) hW hM hW
    let R := (P.map J).trans (e.app A).retract
    R.r ≫ R.i = P.r ≫ P.i := by
  intro J e R
  change (e.inv.app A ≫ J.map P.r) ≫ J.map P.i ≫ e.hom.app A = P.r ≫ P.i
  rw [Category.assoc,← Category.assoc (J.map _),← Functor.map_comp]
  apply (cancel_mono (e.inv.app A)).mp
  erw [Category.assoc,Category.assoc,e.hom_inv_id_app,Category.comp_id]
  unfold e
  rw [bigJFixed_unit_triangle]
  exact ((dmDerivedPullbackIdentityIso W hW).inv.naturality (P.r ≫ P.i)).symm

end HodgeAtoms
