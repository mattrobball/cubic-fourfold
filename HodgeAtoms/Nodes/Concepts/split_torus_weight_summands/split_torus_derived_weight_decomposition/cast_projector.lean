module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution_helpers
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution_helpers.api
public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- The projector of a transported linearization is the conjugate projector. -/
theorem moduleWeightProjector_cast {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {N M : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X}
    (e : N = M)
    (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor)) N)
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor)) M)
    (lin : DmStackModuleLinearization S
      (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      M)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    eqToHom e ≫ moduleWeightProjector r Y hY M hM lin χ ≫ eqToHom e.symm =
      moduleWeightProjector r Y hY N hN
        (dmStackModuleLinearizationCast hY _ _ e.symm lin) χ := by
  subst N
  rw [moduleWeightProjector_def r Y hY M hM lin χ,
    moduleWeightProjector_def r Y hY M hN _ χ]
  rw [dmStackModuleLinearizationCast_lin_hom]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

end HodgeAtoms
