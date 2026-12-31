module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution_helpers
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution_helpers.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cast_projector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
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


/-- On the complex of a two-term presentation the arrow of the two weight
projectors acts degreewise by the projector of the induced linearization. -/
theorem twoTermDoubleLinearization_weight_projector {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {K : DerivedCategory.{u + 1} (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
    (pres : GlobalTwoTermPresentation (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X hY K)
    (lin : EquivariantTwoTermLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K pres
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY))
    (hNeg : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor)) pres.neg)
    (hZero : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor)) pres.zero)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r))
    (t : Arrow.mk pres.differential ⟶ Arrow.mk pres.differential)
    (hl : t.left = moduleWeightProjector r Y hY pres.neg hNeg lin.linNeg χ)
    (hr : t.right = moduleWeightProjector r Y hY pres.zero hZero lin.linZero χ) :
    ∃ hQc : ∀ n : ℤ, SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor))
        (((cochainDoubleFunctor _ (-1)).obj (Arrow.mk pres.differential)).X n),
      ∀ n : ℤ, ((cochainDoubleFunctor _ (-1)).map t).f n =
        moduleWeightProjector r Y hY _ (hQc n) (twoTermDoubleLinearization hY lin n) χ := by
  let f := pres.differential
  let a := Arrow.mk f
  let D := cochainDoubleFunctor (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) (-1)
  let C := D.obj a
  have hz (n : ℤ) (hn : n ≠ -1) (hn' : n ≠ -1 + 1) : IsZero (C.X n) :=
    HomologicalComplex.isZero_double_X f (show (ComplexShape.up ℤ).Rel (-1) (-1 + 1) from rfl)
      n hn hn'
  have hQc (n : ℤ) : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor)) (C.X n) := by
    by_cases hn : n = -1
    · subst n
      rw [show C.X (-1) = pres.neg from cochainDoubleFunctor_obj_X_left (-1) a]
      exact hNeg
    by_cases hn' : n = -1 + 1
    · subst n
      rw [show C.X (-1 + 1) = pres.zero from cochainDoubleFunctor_obj_X_right (-1) a]
      exact hZero
    exact isQuasicoherent_of_zero_object (C.X n) (hz n hn hn')
  have he (n : ℤ) : (D.map t).f n = moduleWeightProjector r Y hY (C.X n) (hQc n)
      (twoTermDoubleLinearization hY lin n) χ := by
    by_cases hn : n = -1
    · subst n
      rw [twoTermDoubleLinearization_neg_one, ← moduleWeightProjector_cast r Y hY (cochainDoubleFunctor_obj_X_left (-1) a) (hQc _) hNeg lin.linNeg χ]
      exact (cochainDoubleFunctor_map_f0 (-1) t).trans (by rw [hl]; rfl)
    by_cases hn' : n = -1 + 1
    · subst n
      rw [twoTermDoubleLinearization_sub_one, ← moduleWeightProjector_cast r Y hY (cochainDoubleFunctor_obj_X_right (-1) a) (hQc _) hZero lin.linZero χ]
      exact (cochainDoubleFunctor_map_f1 (-1) t).trans (by rw [hr]; rfl)
    exact (hz n hn hn').eq_of_src _ _
  exact ⟨hQc, he⟩

end HodgeAtoms
