module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution_helpers.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.moduleWeightSubsheafMap_comp
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_projector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.double_projector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.arrow_splitting
import HodgeAtoms.Nodes.Concepts.presentation_square_cochain_compat_double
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

/-- A compatible two-term presentation represents each weight summand
by its restricted two-term differential. -/
theorem twoTerm_weight_splitting {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    ∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
        (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY) (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
          (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY) (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase)))
        (pres : GlobalTwoTermPresentation (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X hY K)
        (lin : EquivariantTwoTermLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hY (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K pres (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY))
        (_hSq : EquivariantTwoTermLinearization.PresentationSquare S (splitTorusOver S (ULift.{u} (Fin r))).X hY lin (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X) desc)
        (hNegQc : (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor))) pres.neg)
        (hZeroQc : (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor))) pres.zero)
        (χ : TauCeti.SplitTorus.characterGroup (Fin r))
        (Kχ : DerivedCategory.{u + 1} (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
        (incl : Kχ ⟶ K) (retract : K ⟶ Kχ),
        incl ≫ retract = 𝟙 Kχ →
        retract ≫ incl = derivedWeightProjector r Y hY K desc χ →
        Nonempty (DerivedCategory.Q.obj
          (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
            (moduleWeightSubsheafMap r Y hY hNegQc hZeroQc lin.linNeg lin.linZero
              pres.differential χ) (by decide)) ≅ Kχ) := by
  intro K desc pres lin hSq hNeg hZero χ Kχ incl retract hi hr
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let f := pres.differential
  let a := Arrow.mk f
  let D := cochainDoubleFunctor (DifferentialStackModules YOver.X) (-1)
  let C := D.obj a
  let p := moduleWeightProjector r Y hY pres.neg hNeg lin.linNeg χ
  let q := moduleWeightProjector r Y hY pres.zero hZero lin.linZero χ
  have hp : p ≫ p = p := (splitTorus_moduleWeightProjectors r Y hY).1 _ hNeg lin.linNeg χ
  have hq : q ≫ q = q := (splitTorus_moduleWeightProjectors r Y hY).1 _ hZero lin.linZero χ
  have w : p ≫ f = f ≫ q :=
    ((splitTorus_moduleWeightProjectors r Y hY).2.2.1 hNeg hZero lin.linNeg lin.linZero f
      lin.lin_differential χ).symm
  let t : a ⟶ a := Arrow.homMk p q w
  obtain ⟨hQc, he⟩ := twoTermDoubleLinearization_weight_projector r Y hY pres lin hNeg hZero χ t rfl rfl
  have hs := (presentationSquare_iff_cochainPresentationCompatSquare_double hY lin
    (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X) desc).mp hSq
  have hc := cochain_derivedWeightProjector_eq r Y hY K desc C
    (twoTermDoubleLinearization hY lin) (twoTermDoubleLinearization_diff_eq hY lin)
    pres.iso hs hQc χ (D.map t) he
  refine arrow_image_splitting f p q hp hq w _
    (moduleWeightSubsheafMap_comp_ι r Y hY hNeg hZero lin.linNeg lin.linZero f
      lin.lin_differential χ) (D ⋙ DerivedCategory.Q) pres.iso incl retract hi ?_
  rw [hr]
  exact hc

end HodgeAtoms
