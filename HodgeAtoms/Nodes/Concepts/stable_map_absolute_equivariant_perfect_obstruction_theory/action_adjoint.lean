module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.affine_adjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_direct_image_qcoh
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.group_projection_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_sections

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_projection_affine
public noncomputable section
open CategoryTheory Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The underlying coinduced complex computes the derived direct image. -/
theorem actionCoinductionComparison
    {X U : StackInGroupoids.{u}} (p a : StackInGroupoids.Hom U X)
    (hX : IsDeligneMumford X) (hG : IsDeligneMumford U)
    (hf : IsRepresentableWith affineOverTest p)
    (D : CochainComplex (DifferentialStackModules X) ℤ)
    (hD : ∀ i, (D.X i).IsQuasicoherent)
    [D.IsStrictlyGE (-1)] [D.IsStrictlyLE 0]
    :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing U.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism p hX hG
    let ψ := inducedEtaleRingedToposMorphism a hX hG
    letI := (modulePullback_preserves_kflat_and_quasi_iso R T ψ).choose
    letI := (modulePullback_moduleDirectImage_additive p hX hG).2
    let A := modulePullback R T ψ
    let B := moduleDirectImage φ
    let C : CochainComplex (DifferentialStackModules U) ℤ := (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj D
    let J : CochainComplex (DifferentialStackModules X) ℤ := (B.mapHomologicalComplex (ComplexShape.up ℤ)).obj C
    (∀ i, (J.X i).IsQuasicoherent) ∧ J.IsStrictlyGE (-1) ∧ J.IsStrictlyLE 0 ∧
    ∀ ρ : B.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
        DerivedCategory.Q ⋙ unboundedTotalDirectImage φ,
      (∀ E : CochainComplex (DifferentialStackModules U) ℤ, E.IsKInjective →
        IsIso (ρ.app E)) → IsIso (ρ.app C) := by
  intro R T φ ψ A B C J
  have ha : A.Additive := (modulePullback_preserves_kflat_and_quasi_iso R T ψ).choose
  have hb' : B.Additive := (modulePullback_moduleDirectImage_additive p hX hG).2
  have hc : ∀ i, (C.X i).IsQuasicoherent :=
    fun i => Stack.modulePullback_isQuasicoherent a hX hG _ (hD i)
  have hb : {i : ℤ | ¬ IsZero (C.X i)}.Finite := by
    refine (Set.finite_Icc (-1 : ℤ) 0).subset ?_
    intro i hi
    by_contra h
    apply hi
    simp only [Set.mem_Icc, not_and_or, not_le] at h
    change IsZero (A.obj (D.X i))
    apply A.map_isZero
    exact h.elim (fun hi => CochainComplex.isZero_of_isStrictlyGE D (-1) i hi)
      (fun hi => CochainComplex.isZero_of_isStrictlyLE D 0 i hi)
  refine ⟨fun i => affine_moduleDirectImage_isQuasicoherent p hX hG hf _ (hc i), ?_, ?_, ?_⟩
  · exact (CochainComplex.isStrictlyGE_iff J (-1)).2 fun i hi =>
      B.map_isZero (A.map_isZero (CochainComplex.isZero_of_isStrictlyGE D (-1) i hi))
  · exact (CochainComplex.isStrictlyLE_iff J 0).2 fun i hi =>
      B.map_isZero (A.map_isZero (CochainComplex.isZero_of_isStrictlyLE D 0 i hi))
  · exact fun ρ hρ => affine_directImageCochainComparison p hX hG hf ρ hρ C hc hb

end HodgeAtoms
