module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_cech_target_data_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_cech_target_data_equiv
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The Čech augmentation of every level of a smooth atlas is representable smooth. -/
@[blueprint "relative_dm_cotangent_presentation_cech_target_smooth"]
theorem relativeDmCotangentPresentation_cechTarget_smooth
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (a : SmoothAtlas S.toSchPseudofunctor) (n : SemiSimplexCategoryᵒᵖ) :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
        (stackIdentity_isRepresentable S) a n) := by
  obtain ⟨e, he⟩ := relativeCechTargetData_equiv a.map n
  have hp := relativeCechTargetData_smooth hS a n
  have hfst : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (𝟙 S.toSchPseudofunctor ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1))
          S.toSchPseudofunctor)
        (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)) := by
    have h := IsRepresentableWith.comp_equivalence e hp
    have h' : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
        (e.hom ≫ (indexedRelativeTwoFibreProductData n.unop.len
          (Equiv.refl (Fin (n.unop.len + 1))) S.toSchPseudofunctor
          (fun _ => a.U) (fun _ => a.map)).2.1) := h
    exact isRepresentableWith_of_iso he.some h'
  let ech := (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) a n).1.2
  have h := IsRepresentableWith.comp_equivalence (Bicategory.Equivalence.symm ech) hfst
  have h' : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (ech.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (𝟙 S.toSchPseudofunctor ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1))
          S.toSchPseudofunctor)
        (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)) := h
  exact h'

end HodgeAtoms.Stack
