module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_target_smooth
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.power_smooth

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The degree-`n` source augmentation of a relative Čech diagram for a smooth atlas is
representable smooth. -/
@[blueprint "relative_cech_source_augmentation_representable_smooth"]
theorem relativeCechSourceAugmentation_representable_smooth
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (n : SemiSimplexCategoryᵒᵖ) :
    IsRepresentableWith (HoldsViaSome @Smooth)
      (relativeCechSourceAugmentation hS f hf a n) := by
  -- The augmentation is models.inv precomposed with the first projection of the
  -- 2-fibre product of `f ≫ diag` against the power of the atlas map. The power
  -- is representable smooth (relativeCechPowerHom_smooth applied to a.isSmooth),
  -- and the first projection inherits smoothness by base change (the generalised
  -- twoFiberProductFst_isRepresentableWith_gen, for arbitrary pseudofunctors).
  have hpow : IsRepresentableWith (HoldsViaSome @Smooth)
      (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map) :=
    relativeCechPowerHom_smooth a.map a.isSmooth
  have hfst : IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
        (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)) :=
    twoFiberProductFst_isRepresentableWith_gen _ _ hf.1 hpow.1 hpow
  let ech := (relativeCechAlgebraicSpaceModels hS f hf a n).1.2
  have h := IsRepresentableWith.comp_equivalence (Bicategory.Equivalence.symm ech) hfst
  have h' : IsRepresentableWith (HoldsViaSome @Smooth)
      (ech.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
        (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)) := h
  exact h'

end HodgeAtoms.Stack
