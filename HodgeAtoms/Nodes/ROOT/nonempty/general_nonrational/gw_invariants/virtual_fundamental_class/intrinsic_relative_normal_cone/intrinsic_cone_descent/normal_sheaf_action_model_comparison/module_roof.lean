module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.linear_flat_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_quotient_derived_comparison_main
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.quotient_linear_scalar_compatibility.api

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.module_truncation_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence

public noncomputable section


open CategoryTheory Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

/-- A module square whose additive pushforwards are equivalences gives a
scalar-compatible equivalence with the specified underlying pushforward. -/
theorem normalModulePushforward
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (SheafOfModules.{w} (ringCatSheaf O))} (m : d ⟶ e) :
    let W := SheafOfModules.toSheaf (ringCatSheaf O)
    (∀ g : (PicardStackDiagram.ofArrow J (W.mapArrow.obj d)).Hom
        (PicardStackDiagram.ofArrow J (W.mapArrow.obj e))
        (quotientPicardRestriction J _) (quotientPicardRestriction J _),
      IsAdditiveQuotientPushforward J (W.mapArrow.map m) g →
      PicardStackDiagram.IsEquivalence g) →
      let Ld := (moduleQuotient_linearPicard O d.hom).choose
      let Le := (moduleQuotient_linearPicard O e.hom).choose
      ∃ F : PicardStackMorphism
          (abelianQuotientStack J (W.obj d.left) (W.obj d.right) (W.map d.hom))
          (abelianQuotientStack J (W.obj e.left) (W.obj e.right) (W.map e.hom))
          (fun c => Ld.monoidal c.as.unop) (fun c => Le.monoidal c.as.unop)
          (fun c => Ld.symmetric c.as.unop) (fun c => Le.symmetric c.as.unop)
          (fun f => Ld.restrictionMonoidal f) (fun f => Le.restrictionMonoidal f),
        (∀ U : C, (F.toStrongTrans.app ⟨op U⟩).toFunctor.IsEquivalence) ∧
        Nonempty (PicardStackScalarCompatibility Ld Le F) ∧
        ∃ g : (PicardStackDiagram.ofArrow J (W.mapArrow.obj d)).Hom
            (PicardStackDiagram.ofArrow J (W.mapArrow.obj e))
            (quotientPicardRestriction J _) (quotientPicardRestriction J _),
          IsAdditiveQuotientPushforward J (W.mapArrow.map m) g ∧
          F.toStrongTrans = g.toStrongTrans := by
  intro W h
  have compat (d : Arrow (SheafOfModules.{w} (ringCatSheaf O))) : QuotientLinearScalarCompatibility O d.hom
      (moduleQuotient_linearPicard O d.hom).choose := by
    rw [(moduleQuotient_linearPicard O d.hom).choose_spec.1]
    exact quotientPicardLinear_compatibility O _
  obtain ⟨F, hcompat, g, hg, he⟩ := exists_scalarCompatible_pushforward_of_moduleArrowHom O
    m _ _ (compat d) (compat e)
  have hgEq := h g hg
  refine ⟨F, fun U => ?_, hcompat, g, hg, he⟩
  rw [he]
  exact hgEq.app_isEquivalence ⟨op U⟩

end HodgeAtoms.Stack
