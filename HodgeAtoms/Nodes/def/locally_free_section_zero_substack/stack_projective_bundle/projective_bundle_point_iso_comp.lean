module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_point_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_arrow_fiber_coherence

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The point modification of a composite of test arrows is the paste of the point
modification of the first arrow, the second point modification whiskered by the
scheme-stack map of the first arrow, the associator inverse, and transport along the
equality of the scheme-stack map of the composite with the vertical composite. -/
@[blueprint "projective_bundle_point_iso_comp"]
theorem projectiveBundlePointIso_comp {Y : StackInGroupoids.{u}}
    {x₀ x₁ x₂ : Y.toSchPseudofunctor.CoGrothendieck} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) :
    projectiveBundlePointIso (a ≫ b) =
      (projectiveBundlePointIso a ≪≫
        @Bicategory.whiskerLeftIso _ _ (schemeStack x₀.base).toSchPseudofunctor
          (schemeStack x₁.base).toSchPseudofunctor Y.toSchPseudofunctor
          (schemeStackMap a.base) _ _ (projectiveBundlePointIso b) ≪≫
        (Pseudofunctor.StrongTrans.associator (schemeStackMap a.base)
          (schemeStackMap b.base) (projectiveBundlePoint x₂)).symm ≪≫
        eqToIso (congrArg
          (fun φ : Pseudofunctor.StrongTrans (schemeStack x₀.base).toSchPseudofunctor
              (schemeStack x₂.base).toSchPseudofunctor =>
            φ.vcomp (projectiveBundlePoint x₂))
          (schemeStackMap_comp_eq a.base b.base).symm) :
        (show (schemeStack x₀.base).toSchPseudofunctor ⟶ Y.toSchPseudofunctor
            from projectiveBundlePoint x₀) ≅
          (schemeStackMap (a ≫ b).base).vcomp (projectiveBundlePoint x₂)) := by
  apply Eq.symm
  apply projectiveBundlePointIso_eq_of_component (a ≫ b)
  intro T k
  have ha := projectiveBundlePointIso_component a T k
  have hb := projectiveBundlePointIso_component b T
    (((schemeStackMap a.base).app ⟨T⟩).toFunctor.obj k)
  simp only [Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Cat.Hom₂.comp_app, Bicategory.whiskerLeftIso_hom,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
    Iso.symm_hom,
    Pseudofunctor.StrongTrans.isoMk_inv_as_app, Cat.associator_inv_app, eqToIso.hom,
    Pseudofunctor.StrongTrans.eqToHom_as_app, Cat.eqToHom_app]
  apply heq_of_eq
  have haeq := eq_of_heq ha
  have hbeq := eq_of_heq hb
  have hbeq' : ((projectiveBundlePointIso b).hom.as.app ⟨T⟩).toNatTrans.app
        (((schemeStackMap a.base).app ⟨T⟩).toFunctor.obj k) =
      (Y.toSchPseudofunctor.map (a.base.op.toLoc ≫
          (Quiver.Hom.op (pt (yoneda.obj x₀.base) k)).toLoc)).toFunctor.map b.fiber ≫
        (Y.toSchPseudofunctor.mapComp b.base.op.toLoc (a.base.op.toLoc ≫
          (Quiver.Hom.op (pt (yoneda.obj x₀.base) k)).toLoc)).inv.toNatTrans.app
          x₂.fiber := by
    rw [hbeq]
    congr!
  erw [haeq, hbeq']
  simp only [op_comp, Quiver.Hom.comp_toLoc,
    Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, Functor.map_comp]
  have hcoh := projectiveBundleArrowFiberCoherence b
    (pt (yoneda.obj x₀.base) (T := T.unop) k) a.base
  have hα : (α_ b.base.op.toLoc a.base.op.toLoc
      (Quiver.Hom.op (pt (yoneda.obj x₀.base) (T := T.unop) k)).toLoc).inv = 𝟙 _ := rfl
  simp only [op_comp, Quiver.Hom.comp_toLoc, hα] at hcoh
  simp only [Category.assoc, eqToHom_trans]
  simp only [← Category.assoc]
  apply eq_of_heq
  simp only [comp_eqToHom_heq_iff]
  simp at hcoh
  apply heq_of_eq
  apply (cancel_mono ((Y.toSchPseudofunctor.mapComp (b.base.op.toLoc ≫ a.base.op.toLoc)
    (Quiver.Hom.op (pt (yoneda.obj x₀.base) k)).toLoc).hom.toNatTrans.app
      x₂.fiber)).mp
  simp [Category.assoc, hcoh]

end HodgeAtoms.Stack
