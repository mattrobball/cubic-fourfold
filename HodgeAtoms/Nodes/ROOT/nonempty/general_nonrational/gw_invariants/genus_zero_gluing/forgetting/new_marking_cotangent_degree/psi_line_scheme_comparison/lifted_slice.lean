module

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import StacksFrontier.CategoryTheory.Limits.FilteredColimitCatGroupoid
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition

public noncomputable section

open CategoryTheory Opposite Bicategory AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Slice extension commutes with lifting the morphism universe, by an equivalence
which intertwines the two given inclusions. -/
theorem liftedSliceInclusion_equivalence {S : Scheme.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hg : ∀ U : Scheme.{0}ᵒᵖ, IsGroupoid ((sliceExtension F).obj ⟨U⟩))
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1, 0, 0, 1} F i)
    (j : F.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension F).comp catULift.{1}))
    (e : ∀ T, j.app T ≅ (liftStrongTrans.{1} i).app T)
    (he : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (F.comp catULift.{1}).map f ◁ (e b).hom ≫ ((liftStrongTrans.{1} i).naturality f).hom =
        (j.naturality f).hom ≫ (e a).hom ▷ ((Over.forget S).op.toPseudofunctor.comp
          ((sliceExtension F).comp catULift.{1})).map f)
    {k : F.comp catULift.{1} ⟶ (Over.forget S).op.toPseudofunctor.comp
      (sliceExtension (F.comp catULift.{1}))}
    (hk : IsSliceInclusion.{1, 0, 1, 1} (F.comp catULift.{1}) k) :
    ∃ c : sliceExtension (F.comp catULift.{1}) ⟶ (sliceExtension F).comp catULift.{1},
      Nonempty (k ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft c ≅ j) ∧
        ∀ T : Scheme.{0}, (c.app ⟨op T⟩).toFunctor.IsEquivalence := by
  let M₀ := F
  let M := M₀.comp catULift.{1}
  let abs := (Over.forget S).op.toPseudofunctor
  have hM_st_grp : ∀ U : Scheme.{0}ᵒᵖ,
      IsGroupoid (((sliceExtension M₀).comp catULift.{1}).obj ⟨U⟩) := fun U => by
    let down : ULiftHom.{1} ((sliceExtension M₀).obj ⟨U⟩) ⥤
        (sliceExtension M₀).obj ⟨U⟩ := ULiftHom.down
    have hh : down.IsEquivalence := ULiftHom.equiv.isEquivalence_inverse
    exact @Stacks.CategoryTheory.isGroupoid_of_fullyFaithful _ _ _ _
      down hh.full hh.faithful (hg U)
  have hM_ext_grp : ∀ U : Scheme.{0}ᵒᵖ, IsGroupoid ((sliceExtension M).obj ⟨U⟩) := fun U =>
    sliceExtension_isGroupoid (F := M) (fun V => by
      let down : ULiftHom.{1} (M₀.obj ⟨V⟩) ⥤ M₀.obj ⟨V⟩ := ULiftHom.down
      have hh : down.IsEquivalence := ULiftHom.equiv.isEquivalence_inverse
      have h0 : IsGroupoid (M₀.obj ⟨V⟩) :=
        @Stacks.CategoryTheory.isGroupoid_of_fullyFaithful _ _ _ _
          (inclFibre (F := M₀) V.unop.left V.unop.hom) (inclFibre_full _ _) (inclFibre_faithful _ _)
          (hg (op V.unop.left))
      exact @Stacks.CategoryTheory.isGroupoid_of_fullyFaithful _ _ _ _
        down hh.full hh.faithful h0) U.unop
  obtain ⟨cM, ⟨hcM_res⟩⟩ := exists_extension_of_sliceInclusion hM_st_grp hk j
  obtain ⟨cM_inv, ⟨hcM_inv_res⟩⟩ :=
    exists_extension_of_liftedSliceInclusion hM_ext_grp hi j e he k
  have hcM_cM_inv : cM ≫ cM_inv ≅ 𝟙 (sliceExtension M) :=
    strongTransIsoOfSliceRestriction hk
      (Bicategory.whiskerLeftIso k (abs.whiskerLeftComp cM cM_inv) ≪≫
        (α_ k (abs.whiskerLeft cM) (abs.whiskerLeft cM_inv)).symm ≪≫
        Bicategory.whiskerRightIso hcM_res (abs.whiskerLeft cM_inv) ≪≫
        hcM_inv_res ≪≫ (ρ_ k).symm ≪≫
        Bicategory.whiskerLeftIso k (abs.whiskerLeftId (sliceExtension M)).symm)
  obtain ⟨hcM_inv_cM⟩ := iso_of_liftedSliceInclusion_restriction hi j e he
    ⟨Bicategory.whiskerLeftIso j (abs.whiskerLeftComp cM_inv cM) ≪≫
      (α_ j (abs.whiskerLeft cM_inv) (abs.whiskerLeft cM)).symm ≪≫
      Bicategory.whiskerRightIso hcM_inv_res (abs.whiskerLeft cM) ≪≫
      hcM_res ≪≫ (ρ_ j).symm ≪≫
      Bicategory.whiskerLeftIso j (abs.whiskerLeftId ((sliceExtension M₀).comp catULift.{1})).symm⟩
  have hcM_equiv : ∀ T : Scheme.{0}, (cM.app ⟨op T⟩).toFunctor.IsEquivalence := fun T => by
    let F := (cM.app ⟨op T⟩).toFunctor
    let G := (cM_inv.app ⟨op T⟩).toFunctor
    let eqv : CategoryTheory.Equivalence ((sliceExtension M).obj ⟨op T⟩)
        (((sliceExtension M₀).comp catULift.{1}).obj ⟨op T⟩) :=
      CategoryTheory.Equivalence.mk F G
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcM_cM_inv ⟨op T⟩)).symm
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcM_inv_cM ⟨op T⟩))
    exact eqv.isEquivalence_functor
  exact ⟨cM, ⟨hcM_res⟩, hcM_equiv⟩

end HodgeAtoms.Stack
