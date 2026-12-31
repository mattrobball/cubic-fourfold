module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ringed_scheme_site
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.lifted_sections
import Mathlib.CategoryTheory.Sites.Over

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- An additive isomorphism of the presheaves of sections which commutes with
scalar multiplication lifts to an isomorphism of module sheaves. -/
theorem moduleIsoOfSectionIso {C : Type 1} [Category.{1} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} (M N : SheafOfModules.{1} R)
    (e : ((SheafOfModules.toSheaf R).obj M).obj ≅ ((SheafOfModules.toSheaf R).obj N).obj)
    (h : ∀ (B : Cᵒᵖ) (a : R.obj.obj B) (s : M.val.obj B),
      e.hom.app B (a • s) = a • (show N.val.obj B from e.hom.app B s)) :
    Nonempty (M ≅ N) := by
  let b (B : Cᵒᵖ) : M.val.obj B ≃ₗ[R.obj.obj B] N.val.obj B :=
    { toFun := e.hom.app B
      invFun := e.inv.app B
      left_inv := fun x => ConcreteCategory.congr_hom (e.hom_inv_id_app B) x
      right_inv := fun x => ConcreteCategory.congr_hom (e.inv_hom_id_app B) x
      map_add' := fun x y => (e.hom.app B).hom.map_add x y
      map_smul' := h B }
  refine ⟨(SheafOfModules.forget R).preimageIso
    (PresheafOfModules.isoMk (fun B => (b B).toModuleIso) ?_)⟩
  intro B B' f
  ext x
  exact ConcreteCategory.congr_hom (e.hom.naturality f) x

set_option backward.isDefEq.respectTransparency false in
/-- The existential realization and the bundled realization give isomorphic
modules on the big flat slice of each chart. -/
theorem flatSlice_chosen_iso
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (Y : AsSmall.{1} F.CoGrothendieck) :
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let real := flatSlice_vectorModuleRealization F site Y
    ∀ M : QuasicoherentSheaf (down.obj Y).base.left, Nonempty
      (real.choose_spec.choose.obj M ≅ (flatSlice_vectorModuleRealizationBundle F site Y).functor.obj M) := by
  intro down real M
  let V := (down.obj Y).base.left
  let p₀ := Over.post (X := down.obj Y) (Pseudofunctor.CoGrothendieck.forget F) ⋙
    Over.iteratedSliceForward (down.obj Y).base
  let p : Over Y ⥤ Over V := Over.post down ⋙ p₀
  let _ : down.IsEquivalence := (AsSmall.equiv (C := F.CoGrothendieck)).isEquivalence_inverse
  let _ : p₀.IsEquivalence := (flatSlice_ringedSchemeSite F site (down.obj Y)).1
  let _ : p.IsEquivalence := inferInstanceAs (Over.post (X := Y) down ⋙ p₀).IsEquivalence
  let D := flatSlice_vectorModuleRealizationBundle F site Y
  have he := liftedGlobalSections_aut_eq_id p (D.ringIso.symm ≪≫ real.choose)
  have h : real.choose.hom = D.ringIso.hom := by
    apply (cancel_epi D.ringIso.inv).mp
    exact he.trans D.ringIso.inv_hom_id.symm
  let e := real.choose_spec.choose_spec.2.choose
  let f := D.comparison
  apply moduleIsoOfSectionIso _ _ (e.app M ≪≫ (f.app M).symm)
  intro B a s
  have H := real.choose_spec.choose_spec.2.choose_spec M B a s
  have k (x : ((real.choose_spec.choose.obj M).val.obj B)) :
      (f.hom.app M).app B ((f.inv.app M).app B ((e.hom.app M).app B x)) =
        (e.hom.app M).app B x :=
    ConcreteCategory.congr_hom ((f.app M).inv_hom_id_app B) _
  apply (ConcreteCategory.bijective_of_isIso ((f.hom.app M).app B)).1
  change (f.hom.app M).app B ((f.inv.app M).app B ((e.hom.app M).app B (a • s))) =
    (f.hom.app M).app B (a • (show (D.functor.obj M).val.obj B from
      (f.inv.app M).app B ((e.hom.app M).app B s)))
  have L := D.comparison_smul M B a (show (D.functor.obj M).val.obj B from (f.inv.app M).app B ((e.hom.app M).app B s))
  rw [k, L]
  unfold f at k
  rw [k, ← h]
  exact H

end HodgeAtoms.Stack
