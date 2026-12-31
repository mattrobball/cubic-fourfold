module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.ring_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ringed_scheme_site
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.lifted_sections
import Mathlib.CategoryTheory.Sites.Over

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The scalar isomorphism chosen by the existential flat realization sends
the scalar corresponding to a function on the underlying scheme to that function. -/
theorem flatSlice_chosen_ringIso_value
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (Y : AsSmall.{1} F.CoGrothendieck) :
    let T := site.structureSheafAsSmall.{0, 1, 1}
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let real := flatSlice_vectorModuleRealization F site Y
    ∀ (B : Over Y) (t : Scheme.Γ.obj (op (down.obj B.left).base.left))
      (hΓ : T.obj.obj (op B.left) =
        CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op (down.obj B.left).base.left))))
      (s : T.obj.obj (op B.left)) (_ : (eqToHom hΓ).hom s = ULift.up t),
      (real.choose.hom.app (op B) (show (ringCatSheaf (T.over Y)).obj.obj (op B) from s)).down = t := by
  intro T down real B t hΓ s hs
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
  rw [h]
  have hv := flatSlice_ringIso_value F site Y B (p.obj B) (𝟙 _) rfl rfl t hΓ s hs
  have hId : ∀ (Z : Scheme.{0}) (A : Over Z) (x : (Scheme.bigRingCatSheaf Z).obj.obj (op A)),
      (Scheme.bigRingCatSheaf Z).obj.map (𝟙 A).op x = x := by
    intro Z A x
    rw [op_id, (Scheme.bigRingCatSheaf Z).obj.map_id]
    rfl
  exact (hId V (p.obj B) _).symm.trans hv

end HodgeAtoms.Stack
