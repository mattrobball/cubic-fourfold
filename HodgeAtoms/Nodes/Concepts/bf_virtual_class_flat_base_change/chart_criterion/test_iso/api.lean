module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ringed_scheme_site
import Mathlib.CategoryTheory.Sites.Over

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism of a chart test to the scheme of a given flat arrow lifts
to the flat slice, with the prescribed map on the underlying schemes. -/
theorem normalSheafChartTests_lift_iso {S U T : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (q : AsSmall.{1} F.CoGrothendieck)
    (hq : (AsSmall.down.obj q).base.left = U)
    (B : Over q) {x : AsSmall.{1} F.CoGrothendieck} (ψ : x ⟶ q)
    (hx : (AsSmall.down.obj x).base.left = T)
    (u : T ⟶ U)
    (hu : eqToHom hx.symm ≫ (AsSmall.down.map ψ).base.left ≫ eqToHom hq = u)
    (g : (normalSheafChartTests F q hq).obj B ≅ Over.mk u) :
    ∃ κ : B ≅ Over.mk ψ, g.hom.left = (AsSmall.down.map κ.hom.left).base.left ≫ eqToHom hx := by
  subst U T
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hu
  subst u
  let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
  let p₀ := Over.post (X := down.obj q) (Pseudofunctor.CoGrothendieck.forget F) ⋙
    Over.iteratedSliceForward (down.obj q).base
  let p := Over.post (X := q) down ⋙ p₀
  let _ : down.IsEquivalence := (AsSmall.equiv (C := F.CoGrothendieck)).isEquivalence_inverse
  let _ : p₀.IsEquivalence := (flatSlice_ringedSchemeSite F site (down.obj q)).1
  let _ : p.IsEquivalence := inferInstanceAs (Over.post (X := q) down ⋙ p₀).IsEquivalence
  let j : p.obj B ≅ (normalSheafChartTests F q rfl).obj B :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ ((p.obj B).hom ≫ 𝟙 _) = (p.obj B).hom
      rw [Category.id_comp, Category.comp_id])
  let e : p.obj B ≅ p.obj (Over.mk ψ) := j ≪≫ g
  let κ := p.preimageIso (X := B) (Y := Over.mk ψ) e
  refine ⟨κ, ?_⟩
  have he : p.map κ.hom = e.hom := p.map_preimage e.hom
  have h : (AsSmall.down.map κ.hom.left).base.left = 𝟙 _ ≫ g.hom.left :=
    congrArg (fun r : p.obj B ⟶ p.obj (Over.mk ψ) => r.left) he
  rw [h, eqToHom_refl, Category.comp_id, Category.id_comp]

end HodgeAtoms.Stack
