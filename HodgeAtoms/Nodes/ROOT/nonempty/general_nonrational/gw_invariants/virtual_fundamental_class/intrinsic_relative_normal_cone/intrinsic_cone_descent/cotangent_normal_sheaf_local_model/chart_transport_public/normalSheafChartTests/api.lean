module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.site_p_facts
import Mathlib.CategoryTheory.Sites.Over
public meta import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The chart tests identify the small flat slice with the big fppf site over the chart. -/
@[blueprint "HodgeAtoms.Stack.normalSheafChartTests_site"]
theorem normalSheafChartTests_site {S U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (q : AsSmall.{1} F.CoGrothendieck)
    (hq : (AsSmall.down.obj q).base.left = U) :
    (normalSheafChartTests F q hq).IsEquivalence ∧
    (normalSheafChartTests F q hq).inducedTopology (Scheme.fppfTopology.over U) =
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
        site.siteTopology).over q := by
  subst U
  obtain ⟨he, ht⟩ := skelP_facts F site q
  let i : skelP F q ≅ normalSheafChartTests F q rfl :=
    NatIso.ofComponents (fun V => Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (((skelP F q).obj V).hom ≫ 𝟙 _) = ((skelP F q).obj V).hom
      rw [Category.id_comp, Category.comp_id])) (by
        intro V W f
        apply Over.OverMorphism.ext
        change ((skelP F q).map f).left ≫ 𝟙 _ = 𝟙 _ ≫ ((skelP F q).map f).left
        rw [Category.id_comp, Category.comp_id])
  exact ⟨Functor.isEquivalence_of_iso i, (Functor.inducedTopology_eq_of_iso i.symm).trans ht⟩

end HodgeAtoms.Stack
