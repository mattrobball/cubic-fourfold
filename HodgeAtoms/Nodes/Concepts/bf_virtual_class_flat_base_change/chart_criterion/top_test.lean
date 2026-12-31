module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ringed_scheme_site
import Mathlib.CategoryTheory.Sites.Over

public import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.Topology.Category.TopCat.EpiMono

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A flat slice object presented by the full open of the base scheme
is isomorphic over the chart to the identity test. -/
theorem chartTopTestIso {S U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (q : AsSmall.{1} F.CoGrothendieck)
    (hq : (AsSmall.down.obj q).base.left = U) (V : Over q) :
    let project := Over.post (X := q) (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).obj q).base
    ∀ (oi : IsOpenImmersion (project.obj V).hom),
      HEq (project.obj V).hom.opensRange (⊤ : U.Opens) → Nonempty (V ≅ Over.mk (𝟙 q)) := by
  subst U
  intro project oi h
  let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
  let p₀ := Over.post (X := down.obj q) (Pseudofunctor.CoGrothendieck.forget F) ⋙
    Over.iteratedSliceForward (down.obj q).base
  let p := Over.post (X := q) down ⋙ p₀
  let _ : down.IsEquivalence := (AsSmall.equiv (C := F.CoGrothendieck)).isEquivalence_inverse
  let _ : p₀.IsEquivalence := (flatSlice_ringedSchemeSite F site (down.obj q)).1
  let _ : p.IsEquivalence := inferInstanceAs (Over.post (X := q) down ⋙ p₀).IsEquivalence
  have hr : (project.obj V).hom.opensRange = ⊤ := eq_of_heq h
  have he : Epi (project.obj V).hom.base := by
    apply (TopCat.epi_iff_surjective _).mpr
    intro x
    change x ∈ (project.obj V).hom.opensRange
    rw [hr]
    exact Set.mem_univ _
  haveI : IsIso (project.obj V).hom := IsOpenImmersion.isIso _
  exact ⟨p.preimageIso (X := V) (Y := Over.mk (𝟙 q))
    (Over.isoMk (asIso (project.obj V).hom) (by
      change (project.obj V).hom ≫ 𝟙 _ = (project.obj V).hom
      exact Category.comp_id _))⟩

end HodgeAtoms.Stack
