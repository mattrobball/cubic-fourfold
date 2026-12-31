module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_whiskered_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_canonical_chart_arrow
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_morphism_naturality

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
/-- For a Deligne–Mumford stack X and an étale chart U=(V,v), the image between composite charts of an arrow in (h_V)_et commutes with the two canonical arrows to U. -/
@[blueprint "etale_slice_morphism_triangle"]
theorem sliceChartTriangle {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {Q R : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor}
    (g : EtaleSiteHom Q R) :
    sliceChartMorphism hX U g ≫ sliceChartArrow hX U R = sliceChartArrow hX U Q := by
  apply EtaleSiteHom.ext_α
  · apply ObjectProperty.hom_ext
    ext T x
    exact (hom_eq U.V.obj (g.α T x).hom).symm
  · intro T x
    erw [etaleSiteHom_α_comp, Iso.trans_hom]
    erw [etaleSiteHom_α_ofComponents, etaleSiteHom_α_ofComponents, etaleSiteHom_α_ofComponents]
    simp only [Iso.refl_hom]
    have key : ∀ {a b : U.V.obj.obj T}
        (p : ULift.up (Discrete.mk a) ⟶ ULift.up (Discrete.mk b)),
        (U.v.app ⟨T⟩).toFunctor.map p ≍
          (𝟙 ((U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk a))) :
            (U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk a)) ⟶
              (U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk a))) := by
      intro a b p
      have h : a = b := Discrete.eq_of_hom p
      cases h
      exact heq_of_eq ((congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _))
    exact (heq_of_eq (Category.comp_id _)).trans (key (g.α T x).hom)

end HodgeAtoms.Stack
