module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_derived_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.projection_eta.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.two_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonCompId

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack
universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency true in
theorem directImage_single_isZero_of_eta (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf S))
    (t : RingedToposMorphism S S)
    (i j : (RingedToposMorphism.id S).geometric.L ⟶ t.geometric.L)
    (hi : (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction t.geometric).homEquiv S S
          t.structureMap) ≫
      (conjugateEquiv t.geometric.adj (RingedToposMorphism.id S).geometric.adj i).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction (RingedToposMorphism.id S).geometric).homEquiv S S
          (RingedToposMorphism.id S).structureMap))
    (hj : (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction t.geometric).homEquiv S S
          t.structureMap) ≫
      (conjugateEquiv t.geometric.adj (RingedToposMorphism.id S).geometric.adj j).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction (RingedToposMorphism.id S).geometric).homEquiv S S
          (RingedToposMorphism.id S).structureMap))
    (h : ∀ X, (ringedToposTotalLeftPullbackMapOfEta (f := RingedToposMorphism.id S) (f' := t) i hi).app
      ((ringedToposTotalLeftPullback R S φ).obj X) =
      (ringedToposTotalLeftPullbackMapOfEta (f := RingedToposMorphism.id S) (f' := t) j hj).app
        ((ringedToposTotalLeftPullback R S φ).obj X))
    (r : (modulePullback S S t).obj M ⟶ M)
    (hr : (modulePullbackMapOfEta i hi).app M ≫ r = (modulePullbackIdIso S).hom.app M)
    (hz : (modulePullbackMapOfEta j hj).app M ≫ r = 0) :
    IsZero ((unboundedTotalDirectImage φ).obj ((DerivedCategory.singleFunctor _ 0).obj M)) := by
  let := (modulePullback_preserves_kflat_and_quasi_iso S S t).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso S S t).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso S S (RingedToposMorphism.id S)).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso S S (RingedToposMorphism.id S)).choose_spec.2
  let e : ringedToposTotalLeftPullback S S (RingedToposMorphism.id S) ≅ 𝟭 _ := totalPullbackIdentityComparison S
  refine directImage_isZero_of_two_sections φ _ (ringedToposTotalLeftPullback S S t)
    (e.inv ≫ ringedToposTotalLeftPullbackMapOfEta (f := RingedToposMorphism.id S) (f' := t) i hi)
    (e.inv ≫ ringedToposTotalLeftPullbackMapOfEta (f := RingedToposMorphism.id S) (f' := t) j hj) ?_
    (ringedToposSinglePullbackComparison t 0 M ≫ (DerivedCategory.singleFunctor _ 0).map r) ?_ ?_
  · intro X
    simp only [NatTrans.comp_app, h]
  · rw [NatTrans.comp_app, Category.assoc, ringedToposSinglePullbackComparison_eta (f := RingedToposMorphism.id S) (f' := t) i hi 0 M r, hr]
    have eq := ringedToposSinglePullbackComparison_id 0 M (𝟙 M)
    erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at eq
    erw [← eq]
    exact e.inv_hom_id_app _
  · rw [NatTrans.comp_app, Category.assoc, ringedToposSinglePullbackComparison_eta (f := RingedToposMorphism.id S) (f' := t) j hj 0 M r, hz,
      Functor.map_zero, comp_zero, comp_zero]

end HodgeAtoms.Stack
