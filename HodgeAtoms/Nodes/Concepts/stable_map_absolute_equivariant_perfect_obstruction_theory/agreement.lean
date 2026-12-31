module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_derived_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.projection_eta.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.two_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonCompId

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.totalPullbackMapOfEta_composition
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
theorem derivedPullback_agree_of_whisker (φ : RingedToposMorphism R S)
    {p t : RingedToposMorphism S S} (i j : p.geometric.L ⟶ t.geometric.L)
    (hi : (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction t.geometric).homEquiv S S
          t.structureMap) ≫
      (conjugateEquiv t.geometric.adj p.geometric.adj i).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction p.geometric).homEquiv S S
          p.structureMap))
    (hj : (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction t.geometric).homEquiv S S
          t.structureMap) ≫
      (conjugateEquiv t.geometric.adj p.geometric.adj j).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction p.geometric).homEquiv S S
          p.structureMap))
    (he : Functor.whiskerLeft φ.geometric.L i = Functor.whiskerLeft φ.geometric.L j)
    (N : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) :
    (ringedToposTotalLeftPullbackMapOfEta (f := p) (f' := t) i hi).app
        ((ringedToposTotalLeftPullback R S φ).obj N) =
      (ringedToposTotalLeftPullbackMapOfEta (f := p) (f' := t) j hj).app
        ((ringedToposTotalLeftPullback R S φ).obj N) := by
  have a := totalPullbackCompositionComparison_mapOfEta φ (π := p) (σ := t) i hi
  have b := totalPullbackCompositionComparison_mapOfEta φ (π := p) (σ := t) j hj
  have hu := ringedEtaCompat_whiskerLeft φ (π := p) (σ := t) i hi
  have hv := ringedEtaCompat_whiskerLeft φ (π := p) (σ := t) j hj
  have e : ringedToposTotalLeftPullbackMapOfEta (f := φ.comp p) (f' := φ.comp t)
        (Functor.whiskerLeft φ.geometric.L i) hu =
      ringedToposTotalLeftPullbackMapOfEta (f := φ.comp p) (f' := φ.comp t)
        (Functor.whiskerLeft φ.geometric.L j) hv := by
    exact (by congr 1)
  rw [e] at a
  have eq := a.trans b.symm
  exact NatTrans.congr_app ((cancel_epi _).mp eq) N

end HodgeAtoms.Stack
