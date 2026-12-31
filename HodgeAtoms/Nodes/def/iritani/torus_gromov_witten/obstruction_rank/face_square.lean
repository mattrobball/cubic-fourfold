module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivation_transpose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_retraction_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullback.RingTransport

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_topos_cotangent_differential_of_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  
  {A B : Sheaf J CommRingCat.{u + 1}} {R : Sheaf K CommRingCat.{u + 1}}


/-- The second projection of a commutative square induces a map on
differentials with its value on every pulled back generator. -/
theorem ringedToposCotangentDifferential_pointValue
    {E : Type (u + 1)} [SmallCategory E] {H : GrothendieckTopology E}
    {T : Sheaf H CommRingCat.{u + 1}} (t : RingedToposMorphism T B)
    (p g : RingedToposMorphism B R)
    (e : RingedToposMorphism.Iso (t.comp g) (t.comp p)) :
    let M := (sheafDifferentialPair t.structureMap).1
    let N := (sheafDifferentialPair p.structureMap).1
    ∃ f : (modulePullback B R g).obj M ⟶ N,
      ∀ (V : C) (U : D)
        (a : (g.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj
          (yoneda.obj V))).obj.obj (op U)) (b : B.obj.obj (op V)),
        f.val.app (op U) (modulePullbackPointValue g M a
          ((sheafDifferentialPair t.structureMap).2.d b)) =
        (sheafDifferentialPair p.structureMap).2.d
          (cotangentPulledBackRingSections g.geometric g.structureMap a b) := by
  intro M N
  let r := RingedToposMorphism.squareBaseRingMap t p t g e
  obtain ⟨k, _, hk⟩ := exists_ringedToposCotangentDifferential t.structureMap
    p.structureMap g r.val r.property
  let f := ((modulePullbackDirectImageAdjunction B R g).homEquiv M N).symm k
  refine ⟨f, fun V U a b => ?_⟩
  refine (evaluateDirectImageSection_homEquiv g M N f a
    ((sheafDifferentialPair t.structureMap).2.d b)).symm.trans ?_
  have hf : (modulePullbackDirectImageAdjunction B R g).homEquiv M N f = k :=
    Equiv.apply_symm_apply _ _
  rw [hf]
  exact hk V U a b

end HodgeAtoms.Stack
