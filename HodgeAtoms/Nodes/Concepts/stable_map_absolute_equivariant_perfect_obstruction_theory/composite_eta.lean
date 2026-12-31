module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_simplicial_map_of_eta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageMapOfEta.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomMapLeftConjugate

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}

set_option backward.isDefEq.respectTransparency false in
/-- A compatible transformation of inverse images acts on a pulled back
module section by transporting its point of evaluation. -/
theorem modulePullbackMapOfEta_pointValue
    {f f' : RingedToposMorphism R S} (η : f.geometric.L ⟶ f'.geometric.L)
    (hη : (sheafCompose J (forget CommRingCat.{u+1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f'.geometric).homEquiv R S
          f'.structureMap) ≫
      (conjugateEquiv f'.geometric.adj f.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{u+1})).obj S) =
      (sheafCompose J (forget CommRingCat.{u+1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap))
    (M : SheafOfModules.{u+1} (ringCatSheaf R)) {V : C} {U : D}
    (p : (f.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj
      (op U)) (m : M.val.obj (op V)) :
    ((modulePullbackMapOfEta η hη).app M).val.app (op U)
      (modulePullbackPointValue f M p m) =
    modulePullbackPointValue f' M
      ((η.app ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).hom.app (op U) p) m := by
  let N := (modulePullback R S f').obj M
  let a := modulePullbackDirectImageAdjunction R S f
  let b := modulePullbackDirectImageAdjunction R S f'
  have he := Stacks.CategoryTheory.homEquiv_comp_conjugateEquiv b a
    (modulePullbackMapOfEta η hη) M N (𝟙 N)
  dsimp only [a, b] at he
  rw [modulePullbackMapOfEta_conjugateEquiv_apply, Category.comp_id] at he
  refine (evaluateDirectImageSection_homEquiv f M N _ p m).symm.trans ?_
  rw [← he]
  refine (evaluateDirectImageSection_moduleDirectImageMapOfEta η hη N p
    (((b.homEquiv M N) (𝟙 N)).val.app (op V) m)).trans ?_
  exact evaluateDirectImageSection_homEquiv f' M N (𝟙 N) _ m

end HodgeAtoms.Stack
