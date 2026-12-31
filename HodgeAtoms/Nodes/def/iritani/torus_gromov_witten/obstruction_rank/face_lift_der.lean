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


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api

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


/-- Maps out of pulled back differentials agree if they agree on all pulled back generators. -/
theorem modulePullback_differential_ext
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (M : SheafOfModules.{u + 1} (ringCatSheaf B))
    (k j : (modulePullback R B d).obj (sheafDifferentialPair p.structureMap).1 ⟶ M)
    (h : ∀ (V : D) (U : C)
      (q : (d.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
      (k.val.app (op U)).hom (modulePullbackPointValue d _ q
        ((sheafDifferentialPair p.structureMap).2.d z)) =
      (j.val.app (op U)).hom (modulePullbackPointValue d _ q
        ((sheafDifferentialPair p.structureMap).2.d z))) : k = j := by
  let Ω := (sheafDifferentialPair p.structureMap).1
  let adj := modulePullbackDirectImageAdjunction R B d
  have aux (a b : Ω ⟶ (moduleDirectImage d).obj M)
      (hab : ∀ (V : D) (U : C)
        (q : (d.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
        evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose J (forget AddCommGrpCat.{u + 1})).obj M) d.geometric q (a.val.app (op V)
          ((sheafDifferentialPair p.structureMap).2.d z)) =
        evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose J (forget AddCommGrpCat.{u + 1})).obj M) d.geometric q (b.val.app (op V)
          ((sheafDifferentialPair p.structureMap).2.d z))) : a = b := by
    apply (sheafDifferentialPair_universal p.structureMap ((moduleDirectImage d).obj M)).1
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext V
    apply AddMonoidHom.ext
    intro z
    simp only [PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply]
    exact evaluateDirectImageSection_ext d.geometric
      (F := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).obj M)
      fun U q => hab V.unop U q z
  refine (adj.homEquiv Ω M).injective (aux _ _ ?_)
  intro V U q z
  exact (evaluateDirectImageSection_homEquiv d Ω M k q
    ((sheafDifferentialPair p.structureMap).2.d z)).trans
      ((h V U q z).trans
        (evaluateDirectImageSection_homEquiv d Ω M j q
          ((sheafDifferentialPair p.structureMap).2.d z)).symm)

/-- A derivation relative to an isomorphic base is represented by a
map out of pulled back differentials, tested on local generators. -/
theorem ringedRetraction_lift_derivation
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (r : B ⟶ (ringedInverseImage d.geometric).obj R)
    (c : B ≅ (ringedInverseImage d.geometric).obj ((ringedInverseImage p.geometric).obj B))
    (hr : r = c.hom ≫ (ringedInverseImage d.geometric).map p.structureMap)
    (M : SheafOfModules.{u + 1} (ringCatSheaf B))
    (Der : PresheafOfModulesOfCommRing.Derivation'
      (M := ((SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          d.structureMap)).obj M).val) r.hom) :
    ∃ j : (modulePullback R B d).obj (sheafDifferentialPair p.structureMap).1 ⟶ M,
      ∀ (V : D) (U : C)
      (q : (d.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
      (j.val.app (op U)).hom (modulePullbackPointValue d _ q
        ((sheafDifferentialPair p.structureMap).2.d z)) =
        Der.d (cotangentPulledBackRingSections d.geometric (𝟙 _) q z) := by
  let Ω := (sheafDifferentialPair p.structureMap).1
  let adj := modulePullbackDirectImageAdjunction R B d
  have hc : c.inv ≫ r = (ringedInverseImage d.geometric).map p.structureMap := by
    rw [hr, Iso.inv_hom_id_assoc]
  obtain ⟨DD, hDD⟩ := exists_derivation_directImage_of_derivation_restrictScalars d M p.structureMap
    { d := fun {Y} => Der.d
      d_mul := fun a b => Der.d_mul a b
      d_map := fun f y => Der.d_map f y
      d_app := fun {Y} y => (congrArg (fun t => Der.d t)
        (congrArg (fun f => f.hom.app Y y) hc).symm).trans (Der.d_app (c.inv.hom.app Y y)) }
  obtain ⟨g, hg⟩ := (sheafDifferentialPair_universal p.structureMap ((moduleDirectImage d).obj M)).2 DD
  let j := (adj.homEquiv Ω M).symm g
  have hj : ∀ (V : D) (U : C)
      (q : (d.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
      (j.val.app (op U)).hom (modulePullbackPointValue d Ω q
        ((sheafDifferentialPair p.structureMap).2.d z)) =
        Der.d (cotangentPulledBackRingSections d.geometric (𝟙 _) q z) := by
    intro V U q z
    refine (evaluateDirectImageSection_homEquiv d Ω M j q ((sheafDifferentialPair p.structureMap).2.d z)).symm.trans ?_
    have hG : (modulePullbackDirectImageAdjunction R B d).homEquiv _ M j = g :=
      Equiv.apply_symm_apply _ _
    rw [hG, ← hDD, ← hg]
    rfl
  exact ⟨j, @hj⟩

end HodgeAtoms.Stack
