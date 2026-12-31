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

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_aug_univ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api

import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_lift_der

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values

import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_local_transpose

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


/-- Transposing the universal differential gives the reverse generator formula. -/
theorem pulledDifferential_unit_derivation
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (r : B ⟶ (ringedInverseImage d.geometric).obj R)
    (c : B ≅ (ringedInverseImage d.geometric).obj ((ringedInverseImage p.geometric).obj B))
    (hr : r = c.hom ≫ (ringedInverseImage d.geometric).map p.structureMap)
    (L : SheafOfModules.{u + 1} (ringCatSheaf B))
    (g : (sheafDifferentialPair p.structureMap).1 ⟶ (moduleDirectImage d).obj L) :
    ∃ Der : PresheafOfModulesOfCommRing.Derivation'
      (M := ((SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          d.structureMap)).obj L).val) r.hom,
      ∀ (V : D) (U : C)
        (q : (d.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
        Der.d (cotangentPulledBackRingSections d.geometric (𝟙 _) q z) =
          evaluateDirectImageSection
            (F := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
              sheafCompose J (forget AddCommGrpCat.{u + 1})).obj L)
            d.geometric q (g.val.app (op V) ((sheafDifferentialPair p.structureMap).2.d z)) := by
  let Δ : PresheafOfModulesOfCommRing.Derivation'
      (((moduleDirectImage d).obj L).val) p.structureMap.hom := (sheafDifferentialPair p.structureMap).2.postcomp g.val
  obtain ⟨D₀, hD₀⟩ := derivation_restrictScalars_of_directImage_local d L p.structureMap Δ
  subst r
  refine ⟨{ d := fun {Y} => D₀.d
            d_mul := fun a b => D₀.d_mul a b
            d_map := fun f y => D₀.d_map f y
            d_app := fun {Y} y => D₀.d_app (c.hom.hom.app Y y) }, ?_⟩
  intro V U q z
  exact hD₀ q z

/-- Transposing the universal differential gives the reverse generator formula. -/
theorem ringedRetraction_augmented_inverse
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (r : B ⟶ (ringedInverseImage d.geometric).obj R)
    (c : B ≅ (ringedInverseImage d.geometric).obj ((ringedInverseImage p.geometric).obj B))
    (hr : r = c.hom ≫ (ringedInverseImage d.geometric).map p.structureMap) :
    let Ω := (sheafDifferentialPair p.structureMap).1
    let L := (modulePullback R B d).obj Ω
    ∃ Der : PresheafOfModulesOfCommRing.Derivation'
      (M := ((SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          d.structureMap)).obj L).val) r.hom,
      ∀ (V : D) (U : C)
        (q : (d.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
        Der.d (cotangentPulledBackRingSections d.geometric (𝟙 _) q z) =
          modulePullbackPointValue d Ω q ((sheafDifferentialPair p.structureMap).2.d z) := by
  intro Ω L
  let adj := modulePullbackDirectImageAdjunction R B d
  obtain ⟨D₀, hD₀⟩ := pulledDifferential_unit_derivation p d r c hr L (adj.unit.app Ω)
  refine ⟨D₀, fun V U q z => ?_⟩
  rw [modulePullbackPointValue_eq, modulePullbackUnitOnTypes_section]
  exact hD₀ V U q z

/-- The diagonal pullback represents derivations relative to the split
section, with evaluation prescribed on every locally pulled back section. -/
theorem ringedRetraction_augmented_iso
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (e : RingedToposMorphism.Iso (p.comp d) (RingedToposMorphism.id B)) :
    let i := structureSheafSectionOfRingedRetraction p d e
    let h := congrArg (fun k : B ⟶ B => k.hom) i.property
    let P := Over.mk (Under.homMk d.structureMap.hom h :
      Under.mk i.val.hom ⟶ Under.mk (𝟙 B.obj))
    let N := PresheafCotangent.augmentedModule P
    let M := (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj N
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit.app N
    ∃ (j : (modulePullback R B d).obj (sheafDifferentialPair p.structureMap).1 ≅ M)
      (Der : PresheafOfModulesOfCommRing.Derivation'
        (M := ((SheafOfModules.restrictScalars
          ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
            d.structureMap)).obj M).val) i.val.hom),
      (∀ (X : Cᵒᵖ) (x : ((ringedInverseImage d.geometric).obj R).obj.obj X),
        Der.d x = η.app X (PresheafCotangent.generator P X x)) ∧
      ∀ {V : D} {U : C}
        (q : (d.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
        (j.hom.val.app (op U)).hom (modulePullbackPointValue d _ q
          ((sheafDifferentialPair p.structureMap).2.d z)) =
          Der.d (cotangentPulledBackRingSections d.geometric (𝟙 _) q z) := by
  intro i h P N M η
  let Ω := (sheafDifferentialPair p.structureMap).1
  let L := (modulePullback R B d).obj Ω
  let c : B ≅ (ringedInverseImage d.geometric).obj ((ringedInverseImage p.geometric).obj B) :=
    ((RingedToposMorphism.inverseImageIdentityComparison J).app B).symm ≪≫
      ((RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso).app B).symm ≪≫
      (RingedToposMorphism.inverseImageCompositionComparison p.geometric d.geometric).app B
  have hr : i.val = c.hom ≫ (ringedInverseImage d.geometric).map p.structureMap := by
    rw [structureSheafSectionOfRingedRetraction_fst]
    simp only [c, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rfl
  obtain ⟨E, hE⟩ := augmentedModule_sheafified_universal i.val d.structureMap h M
  let Der := E (𝟙 M)
  have hDer : ∀ (X : Cᵒᵖ) (x : ((ringedInverseImage d.geometric).obj R).obj.obj X),
      Der.d x = η.app X (PresheafCotangent.generator P X x) := fun X x => hE _ X x
  obtain ⟨j, hj⟩ := ringedRetraction_lift_derivation p d i.val c hr M Der
  obtain ⟨D₀, hD₀⟩ := ringedRetraction_augmented_inverse p d i.val c hr
  obtain ⟨F, hF⟩ := augmentedModule_sheafified_universal i.val d.structureMap h L
  let k := F.symm D₀
  have hk (X : Cᵒᵖ) (x : ((ringedInverseImage d.geometric).obj R).obj.obj X) :
      (k.val.app X).hom (Der.d x) = D₀.d x := by
    rw [hDer]
    exact (hF k X x).symm.trans (congrArg (fun t => t.d x) (F.apply_symm_apply D₀))
  refine ⟨⟨j, k, ?_, ?_⟩, Der, hDer, fun {V U} => hj V U⟩
  · apply modulePullback_differential_ext p d L
    intro V U q z
    exact (congrArg (k.val.app (op U)).hom (hj V U q z)).trans
      ((hk _ _).trans (hD₀ V U q z))
  · apply E.injective
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext X
    apply AddMonoidHom.ext
    intro x
    refine (hE (k ≫ j) X x).trans ?_
    change (j.val.app X).hom ((k.val.app X).hom (η.app X (PresheafCotangent.generator P X x))) = Der.d x
    rw [← hDer, hk]
    apply eq_of_forall_pullback_data d M x
    intro U f V q z hz
    have hn := PresheafOfModules.naturality_apply j.val f.op (D₀.d x)
    refine hn.symm.trans ?_
    have h1 := D₀.d_map f.op x
    have h2 := Der.d_map f.op x
    refine (congrArg (j.val.app (op U)).hom h1.symm).trans (Eq.trans ?_ h2)
    exact (congrArg (j.val.app (op U)).hom
      ((congrArg (fun t => D₀.d t) hz.symm).trans (hD₀ V U q z))).trans
        ((hj V U q z).trans (congrArg (fun t => Der.d t) hz))

end HodgeAtoms.Stack
