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

public import HodgeAtoms.Nodes.Concepts.cotangent_cochain_with_split_correction
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.correction_arrow.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_augmented
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_retract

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


/-- In the two surviving degrees the split correction arrow is obtained
by pulling back the differential along the common section. -/
theorem ringedSplitPair_truncated_differential
    (p₁ p₂ : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (e₁ : RingedToposMorphism.Iso (p₁.comp d) (RingedToposMorphism.id B))
    (e₂ : RingedToposMorphism.Iso (p₂.comp d) (RingedToposMorphism.id B))
    (φ : A ⟶ B)
    (hφ : φ ≫ (structureSheafSectionOfRingedRetraction p₁ d e₁).val =
      φ ≫ (structureSheafSectionOfRingedRetraction p₂ d e₂).val)
    (E : (modulePullback B R p₂).obj (sheafDifferentialPair φ).1 ⟶
      (sheafDifferentialPair p₁.structureMap).1)
    (hE : ∀ (V : C) (U : D)
      (x : (p₂.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (b : B.obj.obj (op V)),
      (E.val.app (op U)).hom (modulePullbackPointValue p₂ (sheafDifferentialPair φ).1 x
          ((sheafDifferentialPair φ).2.d b)) =
        (sheafDifferentialPair p₁.structureMap).2.d
          (cotangentPulledBackRingSections p₂.geometric p₂.structureMap x b))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))] :
    let i := structureSheafSectionOfRingedRetraction p₁ d e₁
    let j := structureSheafSectionOfRingedRetraction p₂ d e₂
    let T := ((cotangentCochainWithSplitCorrection φ i.val j.val d.structureMap
      i.property j.property hφ).truncLE 1).truncGE 0
    let Ω := (sheafDifferentialPair φ).1
    let L := modulePullback R B d
    ∃ (a : T.X 0 ≅ L.obj ((modulePullback B R p₂).obj Ω))
      (b : T.X 1 ≅ L.obj (sheafDifferentialPair p₁.structureMap).1),
      T.d 0 1 ≫ b.hom = a.hom ≫ L.map E := by
  intro i j T Ω L
  let h := congrArg (fun k : B ⟶ B => k.hom) i.property
  let P := Over.mk (Under.homMk d.structureMap.hom h :
    Under.mk i.val.hom ⟶ Under.mk (𝟙 B.obj))
  let M := (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
    (PresheafCotangent.augmentedModule P)
  obtain ⟨b, c, m, hm, hm'⟩ := cotangentCochainWithSplitCorrection_truncated_arrow
    φ i.val j.val d.structureMap i.property j.property hφ
  obtain ⟨k, Der, hDer, hk⟩ := ringedRetraction_augmented_iso p₁ d e₁
  obtain ⟨l, hl⟩ := ringedRetraction_differential_on_section p₂ d e₂ φ p₁ E hE
    M i.val Der k.hom (fun q z => hk q z)
  have heq : m = l.hom ≫ L.map E ≫ k.hom := by
    apply (sheafDifferentialPair_universal φ M).1
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext X
    apply AddMonoidHom.ext
    intro x
    exact (hm' X x).trans ((hDer X (j.val.hom.app X x)).symm.trans (hl X x).symm)
  refine ⟨b ≪≫ l, c ≪≫ k.symm, ?_⟩
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, hm, heq]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end HodgeAtoms.Stack
