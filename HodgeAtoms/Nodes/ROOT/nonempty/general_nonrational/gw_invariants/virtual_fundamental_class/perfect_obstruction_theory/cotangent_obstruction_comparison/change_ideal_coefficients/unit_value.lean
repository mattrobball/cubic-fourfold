module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}

/-- On the tensor unit the point value of a module section is the pulled-back ring section. -/
theorem modulePullbackUnit_pointValue (φ : RingedToposMorphism R S) {V : C} {U : D}
    (p : (φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (x : R.obj.obj (op V)) :
    letI := modulePullbackMonoidal R S φ
    (Functor.OplaxMonoidal.η (modulePullback R S φ)).val.app (op U)
      (modulePullbackPointValue φ (SheafOfModules.unit (ringCatSheaf R)) p x) =
      cotangentPulledBackRingSections φ.geometric φ.structureMap p x := by
  letI := modulePullbackMonoidal R S φ
  let η := Functor.OplaxMonoidal.η (modulePullback R S φ)
  let adj := modulePullbackDirectImageAdjunction R S φ
  have hη : adj.homEquiv _ _ η = moduleDirectImageLaxMonoidalEpsilon φ :=
    (adj.homEquiv _ _).apply_symm_apply (moduleDirectImageLaxMonoidalEpsilon φ)
  have h := evaluateDirectImageSection_homEquiv φ _ _ η p x
  rw [show (modulePullbackDirectImageAdjunction R S φ).homEquiv _ _ η = _ from hη] at h
  refine h.symm.trans (Eq.trans ?_ ((cotangentPulledBackRingSections_exists
    φ.geometric φ.structureMap p).choose_spec x).symm)
  exact congrArg (evaluateDirectImageSection
    (F := (sheafCompose K (forget CommRingCat.{u+1})).obj S) φ.geometric p)
    (moduleDirectImageLaxMonoidalEpsilon_forget_app φ (op V) x)

end HodgeAtoms.Stack
