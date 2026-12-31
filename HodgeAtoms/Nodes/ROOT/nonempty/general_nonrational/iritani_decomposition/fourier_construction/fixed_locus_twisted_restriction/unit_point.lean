module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.epsilon_mate.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api

public section
open CategoryTheory CategoryTheory.Sheaf Opposite HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- At a comparison point, the monoidal unit sends one to the pullback of one. -/
theorem bigJFixed_unit_point {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [HasWeakSheafify K AddCommGrpCat.{1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {R : Sheaf J CommRingCat.{1}} {S : Sheaf K CommRingCat.{1}}
    (g : RingedToposMorphism R S) {V : C} {U : D}
    (p : (g.geometric.L.obj ((presheafToSheaf J (Type 1)).obj
      (yoneda.obj V))).obj.obj (op U)) :
    letI := modulePullbackMonoidal R S g
    (Functor.Monoidal.εIso (modulePullback R S g)).hom.val.app (op U)
      (1 : S.obj.obj (op U)) =
      modulePullbackPointValue g (𝟙_ _) p (1 : R.obj.obj (op V)) := by
  let := modulePullbackMonoidal R S g
  let e := Functor.Monoidal.εIso (modulePullback R S g)
  let x : R.obj.obj (op V) := 1
  have hm : (modulePullbackDirectImageAdjunction R S g).homEquiv _ _ e.inv =
      moduleDirectImageLaxMonoidalEpsilon g :=
    ((modulePullbackDirectImageAdjunction R S g).homEquiv_unit _ _ e.inv).trans
      (modulePullback_εIso_mate R S g)
  have he : e.inv.val.app (op U) (modulePullbackPointValue g (𝟙_ _) p x) =
      (1 : S.obj.obj (op U)) := by
    refine (modulePullbackPointValue_app g _ _ e.inv p x).trans ?_
    rw [modulePullbackMateOnTypes_homEquiv_section, hm]
    have hh := moduleDirectImageLaxMonoidalEpsilon_forget_app g (op V) x
    refine (congrArg (evaluateDirectImageSection (F := (sheafCompose K
      (forget CommRingCat.{1})).obj S) g.geometric p) hh).trans ?_
    exact (evaluateDirectImageSection_ring g.geometric g.structureMap p x).trans
      (map_one (cotangentPulledBackRingSections g.geometric g.structureMap p))
  refine (congrArg (e.hom.val.app (op U)) he.symm).trans ?_
  change (e.inv ≫ e.hom).val.app (op U) _ = _
  rw [e.inv_hom_id]
  rfl
end HodgeAtoms
