module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

section
universe w
variable {D : Type w} [SmallCategory D] {K : GrothendieckTopology D}

/-- The map out of the sheaf represented by `U` that classifies a section `t`
takes the tautological section to `t`. -/
theorem sheafifiedYoneda_symm_tautological (F : Sheaf K (Type w)) {U : D}
    (t : F.obj.obj (op U)) :
    (((sheafificationAdjunction K (Type w)).homEquiv (yoneda.obj U) F).symm
        (yonedaEquiv.symm t)).hom.app (op U)
      (((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj U)).app (op U) (𝟙 U)) = t := by
  have h := ((sheafificationAdjunction K (Type w)).homEquiv (yoneda.obj U) F).apply_symm_apply
    (yonedaEquiv.symm t)
  rw [Adjunction.homEquiv_unit] at h
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h (op U)) (𝟙 U)
  refine Eq.trans h₁ ?_
  exact yonedaEquiv.apply_symm_apply t

/-- For the identity morphism of a site, evaluating a section at the
tautological point returns the section. -/
theorem evaluateDirectImageSection_tautological (F : Sheaf K (Type w)) {U : D}
    (t : F.obj.obj (op U)) :
    evaluateDirectImageSection (F := F) (GeometricMorphism.id K)
      (((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj U)).app (op U) (𝟙 U)) t =
      t := by
  have h := evaluateDirectImageSection_transpose (g := GeometricMorphism.id K)
    (X := F) (Y := F) (𝟙 F) (V := U) (U := U)
    (((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj U)).app (op U) (𝟙 U)) t
  exact h.trans (sheafifiedYoneda_symm_tautological F t)

end

section
universe u
variable {D : Type (u + 1)} [SmallCategory D] {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {S T : Sheaf K CommRingCat.{u + 1}}

/-- For a change of structure sheaf on one site, the adjoint of a module map is
the map applied to the pulled back section at the tautological point. -/
theorem modulePullback_homEquiv_tautological (β : S ⟶ T)
    (N : SheafOfModules.{u + 1} (ringCatSheaf S)) (Q : SheafOfModules.{u + 1} (ringCatSheaf T))
    (k : (modulePullback S T (ringedToposMorphismOfRingMap β)).obj N ⟶ Q) {U : D}
    (y : N.val.obj (op U)) :
    ((((modulePullbackDirectImageAdjunction S T (ringedToposMorphismOfRingMap β)).homEquiv
      N Q) k).val.app (op U)).hom y =
      (k.val.app (op U)).hom (modulePullbackPointValue (ringedToposMorphismOfRingMap β) N
        (((sheafificationAdjunction K (Type (u + 1))).unit.app (yoneda.obj U)).app
          (op U) (𝟙 U)) y) :=
  (evaluateDirectImageSection_tautological
    ((SheafOfModules.toSheaf (ringCatSheaf T) ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q) _).symm.trans
    (evaluateDirectImageSection_homEquiv (ringedToposMorphismOfRingMap β) N Q k _ y)

end

end HodgeAtoms.Stack
