module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import Mathlib.CategoryTheory.Sites.Sheafification

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The canonical section pair of an algebraic-space morphism at identity
charts. -/
noncomputable def rcspbSpPair {A B : AlgSpace.{u}} (h : A ⟶ B) :
    (sectionPairPresheaf (ofPresheafHom h.hom) (identityChart B)
      (algebraicSpace_isDeligneMumford B)
      (algebraicSpace_isDeligneMumford A)).obj (op (identityChart A)) :=
  ⟨eqToHom (identityChart_underlying A) ≫ h ≫
    eqToHom (identityChart_underlying B).symm,
    eqToIso (by
      have keyBsymm : (ofPresheafHom (eqToHom (identityChart_underlying B).symm).hom).vcomp
            (identityChart B).v =
          Pseudofunctor.StrongTrans.id (ofAlgSpace B).toSchPseudofunctor := by
        rw [← rcspbOfPresheafHom_eqToHom_identityChart (A := B),
          ← ofPresheafHom_comp_algSpace]
        show ofPresheafHom (eqToHom (identityChart_underlying B).symm ≫
          eqToHom (identityChart_underlying B)).hom =
          Pseudofunctor.StrongTrans.id (ofAlgSpace B).toSchPseudofunctor
        rw [eqToHom_trans, eqToHom_refl]
        exact strongTrans_id_ofPresheafHom_algSpace.symm
      show (ofPresheafHom (((eqToHom (identityChart_underlying A)).hom ≫ h.hom) ≫
          (eqToHom (identityChart_underlying B).symm).hom)).vcomp (identityChart B).v =
        ((identityChart A).v).vcomp (ofPresheafHom h.hom)
      simp only [ofPresheafHom_comp_algSpace, strongTrans_vcomp_assoc]
      rw [keyBsymm, strongTrans_vcomp_id_algSpace,
        rcspbOfPresheafHom_eqToHom_identityChart])⟩

set_option backward.isDefEq.respectTransparency false in
/-- The canonical composite 2-cell for composable space maps over a stack. -/
noncomputable def rcspbAlphaCompGen {X : StackInGroupoids.{u}} (_hX : IsDeligneMumford X)
    {A A' A'' : AlgSpace.{u}}
    {v : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v' : (ofAlgSpace A').toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v'' : (ofAlgSpace A'').toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h : A' ⟶ A) (h' : A'' ⟶ A')
    (α : ofPresheafHom h.hom ≫ v ≅ v')
    (α' : ofPresheafHom h'.hom ≫ v' ≅ v'') :
    ofPresheafHom (h' ≫ h).hom ≫ v ≅ v'' :=
  Bicategory.whiskerRightIso (eqToIso (ofPresheafHom_comp_algSpace h'.hom h.hom)) _ ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ α ≪≫ α'

set_option backward.isDefEq.respectTransparency false in
/-- The canonical identity 2-cell for a space map over a stack. -/
noncomputable def rcspbAlphaIdGen {X : StackInGroupoids.{u}} (_hX : IsDeligneMumford X)
    {A : AlgSpace.{u}}
    {v : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor} :
    ofPresheafHom (𝟙 A.obj) ≫ v ≅ v :=
  Bicategory.whiskerRightIso (eqToIso strongTrans_id_ofPresheafHom_algSpace.symm) _ ≪≫
    Bicategory.leftUnitor _

set_option backward.isDefEq.respectTransparency false in
/-- The section pair obtained by pasting a section pair along the canonical
pair of a space map, transported along a specified 2-cell. -/
noncomputable def rcspbPastedPair {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {A A' : AlgSpace.{u}}
    {v : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v' : (ofAlgSpace A').toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h : A' ⟶ A) (α : ofPresheafHom h.hom ≫ v ≅ v')
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (s : (sectionPairPresheaf v V hX (algebraicSpace_isDeligneMumford A)).obj
      (op (identityChart A))) :
    (sectionPairPresheaf v' V hX (algebraicSpace_isDeligneMumford A')).obj
      (op (identityChart A')) :=
  (rcspbPairTransportIso hX (algebraicSpace_isDeligneMumford A') α V).hom.hom.app
    (op (identityChart A'))
    (@etaleCompositeSectionPair X (ofAlgSpace A) (ofAlgSpace A') v
      (ofPresheafHom h.hom) hX (algebraicSpace_isDeligneMumford A)
      (algebraicSpace_isDeligneMumford A') V (identityChart A)
      (identityChart A') s (rcspbSpPair h))

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of sections at the identity chart along a map of spaces over a
stack, at a specified 2-cell, through germs: the germ at the canonical
section pair of the map, the composition identification, and the two-cell
identification. -/
noncomputable def rcspbPB {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {A A' : AlgSpace.{u}}
    {v : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v' : (ofAlgSpace A').toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h : A' ⟶ A) (α : ofPresheafHom h.hom ≫ v ≅ v')
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    (y : ((inducedEtaleGeometricMorphism v hX
      (algebraicSpace_isDeligneMumford A)).L.obj F).obj.obj (op (identityChart A))) :
    ((inducedEtaleGeometricMorphism v' hX
      (algebraicSpace_isDeligneMumford A')).L.obj F).obj.obj (op (identityChart A')) :=
  ((rcspbTwoCellIso hX (algebraicSpace_isDeligneMumford A') α).app F).hom.hom.app
      (op (identityChart A'))
    (((rcspbCompIso hX (algebraicSpace_isDeligneMumford A)
        (algebraicSpace_isDeligneMumford A') v
        (ofPresheafHom h.hom)).inv.app F).hom.app
          (op (identityChart A'))
      (@rcspbGerm (ofAlgSpace A) (ofAlgSpace A') (ofPresheafHom h.hom)
        (algebraicSpace_isDeligneMumford A)
        (algebraicSpace_isDeligneMumford A')
        (identityChart A) (identityChart A')
        (rcspbSpPair h) _ y))

end HodgeAtoms.Stack
