module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_covering_for_fu
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.f_u_representable_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.api.R_map_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory ZeroObject Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The adjunction unit of the induced étale geometric morphism, at a sheafified
representable, evaluated at the unit section, is the inverse of the representable
inverse-image isomorphism. -/
theorem unitGeom_apply_eq_rhoInv {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (R : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    ((inducedEtaleGeometricMorphism φ hY hX).adj.unit.app
      ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj R))).hom.app (op R)
        (((sheafificationAdjunction (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).unit.app
          (yoneda.obj R)).app (op R) (𝟙 R)) =
      ((@inverse_image_sheafified_representable _ _ _ _
        (etaleTopology Y.toSchPseudofunctor) (etaleTopology X.toSchPseudofunctor)
        (sectionPairFunctor φ hY hX)
        (etaleSite_hasPullbacks Y.toSchPseudofunctor)
        (sectionPairFunctor_preservesPullbacks φ hY hX)
        (sectionPairCoveringForFu φ hY hX) R).inv) := by
  letI : HasBinaryProducts (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts Y hY
  letI : HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks Y.toSchPseudofunctor
  letI : PreservesLimitsOfShape (Discrete WalkingPair) (sectionPairFunctor φ hY hX) :=
    sectionPairFunctor_preservesBinaryProducts φ hY hX
  letI : PreservesLimitsOfShape WalkingCospan (sectionPairFunctor φ hY hX) :=
    sectionPairFunctor_preservesPullbacks φ hY hX
  letI := sectionPair_globalCoproductEpi φ hY hX
  let J := etaleTopology Y.toSchPseudofunctor
  let K := etaleTopology X.toSchPseudofunctor
  let U := sectionPairFunctor φ hY hX
  let geom := f_u J K U (sectionPairCoveringForFu φ hY hX)
  let e := inverse_image_sheafified_representable J K U (sectionPairCoveringForFu φ hY hX) R
  let yr := (presheafToSheaf J (Type (u + 1))).obj (yoneda.obj R)
  let s' : yr ⟶ geom.R.obj (geom.L.obj yr) :=
    ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
      (yonedaEquiv.symm (show (geom.R.obj (geom.L.obj yr)).obj.obj (op R) from e.inv))
  have he := (f_u_representable_eval J K U (sectionPairCoveringForFu φ hY hX)).2
    (geom.L.obj yr) R e.inv
  have ht : (geom.adj.homEquiv yr (geom.L.obj yr)).symm s' = 𝟙 _ := by
    apply (cancel_epi e.inv).1
    exact he.trans (Category.comp_id e.inv).symm
  have hs : s' = geom.adj.unit.app yr := by
    have hh := congrArg (geom.adj.homEquiv yr (geom.L.obj yr)) ht
    simp only [Equiv.apply_symm_apply, Adjunction.homEquiv_unit] at hh
    have hid : geom.R.map (𝟙 (geom.L.obj yr)) = 𝟙 _ := geom.R.map_id _
    rw [hid] at hh
    exact hh.trans (Category.comp_id (geom.adj.unit.app yr))
  have heval : s'.hom.app (op R)
      (((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj R)).app (op R) (𝟙 R)) =
      e.inv := by
    have hh : ((sheafificationAdjunction J (Type (u + 1))).homEquiv
      (yoneda.obj R) (geom.R.obj (geom.L.obj yr))) s' = yonedaEquiv.symm e.inv :=
      Equiv.apply_symm_apply _ _
    have hh' := congrArg (fun f => yonedaEquiv f) hh
    rw [Adjunction.homEquiv_unit] at hh'
    simp only [yonedaEquiv_apply, Equiv.apply_symm_apply, NatTrans.comp_app, types_comp_apply,
      ObjectProperty.ι_map, ObjectProperty.ι_obj] at hh'
    exact hh'
  rw [hs] at heval
  have hg : inducedEtaleGeometricMorphism φ hY hX = geom := by
    rw [inducedEtaleGeometricMorphism.eq_def]
  have hunit : HEq
      (((inducedEtaleGeometricMorphism φ hY hX).adj.unit.app yr).hom.app (op R)
        (((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj R)).app (op R) (𝟙 R)))
      ((geom.adj.unit.app yr).hom.app (op R)
        (((sheafificationAdjunction J (Type (u + 1))).unit.app (yoneda.obj R)).app (op R) (𝟙 R))) := by
    cases hg
    rfl
  have hinv : HEq e.inv ((@inverse_image_sheafified_representable _ _ _ _
        (etaleTopology Y.toSchPseudofunctor) (etaleTopology X.toSchPseudofunctor)
        (sectionPairFunctor φ hY hX)
        (etaleSite_hasPullbacks Y.toSchPseudofunctor)
        (sectionPairFunctor_preservesPullbacks φ hY hX)
        (sectionPairCoveringForFu φ hY hX) R).inv) := by
    rfl
  exact eq_of_heq (hunit.trans ((heq_of_eq heval).trans hinv))

set_option backward.isDefEq.respectTransparency false in
/-- The induced étale direct image acts on section-pair morphisms by postcomposition. -/
theorem inducedEtaleGeometricMorphism_R_map_app
    {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y)
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    {G H : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))} (c : G ⟶ H)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (t : (sectionPairFunctor φ hY hX).obj V ⟶ G) :
    ((inducedEtaleGeometricMorphism φ hY hX).R.map c).hom.app (op V) t = t ≫ c := by
  letI : HasBinaryProducts (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts Y hY
  letI : HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks Y.toSchPseudofunctor
  letI : PreservesLimitsOfShape (Discrete WalkingPair) (sectionPairFunctor φ hY hX) :=
    sectionPairFunctor_preservesBinaryProducts φ hY hX
  letI : PreservesLimitsOfShape WalkingCospan (sectionPairFunctor φ hY hX) :=
    sectionPairFunctor_preservesPullbacks φ hY hX
  letI := sectionPair_globalCoproductEpi φ hY hX
  exact @f_u_R_map_app _ _ _ _ (etaleTopology Y.toSchPseudofunctor)
    (etaleTopology X.toSchPseudofunctor) (sectionPairFunctor φ hY hX)
    (etaleSite_hasBinaryProducts Y hY) (etaleSite_hasPullbacks Y.toSchPseudofunctor)
    (sectionPairFunctor_preservesBinaryProducts φ hY hX)
    (sectionPairFunctor_preservesPullbacks φ hY hX)
    (sectionPairCoveringForFu φ hY hX) (sectionPair_globalCoproductEpi φ hY hX)
    G H c V t


set_option backward.isDefEq.respectTransparency false in
/-- For the induced étale geometric morphism `g` of `φ : X ⟶ Y`, the inverse image of the
sheafified representable at `V` is naturally the section-pair sheaf of `V`; through this
identification, evaluating a direct-image section given by a morphism `x` out of the
section-pair sheaf at a section pair is evaluating `x` at it. -/
theorem exists_sheafifiedRepresentableIso_inducedEtale {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X) :
    ∃ ι : yoneda ⋙ presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1)) ⋙
        (inducedEtaleGeometricMorphism φ hY hX).L ≅ sectionPairFunctor φ hY hX,
      (∀ {G : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))}
        (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (x : (sectionPairFunctor φ hY hX).obj V ⟶ G)
        (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (sp : ((sectionPairFunctor φ hY hX).obj V).obj.obj (op W)),
        evaluateDirectImageSection (inducedEtaleGeometricMorphism φ hY hX)
          ((ι.inv.app V).hom.app (op W) sp) x = x.hom.app (op W) sp) ∧
      ∀ V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
        ι.inv.app V =
          ((Presheaf.isExtensionAlongULiftYoneda.{u + 1} (sectionPairFunctor φ hY hX)).inv.app V ≫
            (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor φ hY hX)).map
              ((uliftYonedaIsoYoneda.{u + 1, u + 1}).hom.app V) ≫
            (uliftYoneda.{u + 1}.leftKanExtension (sectionPairFunctor φ hY hX)).map
              ((sheafificationAdjunction (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).unit.app
                (yoneda.obj V)) :
            (sectionPairFunctor φ hY hX).obj V ⟶ (inducedEtaleGeometricMorphism φ hY hX).L.obj
              ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
                (yoneda.obj V))) := by
  letI : HasBinaryProducts (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts Y hY
  letI : HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks Y.toSchPseudofunctor
  letI : PreservesLimitsOfShape (Discrete WalkingPair) (sectionPairFunctor φ hY hX) :=
    sectionPairFunctor_preservesBinaryProducts φ hY hX
  letI : PreservesLimitsOfShape WalkingCospan (sectionPairFunctor φ hY hX) :=
    sectionPairFunctor_preservesPullbacks φ hY hX
  letI := sectionPair_globalCoproductEpi φ hY hX
  let J := etaleTopology Y.toSchPseudofunctor
  let K := etaleTopology X.toSchPseudofunctor
  let U := sectionPairFunctor φ hY hX
  let η := fun V => @inverse_image_sheafified_representable _ _ _ _ J K U
    (etaleSite_hasPullbacks Y.toSchPseudofunctor)
    (sectionPairFunctor_preservesPullbacks φ hY hX)
    (sectionPairCoveringForFu φ hY hX) V
  refine ⟨NatIso.ofComponents η (fun {V V'} k => ?_), ?_⟩
  · have h := (f_u_representable_eval J K U (sectionPairCoveringForFu φ hY hX)).1 k
    rw [← h, Iso.hom_inv_id_assoc]
    rfl
  · refine ⟨?_, ?_⟩
    · intro G V x W sp
      have h := (f_u_representable_eval J K U (sectionPairCoveringForFu φ hY hX)).2 G V x
      exact congrArg (fun f => f.hom.app (op W) sp) h
    · intro V
      exact inverse_image_sheafified_representable_inv J K U (sectionPairCoveringForFu φ hY hX) V

end HodgeAtoms.Stack
