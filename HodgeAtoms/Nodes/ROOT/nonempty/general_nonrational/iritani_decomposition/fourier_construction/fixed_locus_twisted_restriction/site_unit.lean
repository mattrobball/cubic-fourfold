module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity_underlying_transpose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedSquare_of_transpose_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialRingedToposMorphism_underlying_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.site_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_pull_unit
public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite

local notation "Ringed" a:arg =>
  ringedToposMorphism a (pullbackFunctor_isSiteMorphism a)

private theorem pushUnitRight {C D : Type 1} [Category.{1} C] [Category.{1} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (F : C ⥤ D) (G : D ⥤ D) (e : G ≅ 𝟭 _)
    [Functor.IsContinuous F J K] [Functor.IsContinuous G K K] :
    Functor.sheafPushforwardContinuousComp'
      (Functor.isoWhiskerLeft F e ≪≫ F.rightUnitor) (Type 1) J K K =
    Functor.isoWhiskerRight (Functor.sheafPushforwardContinuousId' e (Type 1) K)
      (F.sheafPushforwardContinuous (Type 1) J K) ≪≫
      (F.sheafPushforwardContinuous (Type 1) J K).leftUnitor := by
  apply Iso.ext
  ext A U x
  simp only [Functor.sheafPushforwardContinuousComp'_hom_app_hom_app,
    Iso.trans_inv, Functor.rightUnitor_inv_app, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Category.id_comp]
  rfl

private theorem pushUnitLeft {C D : Type 1} [Category.{1} C] [Category.{1} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (F : C ⥤ D) (G : C ⥤ C) (e : G ≅ 𝟭 _)
    [Functor.IsContinuous F J K] [Functor.IsContinuous G J J] :
    Functor.sheafPushforwardContinuousComp'
      (Functor.isoWhiskerRight e F ≪≫ F.leftUnitor) (Type 1) J J K =
    Functor.isoWhiskerLeft (F.sheafPushforwardContinuous (Type 1) J K)
      (Functor.sheafPushforwardContinuousId' e (Type 1) J) ≪≫
      (F.sheafPushforwardContinuous (Type 1) J K).rightUnitor := by
  apply Iso.ext
  ext A U x
  simp only [Functor.sheafPushforwardContinuousComp'_hom_app_hom_app,
    Iso.trans_inv, Functor.leftUnitor_inv_app, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, Category.id_comp]
  rfl

private theorem siteLift (X : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0})
    (e : pullbackFunctor (𝟙 X) ≅ 𝟭 _)
    (he : ∀ U, (e.hom.app U).hom.left.hom =
      pullback.snd ((𝟙 X : X ⟶ X).app U.obj.right).hom U.obj.hom.hom) :
    letI := (pullbackFunctor_isSiteMorphism (𝟙 X)).1
    ∃ z : Sheaf.RingedToposMorphism.Iso (Ringed (𝟙 X)) (Sheaf.RingedToposMorphism.id (structureSheaf X)),
      z.toGeometricIso.beta = Functor.sheafPushforwardContinuousId' e (Type 1) (topology X) := by
  let ha :=  pullbackFunctor_isSiteMorphism (𝟙 X)
  let := ha.1
  let := ha.2
  let a : X ⟶ X := 𝟙 X
  let lift := commRingUniverseLift.{0, 1}
  let T := ((pullbackFunctor a).sheafPushforwardContinuous CommRingCat.{1}
    (topology X) (topology X)).obj (structureSheaf X)
  let h : structurePresheaf X ⋙ lift ⟶ T.obj :=
    Functor.whiskerRight (structurePresheafMap a) lift ≫
      Functor.whiskerLeft (pullbackFunctor a).op
        (toSheafify (topology X) (structurePresheaf X ⋙ lift))
  let j := (sheafificationAdjunction (topology X) CommRingCat.{1}).homEquiv
    (structurePresheaf X ⋙ lift) T
  let i := Functor.sheafPushforwardContinuousId' e CommRingCat.{1} (topology X)
  have hi : j.symm h = i.inv.app (structureSheaf X) := by
    apply j.injective
    rw [Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext U
    change lift.map ((structurePresheafMap a).app U) ≫ _ =
      (toSheafify (topology X) (structurePresheaf X ⋙ lift)).app U ≫
        (structureSheaf X).obj.map (e.hom.app U.unop).op
    have hw : (structurePresheafMap a).app U =
        (structurePresheaf X).map (e.hom.app U.unop).op := by
      rw [structurePresheafMap_app, ← he U.unop]
      rfl
    rw [hw]
    exact (toSheafify (topology X) (structurePresheaf X ⋙ lift)).naturality _

  have hs : simplicialStructureSheafMap a = i.inv.app (structureSheaf X) := by
    rw [simplicialStructureSheafMap_def, ringedToposMorphism_structureMap_transpose]
    erw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hi
  let β := Functor.sheafPushforwardContinuousId' e (Type 1) (topology X)
  refine ringedSquare_of_transpose_eq (Ringed a) (Sheaf.RingedToposMorphism.id (structureSheaf X)) β ?_
  dsimp only
  erw [Sheaf.RingedToposMorphism.id_underlying_transpose, Category.id_comp]
  ext U x
  have heq := simplicialRingedToposMorphism_underlying_transpose a U x
  rw [hs] at heq
  exact heq.symm

private theorem siteTransport {X Y Z : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}}
    (a : X ⟶ Y) (b : Z ⟶ X) (m q : Z ⟶ Y)
    (w : m = q) (c : pullbackFunctor a ⋙ pullbackFunctor b ≅ pullbackFunctor q)
    (d : pullbackFunctor a ⋙ pullbackFunctor b ≅ pullbackFunctor m)
    (hc : c ≪≫ eqToIso (congrArg (fun f : Z ⟶ Y => pullbackFunctor f) w.symm) = d) :
    letI := (pullbackFunctor_isSiteMorphism a).1
    letI := (pullbackFunctor_isSiteMorphism b).1
    letI := (pullbackFunctor_isSiteMorphism m).1
    letI := (pullbackFunctor_isSiteMorphism q).1
    eqToIso (congrArg (fun k => (Ringed k).geometric.R) w) ≪≫
        (Functor.sheafPushforwardContinuousComp' c (Type 1)
          (topology Y) (topology X) (topology Z)).symm =
      (Functor.sheafPushforwardContinuousComp' d (Type 1)
        (topology Y) (topology X) (topology Z)).symm := by
  subst q
  simp only [eqToIso_refl, Iso.trans_refl] at hc
  subst d
  exact Iso.refl_trans _

/-- The identity isomorphism on the ringed total étale site satisfies
both unit laws with the prescribed simplicial composition isomorphisms. -/
theorem bigJFixed_site_unit (X : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}) :
    ∃ z : Sheaf.RingedToposMorphism.Iso (Ringed (𝟙 X)) (Sheaf.RingedToposMorphism.id (structureSheaf X)),
      (∀ {Y} (a : X ⟶ Y),
        let σ := (ringedToposMorphism_comp_iso a (𝟙 X) a (Category.id_comp _).symm).choose
        (σ.trans (ringedToposCompWhiskerSecondIso (Ringed a) z)).trans
          (Sheaf.RingedToposMorphism.rightUnitor (Ringed a)) =
            Sheaf.RingedToposMorphism.Iso.refl _) ∧
      (∀ {Y} (b : Y ⟶ X),
        let σ := (ringedToposMorphism_comp_iso (𝟙 X) b b (Category.comp_id _).symm).choose
        (σ.trans (ringedToposCompWhiskerFirstIso z (Ringed b))).trans
          (Sheaf.RingedToposMorphism.leftUnitor (Ringed b)) =
            Sheaf.RingedToposMorphism.Iso.refl _) := by
  obtain ⟨e,he,right,left⟩ := bigJFixed_site_pull_unit X
  obtain ⟨z,hz⟩ := siteLift X e he
  refine ⟨z,?_,?_⟩
  · intro Y a σ
    apply bigJFixed_site_right
    rw [hz]
    refine (ringedToposMorphism_comp_iso a (𝟙 X) a (Category.id_comp _).symm).choose_spec.trans ?_
    refine (siteTransport a (𝟙 X) a _ (Category.id_comp _).symm _ _ (right a)).trans ?_
    let := (pullbackFunctor_isSiteMorphism a).1
    let := (pullbackFunctor_isSiteMorphism (𝟙 X)).1
    exact congrArg Iso.symm (pushUnitRight (topology Y) (topology X)
      (pullbackFunctor a) (pullbackFunctor (𝟙 X)) e)
  · intro Y b σ
    apply bigJFixed_site_left
    rw [hz]
    refine (ringedToposMorphism_comp_iso (𝟙 X) b b (Category.comp_id _).symm).choose_spec.trans ?_
    refine (siteTransport (𝟙 X) b b _ (Category.comp_id _).symm _ _ (left b)).trans ?_
    let := (pullbackFunctor_isSiteMorphism b).1
    let := (pullbackFunctor_isSiteMorphism (𝟙 X)).1
    exact congrArg Iso.symm (pushUnitLeft (topology X) (topology Y)
      (pullbackFunctor b) (pullbackFunctor (𝟙 X)) e)

end HodgeAtoms.Stack
