module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_quotient_bc
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.degreeRestriction_module_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivation_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_topos_cotangent_differential_of_square
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open SimplicialSpaceEtaleSite

universe u



local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "Incl" D:arg n:arg => SimplicialSpaceEtaleSite.degreeInclusion D n
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
local notation "EtMap" X:arg Y:arg f:arg =>
  inducedEtaleRingedToposMorphism (SpaceMap f)
    (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)


local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)





local notation "Tot" X:arg => SimplicialSpaceEtaleSite.structureSheaf X
local notation "Top" X:arg => SimplicialSpaceEtaleSite.topology X

set_option backward.isDefEq.respectTransparency false in
/-- A degreewise cartesian square identifies relative differentials on
the total sites, by testing on differential generators in each degree. -/
theorem simplicialDifferentials_cartesian_baseChange
    {W U S Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ S) (p₁ : W ⟶ Y) (p₂ : W ⟶ U) (l : Y ⟶ S)
    (ht : p₁ ≫ l = p₂ ≫ t)
    (hc : ∀ k, @IsTwoCartesian (ofAlgSpace (W.obj k)) (ofAlgSpace (U.obj k))
      (ofAlgSpace (Y.obj k)) (ofAlgSpace (S.obj k))
      (SpaceMap (p₂.app k)) (SpaceMap (p₁.app k)) (SpaceMap (t.app k)) (SpaceMap (l.app k))) :
    let g := Ringed p₂
    let M := (sheafDifferentialPair (Ringed t).structureMap).1
    let N := (sheafDifferentialPair (Ringed p₁).structureMap).1
    let L := modulePullback (Tot U) (Tot W) g
    ∃ f : L.obj M ⟶ N, IsIso f ∧
      (∀ (V : SimplicialSpaceEtaleSite U) (Z : SimplicialSpaceEtaleSite W)
        (a : (g.geometric.L.obj ((presheafToSheaf (Top U) (Type (u+1))).obj
          (yoneda.obj V))).obj.obj (op Z)) (b : (Tot U).obj.obj (op V)),
        f.val.app (op Z) (modulePullbackPointValue g M a
          ((sheafDifferentialPair (Ringed t).structureMap).2.d b)) =
        (sheafDifferentialPair (Ringed p₁).structureMap).2.d
          (cotangentPulledBackRingSections g.geometric g.structureMap a b)) := by
  intro g M₀ N L
  obtain ⟨e, _⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_square_iso t p₂ l p₁ ht.symm
  let r := RingedToposMorphism.squareBaseRingMap (Ringed t) (Ringed p₁) (Ringed l) g e
  obtain ⟨m, _, hm⟩ := exists_ringedToposCotangentDifferential (Ringed t).structureMap
    (Ringed p₁).structureMap g r.val r.property
  let f := ((modulePullbackDirectImageAdjunction _ _ g).homEquiv M₀ N).symm m
  have hf : (∀ (V : SimplicialSpaceEtaleSite U) (Z : SimplicialSpaceEtaleSite W)
        (a : (g.geometric.L.obj ((presheafToSheaf (Top U) (Type (u+1))).obj
          (yoneda.obj V))).obj.obj (op Z)) (b : (Tot U).obj.obj (op V)),
        f.val.app (op Z) (modulePullbackPointValue g M₀ a
          ((sheafDifferentialPair (Ringed t).structureMap).2.d b)) =
        (sheafDifferentialPair (Ringed p₁).structureMap).2.d
          (cotangentPulledBackRingSections g.geometric g.structureMap a b)) := by
    intro V Z a b
    refine (evaluateDirectImageSection_homEquiv g M₀ N f a
      ((sheafDifferentialPair (Ringed t).structureMap).2.d b)).symm.trans ?_
    have hf : (modulePullbackDirectImageAdjunction _ _ g).homEquiv M₀ N f = m :=
      Equiv.apply_symm_apply _ _
    rw [hf]
    exact hm V Z a b
  refine ⟨f, ?_, hf⟩
  apply isIso_of_forall_degreeInclusion_isIso_app
  intro k V
  let M := (sheafDifferentialPair (Ringed t).structureMap).1
  let θ := (exists_degreePullbackIso_pointValue p₂ k).choose
  let i := (degreeRestriction_sheafDifferentialPair_iso_derivation t k).choose
  let i' := (degreeRestriction_sheafDifferentialPair_iso_derivation p₁ k).choose
  let F := θ.hom.app M ≫ (degreeModuleRestriction W k).map f
  have H := isIso_of_relative_quotient_generators
    (algebraicSpace_isDeligneMumford (S.obj k)) (algebraicSpace_isDeligneMumford (U.obj k))
    (algebraicSpace_isDeligneMumford (Y.obj k)) (algebraicSpace_isDeligneMumford (W.obj k))
    (SpaceMap (t.app k)) (SpaceMap (p₁.app k)) (SpaceMap (p₂.app k)) (SpaceMap (l.app k)) (hc k)
    (𝟙 _) (𝟙 _) i.symm i'.symm
    (fun (V : Chart (U.obj k)) (b : (Ring (U.obj k)).obj.obj (op V)) =>
      (degreeRestriction_sheafDifferentialPair_iso_derivation t k).choose.inv.val.app (op V)
        ((sheafDifferentialPair (EtMap (U.obj k) (S.obj k) (t.app k)).structureMap).2.d b))
    (fun (V : Chart (W.obj k)) (b : (Ring (W.obj k)).obj.obj (op V)) =>
      (degreeRestriction_sheafDifferentialPair_iso_derivation p₁ k).choose.inv.val.app (op V)
        ((sheafDifferentialPair (EtMap (W.obj k) (Y.obj k) (p₁.app k)).structureMap).2.d b)) (fun _ _ => rfl) (fun _ _ => rfl)
    F F (by rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
    (simplicialFace_degree_generator t p₁ p₂ k f hf)
  have h : IsIso ((degreeModuleRestriction W k).map f) :=
    (isIso_comp_left_iff (θ.hom.app M) _).mp H
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply (degreeModuleRestriction_map_val_app_bijective_iff k f V).mp
  apply (ConcreteCategory.isIso_iff_bijective _).mp
  let g₁ := (degreeModuleRestriction W k).map f
  refine ⟨(inv g₁).val.app (op V), ?_, ?_⟩
  · exact congrArg (fun m => m.val.app (op V)) (IsIso.hom_inv_id g₁)
  · exact congrArg (fun m => m.val.app (op V)) (IsIso.inv_hom_id g₁)

end HodgeAtoms.Stack
