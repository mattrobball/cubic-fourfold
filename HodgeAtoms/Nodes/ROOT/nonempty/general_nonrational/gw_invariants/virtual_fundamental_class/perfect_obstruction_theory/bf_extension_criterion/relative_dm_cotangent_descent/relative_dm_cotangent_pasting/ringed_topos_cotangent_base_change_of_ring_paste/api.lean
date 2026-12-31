module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.dm_lift_of_ring_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.cotangent_map_ring_square
public import StacksFrontier.Cotangent.SheavesOfRings.FundamentalTriangle

public section

open Stacks.Deformation (AlgebraExtension)

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)
set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (schemeStack_isDeligneMumford _)
    (schemeStack_isDeligneMumford _)
set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

open scoped Bicategory Pseudofunctor.StrongTrans

local notation "D(" X ")" => schemeStack_isDeligneMumford X
local notation "Rep(" X ")" => StackInGroupoids.toSchPseudofunctor (schemeStack X)


set_option backward.isDefEq.respectTransparency false in
theorem affineObstruction_ring_lift_square
    {U V Y : Scheme.{u}} [IsAffine U] (a : U ⟶ Y)
    (j : U ⟶ V) (hj : IsSquareZeroThickening j) :
  let G := inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id (Rep(U))) (D(U)) (D(U))
  let φ : (ringedInverseImage G.geometric).obj
      ((ringedInverseImage (Morph a).geometric).obj (Struct Y)) ⟶ Struct U :=
    (ringedInverseImage G.geometric).map (Morph a).structureMap ≫ G.structureMap
  ∀ t : (ringedInverseImage G.geometric).obj
        ((ringedInverseImage (Morph a).geometric).obj (Struct Y)) ⟶
        (ringedInverseImage (Morph j).geometric).obj (Struct V),
    t ≫ (Morph j).structureMap = φ →
    ∃ (b : V ⟶ Y) (γ : (show Rep(U) ⟶ Rep(Y) from schemeStackMap a) ≅ schemeStackMap j ≫ schemeStackMap b),
      t = (RingedToposMorphism.squareBaseRingMap (Morph a) (Morph j) (Morph b) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id (Rep(U))) (D(U)) (D(U)))
    ((ringedToposIsoSymm (etaleRingedToposCompositionIso (schemeStackMap a) (𝟙 (Rep(U)))
      (D(Y)) (D(U)) (D(U)))).trans
      ((etaleRingedToposTwoCellIso (D(Y)) (D(U))
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (schemeStackMap a) ≪≫ γ)).trans
      (etaleRingedToposCompositionIso (schemeStackMap b) (schemeStackMap j)
        (D(Y)) (D(V)) (D(U)))))).1 := by
  intro G φ t ht
  have : IsClosedImmersion j := hj.1
  let g : Rep(U) ⟶ Rep(Y) := 𝟙 (Rep(U)) ≫ schemeStackMap a
  let c := etaleRingedToposCompositionIso (schemeStackMap a) (𝟙 (Rep(U))) (D(Y)) (D(U)) (D(U))
  let k := RingedToposMorphism.inverseImageTwoMorphismComparison c.toGeometricIso
  let l := RingedToposMorphism.inverseImageCompositionComparison (Morph a).geometric G.geometric
  let s := k.hom.app (Struct Y) ≫ l.hom.app (Struct Y) ≫ t
  have hs : s ≫ (Morph j).structureMap =
      (inducedEtaleRingedToposMorphism g (D(Y)) (D(U))).structureMap := by
    unfold s
    rw [Category.assoc, Category.assoc, ht]
    exact c.structureMap_compat
  obtain ⟨M, ρ, hρ⟩ := affineObstruction_ring_lift_cell (Y := schemeStack Y) (D(Y)) j
    ⟨2, hj.2⟩ g s hs
  obtain ⟨b, rfl, -⟩ := schemeStackHom_representation M
  let u₀ := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (schemeStackMap a)
  refine ⟨b, u₀.symm ≪≫ ρ, ?_⟩
  have hu : u₀ ≪≫ u₀.symm ≪≫ ρ = ρ := by simp
  change t = (RingedToposMorphism.squareBaseRingMap (Morph a) (Morph j) (Morph b) G
    ((ringedToposIsoSymm c).trans ((etaleRingedToposTwoCellIso (D(Y)) (D(U))
      (u₀ ≪≫ u₀.symm ≪≫ ρ)).trans (etaleRingedToposCompositionIso
        (schemeStackMap b) (schemeStackMap j) (D(Y)) (D(V)) (D(U)))))).1
  rw [hu]
  let F := sheafCompose (etaleTopology (Rep(U))) (forget CommRingCat.{u+1})
  let A := (sheafCompose (etaleTopology (Rep(Y))) (forget CommRingCat.{u+1})).obj (Struct Y)
  have hs' : c.toGeometricIso.alpha.hom.app A ≫ F.map t = F.map s := by
    unfold s
    rw [F.map_comp, F.map_comp]
    have hl : F.map (l.hom.app (Struct Y)) = 𝟙 _ :=
      inverseImageComp_forget (Morph a).geometric G.geometric (Struct Y)
    rw [hl]
    exact congrArg (c.toGeometricIso.alpha.hom.app A ≫ ·) (Category.id_comp (F.map t)).symm
  apply F.map_injective
  refine Eq.trans ?_ (squareBaseRingMap_forget.{u+1} (Morph a) (Morph j) (Morph b) G
    ((ringedToposIsoSymm c).trans ((etaleRingedToposTwoCellIso (D(Y)) (D(U)) ρ).trans
      (etaleRingedToposCompositionIso (schemeStackMap b) (schemeStackMap j)
        (D(Y)) (D(V)) (D(U)))))).symm
  have h1 := congrArg (c.toGeometricIso.alpha.inv.app A ≫ ·) (hs'.trans hρ)
  rw [← Category.assoc, c.toGeometricIso.alpha.inv_hom_id_app, Category.id_comp] at h1
  rw [RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.trans_alpha,
    ringedToposIsoSymm_alpha]
  rw [← Category.assoc] at h1
  exact h1

end HodgeAtoms.Stack
