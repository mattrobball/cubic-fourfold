module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_on_composite_scheme_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_trace_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.pullback_shift_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.trace_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_perfect_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_cartesian_base_change_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.internal_dual_comparison
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.image_descent
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

/-- The comparison of derived sections is the Cartesian base-change
mate followed by the identification of the pulled coefficient. -/
theorem bigJFixed_arm_mate {M U N P Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hN : IsDeligneMumford N)
    (hP : IsDeligneMumford P) {π : StackInGroupoids.Hom U M}
    (F : StackInGroupoids.Hom U Y) {k : StackInGroupoids.Hom P U}
    {ϖ : StackInGroupoids.Hom P N} {g : StackInGroupoids.Hom N M}
    (sq : TwoCartesianSquareAt (Y := P.toSchPseudofunctor) π g k ϖ)
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; k.vcomp F, G))
    (Z : D[Y]) :
    mapBaseChange hM hU hP hY π F k hN (cartesianSquareCell sq).symm ε Z =
      nodalCartesianDerivedComparison sq hU hM hP hN ((dmStackDerivedPullback F hY hU).obj Z) ≫
      (R*(ϖ,hN,hP)).map ((dmDerivedPullbackCompIso F k hY hU hP).inv.app Z ≫
        (dmEtaleDerivedTwoMorphism hY hP ε).hom.app Z) := by
  let A := (dmStackDerivedPullback F hY hU).obj Z
  have htwo : (dmEtaleDerivedTwoMorphism hM hP (cartesianSquareCell sq).symm).hom.app
        ((R*(π,hM,hU)).obj A) =
      (dmEtaleDerivedTwoMorphism hM hP (cartesianSquareCell sq)).inv.app
        ((R*(π,hM,hU)).obj A) := by
    have h1 := dmEtaleDerivedTwoMorphism_trans_app hM hP (cartesianSquareCell sq)
      (cartesianSquareCell sq).symm ((R*(π,hM,hU)).obj A)
    rw [show cartesianSquareCell sq ≪≫ (cartesianSquareCell sq).symm = Iso.refl _
        from Iso.ext (Iso.hom_inv_id _),
      dmEtaleDerivedTwoMorphism_refl_app] at h1
    have h2 := congrFun (congrArg NatTrans.app
      (Iso.hom_inv_id (dmEtaleDerivedTwoMorphism hM hP (cartesianSquareCell sq))))
      ((R*(π,hM,hU)).obj A)
    simp only [NatTrans.comp_app, NatTrans.id_app] at h2
    exact (cancel_epi ((dmEtaleDerivedTwoMorphism hM hP (cartesianSquareCell sq)).hom.app
      ((R*(π,hM,hU)).obj A))).mp (h1.symm.trans h2.symm)
  have hmate : (ringedToposTotalLeftPullback Ret[N] Ret[P]
        (inducedEtaleRingedToposMorphism ϖ hN hP)).map
        (nodalCartesianDerivedComparison sq hU hM hP hN A) ≫
      (adj(ϖ,hN,hP)).counit.app ((dmStackDerivedPullback k hU hP).obj A) =
      (dmDerivedPullbackCompIso g ϖ hM hN hP).inv.app ((R*(π,hM,hU)).obj A) ≫
        (dmEtaleDerivedTwoMorphism hM hP (cartesianSquareCell sq).symm).hom.app
          ((R*(π,hM,hU)).obj A) ≫
        (dmDerivedPullbackCompIso π k hM hU hP).hom.app ((R*(π,hM,hU)).obj A) ≫
        (dmStackDerivedPullback k hU hP).map ((adj(π,hM,hU)).counit.app A) := by
    rw [nodalCartesianDerivedComparison_def, dmDerivedBaseChangeComparisonOfCell_eq,
      mateEquiv_counit]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, ← htwo, Category.assoc]
  let v := (dmDerivedPullbackCompIso F k hY hU hP).inv.app Z ≫
    (dmEtaleDerivedTwoMorphism hY hP ε).hom.app Z
  apply ((adj(ϖ,hN,hP)).homEquiv _ _).symm.injective
  rw [mapBaseChange_eq, Equiv.symm_apply_apply, mapEvaluation_eq]
  rw [Adjunction.homEquiv_symm_apply]
  have nc := (adj(ϖ,hN,hP)).counit.naturality v
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj] at nc
  dsimp only [A] at hmate
  rw [Functor.map_comp, Category.assoc, nc, reassoc_of% hmate]
  simp only [v, Category.assoc, Iso.trans_hom, NatTrans.comp_app]

variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {C M : StackOver S}
variable {π : StackInGroupoids.Hom C.X M.X}
variable {actC : DmStackGroupAction (G := G) C.X C.toBase}
variable {actM : DmStackGroupAction (G := G) M.X M.toBase}
variable (m : EquivariantDmStackMorphism C.X M.X C.toBase M.toBase π actC actM)

variable (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
variable (hGC : IsDeligneMumford (groupSchemeActionProduct G C).X)
variable (hGM : IsDeligneMumford (groupSchemeActionProduct G M).X)
variable (sq : DmActionCartesianSquares m)
local notation "Sq[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p


set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency true in
/-- Descent of the actual complex of sections along the arm, with its
comparison written using the two base changes of the universal map. -/

theorem bigJFixed_arm_descent {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (F : StackInGroupoids.Hom C.X Y) (Z : D[Y]) :
    let K := (dmStackDerivedPullback F hY hC).obj Z
    let pr : StackInGroupoids.Hom (groupSchemeActionProduct G C).X C.X := groupSchemeActionProjectionPseudofunctor G C
    let N : StackInGroupoids.{0} := (groupSchemeActionProduct G C).X
    ∀ {P R : StackInGroupoids.Hom N Y}
      (ε : Cell(N,Y; pr.vcomp F,P)) (δ : Cell(N,Y; actC.smul.vcomp F,R))
    (hZ : IsDeligneMumford (tripDom (G := G) C.toBase))
    (hW : IsDeligneMumford (tripDom (G := G) M.toBase))
    (D : EquivariantActionGroupoidDescent S G hC actC K hGC
      (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _))
    (cy : actM.faceDrop.vcomp actM.smul = (actM.assoc.vcomp actM.actWhisker).vcomp
      (groupSchemeActionProjectionPseudofunctor G M))
    [IsIso (nodalCartesianDerivedComparison sq.projection hC hM hGC hGM K)]
    [IsIso (nodalCartesianDerivedComparison sq.action hC hM hGC hGM K)]
    (hm : ∀ (r : StackInGroupoids.Hom (tripDom (G := G) C.toBase) (tripDom (G := G) M.toBase))
      (V : Sq[(tripDom (G := G) C.toBase).toSchPseudofunctor;
        actC.mulWhisker.vcomp actC.smul, r; π, actM.mulWhisker.vcomp actM.smul]),
      Mono (nodalCartesianDerivedComparison V hC hM hZ hW K))
    (hq : IsDmSmallQcoh hM
      ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hC)).obj K)),
    let b := (dmDerivedPullbackCompIso F pr hY hC hGC).symm ≪≫ dmEtaleDerivedTwoMorphism hY hGC ε
    let a := (dmDerivedPullbackCompIso F actC.smul hY hC hGC).symm ≪≫ dmEtaleDerivedTwoMorphism hY hGC δ
    let χ := b.inv.app Z ≫ D.descentIso.hom ≫ a.hom.app Z
    ∃ d : EquivariantActionGroupoidDescent S G hM actM ((R*(π,hM,hC)).obj K)
        hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _),
      d.descentIso.hom ≫ mapBaseChange hM hC hGC hY π F actC.smul hGM
          (cartesianSquareCell sq.action).symm δ Z =
        mapBaseChange hM hC hGC hY π F pr hGM (cartesianSquareCell sq.projection).symm ε Z ≫
          (R*(m.onProduct,hGM,hGC)).map χ := by
  intro K pr N P R ε δ hZ hW D cy hp ha hm hq b a χ
  obtain ⟨d, hd⟩ := exists_directImageDescent (C := C) (M := M) m hC hM hGC hGM sq K hZ hW D cy hm hq
  refine ⟨d, ?_⟩
  dsimp only [pr]
  rw [bigJFixed_arm_mate, hd]
  erw [bigJFixed_arm_mate hY hM hC hGM hGC F sq.projection ε Z]
  let L := R*(m.onProduct,hGM,hGC)
  have he := (dmActionDirectImageMarker (C := C) (M := M) m hC hM hGC hGM sq K D.descentIso).property
  let v := nodalCartesianDerivedComparison sq.projection hC hM hGC hGM K
  erw [← Category.assoc, he]
  change (v ≫ L.map D.descentIso.hom) ≫ L.map (a.hom.app Z) = (v ≫ L.map (b.hom.app Z)) ≫ L.map χ
  rw [Category.assoc, Category.assoc v (L.map (b.hom.app Z))]
  erw [← L.map_comp D.descentIso.hom (a.hom.app Z), ← L.map_comp (b.hom.app Z) χ]
  have h : b.hom.app Z ≫ χ = D.descentIso.hom ≫ a.hom.app Z := by
    unfold χ
    rw [Iso.hom_inv_id_app_assoc]
  exact congrArg (fun f => nodalCartesianDerivedComparison sq.projection hC hM hGC hGM K ≫ L.map f) h.symm

end HodgeAtoms.Stack
