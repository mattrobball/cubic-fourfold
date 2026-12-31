module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change_slice_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.degree_postcomp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.slice_data_with_extra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.universal_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.absolute_postcomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_inv_left.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.pot_transport_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.universal_square_base_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_composite_test_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.etale_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_obstruction_amplitude_of_universal_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_deligne_mumford_of_fiberwiseEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_between_squares.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.pot_target_iso.data

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite AlgebraicGeometry
open MonoidalCategory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] smallEtaleHasDerivedCategory
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] instCategoryDerivedCategory

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "BaseC" => Spec (CommRingCat.of ℂ)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Assemble compatible relative obstruction theories from a fibrewise equivalence
over the base and a Cartesian comparison of the universal lifts. -/
theorem stableMapRelativePOT_targetIso_of_square
    {Y Y' S : Scheme.{0}} (y : Y ⟶ S) (y' : Y' ⟶ S) [Smooth y] [Smooth y']
    (e : Y ≅ Y') (he : e.hom ≫ y' = y) (baseDim : ℤ)
    (M M' : StackOver S)
    (gL : StackInGroupoids.Hom M'.X M.X)
    (hgL : gL.vcomp M.toBase = M'.toBase) (hg : gL.IsFiberwiseEquiv)
    (B C : StackInGroupoids.{0})
    (p : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y) → Prop}
    {isTargetLift' : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom (twoFibreProductStack (gL.vcomp p) q) (schemeStack Y') → Prop}
    (D : StableMapRelativePOTData (U := twoFibreProductStack p q) y baseDim M p q
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q)
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q)
      (twoFibreProductComm p q) isTargetLift)
    (hlift :
    let π := TauCeti.Stack.twoFiberProduct.fst.{1,0} p q
    let π' := TauCeti.Stack.twoFiberProduct.fst.{1,0} (gL.vcomp p) q
    let ρ := TauCeti.Stack.twoFiberProduct.snd.{1,0} p q
    let ρ' := TauCeti.Stack.twoFiberProduct.snd.{1,0} (gL.vcomp p) q
    ∃ (c : TauCeti.Stack.twoFiberProduct.{0+1,0} (gL.vcomp p) q ⟶
        TauCeti.Stack.twoFiberProduct.{0+1,0} p q)
      (sq : TwoCartesianSquareAt π gL c π'),
      (∀ T, (c.app T).toFunctor.IsEquivalence) ∧ c ≫ ρ = ρ' ∧
      HEq ((Pseudofunctor.StrongTrans.associator π' gL p).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (cartesianSquareCell sq).symm p ≪≫
        Pseudofunctor.StrongTrans.associator c π p ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) c (twoFibreProductComm.{0,1} p q) ≪≫
        (Pseudofunctor.StrongTrans.associator c ρ q).symm) (twoFibreProductComm.{0,1} (gL.vcomp p) q) ∧
      isTargetLift' D.h
        (c.vcomp (D.F.vcomp (schemeStackMap e.hom))))
    (hdm : IsDeligneMumford M'.X)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack M')
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack M')
    (hdiag : HasSeparatedUnramifiedDiagonal (gL.vcomp p))
    (hρ' : IsRepresentableWith (fun _ _ _ => True)
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (gL.vcomp p) q :
        StackInGroupoids.Hom (twoFibreProductStack (gL.vcomp p) q) C)) :
    let p' : StackInGroupoids.Hom M'.X B := gL.vcomp p
    let U' := twoFibreProductStack p' q
    let π' : StackInGroupoids.Hom U' M'.X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} p' q
    let ρ' : StackInGroupoids.Hom U' C := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p' q
    ∀
    (_hDescAmp : ∀ (hU' : IsDeligneMumford U')
      (F' : StackInGroupoids.Hom U' (schemeStack Y')) (_ : isTargetLift' D.h F')
      (eF' : Cell(U', schemeStack S; F'.vcomp (schemeStackMap y'), ρ'.vcomp D.h))
      (hc' : hasAffineNodalSchemeCharts π'),
      let Ω' := (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism (schemeStackMap y') (SDM S) (SDM Y')).structureMap).1
      let A' := (DerivedCategory.singleFunctor (Modules U') 0).obj
        ((Sheaf.modulePullback (Ret[schemeStack Y']) (Ret[U'])
          (inducedEtaleRingedToposMorphism F' (SDM Y') hU')).obj Ω')
      let traceData' := (D.system.descent π' hU' hdm hc').data
      let H' := (DerivedCategory.singleFunctor (Modules U') (-1)).obj traceData'.line
      let E' := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π' hdm hU')).obj (A' ⊗ H')
      CotangentMorphismDescentOnSquare y' p' q π' ρ' (twoFibreProductComm p' q)
        hdm hU' D.hB D.hC (SDM Y') (SDM S) hρ' D.h F' eF' D.system hc' ∧
      Nonempty (E' ≅ relativeMapObstructionComplex F' π' (SDM Y') hU' hdm Ω') ∧
      PerfectAmplitudeComplex M'.X hdm E'),
    ∃ (D' : StableMapRelativePOTData (U := twoFibreProductStack (gL.vcomp p) q)
          y' baseDim M' (gL.vcomp p) q
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (gL.vcomp p) q)
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (gL.vcomp p) q)
          (twoFibreProductComm (gL.vcomp p) q)
          isTargetLift'),
        D'.b = D.b ∧
        D.pot.IsBaseChangeCompatible D'.pot gL (𝟙 B.toSchPseudofunctor)
          (Bicategory.rightUnitor (gL ≫ p : M'.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)).symm := by
  intro p' U' π' ρ' hDescAmp
  let cU := hlift.choose
  have hs := hlift.choose_spec
  let sq := hs.choose
  have hw := hs.choose_spec
  have hU' : IsDeligneMumford (twoFibreProductStack (gL.vcomp p) q) :=
    isDeligneMumford_twoFibreProduct_of_equiv p (gL.vcomp p) q cU hw.1 D.hU
  let cU' : StackInGroupoids.Hom U' (twoFibreProductStack p q) := cU
  let F' : StackInGroupoids.Hom U' (schemeStack Y') :=
    cU'.vcomp (D.F.vcomp (schemeStackMap e.hom))
  have hr' : cU'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q) = ρ' :=
    (strongTrans_vcomp_eq_comp cU' (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q)).trans hw.2.1
  let eF' := targetIso_eF y y' e he (U := twoFibreProductStack p q) (U' := U') (C := C)
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q) ρ' cU' hr' D.h D.F D.eF
  let pOver' : StackOver.Hom M' ⟨B, D.b⟩ :=
    Over.homMk p' (by
      have hpO : p.vcomp D.b = M.toBase :=
        (congrArg (fun u : StackInGroupoids.Hom M.X B => u.vcomp D.b) D.hpOver.symm).trans
          (Over.w D.pOver)
      calc p'.vcomp D.b = gL.vcomp (p.vcomp D.b) :=
            stackInGroupoidsCategory.assoc gL p D.b
        _ = gL.vcomp M.toBase := congrArg _ hpO
        _ = M'.toBase := hgL)
  exact stableMapRelativePOT_targetIso_data y y' e he baseDim
      (B := B) (C := C) (U := twoFibreProductStack p q) (U' := U')
      (isTargetLift := isTargetLift) (isTargetLift' := isTargetLift')
      M M' p q (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q)
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q) (twoFibreProductComm p q)
      gL hg p' rfl π' ρ' (twoFibreProductComm p' q) D cU' sq hr' hw.2.2.1
      hdm hsep hft hU' hdiag hρ' pOver' rfl F' rfl hw.2.2.2 eF'
      (hDescAmp hU' F' hw.2.2.2 eF')

end HodgeAtoms.Stack
