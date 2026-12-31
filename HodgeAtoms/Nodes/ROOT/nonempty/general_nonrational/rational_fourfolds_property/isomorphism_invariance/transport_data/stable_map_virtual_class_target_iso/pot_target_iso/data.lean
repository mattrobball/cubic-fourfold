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

/-- On `SchPseudofunctor`, vertical composition `vcomp` agrees with bicategory composition `≫`. -/
theorem strongTrans_vcomp_eq_comp {F G H : SchPseudofunctor.{0}}
    (f : F ⟶ G) (g : G ⟶ H) :
    Pseudofunctor.StrongTrans.vcomp f g = f ≫ g := rfl

/-- On `SchPseudofunctor`, the inverse right unitor of `StrongTrans` on `f.vcomp g` agrees with
the bicategory inverse right unitor on `f ≫ g`. -/
theorem strongTrans_rightUnitor_eq_bicat {X Y Z : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Y Z) :
    (Pseudofunctor.StrongTrans.rightUnitor (f.vcomp g)).symm =
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0})
        ((f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) ≫
          (g : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor))).symm := rfl

/-- Transport the Deligne–Mumford property along an objectwise equivalence between two-fibre
products of stacks, keeping all stacks as plain variables. -/
theorem isDeligneMumford_twoFibreProduct_of_equiv
    {M M' B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M B) (p' : StackInGroupoids.Hom M' B)
    (q : StackInGroupoids.Hom C B)
    (c : TauCeti.Stack.twoFiberProduct.{1, 0} p' q ⟶
      TauCeti.Stack.twoFiberProduct.{1, 0} p q)
    (hc : ∀ T, (c.app T).toFunctor.IsEquivalence)
    (hU : IsDeligneMumford (twoFibreProductStack p q)) :
    IsDeligneMumford (twoFibreProductStack p' q) := by
  let c' : StackInGroupoids.Hom (twoFibreProductStack p' q) (twoFibreProductStack p q) := c
  exact isDeligneMumford_of_fiberwiseEquiv c'
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff c').mpr (fun T => hc ⟨op T⟩)) hU

/-- Transport the base-commutation 2-cell `F ∘ y ≅ ρ ∘ h` along a target scheme isomorphism
`i : Y ≅ Y'` and a curve map `cU : U' → U` over `C`, keeping all stacks as plain variables. -/
def targetIso_eF
    {Y Y' S : Scheme.{0}} (y : Y ⟶ S) (y' : Y' ⟶ S)
    (i : Y ≅ Y') (hi : i.hom ≫ y' = y)
    {U U' C : StackInGroupoids.{0}}
    (ρ : StackInGroupoids.Hom U C) (ρ' : StackInGroupoids.Hom U' C)
    (cU : StackInGroupoids.Hom U' U) (hr : cU.vcomp ρ = ρ')
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom U (schemeStack Y))
    (eF : Cell(U, schemeStack S; F.vcomp (schemeStackMap y), ρ.vcomp h)) :
    Cell(U', schemeStack S;
      (cU.vcomp (F.vcomp (schemeStackMap i.hom))).vcomp (schemeStackMap y'),
      ρ'.vcomp h) :=
  let hTargetComp :
      (schemeStackMap i.hom).vcomp (schemeStackMap y') = schemeStackMap y := by
    rw [← schemeStackMap_comp_eq, hi]
  (Pseudofunctor.StrongTrans.associator cU (F.vcomp (schemeStackMap i.hom))
    (schemeStackMap y')) ≪≫
  Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) cU
    ((Pseudofunctor.StrongTrans.associator F (schemeStackMap i.hom)
      (schemeStackMap y')) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) F
      (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Y).toSchPseudofunctor)
        (G := (schemeStack S).toSchPseudofunctor)) _ _ hTargetComp) ≪≫
    eF) ≪≫
  (Pseudofunctor.StrongTrans.associator cU ρ h).symm ≪≫
  @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
    (F := U'.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor)) _ _
    (congrArg (fun f : StackInGroupoids.Hom U' C => f.vcomp h) hr)

/-- Cotangent descent, étale duality isomorphism, and perfect amplitude on a universal square
for `M_{0,n}(Y', β')` equipped with affine nodal charts. -/
theorem targetIso_descent_and_amplitude
    (Y' : SmoothProjectiveComplexVariety) (n : ℕ)
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    {B C : StackInGroupoids.{0}}
    (p' : StackInGroupoids.Hom (stableMapDMRealization Y' n β').X B)
    (q : StackInGroupoids.Hom C B)
    (hM' : IsDeligneMumford (stableMapDMRealization Y' n β').X)
    (hU' : IsDeligneMumford (twoFibreProductStack p' q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hρ' : IsRepresentableWith (fun _ _ _ => True)
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p' q :
        StackInGroupoids.Hom (twoFibreProductStack p' q) C))
    (hFlatQ : IsRepresentableWith (HoldsViaSome @Flat) q)
    (hPullback' : twoFibreProductObjectwiseCartesian p' q)
    (h : StackInGroupoids.Hom C (schemeStack BaseC))
    (F' : StackInGroupoids.Hom (twoFibreProductStack p' q) (schemeStack Y'.scheme))
    (hF' : IsUniversalStableMapTargetAbsoluteLift Y' n β' p' q h F')
    (eF' : Cell(twoFibreProductStack p' q, schemeStack BaseC;
      F'.vcomp (schemeStackMap Y'.structureMap),
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p' q :
        StackInGroupoids.Hom (twoFibreProductStack p' q) C).vcomp h))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hNorm : IsNormalizedSchemeTraceFamily tr) :
    let U' := twoFibreProductStack p' q
    let π' : StackInGroupoids.Hom U' (stableMapDMRealization Y' n β').X :=
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} p' q
    let ρ' : StackInGroupoids.Hom U' C := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p' q
    ∀ (hc' : hasAffineNodalSchemeCharts π'),
      let Ω' := (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism (schemeStackMap Y'.structureMap) (SDM BaseC) (SDM Y'.scheme)).structureMap).1
      let A' := (DerivedCategory.singleFunctor (Modules U') 0).obj
        ((Sheaf.modulePullback (Ret[schemeStack Y'.scheme]) (Ret[U'])
          (inducedEtaleRingedToposMorphism F' (SDM Y'.scheme) hU')).obj Ω')
      let traceData' := (system.descent π' hU' hM' hc').data
      let H' := (DerivedCategory.singleFunctor (Modules U') (-1)).obj traceData'.line
      let E' := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π' hM' hU')).obj (A' ⊗ H')
      CotangentMorphismDescentOnSquare Y'.structureMap p' q π' ρ' (twoFibreProductComm p' q)
        hM' hU' hB hC (SDM Y'.scheme) (SDM BaseC) hρ' h F' eF' system hc' ∧
      Nonempty (E' ≅ relativeMapObstructionComplex F' π' (SDM Y'.scheme) hU' hM' Ω') ∧
      PerfectAmplitudeComplex (stableMapDMRealization Y' n β').X hM' E' := by
  intro U' π' ρ' hc' Ω' A' traceData' H' E'
  have hGeo' := nodalSchemeCharts_proper_flat_fp π' hU' hM' hc'
  have hFlat' : IsRepresentableWith (HoldsViaSome @Flat) π' :=
    ⟨hGeo'.2.1, hGeo'.2.2.1, fun T t =>
      (hGeo'.2.2.2 T t).elim fun R hR => hR.elim fun A hA => ⟨R, A, hA.1⟩⟩
  have hLFP' : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) π' :=
    ⟨hGeo'.2.1, hGeo'.2.2.1, fun T t =>
      (hGeo'.2.2.2 T t).elim fun R hR => hR.elim fun A hA => ⟨R, A, hA.2⟩⟩
  have hSlice := universal_lift_slice_data Y' n β' p' q h F' hF'
  rcases hSlice with ⟨_, _, _, iU', eAbs', _, _, _, _, _, _, _, hOnCmp'⟩
  let baseData' : UniversalCotangentMorphismDescentBaseData Y' n β' p' q h iU' eAbs' := {
    hM := hM'
    hU := hU'
    hB := hB
    hC := hC
    hY := schemeStack_isDeligneMumford Y'.scheme
    hS := schemeStack_isDeligneMumford BaseC
    hp' := hρ'
    F := F'
    eF := eF'
    tr := tr
    system := system
    hc := hc'
    absoluteLiftComparison := hOnCmp'
    normalizedTrace := hNorm
    proper := hGeo'.1
    flat := hFlat'
    locallyOfFinitePresentation := hLFP'
    hFlatQ := hFlatQ
    hPullback := hPullback'
  }
  have hDesc' : CotangentMorphismDescentOnSquare Y'.structureMap p' q π' ρ'
      (twoFibreProductComm p' q) hM' hU' hB hC (SDM Y'.scheme) (SDM BaseC)
      hρ' h F' eF' system hc' :=
    universalCotangentMorphismDescentSquare Y' n β' p' q h iU' eAbs' baseData'
  have hEtaleDual' :=
    ((cotangentMorphismDescentOnSquare_iff Y'.structureMap p' q π' ρ'
      (twoFibreProductComm p' q) hM' hU' hB hC (SDM Y'.scheme) (SDM BaseC)
      hρ' h F' eF' system hc').mp hDesc').1
  have hEiso' :=
    EtaleSingleDualComparison.nonempty_iso_relativeMapObstructionComplex F' π'
      (SDM Y'.scheme) hU' hM' _ _ _ hEtaleDual'
  have hPerf' := stableMapObstructionAmplitudeOfUniversalLift Y' n β' p' q
    hM' hU' h F' hF' _ hEiso'
  exact ⟨hDesc', hEiso', hPerf'⟩

/-- Abstract transport of `StableMapRelativePOTData` across a moduli fibrewise equivalence and
target scheme isomorphism, keeping all stacks and morphisms as plain variables. -/
theorem stableMapRelativePOT_targetIso_data
    {Y Y' S : Scheme.{0}} (y : Y ⟶ S) (y' : Y' ⟶ S) [Smooth y] [Smooth y']
    (i : Y ≅ Y') (hi : i.hom ≫ y' = y)
    (baseDim : ℤ)
    (M M' : StackOver S)
    {B C U U' : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M.X) (ρ : StackInGroupoids.Hom U C)
    (eComm : Cell(U, B; π.vcomp p, ρ.vcomp q))
    (g : StackInGroupoids.Hom M'.X M.X) (hg : g.IsFiberwiseEquiv)
    (p' : StackInGroupoids.Hom M'.X B) (hp' : g.vcomp p = p')
    (π' : StackInGroupoids.Hom U' M'.X) (ρ' : StackInGroupoids.Hom U' C)
    (eComm' : Cell(U', B; π'.vcomp p', ρ'.vcomp q))
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    {isTargetLift' : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U' (schemeStack Y') → Prop}
    (D : StableMapRelativePOTData (U := U) y baseDim M p q π ρ eComm isTargetLift)
    (cU : StackInGroupoids.Hom U' U)
    (sq : TwoCartesianSquareAt (Y := U'.toSchPseudofunctor) π g cU π')
    (hr : cU.vcomp ρ = ρ')
    (heq : HEq ((Pseudofunctor.StrongTrans.associator π' g p).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (cartesianSquareCell sq).symm p ≪≫
        Pseudofunctor.StrongTrans.associator cU π p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) cU eComm ≪≫
        (Pseudofunctor.StrongTrans.associator cU ρ q).symm) eComm')
    (hM' : IsDeligneMumford M'.X)
    (hSep' : dmFiniteTypeProperStacks.IsSeparatedStack M')
    (hFT' : dmFiniteTypeProperStacks.IsFiniteTypeStack M')
    (hU' : IsDeligneMumford U')
    (hpDiag' : HasSeparatedUnramifiedDiagonal p')
    (hρ' : IsRepresentableWith (fun _ _ _ => True) ρ')
    (pOver' : StackOver.Hom M' ⟨B, D.b⟩)
    (hpOver' : (pOver'.left : StackInGroupoids.Hom M'.X B) = p')
    (F' : StackInGroupoids.Hom U' (schemeStack Y'))
    (hF'_eq : cU.vcomp (D.F.vcomp (schemeStackMap i.hom)) = F')
    (hF' : isTargetLift' D.h F')
    (eF' : Cell(U', schemeStack S; F'.vcomp (schemeStackMap y'), ρ'.vcomp D.h))
    (hDescAmp : ∀ (hc' : hasAffineNodalSchemeCharts π'),
      let Ω' := (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism (schemeStackMap y') (SDM S) (SDM Y')).structureMap).1
      let A' := (DerivedCategory.singleFunctor (Modules U') 0).obj
        ((Sheaf.modulePullback (Ret[schemeStack Y']) (Ret[U'])
          (inducedEtaleRingedToposMorphism F' (SDM Y') hU')).obj Ω')
      let traceData' := (D.system.descent π' hU' hM' hc').data
      let H' := (DerivedCategory.singleFunctor (Modules U') (-1)).obj traceData'.line
      let E' := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π' hM' hU')).obj (A' ⊗ H')
      CotangentMorphismDescentOnSquare y' p' q π' ρ' eComm'
        hM' hU' D.hB D.hC (SDM Y') (SDM S) hρ' D.h F' eF' D.system hc' ∧
      Nonempty (E' ≅ relativeMapObstructionComplex F' π' (SDM Y') hU' hM' Ω') ∧
      PerfectAmplitudeComplex M'.X hM' E') :
    ∃ D' : StableMapRelativePOTData (U := U') y' baseDim M' p' q π' ρ' eComm' isTargetLift',
      D'.b = D.b ∧
      D.pot.IsBaseChangeCompatible D'.pot g (𝟙 B.toSchPseudofunctor)
        (hp' ▸ (Bicategory.rightUnitor (B := SchPseudofunctor.{0})
          (g ≫ p : M'.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)).symm) := by
  subst hp'
  obtain ⟨hc', pot', hCompat, hbc', hproj', hPres', eE', heE'⟩ :=
    stableMapRelativePOT_targetIso_arrow y y' i hi baseDim M M' p q π ρ eComm g hg
      (g.vcomp p) rfl (Pseudofunctor.StrongTrans.rightUnitor (g.vcomp p)).symm HEq.rfl
      π' ρ' eComm' D cU sq hr heq hM' hU' hρ' F' hF'_eq eF'
  obtain ⟨hDesc', hEiso', hPerf'⟩ := hDescAmp hc'
  have hTraceComp' : nodalTraceOnCompositeSchemeTests π' (g.vcomp p) hU' hM' hc' D.system :=
    nodalTraceCompositeTestCompatibility π' (g.vcomp p) hU' hM' D.hB hc' D.system
  have hCellM' : Nonempty (Cell(M'.X, schemeStack S; (g.vcomp p).vcomp D.b, M'.toBase)) :=
    ⟨@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M'.X.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor)) _ _
      (by rw [← hpOver']; exact Over.w pOver')⟩
  have hObs' := targetIso_obs_pack y' (g.vcomp p) q π' ρ' eComm' hM' hU' D.hB D.hC hρ' D.h F' eF'
    D.system hc' D.a D.a' D.aS pot' hDesc' hEiso' hPerf' hbc' hproj' hPres' eE' heE'
  rw [strongTrans_rightUnitor_eq_bicat g p] at hCompat
  exact ⟨{
    hM := hM'
    hSep := hSep'
    hFT := hFT'
    hU := hU'
    hB := D.hB
    hC := D.hC
    h := D.h
    b := D.b
    F := F'
    eF := eF'
    hp := hpDiag'
    hρ := hρ'
    tr := D.tr
    system := D.system
    hc := hc'
    hB_dim := D.hB_dim
    pOver := pOver'
    hpOver := hpOver'
    a := D.a
    a' := D.a'
    aS := D.aS
    pot := pot'
    valid := ⟨hF', D.valid.2.1, hCellM', D.valid.2.2.2.1, hTraceComp', hObs'⟩
  }, rfl, hCompat⟩

/-- From a universal-square witness for a fixed pair `(p', q)` on `M_{0,n}(Y', β')`, recover the
separated unramified diagonal, representability of the second projection, flatness of `q`, and
objectwise Cartesianness of the two-fibre product. -/
theorem stableMapRelativePOT_targetIso_square_geom
    (Y' : SmoothProjectiveComplexVariety) (n : ℕ)
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    {B C : StackInGroupoids.{0}}
    (p' : StackInGroupoids.Hom (stableMapDMRealization Y' n β').X B)
    (q : StackInGroupoids.Hom C B)
    (hSq : ∀ Q : ∀ {D E : StackInGroupoids.{0}},
        StackInGroupoids.Hom (stableMapDMRealization Y' n β').X D →
        StackInGroupoids.Hom E D → Prop,
      Q p' q → stableMapUniversalSquareWith Y' n β' (some Q)) :
    HasSeparatedUnramifiedDiagonal p' ∧
    IsRepresentableWith (fun _ _ _ => True)
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p' q :
        StackInGroupoids.Hom (twoFibreProductStack p' q) C) ∧
    IsRepresentableWith (HoldsViaSome @Flat) q ∧
    twoFibreProductObjectwiseCartesian p' q := by
  letI := degreeStableMapProperty_isClosed Y' n β'
  let Q : ∀ {D E : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y' n β').X D →
      StackInGroupoids.Hom E D → Prop :=
    fun {D E} p₁ q₁ => ∃ (eB : D = B) (eC : E = C), HEq p₁ p' ∧ HEq q₁ q
  have hWith : stableMapUniversalSquareWith Y' n β' (some Q) :=
    hSq Q ⟨rfl, rfl, HEq.rfl, HEq.rfl⟩
  refine stableMapSquare_sliceData_of_withExtra Y' n β' Q hWith ?_
  intro p₀ mp hBG hBS hCG hCS B₁ C₁ iM iB iC p₁ q₁ bCurve ib ip iq hiM hiB hiC hQ
  obtain ⟨eB, eC, hp₁, hq₁⟩ := hQ
  obtain ⟨hDM', hBalg', hCalg', -, hRepP', hFlatQ, -⟩ :=
    stableMapSquare_geometry Y' n β' p₀ mp hBG hBS hCG hCS
      iM iB iC p₁ q₁ bCurve ib ip iq hiM hiB hiC
  have hCart' := stableMapSquare_cartesian Y' n β' p₀ mp hBG hBS hCG hCS
    iM iB iC p₁ q₁ bCurve ib ip iq hiM hiB hiC hDM' hBalg' hCalg' hRepP' hFlatQ
  let p₁' : StackInGroupoids.Hom (stableMapDMRealization Y' n β').X B₁ := p₁
  let q₁' : StackInGroupoids.Hom C₁ B₁ := q₁
  have hPullback' : twoFibreProductObjectwiseCartesian p₁' q₁' :=
    hCart'.2.2.2.2.1
  have hpDiag' : HasSeparatedUnramifiedDiagonal p₁' :=
    cotangentObstructionComparisonForgetfulDiagonal Y' n β' hiM hiB hBalg' ip
  have hρ' : IsRepresentableWith (fun _ _ _ => True)
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₁' q₁' :
        StackInGroupoids.Hom (twoFibreProductStack p₁' q₁') C₁) :=
    twoFibreProductSnd_isRepresentableWith p₁' q₁' hRepP'
  subst eB
  subst eC
  have hpEq : p₁' = p' := eq_of_heq hp₁
  have hqEq : q₁' = q := eq_of_heq hq₁
  subst hpEq
  subst hqEq
  exact ⟨hpDiag', hρ', hFlatQ, hPullback'⟩

end HodgeAtoms.Stack
