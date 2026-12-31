module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_cohom.assembly.api

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.CategoryTheory.Abelian.FreydMitchell
public import Mathlib.Data.FinEnum.Option
public import Mathlib.RingTheory.Henselian
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.universal_square_base_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.bf_square_zero_lift_naturality_of_cotangent_hom
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.lift_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.square_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property.universal_square_open_transform
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.two_iso_compat

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.qc_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tangent_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tangent_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.recovered_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.bf_recovery
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.smooth_target_tangent_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Classes.signed.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.stable_map_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.family_laws.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.stable_recovery

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.intrinsic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_obstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_difference

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening


set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


/-- Pointwise comparison laws for a single square-zero lifting test and its packaged witnesses:
2-fibre-product coherence with `γ`, evaluation characterization of `coeffModule`, point-evaluation
formula with `F`, bijectivity of degree-0 and degree-1 transports, and equality of the pulled-back
cotangent obstruction and lift differences with the fixed-source Čech class and derivation action. -/
def stableMapCotangentComparisonPointwise
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    (E : Der moduli.X) (φ : E ⟶ A.cotangentObject hM hB)
    (TY : Modules (schemeStack Y))
    (hTY : TY = (ihom (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1).obj
        (𝟙_ (Modules (schemeStack Y))))
    (t : SquareZeroLiftingTest p b)
    (model : StableMapCurveModel y p q F t.T t.g)
    (w : StableMapLiftWitness y p q b F hM hU TY t model)
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY) : Prop := by
  let U := twoFibreProductStack p q
  let πU : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
  let P := twoFibreProductStack πU t.g.left
  let πP : StackInGroupoids.Hom P (schemeStack t.T.left) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t.g.left
  let fP : StackInGroupoids.Hom P (schemeStack Y) := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t.g.left).vcomp F
  let hP := dmStackFibreProduct_isDeligneMumford πU t.g.left hU hM (SDM t.T.left)
  let hf := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)
  let coeff' := eqToIso (congrArg (fun M =>
      dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM t.T.left) hP fP πP model.X model.r M
        (comparisonIdeal t.i)) hTY.symm) ≪≫ w.coeffModule
  exact
    isGammaCoherentLiftSquare p q t.i t.g.left t.h' t.γ w.j model.π w.π' w.sq
      model.r w.r' model.eπ w.eπ' w.eC ∧
    isEvaluationCoefficientIso y t.i t.b' hP fP πP model.X model.π model.f hf
      model.r model.ef model.eπ coeff' ∧
    stableMapEvaluateFormula y p q b F hM hU TY t model w ∧
    stableMapCotangentComparisonClasses y p q b F hM hB hU hp A E φ TY t model w e

/-- Family-level cotangent obstruction comparison for stable maps: packages the closed-fibre
models and thickening witnesses across all affine square-zero lifting tests and requires all
pointwise comparison laws together with naturality under morphisms of lifting data and change
of square-zero ideal. -/
def stableMapCotangentComparisonFamily
    {A : Type u} [CommRing A]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A)) [Smooth y]
    {moduli : StackOver (Spec (CommRingCat.of A))}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of A))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (A_pres : RelativeDmCotangentPresentation p)
    (E : Der moduli.X) (φ : E ⟶ A_pres.cotangentObject hM hB)
    (TY : Modules (schemeStack Y))
    (hTY : TY = (ihom (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y)
        (SDM (Spec (CommRingCat.of A))) (SDM Y)).structureMap).1).obj
        (𝟙_ (Modules (schemeStack Y))))
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY) : Prop :=
  ∃ (models : ∀ (T : Over (Spec (CommRingCat.of A))) [IsAffine T.left]
      (g : StackOver.Hom (schemeOverStack T) moduli), StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g)),
    (∀ t : SquareZeroLiftingTest p b,
      stableMapCotangentComparisonPointwise y p q b F hM hB hU hp A_pres E φ TY hTY t
        (models t.T t.g) (witnesses t) e) ∧
    stableMapCotangentComparisonBaseChangeNaturality y p q b F hM hU E TY models witnesses e ∧
    stableMapCotangentComparisonChangeIdealNaturality y p q b F hM hU E TY models witnesses e

/-- The cotangent-obstruction comparison property on the universal stable-map comparison square,
using the square's own slice inclusion `iU` and absolute comparison `eAbs` for the target lift `F`. -/
def cotangentObstructionComparisonOnSquare
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
          (tautologicalCurve Y n β).1))
    (eAbs : HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}) : Prop :=
  let S : Scheme := Spec (.of ℂ)
  let moduli := stableMapDMRealization Y n β
  let M := moduli.X
  let U := twoFibreProductStack p q
  let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
  let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
  let y := schemeStackMap Y.structureMap
  ∃ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
    (eF : Cell(U, schemeStack S; F.vcomp y, ρ.vcomp h))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π),
    IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F ∧
    IsUniversalStableMapTargetAbsoluteLift Y n β p q h F ∧
    Nonempty (Cell(C, schemeStack S; q.vcomp b, h)) ∧
    Nonempty (Cell(M, schemeStack S; p.vcomp b, moduli.toBase)) ∧
    IsNormalizedSchemeTraceFamily tr ∧
    nodalTraceOnCompositeSchemeTests π p hU hM hc system ∧
    CotangentMorphismDescentOnSquare Y.structureMap p q π ρ
      (twoFibreProductComm p q) hM hU hB hC (SDM Y.scheme) (SDM S) hρ h F eF system hc ∧
    let P := inducedEtaleRingedToposMorphism π hM hU
    let R := unboundedTotalDirectImage P
    let D := (system.descent π hU hM hc).data
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism y (SDM S) (SDM Y.scheme)).structureMap).1
    let ΩU := dmModulePullbackObj (SDM Y.scheme) hU F Ω
    let A := (DerivedCategory.singleFunctor (Modules U) 0).obj ΩU
    let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj D.line
    let E := R.obj (A ⊗ H)
    Nonempty (E ≅ relativeMapObstructionComplex F π (SDM Y.scheme) hU hM Ω) ∧
    let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y.scheme)))
    let trace := @NodalTraceData.trace U M π hU hM tr D ≫ (etaleDerivedTensorUnitIso M).inv
    ∀ (a : SmoothAtlas B.toSchPseudofunctor)
      (a' : SmoothAtlas C.toSchPseudofunctor) (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor),
      let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a
      let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
      let d := (smoothTargetRelativeDifferential Y.structureMap (SDM Y.scheme) (SDM S)
        aS hU hC ρ hρ a' h F eF).val
      let c := (RelativeDmCotangentDescent hM hU hB hC p ρ π q
        (twoFibreProductComm p q) I I').val
      let K := I.cotangentObject hM hB
      ∃ hbc : IsIso c,
      let composite := fun hproj => @universalCotangentMorphismComposite U M π hU hM A H
        (I'.cotangentObject hU hC) K d c hbc trace hproj
      ∃ hproj,
      let φ := composite hproj
      bfSquareZeroLiftNaturality hM hB p hp I φ ∧
      dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU
        (SDM Y.scheme) E TY (some (fun e =>
          stableMapCotangentComparisonFamily Y.structureMap p q b F hM hB hU hp I E φ TY rfl e))

/-- The geometric pointwise laws on closed-fibre curve models and thickening lift witnesses:
`γ`-coherence of the pullback square, evaluation characterization of the scheme-chart coefficient
module isomorphism, and the point-evaluation lift-bijection formula. -/
private def stableMapPointwiseGeomLaws
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (TY : Modules (schemeStack Y))
    (hTY : TY = (ihom (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1).obj
        (𝟙_ (Modules (schemeStack Y))))
    (models : ∀ (T : Over S) [IsAffine T.left]
      (g : StackOver.Hom (schemeOverStack T) moduli), StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g)) : Prop :=
  ∀ t : SquareZeroLiftingTest p b,
    let πU : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    let model := models t.T t.g
    let w := witnesses t
    let P_t := twoFibreProductStack πU t.g.left
    let πP : StackInGroupoids.Hom P_t (schemeStack t.T.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t.g.left
    let fP : StackInGroupoids.Hom P_t (schemeStack Y) :=
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t.g.left).vcomp F
    let hP := dmStackFibreProduct_isDeligneMumford πU t.g.left hU hM (SDM t.T.left)
    let hf := model.hf.trans
      (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)
    let coeff' := eqToIso (congrArg (fun M =>
        dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM t.T.left) hP fP πP model.X model.r M
          (comparisonIdeal t.i)) hTY.symm) ≪≫ w.coeffModule
    isGammaCoherentLiftSquare p q t.i t.g.left t.h' t.γ w.j model.π w.π' w.sq
      model.r w.r' model.eπ w.eπ' w.eC ∧
    isEvaluationCoefficientIso y t.i t.b' hP fP πP model.X model.π model.f hf
      model.r model.ef model.eπ coeff' ∧
    stableMapEvaluateFormula y p q b F hM hU TY t model w

/-- Closed-fibre curve models from representability and properness of the first
projection of the 2-fibre product, with the map to `Y` induced by `F` and the
base-compatibility cells. -/
@[blueprint "stable_map_curve_model_exists"]
private theorem stableMapCurveModel_exists
    {S Y : Scheme.{u}} (y : Y ⟶ S) {moduli : StackOver S} {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hπproper : IsProperStack (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q))
    (eF : Cell(twoFibreProductStack p q, schemeStack S;
      F.vcomp (schemeStackMap y), (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q).vcomp h))
    (hbq : Cell(C, schemeStack S; q.vcomp b, h))
    (hbp : Cell(moduli.X, schemeStack S; p.vcomp b, moduli.toBase))
    (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli) :
    Nonempty (StableMapCurveModel y p q F T g) := by
  obtain ⟨_, _, hrep⟩ := (isRepresentableWith_iff _).mp
    ((IsProperStack.iff_representable _).mp hπproper)
  obtain ⟨R, hRproper⟩ := hrep T.left g.left
  let X : AlgSpace.{u} := { obj := R.space, property := R.isAlgebraicSpace }
  let π : X ⟶ AlgSpace.ofScheme.obj T.left := ObjectProperty.homMk R.toBase
  have hπ : ((rfl : X = ({ obj := R.space, property := R.isAlgebraicSpace } : AlgSpace.{u})) ▸ π).hom = R.toBase := rfl
  let r : StackInGroupoids.Hom (ofAlgSpace X)
      (twoFibreProductStack (X := twoFibreProductStack p q) (Y := moduli.X)
        (Z := schemeStack T.left)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) g.left) := by
    have h : (ofAlgSpace X).toSchPseudofunctor =
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space := rfl
    exact Eq.ndrec (motive := fun F₀ : SchPseudofunctor.{u} =>
      Pseudofunctor.StrongTrans F₀
        (TauCeti.Stack.twoFiberProduct (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q)
          g.left))
      R.bicategoricalEquivalence.hom h.symm
  have eπ : Cell(ofAlgSpace X, schemeStack T.left;
      r.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (α := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q :
          StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X))
        (β := g.left)),
      algebraicSpaceStackMap π) :=
    R.bicategoricalEquivalenceToBase
  let Fmap : Pseudofunctor.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Y)) :=
    R.bicategoricalEquivalence.hom.vcomp
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (α := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q :
          StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X))
        (β := g.left)).vcomp F)
  obtain ⟨α, hα⟩ := CategoryTheory.Pseudofunctor.exists_eq_ofPresheafMap Fmap
  let f : X ⟶ AlgSpace.ofScheme.obj Y := ObjectProperty.homMk α
  have ef : Cell(ofAlgSpace X, schemeStack Y;
      r.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (α := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q :
          StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X))
        (β := g.left)).vcomp F),
      algebraicSpaceStackMap f) :=
    eqToIso hα
  have hf : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map T.hom := by
    let stF : StackInGroupoids.Hom
        (twoFibreProductStack (X := twoFibreProductStack p q) (Y := moduli.X)
          (Z := schemeStack T.left)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) g.left)
        (twoFibreProductStack p q) :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (α := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q :
          StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X))
        (β := g.left)
    let sndP : StackInGroupoids.Hom
        (twoFibreProductStack (X := twoFibreProductStack p q) (Y := moduli.X)
          (Z := schemeStack T.left)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) g.left)
        (schemeStack T.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (α := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q :
          StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X))
        (β := g.left)
    let sndpq : StackInGroupoids.Hom (twoFibreProductStack p q) C :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q
    let fstpq : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    let step1 : Cell(ofAlgSpace X, schemeStack S;
        (algebraicSpaceStackMap f).vcomp (schemeStackMap y),
        algebraicSpaceStackMap (f ≫ AlgSpace.ofScheme.map y)) :=
      algebraicSpaceStackMapCompIso f (AlgSpace.ofScheme.map y)
    let step2 : Cell(ofAlgSpace X, schemeStack S;
        (algebraicSpaceStackMap f).vcomp (schemeStackMap y),
        (r.vcomp (stF.vcomp F)).vcomp (schemeStackMap y)) :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ef.symm (schemeStackMap y)
    let step3 : Cell(ofAlgSpace X, schemeStack S;
        (r.vcomp (stF.vcomp F)).vcomp (schemeStackMap y),
        r.vcomp (stF.vcomp (F.vcomp (schemeStackMap y)))) :=
      Pseudofunctor.StrongTrans.associator r (stF.vcomp F) (schemeStackMap y) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
          (Pseudofunctor.StrongTrans.associator stF F (schemeStackMap y))
    let step4 : Cell(ofAlgSpace X, schemeStack S;
        r.vcomp (stF.vcomp (F.vcomp (schemeStackMap y))),
        r.vcomp (stF.vcomp (sndpq.vcomp h))) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) stF eF)
    let step5 : Cell(ofAlgSpace X, schemeStack S;
        r.vcomp (stF.vcomp (sndpq.vcomp h)),
        r.vcomp ((stF.vcomp sndpq).vcomp h)) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (Pseudofunctor.StrongTrans.associator stF sndpq h).symm
    let step6a : Cell(ofAlgSpace X, schemeStack S;
        r.vcomp ((stF.vcomp sndpq).vcomp h),
        r.vcomp ((stF.vcomp sndpq).vcomp (q.vcomp b))) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (stF.vcomp sndpq) hbq.symm)
    let step6b : Cell(ofAlgSpace X, schemeStack S;
        r.vcomp ((stF.vcomp sndpq).vcomp (q.vcomp b)),
        r.vcomp ((stF.vcomp (sndpq.vcomp q)).vcomp b)) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        ((Pseudofunctor.StrongTrans.associator (stF.vcomp sndpq) q b).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            (Pseudofunctor.StrongTrans.associator stF sndpq q) b)
    let step6c : Cell(ofAlgSpace X, schemeStack S;
        r.vcomp ((stF.vcomp (sndpq.vcomp q)).vcomp b),
        r.vcomp ((stF.vcomp (fstpq.vcomp p)).vcomp b)) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) stF
            (twoFibreProductComm.{u, u + 1} p q).symm) b)
    let step6d : Cell(ofAlgSpace X, schemeStack S;
        r.vcomp ((stF.vcomp (fstpq.vcomp p)).vcomp b),
        r.vcomp ((stF.vcomp fstpq).vcomp (p.vcomp b))) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (Pseudofunctor.StrongTrans.associator stF fstpq p).symm b ≪≫
          Pseudofunctor.StrongTrans.associator (stF.vcomp fstpq) p b)
    let step6e : Cell(ofAlgSpace X, schemeStack S;
        r.vcomp ((stF.vcomp fstpq).vcomp (p.vcomp b)),
        r.vcomp ((stF.vcomp fstpq).vcomp moduli.toBase)) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (stF.vcomp fstpq) hbp)
    let step6f : Cell(ofAlgSpace X, schemeStack S;
        r.vcomp ((stF.vcomp fstpq).vcomp moduli.toBase),
        r.vcomp ((sndP.vcomp g.left).vcomp moduli.toBase)) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (twoFibreProductComm.{u, u + 1}
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) g.left) moduli.toBase)
    let step6g : Cell(ofAlgSpace X, schemeStack S;
        r.vcomp ((sndP.vcomp g.left).vcomp moduli.toBase),
        r.vcomp (sndP.vcomp (schemeStackMap T.hom))) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (Pseudofunctor.StrongTrans.associator sndP g.left moduli.toBase ≪≫
          eqToIso (congrArg (fun u => sndP.vcomp u) g.w))
    let step7 : Cell(ofAlgSpace X, schemeStack S;
        r.vcomp (sndP.vcomp (schemeStackMap T.hom)),
        algebraicSpaceStackMap (π ≫ AlgSpace.ofScheme.map T.hom)) :=
      (Pseudofunctor.StrongTrans.associator r sndP (schemeStackMap T.hom)).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eπ
          (schemeStackMap T.hom) ≪≫
        algebraicSpaceStackMapCompIso π (AlgSpace.ofScheme.map T.hom)
    let key : Cell(ofAlgSpace X, schemeStack S;
        algebraicSpaceStackMap (f ≫ AlgSpace.ofScheme.map y),
        algebraicSpaceStackMap (π ≫ AlgSpace.ofScheme.map T.hom)) :=
      step1.symm ≪≫ step2 ≪≫ step3 ≪≫ step4 ≪≫ step5 ≪≫ step6a ≪≫ step6b ≪≫
        step6c ≪≫ step6d ≪≫ step6e ≪≫ step6f ≪≫ step6g ≪≫ step7
    have hEq := hom_schemeStack_eq_of_iso key
    have hhom : (f ≫ AlgSpace.ofScheme.map y).hom =
        (π ≫ AlgSpace.ofScheme.map T.hom).hom := by
      ext b x
      have hb := congrArg (fun η : StackInGroupoids.Hom (ofAlgSpace X) (schemeStack S) =>
        (η.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x))) hEq
      have hb2 := congrArg (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj S) b) hb
      simp only [algebraicSpaceStackMap] at hb2
      exact hb2
    calc f ≫ AlgSpace.ofScheme.map y =
          ObjectProperty.homMk (f ≫ AlgSpace.ofScheme.map y).hom :=
        (CategoryTheory.ObjectProperty.homMk_eta _).symm
      _ = ObjectProperty.homMk (π ≫ AlgSpace.ofScheme.map T.hom).hom :=
        congrArg ObjectProperty.homMk hhom
      _ = π ≫ AlgSpace.ofScheme.map T.hom :=
        CategoryTheory.ObjectProperty.homMk_eta _
  exact ⟨⟨R, X, rfl, π, hπ, hRproper, f, hf, r, rfl, eπ, ef⟩⟩


/-- Starting from the universal stable-map comparison square equipped with its geometric,
base-compatibility, diagonal, properness, and cotangent-morphism descent data, construct global
families of closed-fibre curve models and thickening lift witnesses satisfying `γ`-coherence,
the evaluation characterization of coefficient modules, and the point-evaluation lift formula. -/
@[blueprint "stable_map_universal_square_models_and_lift_witnesses"]
private theorem stableMapUniversalSquareModelsAndLiftWitnesses
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hBase :
      stableMapUniversalSquareWith Y n β none (some (fun {B C} p q h iU eAbs =>
        cotangentObstructionComparisonBaseDataOnSquare Y n β p q h iU eAbs))) :
    stableMapUniversalSquareWith Y n β none (some (fun {B C} p q h iU eAbs =>
      let S : Scheme := Spec (.of ℂ)
      let moduli := stableMapDMRealization Y n β
      let M := moduli.X
      let U := twoFibreProductStack p q
      let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
      let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
      let y := schemeStackMap Y.structureMap
      ∃ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
        (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
        (b : StackInGroupoids.Hom B (schemeStack S))
        (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
        (eF : Cell(U, schemeStack S; F.vcomp y, ρ.vcomp h))
        (hp : HasSeparatedUnramifiedDiagonal p)
        (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
        (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr)
        (hc : hasAffineNodalSchemeCharts π),
        IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F ∧
        IsUniversalStableMapTargetAbsoluteLift Y n β p q h F ∧
        Nonempty (Cell(C, schemeStack S; q.vcomp b, h)) ∧
        Nonempty (Cell(M, schemeStack S; p.vcomp b, moduli.toBase)) ∧
        IsNormalizedSchemeTraceFamily tr ∧
        nodalTraceOnCompositeSchemeTests π p hU hM hc system ∧
        CotangentMorphismDescentOnSquare Y.structureMap p q π ρ
          (twoFibreProductComm p q) hM hU hB hC (SDM Y.scheme) (SDM S) hρ h F eF system hc ∧
        let P := inducedEtaleRingedToposMorphism π hM hU
        let R := unboundedTotalDirectImage P
        let D := (system.descent π hU hM hc).data
        let Ω := (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism y (SDM S) (SDM Y.scheme)).structureMap).1
        let ΩU := dmModulePullbackObj (SDM Y.scheme) hU F Ω
        let A := (DerivedCategory.singleFunctor (Modules U) 0).obj ΩU
        let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj D.line
        let E := R.obj (A ⊗ H)
        let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y.scheme)))
        Nonempty (E ≅ relativeMapObstructionComplex F π (SDM Y.scheme) hU hM Ω) ∧
        IsProperStack π ∧
        ∃ (models : ∀ (T : Over S) [IsAffine T.left]
            (g : StackOver.Hom (schemeOverStack T) moduli),
            StableMapCurveModel Y.structureMap p q F T g)
          (witnesses : ∀ t : SquareZeroLiftingTest p b,
            StableMapLiftWitness Y.structureMap p q b F hM hU TY t (models t.T t.g)),
          stableMapPointwiseGeomLaws Y.structureMap p q b F hM hU TY rfl models witnesses)) := by
  refine stableMapUniversalSquareWith_map_of_faithful_flat
    (stableMapUniversalSquareWith_open Y n β _ hBase) ?_
  intro B C p q h iU eAbs hpf hqf hQ
  obtain ⟨hB₀, hopen⟩ := hQ
  rw [cotangentObstructionComparisonBaseDataOnSquare_iff] at hB₀
  obtain ⟨hM, hU, hB, hC, b, F, eF, hp, hρ, tr, system, hc, hLiftComp, hLiftFull, ⟨hbq⟩, ⟨hbp⟩,
    hNorm, hNodal, hDesc, hEiso, hProper⟩ := hB₀
  let models : ∀ (T : Over (Spec (.of ℂ))) [IsAffine T.left]
      (g : StackOver.Hom (schemeOverStack T) (stableMapDMRealization Y n β)),
      StableMapCurveModel Y.structureMap p q F T g := fun T _ g =>
    (stableMapCurveModel_exists Y.structureMap p q b h F hProper eF hbq hbp T g).some
  have key := fun t : SquareZeroLiftingTest p b =>
    stableMapLiftWitness_of_square Y.structureMap p q b h F hM hU t (models t.T t.g)
      eF hbq (hopen F hLiftComp) (hpf t.T.left) hqf
  choose witnesses hw using key
  exact ⟨hM, hU, hB, hC, b, F, eF, hp, hρ, tr, system, hc, hLiftComp, hLiftFull, ⟨hbq⟩, ⟨hbp⟩,
    hNorm, hNodal, hDesc, hEiso, hProper, models, witnesses, hw⟩

/-- Compute the two BF classes for a prescribed kernel recovering the target differential. -/
@[blueprint "HodgeAtoms.Stack.stableMapTraceKernel_signed_classes"]
private theorem stableMapTraceKernel_signed_classes
    {S Y : Scheme.{0}} (z : Y ⟶ S) [Smooth z] (moduli : StackOver S)
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack S)) :
    let M := moduli.X
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
    let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
    let y := schemeStackMap z
    ∀ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
      (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
      (b : StackInGroupoids.Hom B (schemeStack S))
      (F : StackInGroupoids.Hom U (schemeStack Y))
      (eF : Cell(U, schemeStack S; F.vcomp y, ρ.vcomp h))
      (hp : HasSeparatedUnramifiedDiagonal p)
      (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
      (hc : hasAffineNodalSchemeCharts π),
      Nonempty (Cell(C, schemeStack S; q.vcomp b, h)) →
      Nonempty (Cell(M, schemeStack S; p.vcomp b, moduli.toBase)) →
      let Ω := (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism y (SDM S) (SDM Y)).structureMap).1
      let ΩU := (modulePullback (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism F (SDM Y) hU)).obj Ω
      let A := (DerivedCategory.singleFunctor (Modules U) 0).obj ΩU
      let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y)))
      ∀ (a : SmoothAtlas B.toSchPseudofunctor)
        (a' : SmoothAtlas C.toSchPseudofunctor)
        (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor),
        let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a
        let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
        let d := (smoothTargetRelativeDifferential z (SDM Y) (SDM S)
          aS hU hC ρ hρ a' h F eF).val
        let c := (RelativeDmCotangentDescent hM hU hB hC p ρ π q
          (twoFibreProductComm p q) I I').val
        let K := I.cotangentObject hM hB
        ∀ (hbc : IsIso c) (E : Der M) (φ : E ⟶ K),
          ∀ (models : ∀ (T : Over S) [IsAffine T.left]
              (g : StackOver.Hom (schemeOverStack T) moduli),
              StableMapCurveModel z p q F T g)
            (witnesses : ∀ t : SquareZeroLiftingTest p b,
              StableMapLiftWitness z p q b F hM hU TY t (models t.T t.g)),
            stableMapPointwiseGeomLaws z p q b F hM hU TY rfl models witnesses →
            ∀ (hΩ : SheafOfModules.isFiniteLocallyFree
                (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Ω)
              (hTY : SheafOfModules.isFiniteLocallyFree
                (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) TY),
            let pairY := (traceKernel_single_pairing (X := schemeStack Y) Ω hΩ hTY).choose
            ∀ (k : A ⟶ (dmStackDerivedPullback π hM hU).obj E)
              (e : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU (SDM Y) E TY),
              k ≫ (dmStackDerivedPullback π hM hU).map φ = d ≫ inv c →
              @IsTraceKernelFamily S moduli U (schemeStack Y) π F hU hM (SDM Y) Ω TY E hΩ hTY pairY hc k e →
              ∃ neg : ℤ → Bool, ∀ t : SquareZeroLiftingTest p b,
                StableMapCotangentComparisonRaw z p q b F hM hB hU hp I E φ TY t
                  (models t.T t.g) (witnesses t) (e.sign neg) := by
  refine fun hM hU hB hC b F eF hp hρ hc hq hb a a' aS hbc E φ models witnesses hg hΩ hTY k e hk he => ?_
  unfold stableMapPointwiseGeomLaws at hg
  simp only [eqToIso_refl, Iso.refl_trans] at hg
  exact (stableMapTraceKernel_obstruction_class z moduli p q h hM hU hB hC b F
    eF hp hρ hc hq hb a a' aS hbc models witnesses hg hΩ hTY).elim fun no ho =>
    (stableMapTraceKernel_difference_class z moduli p q h hM hU hB hC b F
      eF hp hρ hc hq hb a a' aS hbc models witnesses hg hΩ hTY).elim fun nd hd =>
    ⟨fun n => if n = 0 then nd else no, fun t =>
      stableMapCotangentComparisonRaw_of_intrinsic z p q b F hM hB hU hp
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a) E φ _ t
        (models t.T t.g) (witnesses t) e (fun n => if n = 0 then nd else no) _ hΩ hTY
        (pairY := (traceKernel_single_pairing (X := schemeStack Y) _ hΩ hTY).choose)
        hc k _ hk he (fun A' Bpres AΔ => ⟨ho t A' Bpres AΔ, hd t A' Bpres AΔ⟩)⟩


/-- Given coherent closed-fibre curve models and lift witnesses together with an obstruction-group
identification family satisfying an extra property `P`, the same family satisfies change-of-ideal
naturality `stableMapCotangentComparisonChangeIdealNaturality`. -/
@[blueprint "stable_map_cotangent_comparison_change_ideal_of_family"]
private theorem stableMapCotangentComparisonChangeIdealOfFamily
    {A : Type u} [CommRing A]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A)) [Smooth y]
    {moduli : StackOver (Spec (CommRingCat.of A))}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of A))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (E : Der moduli.X) (TY : Modules (schemeStack Y))
    (hTY : TY = (ihom (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y)
        (SDM (Spec (CommRingCat.of A))) (SDM Y)).structureMap).1).obj
        (𝟙_ (Modules (schemeStack Y))))
    (models : ∀ (T : Over (Spec (CommRingCat.of A))) [IsAffine T.left]
      (g : StackOver.Hom (schemeOverStack T) moduli), StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (hPointwiseGeom : stableMapPointwiseGeomLaws y p q b F hM hU TY hTY models witnesses)
    (P : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY → Prop)
    (hFam : dmObstructionGroupIdentificationFamilyWith (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY (some P)) :
    dmObstructionGroupIdentificationFamilyWith (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY
      (some (fun e =>
        P e ∧ stableMapCotangentComparisonChangeIdealNaturality y p q b F hM hU E TY
          models witnesses e)) := by
  obtain ⟨e, laws, hP⟩ := hFam
  refine ⟨e, laws, hP, ?_⟩
  exact stableMapCotangentComparison_of_pushout y p q b F hM hU E TY hTY
    models witnesses (fun t => (hPointwiseGeom t).2.1) e ⟨e, laws, rfl⟩
    (fun t => (hPointwiseGeom t).1) (fun t => (hPointwiseGeom t).2.2)

/-- Package the pointwise geometric laws, class comparisons, base-change naturality, and
change-of-ideal naturality into `stableMapCotangentComparisonFamily`. -/
private theorem stableMapCotangentComparisonFamily_of_pieces
    {A : Type u} [CommRing A]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A)) [Smooth y]
    {moduli : StackOver (Spec (CommRingCat.of A))}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of A))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (A_pres : RelativeDmCotangentPresentation p)
    (E : Der moduli.X) (φ : E ⟶ A_pres.cotangentObject hM hB)
    (TY : Modules (schemeStack Y))
    (hTY : TY = (ihom (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y)
        (SDM (Spec (CommRingCat.of A))) (SDM Y)).structureMap).1).obj
        (𝟙_ (Modules (schemeStack Y))))
    (models : ∀ (T : Over (Spec (CommRingCat.of A))) [IsAffine T.left]
      (g : StackOver.Hom (schemeOverStack T) moduli), StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (hGeom : stableMapPointwiseGeomLaws y p q b F hM hU TY hTY models witnesses)
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY)
    (hCls : ∀ t : SquareZeroLiftingTest p b,
      stableMapCotangentComparisonClasses y p q b F hM hB hU hp A_pres E φ TY t
        (models t.T t.g) (witnesses t) e)
    (hBC : stableMapCotangentComparisonBaseChangeNaturality y p q b F hM hU E TY
      models witnesses e)
    (hCI : stableMapCotangentComparisonChangeIdealNaturality y p q b F hM hU E TY
      models witnesses e) :
    stableMapCotangentComparisonFamily y p q b F hM hB hU hp A_pres E φ TY hTY e :=
  ⟨models, witnesses,
    fun t => ⟨(hGeom t).1, (hGeom t).2.1, (hGeom t).2.2, hCls t⟩, hBC, hCI⟩


/-- Comparison data used by the homology criterion. The group equivalences are
natural and the geometric lift data are supplied on each test separately. -/
def cotangentObstructionComparisonOnTests
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
          (tautologicalCurve Y n β).1))
    (eAbs : HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}) : Prop :=
  let S : Scheme := Spec (.of ℂ)
  let moduli := stableMapDMRealization Y n β
  let M := moduli.X
  let U := twoFibreProductStack p q
  let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
  let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
  let y := schemeStackMap Y.structureMap
  ∃ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
    (eF : Cell(U, schemeStack S; F.vcomp y, ρ.vcomp h))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π),
    IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F ∧
    IsUniversalStableMapTargetAbsoluteLift Y n β p q h F ∧
    Nonempty (Cell(C, schemeStack S; q.vcomp b, h)) ∧
    Nonempty (Cell(M, schemeStack S; p.vcomp b, moduli.toBase)) ∧
    IsNormalizedSchemeTraceFamily tr ∧
    nodalTraceOnCompositeSchemeTests π p hU hM hc system ∧
    CotangentMorphismDescentOnSquare Y.structureMap p q π ρ
      (twoFibreProductComm p q) hM hU hB hC (SDM Y.scheme) (SDM S) hρ h F eF system hc ∧
    let P := inducedEtaleRingedToposMorphism π hM hU
    let R := unboundedTotalDirectImage P
    let D := (system.descent π hU hM hc).data
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism y (SDM S) (SDM Y.scheme)).structureMap).1
    let ΩU := dmModulePullbackObj (SDM Y.scheme) hU F Ω
    let A := (DerivedCategory.singleFunctor (Modules U) 0).obj ΩU
    let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj D.line
    let E := R.obj (A ⊗ H)
    Nonempty (E ≅ relativeMapObstructionComplex F π (SDM Y.scheme) hU hM Ω) ∧
    let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y.scheme)))
    let trace := @NodalTraceData.trace U M π hU hM tr D ≫ (etaleDerivedTensorUnitIso M).inv
    ∀ (a : SmoothAtlas B.toSchPseudofunctor)
      (a' : SmoothAtlas C.toSchPseudofunctor) (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor),
      let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a
      let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
      let d := (smoothTargetRelativeDifferential Y.structureMap (SDM Y.scheme) (SDM S)
        aS hU hC ρ hρ a' h F eF).val
      let c := (RelativeDmCotangentDescent hM hU hB hC p ρ π q
        (twoFibreProductComm p q) I I').val
      let K := I.cotangentObject hM hB
      ∃ hbc : IsIso c,
      let composite := fun hproj => @universalCotangentMorphismComposite U M π hU hM A H
        (I'.cotangentObject hU hC) K d c hbc trace hproj
      ∃ hproj,
      let φ := composite hproj
      bfSquareZeroLiftNaturality hM hB p hp I φ ∧
      dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU
        (SDM Y.scheme) E TY (some (fun e =>
          ∀ t : SquareZeroLiftingTest p b,
            ∃ (model : StableMapCurveModel Y.structureMap p q F t.T t.g)
              (w : StableMapLiftWitness Y.structureMap p q b F hM hU TY t model),
              stableMapEvaluateFormula Y.structureMap p q b F hM hU TY t model w ∧
              stableMapCotangentComparisonClasses Y.structureMap p q b F hM hB hU hp I E φ TY t model w e))

/-- Take just the evaluation and class formulas for each test of the same group family. -/
@[blueprint "HodgeAtoms.Stack.stableMapTraceKernel_pointwise_data"]
private theorem stableMapTraceKernel_pointwise_data
    {S Y : Scheme.{0}} (z : Y ⟶ S) [Smooth z] (moduli : StackOver S)
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B)
    (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (I : RelativeDmCotangentPresentation p) (E : Der moduli.X) (φ : E ⟶ I.cotangentObject hM hB)
    (Ω TY : Modules (schemeStack Y))
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) TY)
    [pairY : ExactPairing ((DerivedCategory.singleFunctor (Modules (schemeStack Y)) 0).obj TY)
      ((DerivedCategory.singleFunctor (Modules (schemeStack Y)) 0).obj Ω)]
    (models : ∀ (T : Over S) [IsAffine T.left]
      (g : StackOver.Hom (schemeOverStack T) moduli), StableMapCurveModel z p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness z p q b F hM hU TY t (models t.T t.g))
    (heval : ∀ t : SquareZeroLiftingTest p b,
      stableMapEvaluateFormula z p q b F hM hU TY t (models t.T t.g) (witnesses t)) :
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst p q
    let A := (DerivedCategory.singleFunctor (Modules U) 0).obj ((modulePullback (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism F (SDM Y) hU)).obj Ω)
    ∀ (hc : hasAffineNodalSchemeCharts π)
      (r : A ⟶ (dmStackDerivedPullback π hM hU).obj (I.cotangentObject hM hB)),
      (∃ (k : A ⟶ (dmStackDerivedPullback π hM hU).obj E)
        (e : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU (SDM Y) E TY),
        k ≫ (dmStackDerivedPullback π hM hU).map φ = r ∧
        @IsTraceKernelFamily S moduli U (schemeStack Y) π F hU hM (SDM Y) Ω TY E hΩ hTY pairY hc k e) →
      (∀ (k : A ⟶ (dmStackDerivedPullback π hM hU).obj E)
        (e : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU (SDM Y) E TY),
        k ≫ (dmStackDerivedPullback π hM hU).map φ = r →
        @IsTraceKernelFamily S moduli U (schemeStack Y) π F hU hM (SDM Y) Ω TY E hΩ hTY pairY hc k e →
        ∃ neg : ℤ → Bool, ∀ t : SquareZeroLiftingTest p b,
          StableMapCotangentComparisonRaw z p q b F hM hB hU hp I E φ TY t
            (models t.T t.g) (witnesses t) (e.sign neg)) →
      (∀ (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli)
        (J : Modules (schemeStack T.left)) (_ : J.IsQuasicoherent)
        (i : ℤ), 1 < i → ∀ v : dmCohomGroup (SDM Y) (schemeStack_isDeligneMumford T.left)
          (dmStackFibreProduct_isDeligneMumford π g.left hU hM (schemeStack_isDeligneMumford T.left))
          ((TauCeti.Stack.twoFiberProduct.fst π g.left).vcomp F)
          (TauCeti.Stack.twoFiberProduct.snd π g.left) TY J i, v = 0) →
      dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU
        (SDM Y) E TY (some (fun e =>
          ∀ t : SquareZeroLiftingTest p b,
            ∃ (model : StableMapCurveModel z p q F t.T t.g)
              (w : StableMapLiftWitness z p q b F hM hU TY t model),
              stableMapEvaluateFormula z p q b F hM hU TY t model w ∧
              stableMapCotangentComparisonClasses z p q b F hM hB hU hp I E φ TY t model w e)) := by
  intro U π A hc r hrec hraw hpos
  obtain ⟨k, e, hk, he⟩ := hrec
  obtain ⟨neg, hr⟩ := hraw k e hk he
  have hlaws := dmTraceKernel_laws_of_vanishing moduli π F hU hM (SDM Y) Ω TY E
    hΩ hTY hc k e he hpos
  have hcl := stableMapCotangentComparisonClasses_of_signed_tests z p q b F hM hB hU hp I E φ TY
    models witnesses e hlaws neg hr
  exact (dmObstructionGroupIdentificationFamilyWith.mapAndExtract (R := True) hcl
    (fun _ hcls => ⟨trivial, fun t => ⟨models t.T t.g, witnesses t, heval t, hcls t⟩⟩)).2

/-- Recover the class equations on the chosen comparison square at each atlas. -/
@[blueprint "HodgeAtoms.Stack.cotangentObstructionComparisonOnTests_of_models"]
private theorem cotangentObstructionComparisonOnTests_of_models
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
          (tautologicalCurve Y n β).1))
    (eAbs : HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (hSquare :
      let S : Scheme := Spec (.of ℂ)
      let moduli := stableMapDMRealization Y n β
      let M := moduli.X
      let U := twoFibreProductStack p q
      let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
      let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
      let y := schemeStackMap Y.structureMap
      ∃ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
        (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
        (b : StackInGroupoids.Hom B (schemeStack S))
        (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
        (eF : Cell(U, schemeStack S; F.vcomp y, ρ.vcomp h))
        (hp : HasSeparatedUnramifiedDiagonal p)
        (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
        (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr)
        (hc : hasAffineNodalSchemeCharts π),
        IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F ∧
        IsUniversalStableMapTargetAbsoluteLift Y n β p q h F ∧
        Nonempty (Cell(C, schemeStack S; q.vcomp b, h)) ∧
        Nonempty (Cell(M, schemeStack S; p.vcomp b, moduli.toBase)) ∧
        IsNormalizedSchemeTraceFamily tr ∧
        nodalTraceOnCompositeSchemeTests π p hU hM hc system ∧
        CotangentMorphismDescentOnSquare Y.structureMap p q π ρ
          (twoFibreProductComm p q) hM hU hB hC (SDM Y.scheme) (SDM S) hρ h F eF system hc ∧
        let P := inducedEtaleRingedToposMorphism π hM hU
        let R := unboundedTotalDirectImage P
        let D := (system.descent π hU hM hc).data
        let Ω := (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism y (SDM S) (SDM Y.scheme)).structureMap).1
        let ΩU := dmModulePullbackObj (SDM Y.scheme) hU F Ω
        let A := (DerivedCategory.singleFunctor (Modules U) 0).obj ΩU
        let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj D.line
        let E := R.obj (A ⊗ H)
        let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y.scheme)))
        Nonempty (E ≅ relativeMapObstructionComplex F π (SDM Y.scheme) hU hM Ω) ∧
        IsProperStack π ∧
        ∃ (models : ∀ (T : Over S) [IsAffine T.left]
            (g : StackOver.Hom (schemeOverStack T) moduli),
            StableMapCurveModel Y.structureMap p q F T g)
          (witnesses : ∀ t : SquareZeroLiftingTest p b,
            StableMapLiftWitness Y.structureMap p q b F hM hU TY t (models t.T t.g)),
          stableMapPointwiseGeomLaws Y.structureMap p q b F hM hU TY rfl models witnesses)
    (hNat : ∀ (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
      (hB : IsAlgebraicStack B) (hp : HasSeparatedUnramifiedDiagonal p)
      {E : DerivedCategory (Modules (stableMapDMRealization Y n β).X)}
      (A : RelativeDmCotangentPresentation p) (φ : E ⟶ A.cotangentObject hM hB),
      bfSquareZeroLiftNaturality hM hB p hp A φ) :
    cotangentObstructionComparisonOnTests Y n β p q h iU eAbs := by
  let S : Scheme := Spec (.of ℂ)
  let moduli := stableMapDMRealization Y n β
  let M := moduli.X
  let U := twoFibreProductStack p q
  let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
  let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
  rcases hSquare with ⟨hM, hU, hB, hC, b, F, eF, hp, hρ, tr, system, hc,
    hLiftComp, hLiftFull, hbq, hbp, hNorm, hNodal, hDesc, hEiso, hProper,
    models, witnesses, hPointwiseGeom⟩
  refine ⟨hM, hU, hB, hC, b, F, eF, hp, hρ, tr, system, hc,
    hLiftComp, hLiftFull, hbq, hbp, hNorm, hNodal, hDesc, hEiso, ?_⟩
  have hDescUnfold := (cotangentMorphismDescentOnSquare_iff Y.structureMap p q π ρ
    (twoFibreProductComm p q) hM hU hB hC (SDM Y.scheme) (SDM S) hρ h F eF system hc).mp hDesc
  rcases hDescUnfold with ⟨hdual, hbcAll, hprojAll, _⟩
  refine fun a a' aS => ?_
  refine ⟨hbcAll a a', hprojAll a, ?_, ?_⟩
  · exact hNat hM hB hp _ _
  have hbc := hbcAll a a'
  have hproj := hprojAll a
  have hFull := hLiftFull
  have hGeom := hPointwiseGeom
  let D := (system.descent π hU hM hc).data
  let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a
  let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
  have hΩ := etaleNodalTargetDifferentials_isFiniteLocallyFree Y.structureMap (SDM Y.scheme) (SDM (Spec (.of ℂ)))
  have hTY := (smoothTargetTangentSingleAndFiniteLocallyFree Y.structureMap
    (SDM Y.scheme) (SDM (Spec (.of ℂ)))).2
  let pairY := (traceKernel_single_pairing (X := schemeStack Y.scheme) ((sheafDifferentialPair (inducedEtaleRingedToposMorphism
    (schemeStackMap Y.structureMap) (SDM (Spec (.of ℂ))) (SDM Y.scheme)).structureMap).1) hΩ hTY).choose
  have hk := stableMapTraceKernel_recovery (pairY := pairY) Y n β p q hM hU (SDM Y.scheme)
    (SDM (Spec (.of ℂ))) h F hFull hc _ hΩ hTY system
    ((DerivedCategory.singleFunctor (Modules (twoFibreProductStack p q)) (-1)).obj D.line)
    (@NodalTraceData.trace _ _ π hU hM tr D) hdual
    (I'.cotangentObject hU hC) (I.cotangentObject hM hB)
    (smoothTargetRelativeDifferential Y.structureMap (SDM Y.scheme) (SDM (Spec (.of ℂ)))
      aS hU hC ρ hρ a' h F eF).val
    (RelativeDmCotangentDescent hM hU hB hC p ρ π q (twoFibreProductComm p q) I I').val
    (relativeDmCotangent_isLE I hM hB) (relativeDmCotangent_cohomology_isQuasicoherent I hM hB) hproj
  exact stableMapTraceKernel_pointwise_data (pairY := pairY) Y.structureMap (stableMapDMRealization Y n β) p q b F
    hM hB hU hp I _ _ ((sheafDifferentialPair (inducedEtaleRingedToposMorphism
    (schemeStackMap Y.structureMap) (SDM (Spec (.of ℂ))) (SDM Y.scheme)).structureMap).1) ((ihom ((sheafDifferentialPair (inducedEtaleRingedToposMorphism
    (schemeStackMap Y.structureMap) (SDM (Spec (.of ℂ))) (SDM Y.scheme)).structureMap).1)).obj (𝟙_ (Modules (schemeStack Y.scheme)))) hΩ hTY models witnesses
    (fun t => (hGeom t).2.2) hc _ hk
    (stableMapTraceKernel_signed_classes Y.structureMap (stableMapDMRealization Y n β) p q h
      hM hU hB hC b F eF hp hρ hc hbq hbp a a' aS hbc _ _ models witnesses hGeom hΩ hTY)
    (dmTraceKernel_test_vanishing Y n β p q hM hU (SDM Y.scheme) (SDM (Spec (.of ℂ))) h F hFull hc)

/-- The universal square carries the pointwise comparison needed for the obstruction theory. -/
theorem cotangentObstructionComparisonTests
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    stableMapUniversalSquareWith Y n β none (some (fun {B C} p q h iU eAbs =>
      cotangentObstructionComparisonOnTests Y n β p q h iU eAbs)) := by
  have hBase := cotangentObstructionComparisonUniversalSquareBaseData Y n β
  have hWithModels := stableMapUniversalSquareModelsAndLiftWitnesses Y n β hBase
  rw [stableMapUniversalSquareWith_eq] at hWithModels ⊢
  rcases hWithModels with ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve,
    ib, ip, iq, hData⟩
  rcases hData with ⟨hSM, hSB, hSC, hDM, hAlgB, hAlgC, hFaith, hRepP, hRepQ, hHom, hComp⟩
  rcases hComp with ⟨hUG, hUS, hDMU, hRepPi, hPullback, iU, eAbs, eπ, ep',
    hNatPi, hNatP', hSliceU, hEquiv, hCell, hSquare⟩
  exact ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq,
    hSM, hSB, hSC, hDM, hAlgB, hAlgC, hFaith, hRepP, hRepQ, hHom,
    hUG, hUS, hDMU, hRepPi, hPullback, iU, eAbs, eπ, ep',
    hNatPi, hNatP', hSliceU, hEquiv, hCell,
    cotangentObstructionComparisonOnTests_of_models Y n β
      _ _ _ _ _ hSquare
      (fun hM hB hp {E} A φ => bfSquareZeroLiftNaturality_of_cotangentHom hM hB _ hp A φ)⟩

end HodgeAtoms.Stack
