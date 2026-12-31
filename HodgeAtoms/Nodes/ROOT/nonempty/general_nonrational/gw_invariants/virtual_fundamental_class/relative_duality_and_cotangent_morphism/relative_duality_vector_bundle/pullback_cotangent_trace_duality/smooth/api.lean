module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_trace_duality
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_trace_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_on_composite_scheme_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.stable_map_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.cotangent_naturality.api
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency true

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
open Opposite HodgeAtoms.Nodes.«def».stack_layer.slice_extension
/-- Trace duality for bundles implies the full smooth cotangent specialization,
including its comparison with arbitrary further pullbacks. -/
theorem pullbackCotangentTraceDuality_of_smooth
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hc : hasAffineNodalSchemeCharts π) {tr : SchemeNodalTraceFamily.{u}}
    (system : NodalTraceDescentSystem tr)
    {Y S₀ : Scheme.{u}} (pY : Y ⟶ S₀) [Smooth pY]
    (F : StackInGroupoids.Hom U (schemeStack Y))
    (hδ : ∀ V : Mod[U], SheafOfModules.isFiniteLocallyFree (Oet[U]) V →
      let D := (system.descent π hU hM hc).data
      IsIso (etaleNodalTraceDuality π hU hM ((Single[U]).obj V)
        ((Shift[U]).obj D.line) D.trace)) :
    pullbackCotangentTraceDuality π hU hM hc system pY F := by
  let ΩY : Mod[schemeStack Y] :=
    (sheafDifferentialPair (E[schemeStackMap pY, DM[S₀], DM[Y]]).structureMap).1
  have hΩ : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y]) ΩY :=
    etaleNodalTargetDifferentials_isFiniteLocallyFree pY (DM[Y]) (DM[S₀])
  have h := pullbackTraceDuality_of_bundle π hU hM hc system ΩY hΩ F hδ
  unfold pullbackCotangentTraceDuality
  dsimp only at h ⊢
  with_reducible exact h

/-- Transfer an extra property of a universal square using the comparison
of its first projection with the tautological projection. -/
theorem stableMapUniversalSquareWith_projection
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {P Q : ∀ {B C : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X B →
      StackInGroupoids.Hom C B → Prop}
    (geometry : stableMapUniversalSquareWith Y n β (some P))
    (step : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B), P p q →
        let S₀ : Scheme.{0} := Spec (.of ℂ)
        letI := degreeStableMapProperty_isClosed Y n β
        let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
        let abs : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
          (Over.forget S₀).op.toPseudofunctor
        let U₀ := tautologicalCurve Y n β
        let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
        let U₀abs := sliceExtension U₀.1
        let M := (stableMapDMRealization Y n β).X
        let U := StackInGroupoids.twoFiberProduct p q
        let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
        (∃ (iM : M₀ ⟶ abs.comp Mabs)
            (iU : U₀.1 ⟶ abs.comp U₀abs)
            (eAbs : U₀abs ⟶ U.toSchPseudofunctor.comp catULift.{1}),
            IsSliceInclusion.{1, 0, 0, 1} M₀ iM ∧
            IsSliceInclusion.{1, 0, 1, 1} U₀.1 iU ∧
            (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
            (let leftπ := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} π)
             let rightπ := U₀.2 ≫ liftStrongTrans.{1} iM
             ∃ eπ : ∀ T, leftπ.app T ≅ rightπ.app T,
               ∀ {a b : LocallyDiscrete (Over S₀)ᵒᵖ} (φ : a ⟶ b),
                 U₀.1.map φ ◁ (eπ b).hom ≫ (rightπ.naturality φ).hom =
                   (leftπ.naturality φ).hom ≫
                     (eπ a).hom ▷ ((abs.comp Mabs).comp catULift.{1}).map φ)) → Q p q) :
    stableMapUniversalSquareWith Y n β (some Q) := by
  rw [stableMapUniversalSquareWith_eq] at geometry ⊢
  obtain ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq,
    hSliceM, hSliceB, hSliceC, hDM, hAlgB, hAlgC, hFaithful, hRepP, hRepQ, hFamily,
    hComparison, hP⟩ := geometry
  refine ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq,
    hSliceM, hSliceB, hSliceC, hDM, hAlgB, hAlgC, hFaithful, hRepP, hRepQ, hFamily,
    hComparison, ?_⟩
  refine step _ _ hP ?_
  obtain ⟨_, _, _, _, _, iU, eAbs, eπ, _, hπ, _, hiU, heAbs, _⟩ := hComparison
  dsimp +instances only [StackInGroupoids.twoFiberProduct, congrArg, stableMapDMRealization, StackOver.ofSlice]
  with_reducible refine ⟨iM, iU, eAbs, hSliceM, hiU, heAbs, ?_⟩
  dsimp +instances only [tautologicalCurve] at eπ hπ ⊢
  with_reducible refine ⟨eπ, ?_⟩
  intro a b φ
  with_reducible exact hπ φ


end HodgeAtoms
