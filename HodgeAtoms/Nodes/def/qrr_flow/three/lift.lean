module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_flow.grr.lift
public import HodgeAtoms.Nodes.«def».qrr_flow.three.line
public import HodgeAtoms.Nodes.«def».qrr_flow.three.relation
public import HodgeAtoms.Nodes.«def».qrr_flow.three.character
public import HodgeAtoms.Nodes.«def».qrr_flow.three.segre.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api

import HodgeAtoms.Nodes.«def».qrr_flow.three.chart_line
import HodgeAtoms.Nodes.«def».qrr_flow.three.geometry
import HodgeAtoms.Nodes.«def».qrr_flow.three.scheme
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api.smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped DirectSum
namespace HodgeAtoms
open Stack QRR

/-- Realize the raw Segre powers on the scheme projective bundle. Its map to
the topological bundle of lines over the third factor carries the hyperplane
class to the complexified first Chern class of the twisting line. -/
theorem qrrFlowSegreLift (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    (atlas : TopologicalVectorBundleOnPointsAtlas F.over r V.obj)
    (hr' : 1 ≤ r) :
    let T := schemePower F.over 3
    let S : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
    let p : StackInGroupoids.Hom S.X (schemeStack F.scheme) :=
      schemeStackMap (Limits.WidePullback.π (fun _ : Fin 3 => F.over.hom) 2)
    let V' : FiniteLocallyFreeSheaf.FixedRank F.over.left r :=
      ⟨V, (FiniteLocallyFreeSheaf.isConstantRank_iff V r).mpr hV⟩
    let W := (topologicalVectorBundleOnPoints F.over r V' atlas).Fiber
    let P := SymplecticGeometry.Bundle.ProjectiveBundle ℂ (Fin r → ℂ) W
    let πTop : TopCat.of P ⟶ TopCat.of (ComplexPoint F.over) :=
      TopCat.ofHom (SymplecticGeometry.Bundle.ProjectiveBundle.projection ℂ (Fin r → ℂ) W)
    let c1TautInt : (TopCat.of P).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
      TauCeti.lineFirstChernClass ℂ
        (SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ (Fin r → ℂ) W) (Module.finrank_self ℂ)
    let unliftK := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ)
      (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso ℂ (TopCat.of P)).1
    let pK : (TopCat.of P).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      unliftK.hom.hom
        (((singularCoefficientChange.{0} (Int.castRingHom ℂ) (TopCat.of P)).1.2 2).hom
          c1TautInt)
    let ξ : OrdinaryCohomologyRing P ℂ :=
      DirectSum.of (fun n : ℕ => ((TopCat.of P).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2 pK
    ∀ (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S) (z : ℤ) (x : rationalChowGroup S.X z),
    ∃ (Z : Over (Spec (.of ℂ))) (_ : AlgebraicGeometry.IsIntegral Z.left)
      (_ : IsLocallyNoetherian Z.left) (_ : IsProjective Z.hom) (hft : LocallyOfFiniteType Z.hom)
      (d : ℕ) (_ : SmoothOfRelativeDimension d Z.hom)
      (_ : T2Space (ComplexPoint Z)) (_ : SecondCountableTopology (ComplexPoint Z))
      (f : Z ⟶ T) (_ : IsProper f.left)
      (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
      (B : StackFiniteLocallyFreeModule (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
      (_ : ∀ x t, (B.pullback x).rank t = 1)
      (_ : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale B))
      (L : InvertibleSheaf Z.left) (_ : (B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ L.obj)
      (g : C(ComplexPoint Z, P)) (y : rationalChowGroup (schemeStack Z.left) (z + (r : ℤ) - 1)),
      πTop.hom.comp g = (schemePowerProjTop F.over 3 2).hom.comp (complexAnalytification.map f).hom ∧
      ordinaryCohomologyPullback ℂ g ξ = DirectSum.of (fun n : ℕ =>
        ((TopCat.of (ComplexPoint Z)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (complexIntegralClass (TopCat.of (ComplexPoint Z)) 2 (algebraicLineBundleFirstChernClass Z d L)) ∧
      letI : IsLocallyNoetherian T.left := (schemePower_projective_integral F 3).2.1
      letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) := (schemePower_projective_integral F 3).2.2.2.1
      letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
      letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := hft
      ∀ j : ℕ, let m := z + (r : ℤ) - 1 - (j : ℤ);
        LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ T.left m).toIntLinearMap
          ((segreOperationsDMStacks S hS (stackFiniteLocallyFree_pullback p E) r
            (stackFiniteLocallyFree_pullback_rank p E r hr)).1 j z x) =
        LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ f.left).toIntLinearMap
          (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Z.left m).toIntLinearMap
            (firstChernChowOperationIter (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ (stackFiniteLocallyFree_toEtale B)
              j (z + (r : ℤ) - 1) y)) := by
  exact qrrFlowGRRSegreLift (2 : Fin 3) F V E r hr hV e atlas hr'

end HodgeAtoms
