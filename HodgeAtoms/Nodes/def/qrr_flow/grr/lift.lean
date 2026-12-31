module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.three.line
public import HodgeAtoms.Nodes.«def».qrr_flow.three.relation
public import HodgeAtoms.Nodes.«def».qrr_flow.three.character
public import HodgeAtoms.Nodes.«def».qrr_flow.three.segre.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api

import HodgeAtoms.Nodes.«def».qrr_flow.grr.chart_line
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
the topological bundle of lines over the selected factor carries the hyperplane
class to the complexified first Chern class of the twisting line. -/
theorem qrrFlowGRRSegreLift {ar : ℕ} (pos : Fin ar) (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    (atlas : TopologicalVectorBundleOnPointsAtlas F.over r V.obj)
    (hr' : 1 ≤ r) :
    let T := schemePower F.over ar
    let S : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
    let p : StackInGroupoids.Hom S.X (schemeStack F.scheme) :=
      schemeStackMap (Limits.WidePullback.π (fun _ : Fin ar => F.over.hom) pos)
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
      πTop.hom.comp g = (schemePowerProjTop F.over ar pos).hom.comp (complexAnalytification.map f).hom ∧
      ordinaryCohomologyPullback ℂ g ξ = DirectSum.of (fun n : ℕ =>
        ((TopCat.of (ComplexPoint Z)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (complexIntegralClass (TopCat.of (ComplexPoint Z)) 2 (algebraicLineBundleFirstChernClass Z d L)) ∧
      letI : IsLocallyNoetherian T.left := (schemePower_projective_integral F ar).2.1
      letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) := (schemePower_projective_integral F ar).2.2.2.1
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
  intro T S p V' W P πTop c1TautInt unliftK pK ξ hS z x
  let E' := stackFiniteLocallyFree_pullback p E
  have hrE := stackFiniteLocallyFree_pullback_rank p E r hr
  let A := stackFiniteLocallyFree_toEtale E'
  have hA := stackFiniteLocallyFree_toEtale_hasRank hS.1 E' r hrE
  let a := Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor
  let N := projectiveBundleTestModule hS.1 A hA a
  let M := N.dual
  let D : SheafOfModules T.left.ringCatSheaf := M.obj
  have hloc : D.IsLocallyFree := M.property.1
  let : M.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
  have hN : FiniteLocallyFreeSheaf.isConstantRank T.left r N :=
    projectiveBundleTestModule_isConstantRank hS.1 A hA a
  have hM : FiniteLocallyFreeSheaf.isConstantRank T.left r M := by
    apply (FiniteLocallyFreeSheaf.isConstantRank_iff M r).mpr
    rw [show M.rank = N.rank from FiniteLocallyFreeSheaf.rank_dual N]
    exact (FiniteLocallyFreeSheaf.isConstantRank_iff N r).mp hN
  let Z : Over (Spec (.of ℂ)) := Over.mk (M.obj.projectiveBundleπ ≫ T.hom)
  let f : Z ⟶ T := Over.homMk M.obj.projectiveBundleπ rfl
  let t := ar * TopologicalSpace.dim F.over.left
  let d := r - 1 + t
  have hT := schemePower_projective_integral F ar
  let : AlgebraicGeometry.IsIntegral T.left := hT.1
  let : IsLocallyNoetherian T.left := hT.2.1
  let : IsProjective T.hom := hT.2.2.1
  let : LocallyOfFiniteType T.hom := hT.2.2.2.1
  let : IsSeparated T.hom := hT.2.2.2.2.1
  have ht : SmoothOfRelativeDimension t T.hom :=
    schemePower_smoothOfRelativeDimension F.over (TopologicalSpace.dim F.over.left) ar
  obtain ⟨hI, hPr, hd⟩ := qrrFlowChartGeometry T t M r hr' hM
  let : AlgebraicGeometry.IsIntegral Z.left := hI
  let : IsProjective Z.hom := hPr
  let : SmoothOfRelativeDimension d Z.hom := hd
  let : Smooth Z.hom := SmoothOfRelativeDimension.smooth d _
  let : IsProper Z.hom := IsProjective.isProper
  let : IsProper (f.left ≫ T.hom) := by rw [Over.w]; infer_instance
  let : IsProper f.left := IsProper.of_comp f.left T.hom
  let : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian f.left
  let : SecondCountableTopology (ComplexPoint Z) := ComplexPoint.secondCountableTopology Z
  let X : StackOver (Spec (.of ℂ)) := ⟨schemeStack Z.left, schemeStackMap Z.hom⟩
  have hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X := schemeStackOver_dm_ft Z
  obtain ⟨q, hq, hqp⟩ := qrrFlowProjectiveChart T hS.1 A hA
  let τ := stackTautologicalLineSubbundle S hS.1 E' hrE
  let B := stackFiniteLocallyFree_pullback q τ.twisting
  have hB : ∀ u v, (B.pullback u).rank v = 1 :=
    stackFiniteLocallyFree_pullback_rank q τ.twisting 1 τ.twisting_rank_eq
  have hi := etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank hX.1 B 1 hB)
  obtain ⟨L, eL, g, hg, hξ⟩ := qrrFlowGRRChartLine pos F V E r hr hV e atlas hr' hS Z
    hI hPr d hd inferInstance inferInstance f q hqp
  obtain ⟨y, hy⟩ := qrrFlowSchemePowers f hX hS E' r hrE hr' z x q hq hqp hi
  exact ⟨Z, hI, inferInstance, hPr, inferInstance, d, hd, inferInstance, inferInstance, f,
    inferInstance, hX, B, hB, hi, L, eL, g, y, hg, hξ, hy⟩
end HodgeAtoms
