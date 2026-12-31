module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective
public import HodgeAtoms.Nodes.«def».qrr_flow.three.lift
public import HodgeAtoms.Nodes.«def».qrr_flow.three.line
public import HodgeAtoms.Nodes.«def».qrr_flow.three.relation
public import HodgeAtoms.Nodes.«def».qrr_flow.three.character
public import HodgeAtoms.Nodes.«def».qrr_flow.three.segre.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped DirectSum
namespace HodgeAtoms
open Stack QRR


/-- Push an iterated line operation to the triple product and transport the last
factor and hyperplane power together along a commuting square. -/
theorem qrrFlowProjectivePairing
    (F : SmoothProjectiveComplexVariety)
    (Z : Over (Spec (.of ℂ))) [AlgebraicGeometry.IsIntegral Z.left]
    [IsLocallyNoetherian Z.left] [IsProjective Z.hom] [hZft : LocallyOfFiniteType Z.hom]
    (d : ℕ) [SmoothOfRelativeDimension d Z.hom]
    [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (B : StackFiniteLocallyFreeModule (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
    (hB : ∀ x t, (B.pullback x).rank t = 1)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (L : InvertibleSheaf Z.left) (e : (B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ L.obj)
    (m : ℤ) (x : rationalChowGroup (schemeStack Z.left) m)
    (f : Z ⟶ schemePower F.over 3) [IsProper f.left]
    {P : Type} [TopologicalSpace P] (π : C(P, ComplexPoint F.over)) (g : C(ComplexPoint Z, P))
    (ξ : OrdinaryCohomologyRing P ℂ)
    (hg : π.comp g = (schemePowerProjTop F.over 3 2).hom.comp (complexAnalytification.map f).hom)
    (hc : ordinaryCohomologyPullback ℂ g ξ = DirectSum.of (fun n : ℕ =>
      ((TopCat.of (ComplexPoint Z)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
      (complexIntegralClass (TopCat.of (ComplexPoint Z)) 2 (algebraicLineBundleFirstChernClass Z d L)))
    (a b u : CohomologyRing F) :
    let T := schemePower F.over 3
    letI : AlgebraicGeometry.IsIntegral T.left := (schemePower_projective_integral F 3).1
    letI : IsLocallyNoetherian T.left := (schemePower_projective_integral F 3).2.1
    letI : IsProjective T.hom := (schemePower_projective_integral F 3).2.2.1
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) := (schemePower_projective_integral F 3).2.2.2.1
    letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := hZft
    ∃ A : OrdinaryCohomologyRing P ℂ →+ ℂ, ∀ (v : CohomologyRing F) (j : ℕ),
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T))
        (externalCupProduct ℂ 3 (schemePowerProjTop F.over 3) ![a,b,u*v])
        (projectiveCycleClassTotal T (m - (j : ℤ))
          (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ f.left).toIntLinearMap
            (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Z.left (m - (j : ℤ))).toIntLinearMap
              (firstChernChowOperationIter (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ (stackFiniteLocallyFree_toEtale B) j m x)))) =
      A (ordinaryCohomologyPullback ℂ π v * ξ ^ j) := by
  intro T
  obtain ⟨A, hA⟩ := qrrFlowGRRProjectivePairing (2 : Fin 3) F Z d hZ B hB L e m x f π g ξ hg hc
    (externalCupProduct ℂ 3 (schemePowerProjTop F.over 3) ![a,b,u])
  refine ⟨A, fun v j => ?_⟩
  have hv : externalCupProduct ℂ 3 (schemePowerProjTop F.over 3) ![a,b,u*v] =
      externalCupProduct ℂ 3 (schemePowerProjTop F.over 3) ![a,b,u] *
        ordinaryCohomologyPullback ℂ (schemePowerProjTop F.over 3 2).hom v := by
    simp only [externalCupProduct_eq_def, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, List.prod_cons,
      Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero, List.prod_nil,
      mul_one, AlgHom.toLinearMap_apply, map_mul, mul_assoc]
    rfl
  rw [hv]
  exact hA v j

end HodgeAtoms
