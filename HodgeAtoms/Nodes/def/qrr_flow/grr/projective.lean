module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.lift
public import HodgeAtoms.Nodes.«def».qrr_flow.three.line
public import HodgeAtoms.Nodes.«def».qrr_flow.three.relation
public import HodgeAtoms.Nodes.«def».qrr_flow.three.character
public import HodgeAtoms.Nodes.«def».qrr_flow.three.segre.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped DirectSum
namespace HodgeAtoms
open Stack QRR


/-- Push an iterated line operation to the product and transport a selected
factor and hyperplane power together along a commuting square. -/
theorem qrrFlowGRRProjectivePairing {ar : ℕ} (pos : Fin ar)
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
    (f : Z ⟶ schemePower F.over ar) [IsProper f.left]
    {P : Type} [TopologicalSpace P] (π : C(P, ComplexPoint F.over)) (g : C(ComplexPoint Z, P))
    (ξ : OrdinaryCohomologyRing P ℂ)
    (hg : π.comp g = (schemePowerProjTop F.over ar pos).hom.comp (complexAnalytification.map f).hom)
    (hc : ordinaryCohomologyPullback ℂ g ξ = DirectSum.of (fun n : ℕ =>
      ((TopCat.of (ComplexPoint Z)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
      (complexIntegralClass (TopCat.of (ComplexPoint Z)) 2 (algebraicLineBundleFirstChernClass Z d L)))
    (a : OrdinaryCohomologyRing (ComplexPoint (schemePower F.over ar)) ℂ) :
    let T := schemePower F.over ar
    letI : AlgebraicGeometry.IsIntegral T.left := (schemePower_projective_integral F ar).1
    letI : IsLocallyNoetherian T.left := (schemePower_projective_integral F ar).2.1
    letI : IsProjective T.hom := (schemePower_projective_integral F ar).2.2.1
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) := (schemePower_projective_integral F ar).2.2.2.1
    letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := hZft
    ∃ A : OrdinaryCohomologyRing P ℂ →+ ℂ, ∀ (v : CohomologyRing F) (j : ℕ),
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T))
        (a * ordinaryCohomologyPullback ℂ (schemePowerProjTop F.over ar pos).hom v)
        (projectiveCycleClassTotal T (m - (j : ℤ))
          (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ f.left).toIntLinearMap
            (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Z.left (m - (j : ℤ))).toIntLinearMap
              (firstChernChowOperationIter (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ (stackFiniteLocallyFree_toEtale B) j m x)))) =
      A (ordinaryCohomologyPullback ℂ π v * ξ ^ j) := by
  intro T
  let : AlgebraicGeometry.IsIntegral T.left := (schemePower_projective_integral F ar).1
  let : IsLocallyNoetherian T.left := (schemePower_projective_integral F ar).2.1
  let : IsProjective T.hom := (schemePower_projective_integral F ar).2.2.1
  let : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) := (schemePower_projective_integral F ar).2.2.2.1
  let : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
  let : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := hZft
  let α : OrdinaryCohomologyRing (ComplexPoint Z) ℂ := ordinaryCohomologyPullback ℂ (complexAnalytification.map f).hom
    a
  let cl := projectiveCycleClassTotal Z m
    (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Z.left m).toIntLinearMap x)
  let A : OrdinaryCohomologyRing P ℂ →+ ℂ :=
    { toFun := fun w => totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Z))
        (α * ordinaryCohomologyPullback ℂ g w) cl
      map_zero' := by simp
      map_add' := by intros; simp only [map_add, mul_add, LinearMap.add_apply] }
  refine ⟨A, fun v j => ?_⟩
  let φ : C(ComplexPoint Z, ComplexPoint T) := (complexAnalytification.map f).hom
  let ψ : C(ComplexPoint T, ComplexPoint F.over) := (schemePowerProjTop F.over ar pos).hom
  have hsq : ordinaryCohomologyPullback ℂ φ (ordinaryCohomologyPullback ℂ ψ v) =
      ordinaryCohomologyPullback ℂ g (ordinaryCohomologyPullback ℂ π v) :=
    (ordinaryCohomologyPullback_comp φ ψ v).symm.trans
      ((congrArg (fun h : C(ComplexPoint Z, ComplexPoint F.over) =>
        ordinaryCohomologyPullback ℂ h v) hg.symm).trans (ordinaryCohomologyPullback_comp g π v))
  rw [qrrFlowProperPairing Z T f]
  erw [map_mul (ordinaryCohomologyPullback ℂ φ), hsq]
  refine (qrrFlowLineIter Z d hZ B hB L e m x
    (α * ordinaryCohomologyPullback ℂ g (ordinaryCohomologyPullback ℂ π v)) j).trans ?_
  dsimp only [A, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_mul (ordinaryCohomologyPullback ℂ g), map_pow (ordinaryCohomologyPullback ℂ g), hc, ← mul_assoc]
end HodgeAtoms
