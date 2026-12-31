module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.complex_conjugation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization

/-- Restriction to an integral clopen subvariety commutes with the rational-base-change
conjugation on singular cohomology with lifted complex coefficients. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components_conjugate.clopen_restriction"]
theorem componentRestriction_complexConjugation
    (X : Over (Spec (CommRingCat.of ℂ))) [Smooth X.hom] [IsProjective X.hom]
    (hfinite : ∀ m : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of (ComplexPoint X))).homology m))
    (Y : Over (Spec (CommRingCat.of ℂ))) (i : Y ⟶ X)
    [IsOpenImmersion i.left] [IsClosedImmersion i.left]
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (n : ℕ) :
    let H := TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n
    let res := (H.map (complexAnalytification.map i).op).hom
    ∃ hfiniteY : ∀ m : ℕ, FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of (ComplexPoint Y))).homology m),
      ∀ x : H.obj (Opposite.op (complexAnalytification.obj X)),
        res ((HodgeAtoms.complexConjugation (ComplexPoint X) hfinite n).1 x) =
          (HodgeAtoms.complexConjugation (ComplexPoint Y) hfiniteY n).1 (res x) := by
  intro H res
  have hY := HodgeAtoms.finiteDimensional_singularHomology_smoothProjectiveComplexPoint Y
  refine ⟨hY, fun x => ?_⟩
  let g := complexAnalytification.map i
  let dX := HodgeAtoms.rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint X))
  let dY := HodgeAtoms.rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))
  have hnat := (HodgeAtoms.singularCoefficientChange_naturality (algebraMap ℚ ℂ) g).2 n
  have key : ∀ y, res ((dX.1.2.1 n).hom y) =
      (dY.1.2.1 n).hom ((TopCat.singularCohomologyMap g n).hom y) := by
    intro y
    rw [dX.2.2.1 n, dY.2.2.1 n]
    exact (congrArg (fun f => f.hom y) hnat).symm
  obtain ⟨e, he⟩ := HodgeAtoms.finiteComparison_rationalToComplexCoefficients
    (ComplexPoint X) hfinite n |>.1
  have hfixX := (HodgeAtoms.complexConjugation (ComplexPoint X) hfinite n).2.2.1
  have hfixY := (HodgeAtoms.complexConjugation (ComplexPoint Y) hY n).2.2.1
  have he1 : ∀ (z : ℂ) y, e (z ⊗ₜ[ℚ] y) = z • (dX.1.2.1 n).hom y := fun z y => by
    rw [show e (z ⊗ₜ[ℚ] y) = ((dX.1.2.1 n).hom).liftBaseChange ℂ (z ⊗ₜ[ℚ] y) from
      LinearMap.congr_fun he _, LinearMap.liftBaseChange_tmul]
  obtain ⟨t, rfl⟩ : ∃ t, e t = x := ⟨e.symm x, e.apply_symm_apply x⟩
  induction t with
  | tmul z y =>
    rw [he1]
    erw [map_smulₛₗ (HodgeAtoms.complexConjugation (ComplexPoint X) hfinite n).1, hfixX,
      map_smul res, map_smul res, key,
      map_smulₛₗ (HodgeAtoms.complexConjugation (ComplexPoint Y) hY n).1, hfixY]
    rfl
  | add s u hs hu =>
    rw [map_add, map_add]
    exact (res.map_add _ _).trans ((congrArg₂ (· + ·) hs hu).trans
      ((map_add (HodgeAtoms.complexConjugation (ComplexPoint Y) hY n).1 _ _).symm.trans
        (congrArg _ (res.map_add _ _).symm)))

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
