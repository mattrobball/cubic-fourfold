module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.total_period.smooth_sheaf
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SingularComparison
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.HolomorphicDeRham
import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.Cochain
import Mathlib.Algebra.Homology.Embedding.Extend

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff

namespace HodgeAtoms

variable {X : Over (Spec (CommRingCat.of ℂ))} [IsIntegral X.left] [Smooth X.hom]
  [IsProjective X.hom]
  [ChartedSpace (Fin (TopologicalSpace.dim X.left) → ℂ) (ComplexPoint X)]
  [SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom]
  [IsManifold 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω (ComplexPoint X)]
  [IsManifold 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) ∞ (ComplexPoint X)]

/-- The constant-sheaf augmentation into singular cochains, followed by restriction to
smooth singular cochains, is the smooth singular augmentation. In degree zero this is
naturality of the zero-chain augmentation along the inclusion of the smooth singular
subcomplex. -/
theorem constantsToSingular_comp_continuousToSmooth :
    constantsToSingularCochainComplexInt X ℂ ≫
        continuousToSmoothCochainSheafComplexInt
          (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) =
      constantsToSmoothCochainSheafComplexInt
        (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) := by
  have hAug : ∀ (U : (Opens (ComplexPoint X))ᵒᵖ),
      (SSet.chainComplexMap
          (TauCeti.smoothSingularSubcomplex
            𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) U.unop).ι
          (ModuleCat.of ℂ ℂ)).f 0 ≫
        AlgebraicTopology.Singular.openZeroAugmentation ℂ
          (TopCat.of (ComplexPoint X)) U =
      smoothOpenZeroAugmentation (d := TopologicalSpace.dim X.left) U := by
    intro U
    have e1 : AlgebraicTopology.Singular.openZeroAugmentation ℂ
          (TopCat.of (ComplexPoint X)) U =
        AlgebraicTopology.Singular.simplicialZeroAugmentation ℂ
          (TopCat.toSSet.obj ((Opens.toTopCat (TopCat.of (ComplexPoint X))).obj U.unop)) := by
      unfold AlgebraicTopology.Singular.openZeroAugmentation
      rfl
    rw [e1, smoothOpenZeroAugmentation_eq]
    exact AlgebraicTopology.Singular.simplicialZeroAugmentation_naturality ℂ _
  have hPre : AlgebraicTopology.Singular.constantsToSingularCochainZero ℂ
        (TopCat.of (ComplexPoint X)) ≫
      continuousToSmoothCochainPresheafMap
          (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) 0 =
      constantsToSmoothCochainZero
        (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) := by
    ext U r c
    change ℂ at r
    rw [constantsToSmoothCochainZero_app_apply, constantSmoothZeroCochain_apply]
    simp only [NatTrans.comp_app, AddCommGrpCat.comp_apply]
    refine (LinearMap.congr_fun (continuousToSmoothCochainPresheafMap_app
      (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) 0 U
      ((AlgebraicTopology.Singular.constantsToSingularCochainZero ℂ
        (TopCat.of (ComplexPoint X))).app U r)) c).trans ?_
    change r * (AlgebraicTopology.Singular.openZeroAugmentation ℂ
        (TopCat.of (ComplexPoint X)) U).hom
        (((SSet.chainComplexMap
            (TauCeti.smoothSingularSubcomplex
              𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) U.unop).ι
            (ModuleCat.of ℂ ℂ)).f 0).hom c) =
      r * (smoothOpenZeroAugmentation (d := TopologicalSpace.dim X.left) U).hom c
    congr 1
    exact congrArg (fun f ↦ f.hom c) (hAug U)
  have hNat : AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℂ
        (TopCat.of (ComplexPoint X)) ≫
      continuousToSmoothCochainSheafComplexNat
          (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) =
      constantsToSmoothCochainSheafComplexNat
        (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    rw [CochainComplex.fromSingle₀Equiv_apply_coe,
      CochainComplex.fromSingle₀Equiv_apply_coe, HomologicalComplex.comp_f]
    rw [show (AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℂ
          (TopCat.of (ComplexPoint X))).f 0 =
        AlgebraicTopology.Singular.constantsToSingularCochainZeroSheaf ℂ
          (TopCat.of (ComplexPoint X)) from
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _]
    rw [constantsToSmoothCochainSheafComplexNat_f_zero]
    rw [continuousToSmoothCochainSheafComplexNat_f]
    show AlgebraicTopology.Singular.constantsToSingularCochainZeroSheaf ℂ
          (TopCat.of (ComplexPoint X)) ≫
        (presheafToSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
          AddCommGrpCat).map
          (continuousToSmoothCochainPresheafMap
            (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) 0) =
      constantsToSmoothCochainZeroSheaf
        (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X)
    have e2 : AlgebraicTopology.Singular.constantsToSingularCochainZeroSheaf ℂ
          (TopCat.of (ComplexPoint X)) =
        (presheafToSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
          AddCommGrpCat).map
          (AlgebraicTopology.Singular.constantsToSingularCochainZero ℂ
            (TopCat.of (ComplexPoint X))) := rfl
    rw [e2]
    have key := congrArg
      ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        AddCommGrpCat).map) hPre
    rw [Functor.map_comp] at key
    rw [constantsToSmoothCochainZeroSheaf_eq]
    exact key
  have e1 : constantsToSingularCochainComplexInt X ℂ =
      HomologicalComplex.extendMap
        (AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℂ
          (TopCat.of (ComplexPoint X))) ComplexShape.embeddingUpNat := rfl
  have key := congrArg
    (fun f => HomologicalComplex.extendMap f ComplexShape.embeddingUpNat) hNat
  rw [HomologicalComplex.extendMap_comp] at key
  rw [e1, continuousToSmoothCochainSheafComplexInt_eq,
    constantsToSmoothCochainSheafComplexInt_eq]
  exact key

end HodgeAtoms
