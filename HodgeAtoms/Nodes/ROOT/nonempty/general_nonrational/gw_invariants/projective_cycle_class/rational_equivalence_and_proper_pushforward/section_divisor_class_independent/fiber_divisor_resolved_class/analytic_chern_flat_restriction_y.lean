module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.Diffeomorph
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_flat_restriction_y_preimage_partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_flat_restriction_y_local_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.AlgebraicGeometry.Morphisms.Dominant


/-!
# Flat Chern restriction on the Y side
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- An integral class specified on a finite clopen partition by the first Chern classes of
the restricted line bundle has the same restriction on every constant-dimensional clopen. -/
@[blueprint "analytic_chern_flat_restriction_y"]
theorem analyticChernFlatRestrictionY
    (Y : Over (Spec ↧ℂ))
    [Smooth Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (m : ℕ) (V : Fin m → Y.left.Opens) (de : Fin m → ℕ)
    (hVcl : ∀ i, IsClopen (V i).carrier)
    (hVpair : Pairwise fun i j => Disjoint (V i).carrier (V j).carrier)
    (hVcover : (⋃ i, (V i).carrier) = Set.univ)
    (hVdim : ∀ i, SmoothOfRelativeDimension (de i) ((V i).ι ≫ Y.hom))
    (cY : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2)
    (hcY : ∀ j,
      let U := ComplexPoint.openScheme Y (V j)
      let ι := ComplexPoint.openInclusion Y (V j)
      let M := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι.left).obj L
      let Z := generalAnalyticLineBundle U M
      letI : SmoothOfRelativeDimension (de j) U.hom := hVdim j
      letI : T2Space (ComplexPoint Y) := separated_analytic_points_t2 Y
      letI : SecondCountableTopology (ComplexPoint Y) :=
        generalAnalyticLineBundle_finite_type_second_countable Y
      letI : T2Space (ComplexPoint U) := (ComplexPoint.isOpenEmbedding_map_open Y (V j)).t2Space
      letI : SecondCountableTopology (ComplexPoint U) :=
        (ComplexPoint.isOpenEmbedding_map_open Y (V j)).isEmbedding.secondCountableTopology
      letI : Z.IsContMDiff 𝓘(ℂ, Fin (de j) → ℂ) ω :=
        (algebraicLineBundleCore_isHolomorphic U M).1 (de j)
      AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap ι)) cY =
        integralFirstChernClass (de j) (ComplexPoint U) Z.Fiber)
    (V' : Y.left.Opens) (_ : IsClopen (V' : Set Y.left)) (d' : ℕ)
    [SmoothOfRelativeDimension d' (V'.ι ≫ Y.hom)] :
    let U := ComplexPoint.openScheme Y V'
    let ι := ComplexPoint.openInclusion Y V'
    let M := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι.left).obj L
    let Z := generalAnalyticLineBundle U M
    letI : SmoothOfRelativeDimension d' U.hom :=
      inferInstanceAs (SmoothOfRelativeDimension d' (V'.ι ≫ Y.hom))
    letI : T2Space (ComplexPoint Y) := separated_analytic_points_t2 Y
    letI : SecondCountableTopology (ComplexPoint Y) :=
      generalAnalyticLineBundle_finite_type_second_countable Y
    letI : T2Space (ComplexPoint U) := (ComplexPoint.isOpenEmbedding_map_open Y V').t2Space
    letI : SecondCountableTopology (ComplexPoint U) :=
      (ComplexPoint.isOpenEmbedding_map_open Y V').isEmbedding.secondCountableTopology
    letI : Z.IsContMDiff 𝓘(ℂ, Fin d' → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic U M).1 d'
    AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap ι)) cY =
      integralFirstChernClass d' (ComplexPoint U) Z.Fiber := by
  classical
  let U' := ComplexPoint.openScheme Y V'
  let ι' := ComplexPoint.openInclusion Y V'
  let W : Fin m → U'.left.Opens := fun j => ι'.left ⁻¹ᵁ V j
  obtain ⟨hWcl, hWpair, hWcover⟩ :=
    analyticChernFlatRestrictionYPreimagePartition ι'.left m V hVcl hVpair hVcover
  have hBij := singularCohomology_clopen_partition_bijective U' m W hWcl hWpair hWcover
  apply hBij.1
  funext j
  let Uj := ComplexPoint.openScheme U' (W j)
  let ιU := ComplexPoint.openInclusion U' (W j)
  let Vi := ComplexPoint.openScheme Y (V j)
  let ιV := ComplexPoint.openInclusion Y (V j)
  let fV : Uj ⟶ Vi := Over.homMk (ι'.left.resLE (V j) (W j) le_rfl) (by
    change (ι'.left.resLE (V j) (W j) le_rfl) ≫ ((V j).ι ≫ Y.hom) =
      (W j).ι ≫ (V'.ι ≫ Y.hom)
    calc
      (ι'.left.resLE (V j) (W j) le_rfl) ≫ ((V j).ι ≫ Y.hom) =
          ((ι'.left.resLE (V j) (W j) le_rfl) ≫ (V j).ι) ≫ Y.hom := by
            simp [Category.assoc]
      _ = ((W j).ι ≫ ι'.left) ≫ Y.hom := by
            rw [Scheme.Hom.resLE_comp_ι]
      _ = (W j).ι ≫ (V'.ι ≫ Y.hom) := by
            simp [ComplexPoint.openScheme, ComplexPoint.openInclusion, Category.assoc])
  have hcomp : ιU ≫ ι' = fV ≫ ιV := by
    ext
    change (W j).ι ≫ V'.ι =
      (ι'.left.resLE (V j) (W j) le_rfl) ≫ (V j).ι
    rw [Scheme.Hom.resLE_comp_ι]
    simpa [ι', ComplexPoint.openInclusion]
  haveI : SmoothOfRelativeDimension d' U'.hom :=
    inferInstanceAs (SmoothOfRelativeDimension d' (V'.ι ≫ Y.hom))
  haveI : SmoothOfRelativeDimension d' Uj.hom :=
    inferInstanceAs (SmoothOfRelativeDimension d' ((W j).ι ≫ U'.hom))
  haveI : SmoothOfRelativeDimension (de j) Vi.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (de j) ((V j).ι ≫ Y.hom))
  haveI : T2Space (ComplexPoint Y) := separated_analytic_points_t2 Y
  haveI : SecondCountableTopology (ComplexPoint Y) :=
    generalAnalyticLineBundle_finite_type_second_countable Y
  haveI : T2Space (ComplexPoint U') := (ComplexPoint.isOpenEmbedding_map_open Y V').t2Space
  haveI : SecondCountableTopology (ComplexPoint U') :=
    (ComplexPoint.isOpenEmbedding_map_open Y V').isEmbedding.secondCountableTopology
  haveI : T2Space (ComplexPoint Uj) := (ComplexPoint.isOpenEmbedding_map_open U' (W j)).t2Space
  haveI : SecondCountableTopology (ComplexPoint Uj) :=
    (ComplexPoint.isOpenEmbedding_map_open U' (W j)).isEmbedding.secondCountableTopology
  haveI : T2Space (ComplexPoint Vi) := (ComplexPoint.isOpenEmbedding_map_open Y (V j)).t2Space
  haveI : SecondCountableTopology (ComplexPoint Vi) :=
    (ComplexPoint.isOpenEmbedding_map_open Y (V j)).isEmbedding.secondCountableTopology
  let M' := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι'.left).obj L
  let MU := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ιU.left).obj M'
  let MV := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ιV.left).obj L
  let Z' := generalAnalyticLineBundle U' M'
  let ZV := generalAnalyticLineBundle Vi MV
  letI : Z'.IsContMDiff 𝓘(ℂ, Fin d' → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic U' M').1 d'
  letI : ZV.IsContMDiff 𝓘(ℂ, Fin (de j) → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Vi MV).1 (de j)
  have htop :
      TopCat.ofHom (Point.continuousMap ιU) ≫ TopCat.ofHom (Point.continuousMap ι') =
        TopCat.ofHom (Point.continuousMap fV) ≫ TopCat.ofHom (Point.continuousMap ιV) := by
    ext z
    simp [Point.continuousMap, Point.map, hcomp]
  have hApiU := algebraicLineBundleFirstChernClass_eq_integralFirstChernClass U' d' M'
  have hApiV := algebraicLineBundleFirstChernClass_eq_integralFirstChernClass Vi (de j) MV
  have hNatU := algebraicLineBundleFirstChernClass_pullback Uj U' d' d' ιU M'
  have hNatV := algebraicLineBundleFirstChernClass_pullback Uj Vi d' (de j) fV MV
  have hLocal := analyticChernFlatRestrictionYLocalCompatibility
    Uj U' Vi Y ιU ι' fV ιV hcomp d' d' (de j) L
  have hPart := hcY j
  calc
    AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap ιU))
        (AlgebraicTopology.Singular.cohomologyMap ℤ 2
          (TopCat.ofHom (Point.continuousMap ι')) cY) =
      AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap fV))
        (AlgebraicTopology.Singular.cohomologyMap ℤ 2
          (TopCat.ofHom (Point.continuousMap ιV)) cY) := by
          have hcoh := congrArg (fun f => AlgebraicTopology.Singular.cohomologyMap ℤ 2 f) htop
          simpa only [AlgebraicTopology.Singular.cohomologyMap_comp, LinearMap.comp_apply]
            using congrArg (fun f => f cY) hcoh
    _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap fV))
        (algebraicLineBundleFirstChernClass Vi (de j) MV) := by
          rw [hPart, ← hApiV]
    _ = algebraicLineBundleFirstChernClass Uj d'
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback fV.left).obj MV) := hNatV
    _ = algebraicLineBundleFirstChernClass Uj d' MU := hLocal.symm
    _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap ιU))
        (algebraicLineBundleFirstChernClass U' d' M') := hNatU.symm
    _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap ιU))
        (integralFirstChernClass d' (ComplexPoint U') (generalAnalyticLineBundle U' M').Fiber) := by
          rw [hApiU]

end HodgeAtoms
