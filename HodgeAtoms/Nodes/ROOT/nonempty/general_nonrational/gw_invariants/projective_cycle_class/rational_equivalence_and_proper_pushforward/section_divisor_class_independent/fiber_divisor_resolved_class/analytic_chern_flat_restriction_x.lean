module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_flat_restriction_y_preimage_partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_flat_restriction_y_local_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
import TauCeti.AlgebraicGeometry.Morphisms.Dominant


/-!
# Flat Chern restriction on the X side
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open TopologicalSpace.Opens

namespace HodgeAtoms

/-- Step of the analytic pullback Chern class gluing: the integral singular first Chern classes
glue over X's clopen pieces of constant smooth relative dimension. -/
@[blueprint "analytic_chern_flat_restriction_x"]
theorem analyticChernFlatRestrictionX
    (X : Over (Spec ↧ℂ))
    [Smooth X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (Lx : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
    (n : ℕ) (U : Fin n → X.left.Opens) (d : Fin n → ℕ)
    (hUcl : ∀ i, IsClopen (U i).carrier)
    (hUpair : Pairwise fun i j => Disjoint (U i).carrier (U j).carrier)
    (hUcover : (⋃ i, (U i).carrier) = Set.univ)
    (hUdim : ∀ i, SmoothOfRelativeDimension (d i) ((U i).ι ≫ X.hom))
    (cX : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint X)) 2) :
    let chern (V : X.left.Opens) (r : ℕ)
        (hDim : SmoothOfRelativeDimension r (V.ι ≫ X.hom)) :
        AlgebraicTopology.Singular.Cohomology ℤ
          (TopCat.of (ComplexPoint (ComplexPoint.openScheme X V))) 2 := by
      let Y := ComplexPoint.openScheme X V
      let N := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (ComplexPoint.openInclusion X V).left).obj Lx
      letI : SmoothOfRelativeDimension r Y.hom := hDim
      letI : T2Space (ComplexPoint X) := separated_analytic_points_t2 X
      letI : SecondCountableTopology (ComplexPoint X) :=
        generalAnalyticLineBundle_finite_type_second_countable X
      letI : T2Space (ComplexPoint Y) := (ComplexPoint.isOpenEmbedding_map_open X V).t2Space
      letI : SecondCountableTopology (ComplexPoint Y) :=
        (ComplexPoint.isOpenEmbedding_map_open X V).isEmbedding.secondCountableTopology
      exact algebraicLineBundleFirstChernClass Y r N
    (∀ j, AlgebraicTopology.Singular.cohomologyMap ℤ 2
      (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion X (U j)))) cX =
        chern (U j) (d j) (hUdim j)) →
    ∀ (U' : X.left.Opens) (_ : IsClopen U'.carrier) (e : ℕ)
      [hDim : SmoothOfRelativeDimension e (U'.ι ≫ X.hom)],
      AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion X U'))) cX =
        chern U' e hDim := by
  intro chern h U' hU'cl e hDim
  classical
  let Z := ComplexPoint.openScheme X U'
  let ι' := ComplexPoint.openInclusion X U'
  let W : Fin n → Z.left.Opens := fun j => ι'.left ⁻¹ᵁ U j
  obtain ⟨hWcl, hWpair, hWcover⟩ :=
    analyticChernFlatRestrictionYPreimagePartition ι'.left n U hUcl hUpair hUcover
  have hBij := singularCohomology_clopen_partition_bijective Z n W hWcl hWpair hWcover
  apply hBij.1
  funext j
  let Uj := ComplexPoint.openScheme Z (W j)
  let ιU := ComplexPoint.openInclusion Z (W j)
  let Vi := ComplexPoint.openScheme X (U j)
  let ιV := ComplexPoint.openInclusion X (U j)
  let fV : Uj ⟶ Vi := Over.homMk (ι'.left.resLE (U j) (W j) le_rfl) (by
    change (ι'.left.resLE (U j) (W j) le_rfl) ≫ ((U j).ι ≫ X.hom) =
      (W j).ι ≫ (U'.ι ≫ X.hom)
    calc
      (ι'.left.resLE (U j) (W j) le_rfl) ≫ ((U j).ι ≫ X.hom) =
          ((ι'.left.resLE (U j) (W j) le_rfl) ≫ (U j).ι) ≫ X.hom := by
            simp [Category.assoc]
      _ = ((W j).ι ≫ ι'.left) ≫ X.hom := by
            rw [Scheme.Hom.resLE_comp_ι]
      _ = (W j).ι ≫ (U'.ι ≫ X.hom) := by
            simp [ComplexPoint.openScheme, ComplexPoint.openInclusion, Category.assoc])
  have hcomp : ιU ≫ ι' = fV ≫ ιV := by
    ext
    change (W j).ι ≫ U'.ι =
      (ι'.left.resLE (U j) (W j) le_rfl) ≫ (U j).ι
    rw [Scheme.Hom.resLE_comp_ι]
    simpa [ι', ComplexPoint.openInclusion]
  haveI : SmoothOfRelativeDimension e Z.hom :=
    inferInstanceAs (SmoothOfRelativeDimension e (U'.ι ≫ X.hom))
  haveI : SmoothOfRelativeDimension e Uj.hom :=
    inferInstanceAs (SmoothOfRelativeDimension e ((W j).ι ≫ Z.hom))
  haveI : SmoothOfRelativeDimension (d j) Vi.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (d j) ((U j).ι ≫ X.hom))
  haveI : T2Space (ComplexPoint X) := separated_analytic_points_t2 X
  haveI : SecondCountableTopology (ComplexPoint X) :=
    generalAnalyticLineBundle_finite_type_second_countable X
  haveI : T2Space (ComplexPoint Z) := (ComplexPoint.isOpenEmbedding_map_open X U').t2Space
  haveI : SecondCountableTopology (ComplexPoint Z) :=
    (ComplexPoint.isOpenEmbedding_map_open X U').isEmbedding.secondCountableTopology
  haveI : T2Space (ComplexPoint Uj) := (ComplexPoint.isOpenEmbedding_map_open Z (W j)).t2Space
  haveI : SecondCountableTopology (ComplexPoint Uj) :=
    (ComplexPoint.isOpenEmbedding_map_open Z (W j)).isEmbedding.secondCountableTopology
  haveI : T2Space (ComplexPoint Vi) := (ComplexPoint.isOpenEmbedding_map_open X (U j)).t2Space
  haveI : SecondCountableTopology (ComplexPoint Vi) :=
    (ComplexPoint.isOpenEmbedding_map_open X (U j)).isEmbedding.secondCountableTopology
  let M' := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι'.left).obj Lx
  let MU := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ιU.left).obj M'
  let MV := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ιV.left).obj Lx
  have htop :
      TopCat.ofHom (Point.continuousMap ιU) ≫ TopCat.ofHom (Point.continuousMap ι') =
        TopCat.ofHom (Point.continuousMap fV) ≫ TopCat.ofHom (Point.continuousMap ιV) := by
    ext z
    simp [Point.continuousMap, Point.map, hcomp]
  have hNatU := algebraicLineBundleFirstChernClass_pullback Uj Z e e ιU M'
  have hNatV := algebraicLineBundleFirstChernClass_pullback Uj Vi e (d j) fV MV
  have hLocal := analyticChernFlatRestrictionYLocalCompatibility
    Uj Z Vi X ιU ι' fV ιV hcomp e e (d j) Lx
  have hPart := h j
  calc
    AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap ιU))
        (AlgebraicTopology.Singular.cohomologyMap ℤ 2
          (TopCat.ofHom (Point.continuousMap ι')) cX) =
      AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap fV))
        (AlgebraicTopology.Singular.cohomologyMap ℤ 2
          (TopCat.ofHom (Point.continuousMap ιV)) cX) := by
          have hcoh := congrArg (fun f => AlgebraicTopology.Singular.cohomologyMap ℤ 2 f) htop
          simpa only [AlgebraicTopology.Singular.cohomologyMap_comp, LinearMap.comp_apply]
            using congrArg (fun f => f cX) hcoh
    _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap fV))
        (chern (U j) (d j) (hUdim j)) := by
          rw [hPart]
    _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap fV))
        (algebraicLineBundleFirstChernClass Vi (d j) MV) := by
          rfl
    _ = algebraicLineBundleFirstChernClass Uj e
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback fV.left).obj MV) := hNatV
    _ = algebraicLineBundleFirstChernClass Uj e MU := hLocal.symm
    _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap ιU))
        (algebraicLineBundleFirstChernClass Z e M') := hNatU.symm
    _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap ιU))
        (chern U' e hDim) := rfl

end HodgeAtoms
