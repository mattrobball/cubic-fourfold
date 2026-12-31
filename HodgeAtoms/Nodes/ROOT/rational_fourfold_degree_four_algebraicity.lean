module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import Other.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
public import Hironaka.Algebra.Proj.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.birational_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.hc_projective_composite
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.projective_space
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.of_iso
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowdown
import Hironaka.Scheme.FiniteType
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import Mathlib.Algebra.Category.Grp.CartesianMonoidal
import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.TStructure
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Graded
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicTopology.ModelCategory.Opposite
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.CategoryTheory.Abelian.Preradical.Basic
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.DifferentialObject
import Mathlib.CategoryTheory.Enriched.Limits.HasConicalTerminal
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Galois.FullSubcategory
import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Computability.Primrec.List
import Mathlib.Condensed.Discrete.Characterization
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Data.Rat.Denumerable
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.LinearAlgebra.TensorProduct.Graded.External
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Grade
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Algebra.Algebra.Rat
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Convenient.Category
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.WithTop
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
import Oka.Topology.Sheaves.Cohomology.Basic
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import TauCeti.Algebra.Homology.Monoidal.Braiding
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.AlgebraicGeometry.Curves.Family
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.GroupTheory.Finiteness
import TauCeti.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Topology.Sheaves.Flasque.Basic

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

namespace HodgeAtoms

/-- Rational degree-four Hodge classes on a smooth projective rational
complex fourfold are in the image of the rational surface cycle-class map. -/
@[blueprint "rational_fourfold_degree_four_algebraicity"]
theorem rationalFourfoldDegreeFourAlgebraicity
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType X.hom]
    [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom]
    [T2Space (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U]
    (rational : Scheme.BirationalOver X.hom
      (_root_.ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)))) :
    letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
    letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.hom)
    let T := TopCat.of (ComplexPoint X)
    let cochainComparison := Classical.choose (betti_hc_cochain_comparison ℚ)
    let cohomologyComparison :=
      (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
        (cochainComparison T)
    let e := (rationalCohomologyLinearEquivSingularCohomology X 4).trans
      cohomologyComparison.toLinearEquiv.symm
    (hodgeClasses ℚ X 2).map e.toLinearMap ≤
      LinearMap.range (projectiveCohomologicalClass X 4 2) := by
  change FourfoldHodgeAlgebraic X
  obtain ⟨φ, hφ⟩ := rational
  let P4 : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (_root_.ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)))
  have hP4int : AlgebraicGeometry.IsIntegral P4.left := by
    have := (Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected ℂ 4).1
    let a := Spec.map (CommRingCat.ofHom (algebraMap (ULift.{0} ℤ) ℂ))
    let b := Proj.projToSpec (Fin (4 + 1)) (ULift.{0} ℤ)
    let baseIso :
        Limits.pullback a b ≅
          Limits.pullback (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
            (Limits.terminal.from
              (Proj (MvPolynomial.homogeneousSubmodule (Fin (4 + 1)) (ULift.{0} ℤ)))) :=
      { hom := Limits.pullback.map a b _ _ (𝟙 _) (𝟙 _) (Limits.terminal.from _)
          (by subsingleton) (by subsingleton)
        inv := Limits.pullback.map _ _ a b (𝟙 _) (𝟙 _) (specULiftZIsTerminal.from _)
          (specULiftZIsTerminal.hom_ext _ _) (specULiftZIsTerminal.hom_ext _ _)
        hom_inv_id := by apply Limits.pullback.hom_ext <;> simp [Category.assoc, a, b]
        inv_hom_id := by apply Limits.pullback.hom_ext <;> simp [Category.assoc, a, b] }
    let eP : Proj (MvPolynomial.homogeneousSubmodule (Fin (4 + 1)) ℂ) ≅ P4.left :=
      Proj.projBaseChangeIso (Fin (4 + 1)) (ULift.{0} ℤ) ℂ ≪≫ baseIso
    exact IsIntegral.of_isIso eP.hom
  have hP4dim : SmoothOfRelativeDimension 4 P4.hom :=
    projective_space_smooth_relative_dimension 4
  have hP4sm : Smooth P4.hom := SmoothOfRelativeDimension.smooth 4 P4.hom
  have hP4closed : IsClosedImmersion (𝟙 (_root_.ProjectiveSpace.{0, 0} (Fin (4 + 1))
      (Spec (CommRingCat.of ℂ)))) := inferInstance
  have hP4proj : IsProjective P4.hom :=
    ⟨⟨{ ambientDimension := 4
        immersion := 𝟙 (_root_.ProjectiveSpace.{0, 0} (Fin (4 + 1)) (Spec (CommRingCat.of ℂ)))
        immersion_toBase := by simp [P4] }⟩⟩
  obtain ⟨m, V, hInt, hProp, hSm, Ustage, e₀, eLast, φstep, prefixMap, U₂, -, -, -, -, -,
      hsteps, j₀, -, -, hproj⟩ :=
    weakFactorization (X₁ := X) (X₂ := P4) φ hφ ⊥ bot_le
  have := hInt
  have := hProp
  have := hSm
  have hVproj : ∀ j, IsProjective (V j).hom := by
    intro j
    have hG : IsGrothendieckProjective (V j).hom :=
      hproj ⟨projectiveToGrothendieckProjective X.hom,
        projectiveToGrothendieckProjective P4.hom⟩ j
    let B : AlgScheme ℂ := MorphismProperty.Over.mk ⊤ (𝟙 (Spec (CommRingCat.of ℂ)))
      ⟨by constructor, inferInstance⟩
    have hB : IsProjective B.hom := complexSpecIdentity_isProjective
    exact @hironakaGrothendieckProjectiveToHC B hB _ (V j).hom hG
  have := hVproj
  have hdim : ∀ j, TopologicalSpace.dim (V j).left = 4 := by
    intro j
    refine Fin.induction ?_ ?_ j
    · let e0 : (V 0).left ≅ X.left := (Over.forget _).mapIso (eqToIso e₀)
      have hK : topologicalKrullDim (V 0).left = topologicalKrullDim X.left :=
        IsHomeomorph.topologicalKrullDim_eq e0.hom.homeomorph e0.hom.homeomorph.isHomeomorph
      have hEq : TopologicalSpace.dim (V 0).left = TopologicalSpace.dim X.left := by
        change ((topologicalKrullDim _).unbotD 0).toNat =
          ((topologicalKrullDim _).unbotD 0).toNat
        rw [hK]
      exact hEq.trans (SmoothOfRelativeDimension.dim_eq (f := X.hom) 4)
    · intro i ih
      obtain ⟨d, h₁, h₂⟩ := birational_dimension (V i.castSucc).hom (V i.succ).hom
        ⟨φstep i, (hsteps i).1⟩
      have hEq : TopologicalSpace.dim (V i.succ).left =
          TopologicalSpace.dim (V i.castSucc).left := by
        change ((topologicalKrullDim _).unbotD 0).toNat =
          ((topologicalKrullDim _).unbotD 0).toNat
        rw [h₁, h₂]
      exact hEq.trans ih
  have hVdim : ∀ j, SmoothOfRelativeDimension 4 (V j).hom := by
    intro j
    have h := SmoothOfRelativeDimension.of_isIntegral (X := (V j).left) (f := (V j).hom)
    rwa [hdim j] at h
  have := hVdim
  have hVnoeth : ∀ j, IsLocallyNoetherian (V j).left := fun j =>
    (isNoetherian_of_isProjective (V j)).toIsLocallyNoetherian
  have hVpar : ∀ (j) (U : TopologicalSpace.Opens (ComplexPoint (V j))), ParacompactSpace U :=
    fun j U => openParacompactSpace (V j) U
  have key : ∀ j, FourfoldHodgeAlgebraic (V j) := by
    intro j
    refine Fin.reverseInduction ?_ ?_ j
    · exact fourfoldHodgeAlgebraic_projectiveSpace (V (Fin.last m))
        ((Over.forget _).mapIso (eqToIso eLast)) (Over.w (eqToHom eLast))
    · intro i ih
      obtain ⟨-, -, -, -, -, hcase⟩ := hsteps i
      rcases hcase with ⟨e, -, he⟩ | ⟨C, b, hC, hCs, hCi, -, -, hb, e, hee⟩ |
        ⟨C, b, hC, hCs, hCi, -, -, hb, e, hee⟩
      · exact fourfoldHodgeAlgebraic_of_iso (V i.succ) (V i.castSucc) e.symm
          (by rw [Iso.symm_hom, Iso.inv_comp_eq, he]) ih
      · exact fourfoldHodgeAlgebraic_blowup (V i.succ) (V i.castSucc) C b hC hCs hCi hb e hee ih
      · exact fourfoldHodgeAlgebraic_blowdown (V i.castSucc) (V i.succ) C b hC hCs hCi hb e hee ih
  exact fourfoldHodgeAlgebraic_of_iso (V 0) X
    ((Over.forget _).mapIso (eqToIso e₀)) (Over.w (eqToHom e₀)) (key 0)

end HodgeAtoms
