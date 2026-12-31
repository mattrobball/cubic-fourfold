module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.hyperplane_kronecker_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_numerical
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import Hironaka.AnalyticSpace.KSpace
import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a degree-one homology class `β`, the geometric fiber Euler degree of `O(1)` on any object
of the fixed-class two-pointed genus-zero stable-map stack equals `1`. -/
@[blueprint "degree_one_stable_map_field_irreducible_fiber_degree"]
theorem fiberEulerDegreeEqOne
    (N : ℕ) (V : SmoothProjectiveComplexVariety)
    (i : V.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left]
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
    (hβ :
      let Ttop := TopCat.of (AlgebraicGeometry.ComplexPoint V.over)
      let HC : ℕ → Type _ := fun k ↦
        ↥(Ttop.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
      letI : ∀ k, Module ℚ (HC k) := fun _ ↦ Module.compHom _ (algebraMap ℚ ℂ)
      let P : HC 2 :=
        HodgeAtoms.rationalToComplexCohomology Ttop 2 (hyperplaneClass V.over i)
      (Ttop.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 P).hom
        (HodgeAtoms.integralToComplexHomology (ComplexPoint V.over) 2
          (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β)) = 1)
    (S : Over (Spec (CommRingCat.of ℂ)))
    (fib : letI := degreeStableMapProperty_isClosed V 2 β
      (degreeStableMapProperty V 2 β).fullsubcategory.obj ⟨op S⟩)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    (g : Spec (CommRingCat.of Ω) ⟶ S.left) :
    HilbertGraph.fiberEulerDegree fib.obj.of.obj.curve.toBase
      (fib.obj.of.obj.map ≫ pullback.fst V.structureMap S.hom)
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)
      Ω g = 1 := by
  let Ttop := TopCat.of (AlgebraicGeometry.ComplexPoint V.over)
  let H : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
  have : Smooth V.over.hom := V.smooth
  have : IsProjective V.over.hom := V.projective
  have : IsProper V.over.hom := inferInstance
  have : T2Space (ComplexPoint V.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen V.over (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := V.over.hom))) z w)
  have : SecondCountableTopology (ComplexPoint V.over) :=
    ComplexPoint.secondCountableTopology V.over
  have : SmoothOfRelativeDimension (TopologicalSpace.dim V.scheme) V.over.hom := by
    change SmoothOfRelativeDimension (TopologicalSpace.dim V.scheme) V.structureMap
    infer_instance
  have hnum := HilbertGraph.homologicalDegreeComponent_numerical.{0} V 2 β N i S fib Ω g
  have h1 := hyperplaneClass_kronecker_eq_chern_pairing V.over (TopologicalSpace.dim V.scheme) i β
  have h2 := HodgeAtoms.IntegralKronecker.pairing_eq_singularKronecker Ttop 2
    (algebraicLineBundleFirstChernClass V.over (TopologicalSpace.dim V.scheme) H) β
  have hdC :
      (((Ttop.singularKronecker ℤ 2
        ((cochainModelComparison ℤ Ttop 2).hom
          (algebraicLineBundleFirstChernClass V.over (TopologicalSpace.dim V.scheme) H))).hom
        (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β) : ℤ) : ℂ) = 1 := by
    rw [← h2]
    exact h1.symm.trans hβ
  have hd :
      (Ttop.singularKronecker ℤ 2
        ((cochainModelComparison ℤ Ttop 2).hom
          (algebraicLineBundleFirstChernClass V.over (TopologicalSpace.dim V.scheme) H))).hom
        (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β) = 1 := by
    exact_mod_cast hdC
  exact hnum.trans hd

end HodgeAtoms
