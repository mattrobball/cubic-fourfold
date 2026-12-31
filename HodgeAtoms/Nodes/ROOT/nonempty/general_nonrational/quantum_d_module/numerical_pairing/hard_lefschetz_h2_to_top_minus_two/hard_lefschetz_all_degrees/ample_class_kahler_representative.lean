module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.complex_coefficient_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.projective_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.pullback_kahler_metric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import TauCeti.Topology.FiberBundle.Proper

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- For a smooth connected projective complex variety `Y` of complex dimension `N ≥ 2` and an
ample algebraic invertible sheaf `A` on `Y`, there exist a nonzero integer `m` and a Kähler form
`σ` on `M = Y(ℂ)` such that the de Rham class of `σ` equals
`(m : ℂ) • HodgeAtoms.complexCoefficientImage Y N A`, where
`HodgeAtoms.complexCoefficientImage Y N A` is the complex coefficient image of the first Chern
class `c₁(A)` through the rational and complex singular coefficient maps. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative"]
theorem ample_class_kahler_representative
    (Y : Over (Spec (CommRingCat.of ℂ)))
    (N : ℕ) (hN : 2 ≤ N)
    (hY : «def.projective_variety» Y.left Y.hom)
    [ConnectedSpace Y.left]
    [SmoothOfRelativeDimension N Y.hom]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hA : HodgeAtoms.IsAmple Y.left A) :
    letI : AlgebraicGeometry.IsIntegral Y.left := hY.1
    letI : IsProjective Y.hom := hY.2
    letI : T2Space (ComplexPoint Y) :=
      (analytic_manifold_orientation_fundamental_class N Y).1.2.2.1
    letI : SecondCountableTopology (ComplexPoint Y) :=
      (analytic_manifold_orientation_fundamental_class N Y).1.2.2.2.1
    let hn : Module.finrank ℂ (Fin N → ℂ) = N := Module.finrank_fin_fun ℂ
    letI : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ (ComplexPoint Y) :=
      (HodgeAtoms.underlyingRealTangent N hn (ComplexPoint Y)).property.1
    ∃ (m : ℤ) (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin N → ℂ) (ComplexPoint Y)),
      σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ) (ComplexPoint Y)) ∧
      m ≠ 0 ∧
      ∃ (η : _) (_hη : (η.1 : ∀ x : ComplexPoint Y,
            TangentSpace 𝓘(ℝ, Fin N → ℂ) x [⋀^Fin 2]→L[ℝ] ℂ) =
            (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ).1),
        (HodgeAtoms.deRhamClass (E := Fin N → ℂ) (ComplexPoint Y)).1 2 η =
          (m : ℂ) • HodgeAtoms.complexCoefficientImage Y N A := by
  intro hn'
  have hInt : AlgebraicGeometry.IsIntegral Y.left := hY.1
  have hProj : IsProjective Y.hom := hY.2
  have hT2 : T2Space (ComplexPoint Y) :=
    (analytic_manifold_orientation_fundamental_class N Y).1.2.2.1
  have hSC : SecondCountableTopology (ComplexPoint Y) :=
    (analytic_manifold_orientation_fundamental_class N Y).1.2.2.2.1
  choose n f r hr i hEmbedding using HodgeAtoms.ampleClassProjectiveImmersion Y N hN hY A hA
  have hf := hEmbedding.2.2.2.1
  have himm := hEmbedding.2.2.2.2
  obtain ⟨G, g, hG, hg, hFS, hPullback⟩ :=
    HodgeAtoms.ampleClassPullbackKahlerMetric Y N hN hY A hA n f hf himm
  refine ⟨(r : ℤ), g, hg, Int.natCast_ne_zero.mpr (Nat.ne_of_gt hr), ?_⟩
  refine HodgeAtoms.ampleClassDeRhamNormalization Y N hN hY A hA n f r hr i
    hEmbedding.1 hEmbedding.2.1 hEmbedding.2.2.1 hf himm hT2 hSC G hG hFS g hg ?_
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simpa only [TauCeti.mpullback_apply] using hPullback x v
end HodgeAtoms
