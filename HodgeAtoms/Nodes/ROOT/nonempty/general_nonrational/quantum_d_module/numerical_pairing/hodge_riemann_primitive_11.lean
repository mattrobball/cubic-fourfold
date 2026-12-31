module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.e0c33bf04f640f53f2ffa6dc
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.hodgeRiemannPrimitive11_real_harmonic_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.hodgeRiemannPrimitive11_negative_from_real_harmonic_representative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.Topology.Instances.ENat
import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.RingTheory.TensorProduct.IsDomain
import TauCeti.Topology.Algebra.ConstMulAction
public section

open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped Manifold ContDiff

namespace HodgeAtoms

/-! The realification and integral sign steps are separate child nodes of the main theorem. -/

set_option cleanup.letToHave false in
/-- The Hodge-Riemann relation in degree two: a nonzero real primitive class of type `(1,1)`
has negative self-intersection with respect to an ample polarization. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11"]
theorem hodgeRiemannPrimitive11
    (N : ℕ) (hN : 2 ≤ N)
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension N Y.structureMap]
    (hProjective : IsGrothendieckProjective Y.structureMap)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : HodgeAtoms.IsAmple Y.scheme A) :
    let X := AlgebraicGeometry.ComplexPoint Y.over
    let T := TopCat.of X
    let H2R := T.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2
    let H2C := T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
    let EU : ∀ (k : Type) [CommRing k],
        T.singularCohomology (ModuleCat.of k (ULift.{0} k)) k
          (ModuleCat.of k (ULift.{0} k)) 2 ≅ T.singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) 2 :=
      fun k _ => (HomologicalComplex.homologyFunctor _ _ 2).mapIso
        (HodgeAtoms.singularCochainULiftIso k T).1
    let c : H2R → H2C := fun v =>
      (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).1.2 2
        ((EU ℝ).inv v))
    let fundamental := Classical.choose (ExistsUnique.exists
      (HodgeAtoms.integral_complex_fundamental_class N Y.over))
    let fundamentalC := HodgeAtoms.integralToComplexHomology X (2 * N) fundamental
    let H : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
    let cupC : ∀ {a b : ℕ},
        T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a →
        T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b →
        T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (a + b) :=
      fun {a b} u v => T.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom a b (a + b) rfl u v
    let omega := (HodgeAtoms.cochainModelComparison ℝ T 2).hom
      (HodgeAtoms.realPolarizationClass Y N hProjective A hA)
    let omegaPower := (HodgeAtoms.singularCohomologyCupPower T (c omega)).1
    ∀ (h : H2R),
      letI : SecondCountableTopology X :=
        ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) X
      letI : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ X :=
        (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin N → ℂ)) rfl X).2.1
      c h ∈ (HodgeAtoms.deRhamClass (E := Fin N → ℂ) X).2 1 1 →
      h ≠ 0 →
      (T.singularKronecker ℂ (2 * N)
        (show H (2 * N) from by
          have hd : 2 * (N - 1) + 2 = 2 * N := by omega
          rw [← hd]
          exact cupC (omegaPower (N - 1)) (c h))).hom fundamentalC = 0 →
      Complex.re ((T.singularKronecker ℂ (2 * N)
        (show H (2 * N) from by
          have hd : 2 * (N - 2) + (2 + 2) = 2 * N := by omega
          rw [← hd]
          exact cupC (omegaPower (N - 2)) (cupC (c h) (c h)))).hom fundamentalC) < 0 := by
  intro X T H2R H2C EU c fundamental fundamentalC H cupC omega omegaPower h
  have hNpos : 0 < N := by omega
  intro hType hne hPrim
  have hY : «def.projective_variety» Y.scheme Y.structureMap :=
    ⟨Y.isIntegral, Y.projective⟩
  obtain ⟨m, σ, hσ, hm, η, hη, hclass⟩ :=
    HodgeAtoms.ample_class_kahler_representative Y.over N hN hY A hA
  letI : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) X
  letI : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ X :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin N → ℂ)) rfl X).2.1
  letI : T2Space X :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class N Y.over).1.2.2.1
  have hfinite :=
    HodgeAtoms.finiteDimensional_singularHomology_smoothProjectiveComplexPoint Y.over
  have hcanonical : HodgeAtoms.singularCohomologyULiftEquiv ℂ T 2
      ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).1.2 2
        ((HodgeAtoms.singularCohomologyULiftEquiv ℝ T 2).symm h)) = c h := by
    rw [HodgeAtoms.singularCohomologyULiftEquiv.eq_def,
      HodgeAtoms.singularCohomologyULiftEquiv.eq_def]
    exact Eq.refl _
  have hTypeCanon := hType
  rw [← hcanonical] at hTypeCanon
  have hRealRep :=
    HodgeAtoms.hodgeRiemannPrimitive11_real_harmonic_representative
      (E := Fin N → ℂ) (M := X) σ hσ hfinite h hTypeCanon
  rw [hcanonical] at hRealRep
  exact HodgeAtoms.hodgeRiemannPrimitive11_negative_from_real_harmonic_representative
    N hN Y hProjective A hA h hType hne hPrim σ hσ hRealRep

end HodgeAtoms
