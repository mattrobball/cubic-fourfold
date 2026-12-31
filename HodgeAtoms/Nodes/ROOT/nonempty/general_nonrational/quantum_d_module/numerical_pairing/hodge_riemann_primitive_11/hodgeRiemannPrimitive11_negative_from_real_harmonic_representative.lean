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
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.Instances.ENat
import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.RingTheory.TensorProduct.IsDomain
import TauCeti.Topology.Algebra.ConstMulAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness
import HodgeAtoms.Nodes.«def».projective_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.hodgeRiemannPrimitive11_real_harmonic_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.sing_pairing_eq_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.harmonic_pointwise_primitive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.primitive_integral_negative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.complex_coefficient_image_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.ample_multiple_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.real_complex_injective
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.data_production
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.stage2
public section

open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry TauCeti ContinuousAlternatingMap
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option cleanup.letToHave false in
/-- Given the real harmonic representative, the primitive-form argument proves the strict sign. -/
@[blueprint "HodgeAtoms.hodgeRiemannPrimitive11_negative_from_real_harmonic_representative"]
theorem hodgeRiemannPrimitive11_negative_from_real_harmonic_representative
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
      ∀ (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin N → ℂ) X)
        (hσ : σ.IsKahler
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ) X)),
      (∃ α : (HodgeAtoms.closedForms (Fin N → ℂ) X).1 (1 + 1),
        HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin N → ℂ) X (1 + 1) α.1 ∈
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
            (Fin N → ℂ) X).typeForms (F := ℂ) 1 1 ∧
        (∀ (y : X) (u : Fin (1 + 1) → TangentSpace 𝓘(ℝ, Fin N → ℂ) y),
          (α.1.1 y u).im = 0) ∧
        α.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ.compatible.metric
          (fun x v w => by
            convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
              exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply
                (E := Fin N → ℂ) x _).symm)).2.2.1 (1 + 1) ∧
        (HodgeAtoms.deRhamClass (E := Fin N → ℂ) X).1 (1 + 1) α = c h) →
      Complex.re ((T.singularKronecker ℂ (2 * N)
          (show H (2 * N) from by
            have hd : 2 * (N - 2) + (2 + 2) = 2 * N := by omega
            rw [← hd]
            exact cupC (omegaPower (N - 2))
              (cupC (c h) (c h)))).hom fundamentalC) < 0 := by
  intro X T H2R H2C EU c fundamental fundamentalC H cupC omega omegaPower h
  intro hType hne hPrim σ hσ hσexists
  letI : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) X
  letI : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ X :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin N → ℂ)) rfl X).2.1
  letI : T2Space X :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class N Y.over).1.2.2.1
  letI : QuasiSeparated Y.structureMap := inferInstance
  letI : QuasiSeparatedSpace Y.over.left := quasiSeparatedSpace_of_quasiSeparated Y.structureMap
  letI : ConnectedSpace Y.over.left := inferInstance
  haveI : ConnectedSpace X := AlgebraicGeometry.ComplexPoint.connectedSpace Y.over
  obtain ⟨m, σ0, hσ0, η, hηform, hηclass, ⟨α0, hαtype, hαreal, hαharm, hαclass, hαne⟩, hmpos⟩ :=
    HodgeAtoms.hodgeRiemannPrimitive11_data_production
      N hN Y hProjective A hA EU c omega (fun k _ => rfl) (fun v => rfl) rfl h hType hne
  have hC1 := HodgeAtoms.hodgeRiemannPrimitive11_singPairingEqIntegral
    N hN Y hProjective A hA c omega fundamentalC cupC omegaPower (fun u v => rfl) rfl rfl
    h σ0 hσ0 m η hηform hηclass
  exact HodgeAtoms.hodgeRiemannPrimitive11_stage2
    N hN Y hProjective A hA c omega fundamentalC cupC omegaPower h
    σ0 hσ0 m α0 hαtype hαreal hαharm hαclass hαne (hC1 α0 hαreal hαclass) hPrim hmpos

end HodgeAtoms
