module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import Mathlib.Topology.VectorBundle.Constructions
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
public import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.ProjectiveSpace
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates.weight_one_hyperplane
import HodgeAtoms.Nodes.«def».thom_class.ulift_integral_cohomology_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.«kernel_torsion_evaluation_chern_comparison.integralLineFirstChernClass_spanModel_eq_eulerClass_choose»
import HodgeAtoms.Nodes.Concepts.line_euler_coeff_change
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.api
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.pairing_compat
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing.api
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass.api
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.borel_trivial_weight_one_euler_pullback

public noncomputable section

open CategoryTheory AlgebraicTopology Bundle

namespace HodgeAtoms

/-- The chosen complex Euler class of the weight-one line bundle takes on the complexification of
an integral class the value of the pulled-back hyperplane class. -/
private theorem weightOneComplexEuler_kronecker
    (τ : ↑(Singular.Homology ℤ (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) 2)) :
    let P := TopCat.of (TauCeti.ComplexProjectiveSpace 2)
    let c : P.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      Complex.finrank_real_complex ▸
        (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
          (underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) (weightOneLineBundle 2)).Fiber
          (Module.finrank ℝ ℂ)).hom
          (Classical.choose (complexCoeffOrientationThomClass_exists_unique
            (weightOneLineBundle 2)).exists)
    (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) P ℂ 2 c).hom
        (integralToComplexHomology P 2 τ) =
      ((P.integralKronecker 2 ((P.uliftIntegralCohomologyIso 2).hom
        (TauCeti.complexEulerClass (r := 0) ℂ (weightOneLineBundle 2).Fiber
          (Module.finrank_self ℂ))) τ : ℤ) : ℂ) := by
  intro P c
  let α := integralLineFirstChernClass (TauCeti.ComplexProjectiveSpace 2) ℂ
    (weightOneLineBundle 2).Fiber (Module.finrank_self ℂ)
  have hc : c =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℂ P).1).hom
        ((singularCoefficientChange (Int.castRingHom ℂ) P).1.2 2
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℤ P).1).inv α)) := by
    rw [show α = singularCohomologyULiftEquiv ℤ P 2
      (TauCeti.lineFirstChernClass ℂ (weightOneLineBundle 2).Fiber
        (Module.finrank_self ℂ)) from integralLineFirstChernClass_eq _ _ _ _]
    change c = singularCohomologyULiftEquiv ℂ P 2
      ((singularCoefficientChange (Int.castRingHom ℂ) P).1.2 2
        ((singularCohomologyULiftEquiv ℤ P 2).symm
          (singularCohomologyULiftEquiv ℤ P 2
            (TauCeti.lineFirstChernClass ℂ (weightOneLineBundle 2).Fiber
              (Module.finrank_self ℂ)))))
    have hcancel : (singularCohomologyULiftEquiv ℤ P 2).symm
        ((singularCohomologyULiftEquiv ℤ P 2)
          (TauCeti.lineFirstChernClass ℂ (weightOneLineBundle 2).Fiber
            (Module.finrank_self ℂ))) =
        TauCeti.lineFirstChernClass ℂ (weightOneLineBundle 2).Fiber
          (Module.finrank_self ℂ) := LinearEquiv.symm_apply_apply _ _
    rw [hcancel, ← complexEulerClass_eq_singularCoefficientChange_lineFirstChernClass,
      eulerClass_choose_pointIndexedCore_eq_public]
  have hα : P.integralCohomologyEquiv 2 ((P.uliftIntegralCohomologyIso 2).hom
      (TauCeti.complexEulerClass (r := 0) ℂ (weightOneLineBundle 2).Fiber
        (Module.finrank_self ℂ))) = α := by
    rw [show α = singularCohomologyULiftEquiv ℤ P 2
      (TauCeti.lineFirstChernClass ℂ (weightOneLineBundle 2).Fiber
        (Module.finrank_self ℂ)) from integralLineFirstChernClass_eq _ _ _ _]
    rw [TauCeti.lineFirstChernClass_def]
    exact uliftIntegralCohomologyIso_eq_cochainULiftIso P 2 _
  rw [hc]
  have hpair := pairingCompat_kronecker_intCast_complex P 2 α τ
  rw [TopCat.integralKronecker_apply, hα]
  rw [integralToComplexHomology_eq]
  exact hpair.symm

/-- On a point with the trivial action, the pairing of a degree-two class of the second finite
Borel model with the weight-one line bundle is minus the value of the hyperplane class of
projective two-space on its projection. -/
theorem equivariantDivisorPairing_point_eq_neg_hyperplane :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    ∀ (σ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2))
      (hρ_one : ∀ (y : PUnit.{1}) (v : ℂ),
          (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) = ⟨y, v⟩)
      (hρ_mul : ∀ (s t : ℂˣ) (y : PUnit.{1}) (v : ℂ),
          (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) =
            ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
              ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
      (hρ_cont : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
          (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)))),
      equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
          (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one hρ_mul hρ_cont σ =
        -(((TopCat.of (Projectivization ℂ (Fin (2 + 1) → ℂ))).integralKronecker 2
          (Projectivization.hyperplaneClass (Fin (2 + 1) → ℂ))
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
            (TopCat.ofHom ((TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 2).toContinuousMap.comp
              (finiteModelProjectiveProjection PUnit.{1} 2)))).hom σ) : ℤ) : ℂ) := by
  let _ : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  intro σ hρ_one hρ_mul hρ_cont
  let P := TopCat.of (TauCeti.ComplexProjectiveSpace 2)
  let B := TopCat.of (borelApproximation PUnit.{1} 2)
  let f : B ⟶ P := TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} 2)
  let c : P.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
    Complex.finrank_real_complex ▸
      (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
        (underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) (weightOneLineBundle 2)).Fiber
        (Module.finrank ℝ ℂ)).hom
        (Classical.choose (complexCoeffOrientationThomClass_exists_unique
          (weightOneLineBundle 2)).exists)
  have hc : equivariantFirstChernClass PUnit.{1} (fun _ => ℂ)
      (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one hρ_mul hρ_cont =
      -(TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) f 2).hom c := by
    apply Eq.trans (equivariantFirstChernClass_eq_neg_eulerClass_choose PUnit.{1} (fun _ => ℂ)
      (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one hρ_mul hρ_cont)
    refine congrArg Neg.neg ?_
    convert borelTrivialWeightOneEuler_eq_pullback hρ_one hρ_mul hρ_cont using 2
    dsimp only [c, f]
    apply iff_of_eq
    congr 2
    apply eq_of_heq
    refine HEq.trans (eqRec_heq_self _ _) ?_
    apply HEq.symm
    apply HEq.trans (eqRec_heq_self _ _)
    exact eqRec_heq_self _ _
  have hneg : ∀ (x : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
      (y : ↑(Singular.Homology ℂ B 2)),
      (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) B ℂ 2 (-x)).hom y =
        -(TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
          B ℂ 2 x).hom y := by
    intro x y
    rw [map_neg]
    rfl
  refine (equivariantDivisorPairing_apply _ _ _ _ _ _ _).trans ?_
  rw [hc]
  refine (hneg _ _).trans (congrArg Neg.neg ?_)
  refine (singularKronecker_integralToComplexHomology_naturality f c σ).trans ?_
  refine (weightOneComplexEuler_kronecker _).trans (congrArg (Int.cast (R := ℂ)) ?_)
  rw [weightOneLineBundle_eulerClass_eq_hyperplaneClass 2]
  refine (TopCat.integralKronecker_naturality _ 2 _ _).trans ?_
  refine congrArg _ ?_
  exact (ConcreteCategory.congr_hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).map_comp f (TopCat.ofHom
      (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 2).toContinuousMap)) σ).symm

end HodgeAtoms
