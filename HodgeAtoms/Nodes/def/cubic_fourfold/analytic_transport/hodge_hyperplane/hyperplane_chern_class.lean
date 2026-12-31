module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection
public import Mathlib.Algebra.Group.Action.Sigma
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.Topology.Algebra.Projectivization
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.hodge_hyperplane.hyperplane_chern_class.comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.api.hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.complex_coefficient_cup
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.standard_projective_o1_hypotheses
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_geometric_euler
import HodgeAtoms.Nodes.«def».geometric_line_euler_class.api
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1.api
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.rank_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.coefficient_map_natural_for_blowup.v1
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

set_option quotPrecheck false
local notation "H[" K "," T "," m "]" =>
  TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) T m
local notation "H↑[" K "," T "," m "]" =>
  TopCat.singularCohomology (ModuleCat.of K (ULift.{0} K)) K
    (ModuleCat.of K (ULift.{0} K)) T m

open scoped Manifold ContDiff in
/-- On a smooth complex scheme `Y` of relative dimension `d` whose complex points are compact,
Hausdorff and second countable, the rational image of the integral exponential-sequence first
Chern class of an invertible sheaf `L` is minus the rational image of the raw Tau Ceti integral
first Chern class of its analytic line bundle. -/
private theorem rationalAlgebraicChern_eq_neg_lineChern
    (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    [CompactSpace (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    let X : TopCat.{0} := TopCat.of (ComplexPoint Y)
    (integralCoefficientMap X 2).hom
        ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass Y d L)) =
      -(integralCoefficientMap X 2).hom
        (integralLineFirstChernClass (ComplexPoint Y) ℂ (generalAnalyticLineBundle Y L).Fiber
          (Module.finrank_self ℂ)) := by
  intro X
  letI : (generalAnalyticLineBundle Y L).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y L).1 d
  letI : VectorBundle ℝ ℂ (generalAnalyticLineBundle Y L).Fiber :=
    VectorBundle.restrictScalars ℝ ℂ ℂ (generalAnalyticLineBundle Y L).Fiber
  have hA := algebraicLineBundleFirstChernClass_eq_integralFirstChernClass Y d L
  have hB := complexLineBundleC1_eq_geometricEuler d (ComplexPoint Y)
    (generalAnalyticLineBundle Y L).Fiber
  have hC := geometricLineEulerClass_def (ComplexPoint Y) ℂ
    (generalAnalyticLineBundle Y L).Fiber (Module.finrank_self ℂ)
  simp only at hA hB
  rw [hA, hB, hC]
  exact map_neg _ _

/-- On any space `X`, if two integral degree-two classes `a`, `b` have rational images with
`a ↦ -(b ↦)`, then the complexification of the rational image of `a` (through the `ULift`
comparisons) is minus the direct change of coefficients `ℤ → ℂ` of `b`: each coefficient map is
additive and the composite `ℤ → ℚ → ℂ` is the direct change. -/
private theorem complexified_neg_of_rational_neg (X : TopCat.{0})
    (a b : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2)
    (h : (integralCoefficientMap X 2).hom a = -(integralCoefficientMap X 2).hom b) :
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℂ X).1).hom
      ((rationalToComplexBettiCoefficients X).1.2.1 2
        (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℚ X).1).inv
          ((integralCoefficientMap X 2).hom a))) =
      -((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℂ X).1).hom
        ((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 2
          ((((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℤ X).1).inv).hom b)) := by
  -- Each coefficient map is additive, so it carries the sign.
  have hq : ∀ w : (ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
      (X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2),
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ X).1).inv.hom (-w) =
      -((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ X).1).inv.hom w :=
    fun w => map_neg _ w
  have hr : ∀ w : X.singularCohomology (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) 2,
      ((rationalToComplexBettiCoefficients X).1.2.1 2).hom (-w) =
        -((rationalToComplexBettiCoefficients X).1.2.1 2).hom w :=
    fun w => map_neg _ w
  have hu : ∀ v : X.singularCohomology (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) 2,
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℂ X).1).hom
          (-((rationalToComplexBettiCoefficients X).1.2.1 2).hom v) =
      -((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℂ X).1).hom
          (((rationalToComplexBettiCoefficients X).1.2.1 2).hom v) :=
    fun v => map_neg _ _
  -- The coefficient map `ℤ → ℚ → ℂ` is the direct change of coefficients `ℤ → ℂ`.
  have hcomp : ∀ a : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2,
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℂ X).1).hom
        (((rationalToComplexBettiCoefficients X).1.2.1 2).hom
          (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℚ X).1).inv.hom
            ((integralCoefficientMap X 2).hom a))) =
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℂ X).1).hom
        ((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 2
          ((((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℤ X).1).inv).hom a)) := by
    intro a
    have hj : (rationalToComplexBettiCoefficients X).1.2.1 2 =
        (singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 2 :=
      (rationalToComplexBettiCoefficients X).2.2.1 2
    rw [hj]
    have hFact := (complexCoefficientCupMultiplicative X).1 2 a
    dsimp only at hFact
    exact hFact
  rw [h, hq, hr, hu]
  exact congrArg Neg.neg (hcomp b)

/-- On any space `X`, the inverse `ULift` comparison in singular cohomology sends the image
of a class under `singularCohomologyULiftEquiv` back to that class. -/
private theorem singularCohomologyULiftEquiv_inv_apply (X : TopCat.{0})
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    (((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℤ X).1).inv).hom
      (singularCohomologyULiftEquiv ℤ X 2 a) = a :=
  (congrArg _ (singularCohomologyULiftEquiv_apply ℤ X 2 a)).trans
    (CategoryTheory.Iso.hom_inv_id_apply
      ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℤ X).1) _)

/-- The raw complex first Chern class of an invertible sheaf `L` is the direct change of
coefficients `Z -> C` of the raw Tau Ceti class of its analytic line bundle, read through
the `ULift` comparison isomorphisms. -/
private theorem algebraicComplexChern_eq_uliftTau
    (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    [CompactSpace (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    let X : TopCat.{0} := TopCat.of (ComplexPoint Y)
    algebraicLineBundleComplexFirstChern Y L =
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℂ X).1).hom
        ((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 2
          ((((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℤ X).1).inv).hom
            (singularCohomologyULiftEquiv ℤ (TopCat.of (ComplexPoint Y)) 2
              (TauCeti.lineFirstChernClass ℂ (generalAnalyticLineBundle Y L).Fiber
                (Module.finrank_self ℂ))))) := by
  intro X
  have hcx :
    algebraicLineBundleComplexFirstChern Y L =
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℂ X).1).hom
        ((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 2
          ((((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℤ X).1).inv).hom
            (singularCohomologyULiftEquiv ℤ (TopCat.of (ComplexPoint Y)) 2
              (TauCeti.lineFirstChernClass ℂ (generalAnalyticLineBundle Y L).Fiber
                (Module.finrank_self ℂ))))) := by
    rw [singularCohomologyULiftEquiv_inv_apply, algebraicLineBundleComplexFirstChern_eq,
      generalAnalyticLineBundle_eq]
    exact singularCohomologyULiftEquiv_apply ℂ _ 2 _
  exact hcx

/-- With the raw Thom convention, the complex first Chern class is the negative
of the complexification of the exponential-sequence class. -/
theorem algebraicLineBundleComplexFirstChern_eq_neg_complexification
    (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    [CompactSpace (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    let X := TopCat.of (ComplexPoint Y)
    let c := (integralCoefficientMap X 2).hom
      ((cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass Y d L))
    algebraicLineBundleComplexFirstChern Y L =
      -((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℂ X).1).hom
        ((rationalToComplexBettiCoefficients X).1.2.1 2
          (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℚ X).1).inv c)) := by
  intro X c
  have hρ : (integralCoefficientMap X 2).hom
        ((cochainModelComparison ℤ X 2).hom
          (algebraicLineBundleFirstChernClass Y d L)) =
      -(integralCoefficientMap X 2).hom
        (integralLineFirstChernClass (ComplexPoint Y) ℂ
          (generalAnalyticLineBundle Y L).Fiber (Module.finrank_self ℂ)) :=
    rationalAlgebraicChern_eq_neg_lineChern Y d L
  have hcx := complexified_neg_of_rational_neg X _ _ hρ
  have hD := integralLineFirstChernClass_eq (ComplexPoint Y) ℂ
    (generalAnalyticLineBundle Y L).Fiber (Module.finrank_self ℂ)
  rw [hD] at hcx
  exact (algebraicComplexChern_eq_uliftTau Y d L).trans
    ((neg_neg _).symm.trans (congrArg Neg.neg hcx.symm))

/-- The hyperplane Chern class transports along the biholomorphism: the complex first
Chern class of `O_{X_b}(1)` on the universal fiber is carried by `(ψ⁻¹)*` to the complex
first Chern class of `O_{H_F}(1)` on the hypersurface, transported to the projective zero
set, and that complex class is minus the complexification of the rational hyperplane class.
The fiber isomorphism `φ` and the homeomorphism `η` are existentially quantified, with `η`
compatible with the projective coordinates of `ℙ⁵`, so the statement names the compatible
comparison of the English and states the source equality
`c₁(O_{X_b}(1)) = φ^*c₁(O_{H_F}(1))` before the transport. Here `c₁` is the raw Thom-Euler class
built on Tau Ceti's homological generator, while the hyperplane class comes from the holomorphic
exponential sequence on `H_F^an`; the two normalizations are opposite, whence the minus sign. -/
@[blueprint "def.cubic_fourfold.analytic_transport.hodge_hyperplane.hyperplane_chern_class"]
theorem universalCubicFiber_hyperplane_chern_class
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (_hb : IsCubicFormPoint F hhom b)
    (ψ : ComplexPoint (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)) ≃ₜ
        cubicFourfoldComplexPoints F hF hhom)
    (_hψ : IsAmbientComparison b (fun x => (ψ x).1))
    (ι : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1 ⟶
      (standardProjectiveO1 5).1) [IsClosedImmersion ι.left]
    (_hι : ι.left = cubicHypersurfaceInclusion F hF hhom) :
    let Xsch : Over (Spec (CommRingCat.of ℂ)) := Over.mk
      (pullback.snd «def.parameter_space_of_cubics.universal_hypersurface».hom b)
    let Hsch : Over (Spec (CommRingCat.of ℂ)) :=
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let P5 := (standardProjectiveO1 5).1
    let iX : Xsch.left ⟶ P5.left :=
      pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
        universalAmbientProjection
    let LX := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback iX).obj
      (standardProjectiveO1 5).2
    let LH := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι.left).obj
      (standardProjectiveO1 5).2
    let cX := HodgeAtoms.algebraicLineBundleComplexFirstChern Xsch LX
    let cH := HodgeAtoms.algebraicLineBundleComplexFirstChern Hsch LH
    let X : TopCat.{0} := TopCat.of (ComplexPoint Xsch)
    let T : TopCat.{0} := cubicFourfoldComplexPoints F hF hhom
    let HH : TopCat.{0} := TopCat.of (ComplexPoint Hsch)
    let fInv : T ⟶ X := TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩
    let hH := (letI : Smooth Hsch.hom := hsmooth;
      HodgeAtoms.hyperplaneClass Hsch ι)
    let unlift (K : Type) [Field K] (m : ℕ) : H↑[K, T, m] ≅ H[K, T, m] :=
      (HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) m).mapIso
        (singularCochainULiftIso K T).1
    let coeff (a : H[ℚ, T, 2]) : H[ℂ, T, 2] :=
      (unlift ℂ 2).hom ((rationalToComplexBettiCoefficients T).1.2.1 2
        ((unlift ℚ 2).inv a))
    ∃ (φ : Xsch ≅ Hsch) (η : T ≃ₜ HH),
      (φ.hom.left ≫ ι.left = iX) ∧
      (∀ x, (η (ψ x)).left = x.left ≫ φ.hom.left) ∧
      (letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
        MvPolynomial.gradedAlgebra
       ∀ (p : cubicFourfoldComplexPoints F hF hhom) (v : Fin 6 → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv = p.1 →
          ∀ (d : ℕ) (f : MvPolynomial (Fin 6) ℂ)
            (_ : f ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ d),
            f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) from
              ((η p).left ≫ cubicHypersurfaceInclusion F hF hhom).base
                (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal ↔
              MvPolynomial.eval v f = 0) ∧
      (Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ.hom.left).obj LH ≅ LX)) ∧
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap φ.hom)) 2).hom cH = cX) ∧
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) fInv 2).hom cX =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom ⟨η, η.continuous⟩) 2).hom cH) ∧
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom ⟨η, η.continuous⟩) 2).hom cH =
        -coeff ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) (TopCat.ofHom ⟨η, η.continuous⟩) 2).hom hH)) := by
  intro Xsch Hsch P5 iX LX LH cX cH X T HH fInv hH unlift coeff
  obtain ⟨φ, η, h1, h2, h3, h4, h5, h6⟩ :=
    universalCubicFiber_hyperplane_chern_comparison F hF hhom hsmooth b _hb ψ _hψ ι _hι
  refine ⟨φ, η, h1, h2, h3, h4, h5, h6, ?_⟩
  haveI : Smooth Hsch.hom := hsmooth
  haveI : SmoothOfRelativeDimension 4 Hsch.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  haveI : IsProper P5.hom := by
    show IsProper (standardProjectiveO1 5).1.hom
    rw [standardProjectiveO1_hom_eq_projToSpec 5]
    exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec 5 ℂ))
  haveI : IsProper Hsch.hom := by
    rw [← Over.w ι]
    infer_instance
  haveI : QuasiCompact Hsch.hom := inferInstance
  haveI : LocallyOfFiniteType Hsch.hom := inferInstance
  have hsepH : Hsch.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from Hsch.hom]
    infer_instance
  haveI : T2Space (ComplexPoint Hsch) :=
    @HodgeAtoms.separated_analytic_points_t2 Hsch (inferInstanceAs (IsSeparated Hsch.hom))
  haveI : SecondCountableTopology (ComplexPoint Hsch) :=
    generalAnalyticLineBundle_finite_type_second_countable Hsch
  haveI : CompactSpace (ComplexPoint Hsch) := proper_analytic_points_compact Hsch
  have hHrat : hH = (integralCoefficientMap HH 2).hom
      ((cochainModelComparison ℤ HH 2).hom
        (algebraicLineBundleFirstChernClass Hsch 4 LH)) :=
    (hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass Hsch ι).trans
      (rationalFirstChern_eq_of_constantDimension Hsch 4 hsepH LH)
  have hcH : cH = -((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℂ HH).1).hom
      ((rationalToComplexBettiCoefficients HH).1.2.1 2
        (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℚ HH).1).inv hH)) := by
    rw [hHrat]
    exact algebraicLineBundleComplexFirstChern_eq_neg_complexification Hsch 4 LH
  rw [hcH, map_neg]
  -- Extension of coefficients `Q -> C` commutes with pullback.
  have hnat : ∀ {A B : TopCat.{0}} (f : A ⟶ B) (n : ℕ) (a : B.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          f n).hom
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ B).1).hom
          ((rationalToComplexBettiCoefficients B).1.2.1 n
            (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℚ B).1).inv a))) =
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℂ A).1).hom
        ((rationalToComplexBettiCoefficients A).1.2.1 n
          (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ A).1).inv
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) f n).hom a))) := by
    intro A B f n a
    have hnatQ := (singularCochainULiftIso_naturality ℚ f).2 n
    have hnatC := (singularCochainULiftIso_naturality ℂ f).2 n
    have step1 : (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ A).1).inv).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          f n).hom a) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
        (M := ModuleCat.of ℚ (ULift.{0} ℚ)) f n).hom
        ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ B).1).inv).hom a) := by
      apply (CategoryTheory.ConcreteCategory.bijective_of_isIso
        (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ A).1).hom)).injective
      have h := congrArg (fun φr => φr.hom
        ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ B).1).inv).hom a)) hnatQ
      simp only [CategoryTheory.ConcreteCategory.comp_apply] at h
      rw [CategoryTheory.Iso.inv_hom_id_apply] at h
      exact (CategoryTheory.Iso.inv_hom_id_apply _ _).trans h.symm
    have step2 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) f n).hom
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ B).1).hom.hom
        ((rationalToComplexBettiCoefficients B).1.2.1 n
          ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ B).1).inv).hom a))) =
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℂ A).1).hom.hom
        ((rationalToComplexBettiCoefficients A).1.2.1 n
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
            (M := ModuleCat.of ℚ (ULift.{0} ℚ)) f n).hom
            ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℚ B).1).inv).hom a))) := by
      have hC := congrArg (fun φr => φr.hom
        ((rationalToComplexBettiCoefficients B).1.2.1 n
          ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ B).1).inv).hom a))) hnatC
      have hJ := congrArg (fun φr => φr.hom
        ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ B).1).inv).hom a)) ((coefficient_map_natural_for_blowup f).1 n)
      exact hC.symm.trans (congrArg _ hJ.symm)
    exact step2.trans (by rw [step1])
  exact congrArg Neg.neg (hnat (TopCat.ofHom ⟨η, η.continuous⟩) 2 hH)

end HodgeAtoms
