module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map.ulift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_neg_euler
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.fiber_equivalences_from_compatible_frames
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.coordinate_cover_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map_projectivization_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class_helpers
import TauCeti.Geometry.Manifold.Instances.Projectivization
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.holomorphicity_of_frame_preserving_equivalences
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.c1_euler_pullback_fiber_equiv
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold

public section

open AlgebraicGeometry AlgebraicTopology Bundle CategoryTheory MonoidalCategory TauCeti
open scoped ContDiff Manifold

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The complex Euler class of a line bundle fibrewise isomorphic to a pullback equals
the pullback of the first Chern class. -/
private theorem c1EulerPullbackEulerAux {B' B : Type} [TopologicalSpace B'] [TopologicalSpace B]
    {E' : B' → Type} [TopologicalSpace (Bundle.TotalSpace ℂ E')]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℂ (E' b)] [∀ b, Module ℝ (E' b)]
    [∀ b, IsScalarTower ℝ ℂ (E' b)] [∀ b, TopologicalSpace (E' b)]
    [FiberBundle ℂ E'] [VectorBundle ℂ ℂ E']
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    {f : C(B', B)} {φ : ∀ b, E' b ≃L[ℂ] ((⇑f) *ᵖ E) b}
    (hφ : Continuous (fun v : Bundle.TotalSpace ℂ E' =>
      Bundle.TotalSpace.mk' ℂ v.proj (φ v.proj v.snd))) :
    TauCeti.complexEulerClass ℂ E' (r := 0) (Module.finrank_self ℂ) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift ℤ)) (TopCat.ofHom f) 2).hom
        (TauCeti.firstChernClass ℂ E) := by
  have step1 : TauCeti.complexEulerClass ℂ E' (r := 0) (Module.finrank_self ℂ) =
      TauCeti.firstChernClass ℂ E' :=
    (TauCeti.lineFirstChernClass_def ℂ E' (Module.finrank_self ℂ)).symm.trans
      (TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ)).symm
  have step2 : TauCeti.firstChernClass ℂ E' =
      TauCeti.firstChernClass ℂ ((⇑f) *ᵖ E) :=
    TauCeti.firstChernClass_eq_of_fiberwise hφ
  have step3 : TauCeti.firstChernClass ℂ ((⇑f) *ᵖ E) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift ℤ)) (TopCat.ofHom f) 2).hom
        (TauCeti.firstChernClass ℂ E) :=
    TauCeti.firstChernClass_pullback f
  exact step1.trans (step2.trans step3)

attribute [local instance] Pi.normedSpace in
/-- The canonical map from linear projectivization to projective complex points is
holomorphic, by covering with the standard affine charts. -/
private theorem c1EulerPullbackQhatContMDiff (d : ℕ)
    [SmoothOfRelativeDimension d
      (CategoryTheory.Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) (Spec ↧ℂ))).hom] :
    letI : ChartedSpace (Fin d → ℂ) (Projectivization ℂ (Fin (d + 1) → ℂ)) :=
      Projectivization.instChartedSpace
    letI : ChartedSpace (Fin d → ℂ)
        (ComplexPoint (CategoryTheory.Over.mk
          (ProjectiveSpace.toBase (Fin (d + 1)) (Spec ↧ℂ)))) :=
      ComplexPoint.instChartedSpaceForallFinComplexOfSmoothOfRelativeDimensionHomScheme _ d
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
      (ComplexProjectiveSpace.projectivizationToComplexPoint (n := d)) := by
  letI : ChartedSpace (Fin d → ℂ) (Projectivization ℂ (Fin (d + 1) → ℂ)) :=
    Projectivization.instChartedSpace
  letI : ChartedSpace (Fin d → ℂ)
      (ComplexPoint (CategoryTheory.Over.mk
        (ProjectiveSpace.toBase (Fin (d + 1)) (Spec ↧ℂ)))) :=
      ComplexPoint.instChartedSpaceForallFinComplexOfSmoothOfRelativeDimensionHomScheme _ d
  show ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
    (ComplexProjectiveSpace.projectivizationToComplexPoint (n := d))
  have hopen : ∀ i : Fin (d + 1), IsOpen (Projectivization.affineOpen (K := ℂ) i) :=
    fun i => Projectivization.isOpen_affineOpen i
  have hcover : (⋃ i : Fin (d + 1), Projectivization.affineOpen (K := ℂ) i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen x
    exact ⟨i, hi⟩
  rw [← contMDiffOn_univ, ← hcover]
  refine (contMDiffOn_iUnion_iff_of_isOpen hopen).2 ?_
  intro i
  have hchart : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
      (fun z : Fin d → ℂ => ComplexProjectiveSpace.projectivizationToComplexPoint
        ((Projectivization.affineChart (K := ℂ) i).symm z)) := by
    simpa only [TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_affineParam] using
      standardProjectiveComplexPointMapProjectivizationChartHolomorphic d i
  have hcomp : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
      ((fun z : Fin d → ℂ => ComplexProjectiveSpace.projectivizationToComplexPoint
        ((Projectivization.affineChart (K := ℂ) i).symm z)) ∘
        (Projectivization.affineChart (K := ℂ) i))
      (Projectivization.affineOpen (K := ℂ) i) :=
    hchart.comp_contMDiffOn (Projectivization.contMDiffOn_affineChart i ω)
  refine hcomp.congr ?_
  intro x hx
  have hx' : x ∈ (Projectivization.affineChart (K := ℂ) i).source := by
    rw [Projectivization.affineChart_source]
    exact hx
  exact congrArg ComplexProjectiveSpace.projectivizationToComplexPoint
    ((Projectivization.affineChart (K := ℂ) i).left_inv hx').symm

set_option backward.isDefEq.respectTransparency false in
/-- The Tau Ceti Euler class of the standard twist equals the pullback of the first Chern
class of the analytic Serre twist along the projectivization-to-complex-point map. -/
theorem c1EulerPullbackEulerId (n : ℕ) :
    let A (d : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) (ULift ℤ)
    let Y (d : ℕ) : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)))
    letI (d : ℕ) : SmoothOfRelativeDimension d (Y d).hom :=
      projective_space_smooth_relative_dimension d
    let P (d : ℕ) : Type := ComplexPoint (Y d)
    let T (d : ℕ) : TopCat := TopCat.of (P d)
    letI (d : ℕ) : SecondCountableTopology (P d) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (P d)
    let projMap (d : ℕ) : (Y d).left ⟶ Proj (A d) :=
      Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (A d)))
    letI (d : ℕ) : TauCeti.SheafOfModules.IsInvertible (R := (Proj (A d)).ringCatSheaf)
        (Proj.twistingSheaf (A d) 1) :=
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun i : Fin (d + 1) => MvPolynomial.X i)
        (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X (R := ULift ℤ) i))
        (ComplexProjectiveSpace.iSup_coordinateBasicOpen_eq_top d) 1
    let N (d : ℕ) : TauCeti.AlgebraicGeometry.InvertibleSheaf (Y d).left :=
      ⟨(Scheme.Modules.pullback (projMap d)).obj (Proj.twistingSheaf (A d) 1),
        TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
          (projMap d) (Proj.twistingSheaf (A d) 1)⟩
    let L (d : ℕ) := generalAnalyticLineBundle (Y d) (N d)
    letI (d : ℕ) : (L d).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic (Y d) (N d)).1 d
    let CP (d : ℕ) := Projectivization ℂ (Fin (d + 1) → ℂ)
    let pToCP (d : ℕ) : TopCat.of (CP d) ⟶ T d :=
      TopCat.ofHom
        ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := d),
          ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := d)⟩
    let V := Projectivization.twistCore (𝕜 := ℂ) (n := n + 1) 1
    letI : ∀ x : CP (n + 1), TopologicalSpace (V.Fiber x) :=
      fun x => VectorBundleCore.topologicalSpaceFiber V x
    letI : ∀ x : CP (n + 1), AddCommGroup (V.Fiber x) :=
      fun x => VectorBundleCore.addCommGroupFiber V x
    letI : ∀ x : CP (n + 1), Module ℂ (V.Fiber x) :=
      fun x => VectorBundleCore.moduleFiber V x
    letI : ∀ x : CP (n + 1), Module ℝ (V.Fiber x) :=
      fun x => Module.compHom (V.Fiber x) (algebraMap ℝ ℂ)
    letI : FiberBundle ℂ V.Fiber := VectorBundleCore.fiberBundle V
    letI : VectorBundle ℂ ℂ V.Fiber := VectorBundleCore.vectorBundle V
    TauCeti.complexEulerClass ℂ V.Fiber (r := 0) (Module.finrank_self ℂ) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift ℤ)) (pToCP (n + 1)) 2).hom
        (TauCeti.firstChernClass ℂ (L (n + 1)).Fiber) := by
  intro A Y P T projMap N L CP pToCP V
  haveI : SmoothOfRelativeDimension (n + 1) (Y (n + 1)).hom :=
    projective_space_smooth_relative_dimension (n + 1)
  haveI : (L (n + 1)).IsContMDiff 𝓘(ℂ, Fin (n + 1) → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic (Y (n + 1)) (N (n + 1))).1 (n + 1)
  haveI : SecondCountableTopology (P (n + 1)) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (n + 1) → ℂ) (P (n + 1))
  letI : ChartedSpace (Fin (n + 1) → ℂ) (CP (n + 1)) := Projectivization.instChartedSpace
  let qhat : C^ω⟮𝓘(ℂ, Fin (n + 1) → ℂ), CP (n + 1); 𝓘(ℂ, Fin (n + 1) → ℂ), P (n + 1)⟯ :=
    ⟨ComplexProjectiveSpace.projectivizationToComplexPoint,
      c1EulerPullbackQhatContMDiff (n + 1)⟩
  have hqhat : ∀ x, qhat x =
      ComplexProjectiveSpace.projectivizationToComplexPoint x := fun _ => rfl
  obtain ⟨φ, hφcont⟩ := c1EulerPullbackFiberEquiv n qhat hqhat
  letI : ∀ x : CP (n + 1), TopologicalSpace (V.Fiber x) :=
    fun x => VectorBundleCore.topologicalSpaceFiber V x
  letI : ∀ x : CP (n + 1), AddCommGroup (V.Fiber x) :=
    fun x => VectorBundleCore.addCommGroupFiber V x
  letI : ∀ x : CP (n + 1), Module ℂ (V.Fiber x) :=
    fun x => VectorBundleCore.moduleFiber V x
  letI : ∀ x : CP (n + 1), Module ℝ (V.Fiber x) :=
    fun x => Module.compHom (V.Fiber x) (algebraMap ℝ ℂ)
  letI : FiberBundle ℂ V.Fiber := VectorBundleCore.fiberBundle V
  letI : VectorBundle ℂ ℂ V.Fiber := VectorBundleCore.vectorBundle V
  letI : ∀ x : CP (n + 1), IsScalarTower ℝ ℂ (V.Fiber x) :=
    fun x => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact c1EulerPullbackEulerAux
    (f := ⟨ComplexProjectiveSpace.projectivizationToComplexPoint,
      ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩)
    (φ := φ) hφcont

/-- Generic second half: given a class `c` on `Y` in degree `k`, a class `e` on `X` equal to
its ULift pullback along `f`, and ULift naturality for `c` along `f`, the integral coefficient
map applied to the plain pullback of the negated ULift transport of `c` is minus the
rationalised `e`. -/
private theorem c1EulerPullbackPart2Generic {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (c : Y.singularCohomology (ModuleCat.of ℤ (ULift ℤ)) ℤ (ModuleCat.of ℤ (ULift ℤ)) k)
    (e : X.singularCohomology (ModuleCat.of ℤ (ULift ℤ)) ℤ (ModuleCat.of ℤ (ULift ℤ)) k)
    (hEuler : e = (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift ℤ)) f k).hom c)
    (hnat : ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) k).mapIso
          (singularCochainULiftIso ℤ X).1).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift ℤ)) (k := ℤ)
          (M := ModuleCat.of ℤ (ULift ℤ)) f k).hom c) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
          (M := ModuleCat.of ℤ ℤ) f k).hom
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) k).mapIso
          (singularCochainULiftIso ℤ Y).1).hom c)) :
    (integralCoefficientMap X k).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
            (M := ModuleCat.of ℤ ℤ) f k).hom
          (-(((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) k).mapIso
            (singularCochainULiftIso ℤ Y).1).hom c))) =
      -(((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) k).mapIso
          (singularCochainULiftIso ℚ X).1).hom
        ((singularCoefficientChange (Int.castRingHom ℚ) X).1.2 k e)) := by
  have stepA : (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
          (M := ModuleCat.of ℤ ℤ) f k).hom
        (-(((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) k).mapIso
          (singularCochainULiftIso ℤ Y).1).hom c)) =
      -(((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) k).mapIso
          (singularCochainULiftIso ℤ X).1).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift ℤ)) (k := ℤ)
          (M := ModuleCat.of ℤ (ULift ℤ)) f k).hom c)) := by
    rw [map_neg, ← hnat]
  have stepB : (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
          (M := ModuleCat.of ℤ ℤ) f k).hom
        (-(((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) k).mapIso
          (singularCochainULiftIso ℤ Y).1).hom c)) =
      -(((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) k).mapIso
          (singularCochainULiftIso ℤ X).1).hom e) :=
    stepA.trans (by rw [hEuler])
  rw [stepB, map_neg]
  exact congrArg Neg.neg (integralCoefficientMap_ulift k e)

set_option backward.isDefEq.respectTransparency false in
/-- Second half of the Chern-Euler pullback: the integral coefficient map applied to the
plain pullback of the negated ULift-transported first Chern class, identified through the
analytic twist fibre identification, is minus the rationalised Tau Ceti Euler class. -/
theorem c1EulerPullbackPart2 (n : ℕ) :
    let A (d : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) (ULift ℤ)
    let Y (d : ℕ) : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)))
    letI (d : ℕ) : SmoothOfRelativeDimension d (Y d).hom :=
      projective_space_smooth_relative_dimension d
    let P (d : ℕ) : Type := ComplexPoint (Y d)
    let T (d : ℕ) : TopCat := TopCat.of (P d)
    letI (d : ℕ) : SecondCountableTopology (P d) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (P d)
    let projMap (d : ℕ) : (Y d).left ⟶ Proj (A d) :=
      Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (A d)))
    letI (d : ℕ) : TauCeti.SheafOfModules.IsInvertible (R := (Proj (A d)).ringCatSheaf)
        (Proj.twistingSheaf (A d) 1) :=
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun i : Fin (d + 1) => MvPolynomial.X i)
        (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X (R := ULift ℤ) i))
        (ComplexProjectiveSpace.iSup_coordinateBasicOpen_eq_top d) 1
    let N (d : ℕ) : TauCeti.AlgebraicGeometry.InvertibleSheaf (Y d).left :=
      ⟨(Scheme.Modules.pullback (projMap d)).obj (Proj.twistingSheaf (A d) 1),
        TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
          (projMap d) (Proj.twistingSheaf (A d) 1)⟩
    let L (d : ℕ) := generalAnalyticLineBundle (Y d) (N d)
    letI (d : ℕ) : (L d).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic (Y d) (N d)).1 d
    let CP (d : ℕ) := Projectivization ℂ (Fin (d + 1) → ℂ)
    let pToCP (d : ℕ) : TopCat.of (CP d) ⟶ T d :=
      TopCat.ofHom
        ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := d),
          ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := d)⟩
    let V := Projectivization.twistCore (𝕜 := ℂ) (n := n + 1) 1
    (integralCoefficientMap (TopCat.of (CP (n + 1))) 2).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
            (M := ModuleCat.of ℤ ℤ) (pToCP (n + 1)) 2).hom
          (-(((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
              (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso ℤ (T (n + 1))).1).hom
            (TauCeti.firstChernClass ℂ (L (n + 1)).Fiber)))) =
      -(((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℚ (TopCat.of (CP (n + 1)))).1).hom
        ((singularCoefficientChange (Int.castRingHom ℚ)
          (TopCat.of (CP (n + 1)))).1.2 2
          (complexEulerClass ℂ V.Fiber (r := 0) (Module.finrank_self ℂ)))) := by
  intro A Y P T projMap N L CP pToCP V
  exact c1EulerPullbackPart2Generic (pToCP (n + 1)) 2
    (TauCeti.firstChernClass ℂ (L (n + 1)).Fiber)
    (complexEulerClass ℂ V.Fiber (r := 0) (Module.finrank_self ℂ))
    (c1EulerPullbackEulerId n)
    (by
      have h := CategoryTheory.ConcreteCategory.congr_hom
        ((singularCochainULiftIso_naturality ℤ (pToCP (n + 1))).2 2)
        (TauCeti.firstChernClass ℂ (L (n + 1)).Fiber)
      simp only [ModuleCat.comp_apply] at h
      exact h)

end HodgeAtoms
