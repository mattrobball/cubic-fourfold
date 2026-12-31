module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.CategoryTheory.Iso
public import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane
public import Oka.AlgebraicGeometry.ProjectiveSpace.Twist
public import Hironaka.Algebra.Proj.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.data_leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.standard_projective_o1_hypotheses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_comparison.proj_smooth_transport
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serretwist.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.projective_closure.diagProjActionMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicTopology.Singular

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

variable (n : ℕ)

/-- The graded surjection `ℂ[X₀, …, Xₙ₊₁] → ℂ[X₀, …, Xₙ]`, `Xₙ₊₁ ↦ 0`, on homogeneous parts. -/
noncomputable abbrev polyKillLast :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1 + 1)) ℂ →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ :=
  AlgebraicGeometry.ProjectiveSpace.hyperplaneGradedHom n ℂ

/-- The canonical comparison `(Proj.map (polyKillLast n))^* O(1) ⟶ O(1)` is an
isomorphism. -/
theorem isIso_pullbackTwistingSheafMap_polyKillLast :
    IsIso (AlgebraicGeometry.Proj.pullbackTwistingSheafMap (polyKillLast n)
      (AlgebraicGeometry.ProjectiveSpace.irrelevant_le_map_hyperplaneGradedHom n ℂ) 1) := by
  have hX : ∀ j : Fin (n + 1 + 1),
      (MvPolynomial.X j : MvPolynomial (Fin (n + 1 + 1)) ℂ) ∈
        MvPolynomial.homogeneousSubmodule (Fin (n + 1 + 1)) ℂ 1 :=
    fun j => (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
  have hcov :
      ⨆ i : Fin (n + 1 + 1), AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1 + 1)) ℂ) (MvPolynomial.X i) = ⊤ :=
    AlgebraicGeometry.Proj.iSup_basicOpen_X_eq_top ℂ (Fin (n + 1 + 1))
  exact AlgebraicGeometry.Proj.isIso_pullbackTwistingSheafMap (polyKillLast n) _ _ hX hcov 1

/-- The hyperplane inclusion `Proj ℂ[X₀,…,Xₙ] ⟶ Proj ℂ[X₀,…,Xₙ₊₁]` is a morphism over
`Spec ℂ` for the coefficient structure maps. -/
theorem hyperplane_toSpecCoeff :
    AlgebraicGeometry.ProjectiveSpace.hyperplane n ℂ ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1 + 1)) ℂ) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) := by
  have hR : ∀ r : ℂ, (polyKillLast n).gradedZeroRingHom
      (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1 + 1)) ℂ 0) r) =
      algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0) r := by
    intro r
    apply Subtype.ext
    simp [polyKillLast, AlgebraicGeometry.ProjectiveSpace.hyperplaneGradedHom_apply]
  have h := Proj.map_toSpecCoeff (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1 + 1)) ℂ)
    (ℬ := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (polyKillLast n)
    (AlgebraicGeometry.ProjectiveSpace.irrelevant_le_map_hyperplaneGradedHom n ℂ) hR
  exact h

/-- The standard degree-one invertible sheaf on projective space. -/
noncomputable abbrev projO1 (k : ℕ) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℂ)) :=
  ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℂ) 1,
    standardProjectiveO1_isInvertible k⟩
/-- The pullback of the degree-one twist along the hyperplane is the degree-one twist. -/
theorem pullback_hyperplane_projO1 :
    Nonempty
      (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (AlgebraicGeometry.ProjectiveSpace.hyperplane n ℂ)).obj (projO1 (n + 1))).obj ≅
        (projO1 n).obj) := by
  refine ⟨?_⟩
  haveI hI : IsIso (AlgebraicGeometry.Proj.pullbackTwistingSheafMap (polyKillLast n)
      (AlgebraicGeometry.ProjectiveSpace.irrelevant_le_map_hyperplaneGradedHom n ℂ) 1) :=
    isIso_pullbackTwistingSheafMap_polyKillLast n
  let e0 :
      (Scheme.Modules.pullback (AlgebraicGeometry.Proj.map (polyKillLast n)
          (AlgebraicGeometry.ProjectiveSpace.irrelevant_le_map_hyperplaneGradedHom n ℂ))).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1 + 1)) ℂ) 1)
      ≅ Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) 1 :=
    asIso (AlgebraicGeometry.Proj.pullbackTwistingSheafMap (polyKillLast n)
      (AlgebraicGeometry.ProjectiveSpace.irrelevant_le_map_hyperplaneGradedHom n ℂ) 1)
  exact (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj
      (AlgebraicGeometry.ProjectiveSpace.hyperplane n ℂ) (projO1 (n + 1)))).trans e0

/-- The `Over (Spec ℂ)` schemes of the standard projective spaces. -/
noncomputable abbrev projOver (k : ℕ) : Over (Spec ↧ℂ) :=
  Over.mk (Proj.projToSpec (Fin (k + 1)) ℂ)

/-- The hyperplane is a morphism of schemes over `Spec ℂ` between the standard projective
spaces. -/
noncomputable def hyperplaneOver' :
    projOver n ⟶ projOver (n + 1) :=
  Over.homMk (AlgebraicGeometry.ProjectiveSpace.hyperplane n ℂ) (by
    exact AlgebraicGeometry.ProjectiveSpace.hyperplane_toSpec)

/-- The standard projective space is smooth over `Spec ℂ` of relative dimension `k`. -/
lemma projOver_smooth (k : ℕ) : SmoothOfRelativeDimension k (projOver k).hom :=
  proj_smooth_transport k

lemma projOver_t2 (k : ℕ) : T2Space (ComplexPoint (projOver k)) := by
  have h : IsSeparated (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℂ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ
        (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℂ 0)))) := inferInstance
  haveI : IsSeparated (projOver k).hom := h
  exact HodgeAtoms.separated_analytic_points_t2 (projOver k)

lemma projOver_secondCountable (k : ℕ) :
    SecondCountableTopology (ComplexPoint (projOver k)) := by
  have h : QuasiCompact (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℂ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ
        (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℂ 0)))) := inferInstance
  haveI : QuasiCompact (projOver k).hom := h
  haveI : SmoothOfRelativeDimension k (projOver k).hom := projOver_smooth k
  haveI : Smooth (projOver k).hom := SmoothOfRelativeDimension.smooth k (projOver k).hom
  exact HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable (projOver k)

instance instSmoothProjOver (k : ℕ) :
    SmoothOfRelativeDimension k (projOver k).hom := projOver_smooth k

instance instT2ProjOver (k : ℕ) : T2Space (ComplexPoint (projOver k)) := projOver_t2 k

instance instSecondCountableProjOver (k : ℕ) :
    SecondCountableTopology (ComplexPoint (projOver k)) := projOver_secondCountable k

/-- Naturality of the first Chern class under the hyperplane inclusion for the standard
degree-one twists. -/
theorem hyperplane_chern_pullback :
    AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap (hyperplaneOver' n)))
          (algebraicLineBundleFirstChernClass (projOver (n + 1)) (n + 1) (projO1 (n + 1))) =
      algebraicLineBundleFirstChernClass (projOver n) n (projO1 n) := by
  rw [algebraicLineBundleFirstChernClass_pullback (projOver n) (projOver (n + 1)) n (n + 1)
    (hyperplaneOver' n) (projO1 (n + 1))]
  exact algebraicLineBundleFirstChernClass_of_iso (projOver n) n
    (pullback_hyperplane_projO1 n)


/-- The standard degree-one twist on polynomial projective space is the second component of
`standardProjectiveO1`. -/
lemma projO1_eq_standardProjectiveO1 (k : ℕ) :
    projO1 k = (standardProjectiveO1 k).2 := by
  unfold projO1 standardProjectiveO1
  rfl

/-- The comparison `projComparisonOver 1` satisfies the pullback identification of the
degree-one twists. -/
theorem primitive_one :
    ∃ m : Cohomology ℤ (TopCat.of (ComplexPoint (projOver 1))) 2 →+ ℤ,
      m (algebraicLineBundleFirstChernClass (projOver 1) 1 (projO1 1)) = 1 := by
  let Y : Over (Spec ↧ℂ) := Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec ↧ℂ))
  letI : SmoothOfRelativeDimension 1 Y.hom :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  letI : IsProjective Y.hom :=
    ⟨⟨{ ambientDimension := 1, immersion := 𝟙 Y.left, immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace Y.left := HodgeAtoms.projective_line_connected
  letI : SecondCountableTopology (ComplexPoint Y) :=
    HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable Y
  let X : TopCat.{0} := TopCat.of (ComplexPoint Y)
  let fundamental : IntegralSingularHomology 2 X :=
    (IntegralKronecker.homologyComparison X 2).symm
      (Classical.choose (HodgeAtoms.integral_complex_fundamental_class 1 Y))
  let L0 : TauCeti.AlgebraicGeometry.InvertibleSheaf (projOver 1).left :=
    HodgeAtoms.projectiveLineSerreTwist 1
  let cY : Cohomology ℤ X 2 :=
    algebraicLineBundleFirstChernClass Y 1
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (standardProjectiveComparison 1).inv).obj L0)
  -- the pairing says the evaluation of cY is 1
  have hpair :
      (X.integralKronecker 2 ((X.integralCohomologyEquiv 2).symm
        ((cochainModelComparison ℤ X 2).hom cY)))
        (IntegralKronecker.homologyComparison X 2 fundamental) = 1 := by
    have hp := HodgeAtoms.projectiveLineSerreOneChernPairing
    dsimp only at hp
    exact hp
  -- the Over isomorphism between P^1 as projOver 1 and Y
  let φ : projOver 1 ≅ Y := projComparisonOver 1
  -- the sheaf identification
  have hL0 : L0 = projO1 1 := by
    rw [show L0 = (standardProjectiveO1 1).2 from
      HodgeAtoms.projectiveLineSerreTwist_one_eq_standardProjectiveO1_two]
    exact projO1_eq_standardProjectiveO1 1
  -- naturality of the Chern class along φ
  have hnat :
      AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap φ.hom)) cY =
        algebraicLineBundleFirstChernClass (projOver 1) 1 (projO1 1) := by
    have hc := algebraicLineBundleFirstChernClass_pullback (projOver 1) Y 1 1 φ.hom
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (standardProjectiveComparison 1).inv).obj L0)
    have hφl : φ.hom.left = (standardProjectiveComparison 1).hom := projComparisonOver_hom_left 1
    have eL : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ.hom.left).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (standardProjectiveComparison 1).inv).obj L0) ≅ projO1 1 := by
      rw [hφl]
      have isoC := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackCompIsoOfEq
        (f := (standardProjectiveComparison 1).hom) (g := (standardProjectiveComparison 1).inv)
        (h := 𝟙 (projOver 1).left) (standardProjectiveComparison 1).hom_inv_id).app L0
      have isoId := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackId
        (projOver 1).left).app L0
      refine isoC ≪≫ isoId ≪≫ ?_
      exact eqToIso hL0
    have hc' := hc.trans (algebraicLineBundleFirstChernClass_of_iso (projOver 1) 1
      (L := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ.hom.left).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (standardProjectiveComparison 1).inv).obj L0))
      (M := projO1 1)
      ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (projOver 1).left).ι.mapIso eL⟩)
    exact hc'
  -- define the evaluation in a linear-looking form
  let E : Cohomology ℤ X 2 →ₗ[ℤ] ℤ :=
    (LinearMap.flip (X.integralKronecker 2) (IntegralKronecker.homologyComparison X 2 fundamental)).comp
      (((X.integralCohomologyEquiv 2).symm).toLinearMap.comp
        ((cochainModelComparison ℤ X 2).toLinearEquiv.toLinearMap))
  have hE : E cY = 1 := by
    simpa [E, LinearMap.flip_apply] using hpair
  -- the inverse cohomology map
  let f : TopCat.of (ComplexPoint (projOver 1)) ⟶ X :=
    TopCat.ofHom (Point.continuousMap φ.hom)
  let g : X ⟶ TopCat.of (ComplexPoint (projOver 1)) :=
    TopCat.ofHom (Point.continuousMap φ.inv)
  have hgf : g ≫ f = 𝟙 X := by
    rw [show (g ≫ f) = TopCat.ofHom
        ((Point.continuousMap φ.hom).comp (Point.continuousMap φ.inv)) from
      (TopCat.ofHom_comp (Point.continuousMap φ.inv) (Point.continuousMap φ.hom)).symm]
    have : (Point.continuousMap φ.hom).comp (Point.continuousMap φ.inv) = ContinuousMap.id _ := by
      ext z
      simp only [ContinuousMap.comp_apply, Point.continuousMap, ContinuousMap.coe_mk,
        ContinuousMap.id_apply]
      rw [← Point.map_comp_apply φ.inv φ.hom z, Iso.inv_hom_id, Point.map_id]
    rw [this, TopCat.ofHom_id]
  refine ⟨(LinearMap.toAddMonoidHom E).comp (cohomologyMap ℤ 2 g).toAddMonoidHom, ?_⟩
  show E (cohomologyMap ℤ 2 g (algebraicLineBundleFirstChernClass (projOver 1) 1 (projO1 1))) = 1
  rw [← hnat]
  have hcomp : cohomologyMap ℤ 2 g (cohomologyMap ℤ 2 f cY) = cY := by
    change ((cohomologyMap ℤ 2 g).comp (cohomologyMap ℤ 2 f)) cY = cY
    rw [← cohomologyMap_comp ℤ 2 g f, hgf, cohomologyMap_id]
    rfl
  rw [hcomp, hE]

/-- Every standard degree-one twist on complex projective space has primitive integral first
Chern class. -/
theorem primitive_all (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : Cohomology ℤ (TopCat.of (ComplexPoint (projOver n))) 2 →+ ℤ,
      m (algebraicLineBundleFirstChernClass (projOver n) n (projO1 n)) = 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact primitive_one
  | succ k hk ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m.comp (cohomologyMap ℤ 2
      (TopCat.ofHom (Point.continuousMap (hyperplaneOver' k)))).toAddMonoidHom, ?_⟩
    change m ((cohomologyMap ℤ 2
      (TopCat.ofHom (Point.continuousMap (hyperplaneOver' k))))
      (algebraicLineBundleFirstChernClass (projOver (k + 1)) (k + 1) (projO1 (k + 1)))) = 1
    rw [hyperplane_chern_pullback k]
    exact hm

end HodgeAtoms
