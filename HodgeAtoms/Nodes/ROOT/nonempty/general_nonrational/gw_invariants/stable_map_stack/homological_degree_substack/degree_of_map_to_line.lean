module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serretwist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_fundamental_naturality
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dominant_graph_resolution.surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_power_classification.serre_power_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import TauCeti.AlgebraicGeometry.Curves.Morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.holomorphic_regular_fiber_pushforward
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.KrullDimension.Irreducible
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj.api
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.constant_map_euler_degree
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
public section
open CategoryTheory AlgebraicGeometry
open scoped Manifold
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeAtoms
local notation "B" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

/-- The Serre twist `O(1)` on the complex projective line, transported from the
`Proj` model along the canonical comparison isomorphism. -/
noncomputable def projectiveLineO1 : TauCeti.AlgebraicGeometry.InvertibleSheaf (P).left :=
  (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (standardProjectiveComparison 1).inv).obj
    (projectiveLineSerreTwist 1)

/-- The Euler degree of `O(1)` on the complex projective line is `1`. -/
theorem projectiveLineO1_eulerDegree :
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ projectiveLineO1 = 1 := by
  let e := standardProjectiveComparison 1
  letI : (P).left.Over (Spec (CommRingCat.of ℂ)) := ⟨(P).hom⟩
  letI : (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).Over
      (Spec (CommRingCat.of ℂ)) := projMvPolynomialOver ℂ 1
  letI : ((standardProjectiveO1 1).1.left).Over (Spec (CommRingCat.of ℂ)) :=
    projMvPolynomialOver ℂ 1
  letI : (ProjectiveSpace (Fin (1 + 1)) (Spec (CommRingCat.of ℂ))).Over
      (Spec (CommRingCat.of ℂ)) := ⟨(P).hom⟩
  have he' : e.hom ≫ (P).hom = Proj.projToSpec (Fin 2) ℂ := by
    show (standardProjectiveComparison 1).hom ≫
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) =
      Proj.projToSpec (Fin 2) ℂ
    unfold standardProjectiveComparison ProjectiveSpace.toBase
    exact IsPullback.isoPullback_hom_fst _
  have hproj : ((standardProjectiveO1 1).1.left ↘ Spec (CommRingCat.of ℂ)) =
      Proj.projToSpec (Fin 2) ℂ := by
    show (relativeProjOverComplex (MvPolynomial (Fin 2) ℂ)
        (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).hom = Proj.projToSpec (Fin 2) ℂ
    rw [relativeProjOverComplex_hom, Proj.toSpecCoeff_def]
    simp only [Proj.projToSpec]
    congr
  have hover : e.inv ≫ ((standardProjectiveO1 1).1.left ↘ Spec (CommRingCat.of ℂ)) =
      (P).hom := by
    rw [hproj, ← he', Iso.inv_hom_id_assoc]
  have hdeg : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj
          (projectiveLineSerreTwist 1)) =
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ (projectiveLineSerreTwist 1) := by
    have h := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso
      (k := ℂ) (X := (standardProjectiveO1 1).1.left) (Y := (P).left) e.inv hover
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk (projectiveLineSerreTwist 1))
    calc TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj
            (projectiveLineSerreTwist 1))
        = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj
                (projectiveLineSerreTwist 1))) :=
          (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk (k := ℂ) _).symm
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
            (TauCeti.AlgebraicGeometry.LineBundleClass.pullback e.inv
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk (projectiveLineSerreTwist 1))) :=
          congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ)
            (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk e.inv
              (projectiveLineSerreTwist 1)).symm
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk (projectiveLineSerreTwist 1)) := h
      _ = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
            (projectiveLineSerreTwist 1) :=
          TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk (k := ℂ) _
  have h1 : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
      (projectiveLineSerreTwist 1) = 1 := by
    have h := projectiveLineSerre_power_degree 1
    simpa [TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] using h
  exact hdeg.trans h1

/-- For a morphism `g` of the complex projective line over `ℂ`, the pushforward of the
complex-oriented fundamental class is the Euler degree of `g^* O(1)` times the fundamental
class. -/
theorem projectiveLine_homologyMap_fundamentalClass_eq_eulerDegree_smul (g : P ⟶ P) :
    letI : AlgebraicGeometry.IsIntegral (P).left :=
      HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
    letI : SmoothOfRelativeDimension 1 (P).hom :=
      projective_space_smooth_relative_dimension 1
    letI : IsProjective (P).hom :=
      ⟨⟨{ ambientDimension := 1
          immersion := 𝟙 (P).left
          immersion_toBase := Category.id_comp _ }⟩⟩
    AlgebraicTopology.Singular.homologyMap ℤ 2
        (AlgebraicGeometry.complexAnalytification.map g)
        (Classical.choose (ExistsUnique.exists
          (analytic_manifold_orientation_fundamental_class 1 P).2.2.2)) =
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj projectiveLineO1) •
        ((Classical.choose (ExistsUnique.exists
          (analytic_manifold_orientation_fundamental_class 1 P).2.2.2)) :
          AlgebraicTopology.Singular.Homology ℤ
            (AlgebraicGeometry.complexAnalytification.obj P) 2) := by
  letI : AlgebraicGeometry.IsIntegral (P).left :=
    HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  letI : SmoothOfRelativeDimension 1 (P).hom :=
    projective_space_smooth_relative_dimension 1
  letI : IsProjective (P).hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 (P).left
        immersion_toBase := Category.id_comp _ }⟩⟩
  classical
  by_cases hdom : AlgebraicGeometry.IsDominant g.left
  · haveI := hdom
    haveI : AlgebraicGeometry.IsProper g.left := by
      haveI : AlgebraicGeometry.IsProper (g.left ≫ (P).hom) := by
        rw [g.w]
        infer_instance
      exact AlgebraicGeometry.IsProper.of_comp g.left (P).hom
    have hsurj : Function.Surjective (Point.continuousMap g) :=
      dominantProperSurjectivePoints P P g
    obtain ⟨hdom', e, he_some, hhom, -⟩ :=
      generic_degree_fundamental_class 1 P P g hsurj
    haveI := hdom'
    have hd : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj projectiveLineO1) =
        (e : ℤ) := by
      haveI : g.left.IsOver (Spec (CommRingCat.of ℂ)) := ⟨by exact g.w⟩
      haveI : (P).left.IsCurveOver ℂ := projectiveLine_isCurveOver
      haveI : AlgebraicGeometry.IsFinite g.left :=
        AlgebraicGeometry.Scheme.Hom.isFinite_of_isDominant_of_isCurveOver (k := ℂ) g.left
      haveI : IsProjective ((P).left ↘ Spec (CommRingCat.of ℂ)) :=
        ⟨⟨{ ambientDimension := 1
            immersion := 𝟙 ((P).left)
            immersion_toBase := Category.id_comp _ }⟩⟩
      haveI : AlgebraicGeometry.IsProper ((P).left ↘ Spec (CommRingCat.of ℂ)) := inferInstance
      haveI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1
          ((P).left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (P).hom)
      haveI : FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial (P).left).obj 0) :=
        finiteDimensional_cohomology_of_isProper ℂ (P).left _ 0
      haveI : FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial (P).left).obj 1) :=
        finiteDimensional_cohomology_of_isProper ℂ (P).left _ 1
      have h := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isDominant
        ℂ g.left (TauCeti.AlgebraicGeometry.LineBundleClass.mk projectiveLineO1)
      simp only [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
        projectiveLineO1_eulerDegree, mul_one] at h
      rw [h]
      have hfin : Module.finrank ↥(g.left.functionFieldMap.hom.fieldRange)
          ↥(P).left.functionField = e := by
        letI : Algebra (P).left.functionField (P).left.functionField :=
          (g.left.functionFieldAlgHom ℂ).toRingHom.toAlgebra
        have hhom_eq : (g.left.functionFieldAlgHom ℂ).toRingHom =
            g.left.functionFieldMap.hom :=
          RingHom.ext fun a =>
            AlgebraicGeometry.Scheme.Hom.functionFieldAlgHom_apply ℂ g.left a
        have hfr0 := AlgHom.finrank_fieldRange (g.left.functionFieldAlgHom ℂ) (fun z => rfl)
        have hfr : Module.finrank ↥(g.left.functionFieldMap.hom.fieldRange)
            ↥(P).left.functionField =
            @Module.finrank (P).left.functionField (P).left.functionField _ _
              (@Algebra.toModule _ _ _ _
                (g.left.functionFieldAlgHom ℂ).toRingHom.toAlgebra) := by
          rw [← hhom_eq]
          exact hfr0
        unfold finiteFunctionFieldExtensionAlongMorphism at he_some
        split at he_some
        · have hfinrank : @Module.finrank (P).left.functionField (P).left.functionField _ _
              (@Algebra.toModule _ _ _ _
                (g.left.functionFieldAlgHom ℂ).toRingHom.toAlgebra) = e :=
            Option.some.inj he_some
          rw [hfr, hfinrank]
        · simp at he_some
      rw [hfin]
    have hhom2 : AlgebraicTopology.Singular.homologyMap ℤ 2
          (AlgebraicGeometry.complexAnalytification.map g)
          (Classical.choose (ExistsUnique.exists
            (analytic_manifold_orientation_fundamental_class 1 P).2.2.2)) =
        (e : ℤ) • ((Classical.choose (ExistsUnique.exists
            (analytic_manifold_orientation_fundamental_class 1 P).2.2.2)) :
            AlgebraicTopology.Singular.Homology ℤ
              (AlgebraicGeometry.complexAnalytification.obj P) 2) := by
      have step1 : AlgebraicTopology.Singular.homologyMap ℤ 2
            (AlgebraicGeometry.complexAnalytification.map g)
            (Classical.choose (ExistsUnique.exists
              (analytic_manifold_orientation_fundamental_class 1 P).2.2.2)) =
          AlgebraicTopology.Singular.homologyMap ℤ (2 * 1)
            (AlgebraicGeometry.complexAnalytification.map g)
            (Classical.choose (ExistsUnique.exists
              (analytic_manifold_orientation_fundamental_class 1 P).2.2.2)) := rfl
      rw [step1, hhom]
      exact_mod_cast rfl
    rw [hhom2, hd]
  · haveI : (P).left.IsCurveOver ℂ := projectiveLine_isCurveOver
    have hdimY : topologicalKrullDim (P).left = 1 :=
      AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ
    set η := genericPoint (P).left with hηdef
    set p := g.left η with hpdef
    have hp : p ≠ η := by
      intro h
      exact hdom (AlgebraicGeometry.isDominant_iff_genericPoint_eq.mpr h)
    have hclosure : closure ({p} : Set (P).left) ≠ Set.univ := by
      intro h
      have h1 : Specializes p η :=
        specializes_iff_mem_closure.mpr (by rw [h]; exact Set.mem_univ _)
      have h2 : Specializes η p := genericPoint_specializes p
      exact hp (Specializes.antisymm h1 h2).eq
    haveI : IrreducibleSpace ↥(closure ({p} : Set (P).left)) :=
      Subtype.irreducibleSpace (isIrreducible_singleton.closure)
    have hdimZ : topologicalKrullDim ↥(closure ({p} : Set (P).left)) = 0 := by
      have hle := isClosed_closure.topologicalKrullDim_add_one_le hclosure
      rw [hdimY] at hle
      have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim ↥(closure ({p} : Set (P).left)) :=
        (WithBot.coe_le_coe.mpr zero_le).trans
          (TauCeti.coheight_le_topologicalKrullDim ⟨p, subset_closure rfl⟩)
      have hnetop : topologicalKrullDim ↥(closure ({p} : Set (P).left)) ≠ ⊤ := by
        intro ht
        rw [ht] at hle
        exact (by decide : ¬ ((⊤ : WithBot ℕ∞) + 1 ≤ 1)) hle
      have hlt := isClosed_closure.topologicalKrullDim_lt hclosure hnetop
      rw [hdimY] at hlt
      exact le_antisymm (ENat.WithBot.lt_add_one_iff.mp (by simpa using hlt)) h0
    have hsub : Subsingleton ↥(closure ({p} : Set (P).left)) :=
      TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp hdimZ
    have hcl : closure ({p} : Set (P).left) = {p} := by
      apply Set.Subset.antisymm _ subset_closure
      intro y hy
      have h := Subsingleton.elim (⟨y, hy⟩ : ↥(closure ({p} : Set (P).left)))
        ⟨p, subset_closure rfl⟩
      exact Set.mem_singleton_iff.mpr (congrArg Subtype.val h)
    have hpclosed : IsClosed ({p} : Set (P).left) := by
      rw [← hcl]
      exact isClosed_closure
    have hconst : ∀ x : (P).left, g.left x = p := by
      intro x
      have hspec : Specializes p (g.left x) :=
        (genericPoint_specializes x).map g.left.continuous
      have hmem : g.left x ∈ closure ({p} : Set (P).left) :=
        specializes_iff_mem_closure.mp hspec
      rw [hcl] at hmem
      exact Set.mem_singleton_iff.mp hmem
    -- a closed point different from p, and a complex point over it
    obtain ⟨q, hqclosed, hqne⟩ :
        ∃ q : (P).left, IsClosed ({q} : Set (P).left) ∧ q ≠ p := by
      haveI : JacobsonSpace (P).left := LocallyOfFiniteType.jacobsonSpace (P).hom
      have hdense : Dense (closedPoints (P).left) :=
        dense_iff_closure_eq.mpr closure_closedPoints
      have hopen : IsOpen ({p}ᶜ : Set (P).left) := hpclosed.isOpen_compl
      have hne : ({p}ᶜ : Set (P).left).Nonempty :=
        ⟨η, by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact Ne.symm hp⟩
      obtain ⟨q, hq1, hq2⟩ := hdense.inter_open_nonempty _ hopen hne
      exact ⟨q, hq2, by simpa using hq1⟩
    let y : ComplexPoint P := Over.homMk (pointOfClosedPoint (P).hom q hqclosed)
      (pointOfClosedPoint_comp (P).hom q hqclosed)
    have hyunder : y.underlying = q := pointOfClosedPoint_apply (P).hom q hqclosed _
    have hhom0 : AlgebraicTopology.Singular.homologyMap ℤ 2
          (AlgebraicGeometry.complexAnalytification.map g)
          (Classical.choose (ExistsUnique.exists
            (analytic_manifold_orientation_fundamental_class 1 P).2.2.2)) = 0 := by
      have hcard : Nat.card {x : ComplexPoint P // Point.map g x = y} = 0 := by
        rw [Nat.card_eq_zero]
        left
        refine ⟨fun x => ?_⟩
        have h1 : (Point.map g x.val).underlying = p := by
          rw [Point.underlying_map]
          exact hconst _
        have h2 : (Point.map g x.val).underlying = y.underlying := by
          rw [x.property]
        rw [hyunder] at h2
        exact hqne (h1.symm.trans h2).symm
      have hreg : ∀ x : ComplexPoint P, Point.map g x = y →
          Function.Bijective (mfderiv 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ)
            (Point.map g : ComplexPoint P → ComplexPoint P) x) := by
        intro x hx
        exfalso
        have h1 : (Point.map g x).underlying = p := by
          rw [Point.underlying_map]
          exact hconst _
        have h2 : (Point.map g x).underlying = y.underlying := by rw [hx]
        rw [hyunder] at h2
        exact hqne (h1.symm.trans h2).symm
      have hh := holomorphic_regular_fiber_pushforward 1 P P g y 0 hcard hreg
      have hh' : AlgebraicTopology.Singular.homologyMap ℤ (2 * 1)
            (AlgebraicGeometry.complexAnalytification.map g)
            (Classical.choose (ExistsUnique.exists
              (analytic_manifold_orientation_fundamental_class 1 P).2.2.2)) = 0 := by
        convert hh using 1
        simp
        exact Iff.rfl
      exact hh'
    have hdeg0 : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj
          projectiveLineO1) = 0 :=
      eulerDegree_pullback_eq_zero_of_constant (P).hom (P).hom g.left (Over.w g) p hpclosed hconst
        projectiveLineO1
    rw [hhom0, hdeg0, zero_smul]

/-- The same formula in the `integralHomologyMap` form, with the transported integral
fundamental class. -/
theorem projectiveLine_integralHomologyMap_fundamentalClass_eq_eulerDegree_smul
    (g : P ⟶ P) :
    letI : SmoothOfRelativeDimension 1 (P).hom :=
      projective_space_smooth_relative_dimension 1
    letI : IsProjective (P).hom :=
      ⟨⟨{ ambientDimension := 1
          immersion := 𝟙 (P).left
          immersion_toBase := Category.id_comp _ }⟩⟩
    letI : ConnectedSpace (P).left := projective_line_connected
    IntegralKronecker.integralHomologyMap 2
        (AlgebraicGeometry.complexAnalytification.map g)
        ((IntegralKronecker.homologyComparison (AlgebraicGeometry.complexAnalytification.obj P) 2).symm
          (Classical.choose (integral_complex_fundamental_class 1 P))) =
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj projectiveLineO1) •
        (((IntegralKronecker.homologyComparison (AlgebraicGeometry.complexAnalytification.obj P) 2).symm
          (Classical.choose (integral_complex_fundamental_class 1 P))) :
          AlgebraicTopology.Singular.IntegralSingularHomology 2
            ↥(AlgebraicGeometry.complexAnalytification.obj P)) := by
  classical
  letI : SmoothOfRelativeDimension 1 (P).hom :=
    projective_space_smooth_relative_dimension 1
  letI : IsProjective (P).hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 (P).left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace (P).left := projective_line_connected
  haveI : AlgebraicGeometry.IsIntegral (P).left :=
    HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  have hclass : Classical.choose (integral_complex_fundamental_class 1 P) =
      Classical.choose (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class 1 P).2.2.2) := by
    apply (integral_complex_fundamental_class 1 P).unique
    · exact (Classical.choose_spec (integral_complex_fundamental_class 1 P)).1
    · intro x φ hφ hx
      exact Classical.choose_spec (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class 1 P).2.2.2) x φ hφ hx
  apply EquivLike.injective (IntegralKronecker.homologyComparison (AlgebraicGeometry.complexAnalytification.obj P) 2)
  rw [IntegralKronecker.homologyComparison_naturality, map_zsmul,
    AddEquiv.apply_symm_apply]
  convert projectiveLine_homologyMap_fundamentalClass_eq_eulerDegree_smul g using 2
  all_goals exact hclass

/-- Pushing the sum of the component sphere classes along a map to the projective line
gives the sum of the Euler degrees of the pulled-back `O(1)` on the components, times
the fundamental class. -/
theorem projectiveLine_sum_integralHomologyMap_eq_sum_eulerDegree_smul
    {C' : Over B} {ι : Type} [Fintype ι] (s : ι → (P ⟶ C')) (h : C' ⟶ P) :
    letI : SmoothOfRelativeDimension 1 (P).hom :=
      projective_space_smooth_relative_dimension 1
    letI : IsProjective (P).hom :=
      ⟨⟨{ ambientDimension := 1
          immersion := 𝟙 (P).left
          immersion_toBase := Category.id_comp _ }⟩⟩
    letI : ConnectedSpace (P).left := projective_line_connected
    IntegralKronecker.integralHomologyMap 2
        (AlgebraicGeometry.complexAnalytification.map h)
        (∑ v, IntegralKronecker.integralHomologyMap 2
          (AlgebraicGeometry.complexAnalytification.map (s v))
          ((IntegralKronecker.homologyComparison (AlgebraicGeometry.complexAnalytification.obj P) 2).symm
            (Classical.choose (integral_complex_fundamental_class 1 P)))) =
      (∑ v, TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ((s v).left ≫ h.left)).obj
            projectiveLineO1)) •
        (((IntegralKronecker.homologyComparison (AlgebraicGeometry.complexAnalytification.obj P) 2).symm
          (Classical.choose (integral_complex_fundamental_class 1 P))) :
          AlgebraicTopology.Singular.IntegralSingularHomology 2
            ↥(AlgebraicGeometry.complexAnalytification.obj P)) := by
  classical
  letI : SmoothOfRelativeDimension 1 (P).hom :=
    projective_space_smooth_relative_dimension 1
  letI : IsProjective (P).hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 (P).left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace (P).left := projective_line_connected
  have hcomp : ∀ {X Y Z : TopCat} (a : X ⟶ Y) (b : Y ⟶ Z)
      (c : AlgebraicTopology.Singular.IntegralSingularHomology 2 X),
      IntegralKronecker.integralHomologyMap 2 b
          (IntegralKronecker.integralHomologyMap 2 a c) =
        IntegralKronecker.integralHomologyMap 2 (a ≫ b) c := by
    intro X Y Z a b c
    simp [IntegralKronecker.integralHomologyMap_def, Functor.map_comp]
  have step : ∀ v, IntegralKronecker.integralHomologyMap 2
        (AlgebraicGeometry.complexAnalytification.map h)
        (IntegralKronecker.integralHomologyMap 2
          (AlgebraicGeometry.complexAnalytification.map (s v))
          ((IntegralKronecker.homologyComparison (AlgebraicGeometry.complexAnalytification.obj P) 2).symm
            (Classical.choose (integral_complex_fundamental_class 1 P)))) =
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            ((s v).left ≫ h.left)).obj projectiveLineO1)) •
        ((IntegralKronecker.homologyComparison (AlgebraicGeometry.complexAnalytification.obj P) 2).symm
          (Classical.choose (integral_complex_fundamental_class 1 P))) := by
    intro v
    have hc := projectiveLine_integralHomologyMap_fundamentalClass_eq_eulerDegree_smul
      (s v ≫ h)
    rw [Functor.map_comp] at hc
    rw [← hcomp] at hc
    simpa [Over.comp_left] using hc
  rw [map_sum]
  have hsum : ∀ t : Finset ι,
      (∑ v ∈ t, TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            ((s v).left ≫ h.left)).obj projectiveLineO1)) •
        ((IntegralKronecker.homologyComparison (AlgebraicGeometry.complexAnalytification.obj P) 2).symm
          (Classical.choose (integral_complex_fundamental_class 1 P))) =
      ∑ v ∈ t, (TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            ((s v).left ≫ h.left)).obj projectiveLineO1)) •
        ((IntegralKronecker.homologyComparison (AlgebraicGeometry.complexAnalytification.obj P) 2).symm
          (Classical.choose (integral_complex_fundamental_class 1 P))) := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_zsmul, ih]
  exact (Finset.sum_congr rfl fun v _ => step v).trans (hsum Finset.univ).symm



end HodgeAtoms

