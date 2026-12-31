module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.holomorphic_regular_fiber_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.constant_map_euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dominant_graph_resolution.surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Curves.Morphism
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The pushforward of the complex-oriented fundamental class of a smooth connected
projective curve along a morphism to the projective line is a nonnegative integral
multiple of any complex-oriented fundamental class of the projective line. -/
theorem projectiveCurveMap_homologyMap_eq_natCast_smul
    {C : Over (Spec (CommRingCat.of ℂ))}
    [ConnectedSpace C.left]
    [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom]
    [SmoothOfRelativeDimension 1 (P₁).hom]
    [IsProjective (P₁).hom]
    [ConnectedSpace (P₁).left]
    (g : C ⟶ P₁)
    (c : Homology ℤ (TopCat.of (ComplexPoint C)) 2)
    (hc : ∀ (x : ComplexPoint C) (φ : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) →
      ∀ hx : x ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
          chartLocalClass 1 φ x hx)
    (fundP : Homology ℤ (TopCat.of (ComplexPoint P₁)) 2)
    (hfundP : ∀ (x : ComplexPoint P₁)
      (φ : OpenPartialHomeomorph (ComplexPoint P₁) (Fin 1 → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint P₁) →
      ∀ hx : x ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom fundP =
          chartLocalClass 1 φ x hx) :
    ∃ m : ℕ, homologyMap ℤ 2 (complexAnalytification.map g) c = (m : ℤ) • fundP := by
  classical
  letI : SmoothOfRelativeDimension 1 (P₁).hom := projective_space_smooth_relative_dimension 1
  letI : IsProjective (P₁).hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 (P₁).left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace (P₁).left := projective_line_connected
  haveI : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom
  haveI : IsIntegral C.left :=
    Stacks.AlgebraicGeometry.isIntegral_of_smooth_of_connectedSpace C.hom
  haveI : IsIntegral (P₁).left :=
    HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  have hcC : c = Classical.choose (ExistsUnique.exists
      (analytic_manifold_orientation_fundamental_class 1 C).2.2.2) :=
    (integral_complex_fundamental_class 1 C).unique hc
      (Classical.choose_spec (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class 1 C).2.2.2))
  have hfund : fundP = Classical.choose (ExistsUnique.exists
      (analytic_manifold_orientation_fundamental_class 1 P₁).2.2.2) :=
    (integral_complex_fundamental_class 1 P₁).unique hfundP
      (Classical.choose_spec (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class 1 P₁).2.2.2))
  by_cases hdom : IsDominant g.left
  · haveI := hdom
    haveI : IsProper g.left := by
      have : IsProper (g.left ≫ (P₁).hom) := by
        rw [g.w]
        infer_instance
      exact IsProper.of_comp g.left (P₁).hom
    have hsurj : Function.Surjective (Point.continuousMap g) :=
      dominantProperSurjectivePoints C P₁ g
    obtain ⟨hdom', e, hfin, hhom, -⟩ :=
      generic_degree_fundamental_class 1 C P₁ g hsurj
    haveI := hdom'
    letI : C.left.Over S := ⟨C.hom⟩
    haveI : IsProper (C.left ↘ S) := inferInstanceAs (IsProper C.hom)
    haveI : SmoothOfRelativeDimension 1 (C.left ↘ S) :=
      inferInstanceAs (SmoothOfRelativeDimension 1 C.hom)
    haveI : C.left.IsCurveOver ℂ := Scheme.IsCurveOver.of_smooth ℂ C.left
    letI : (P₁).left.Over S := ⟨(P₁).hom⟩
    haveI : (P₁).left.IsCurveOver ℂ := projectiveLine_isCurveOver
    have hd : InvertibleSheaf.eulerDegree ℂ
        ((InvertibleSheaf.pullback g.left).obj projectiveLineO1) = (e : ℤ) := by
      haveI : g.left.IsOver (Spec (CommRingCat.of ℂ)) := ⟨by exact g.w⟩
      haveI : IsFinite g.left :=
        Scheme.Hom.isFinite_of_isDominant_of_isCurveOver (k := ℂ) g.left
      haveI : IsProjective ((P₁).left ↘ Spec (CommRingCat.of ℂ)) :=
        ⟨⟨{ ambientDimension := 1
            immersion := 𝟙 (P₁).left
            immersion_toBase := Category.id_comp _ }⟩⟩
      haveI : IsProper ((P₁).left ↘ Spec (CommRingCat.of ℂ)) := inferInstance
      haveI : RelativeDimensionLE 1 ((P₁).left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (RelativeDimensionLE 1 (P₁).hom)
      haveI : FiniteDimensional ℂ (Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial C.left).obj 0) :=
        finiteDimensional_cohomology_of_isProper ℂ C.left _ 0
      haveI : FiniteDimensional ℂ (Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial C.left).obj 1) :=
        finiteDimensional_cohomology_of_isProper ℂ C.left _ 1
      letI : (P₁).left.Over S := ⟨(P₁).hom⟩
      haveI : FiniteDimensional ℂ (Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial (P₁).left).obj 0) :=
        finiteDimensional_cohomology_of_isProper ℂ (P₁).left _ 0
      haveI : FiniteDimensional ℂ (Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial (P₁).left).obj 1) :=
        finiteDimensional_cohomology_of_isProper ℂ (P₁).left _ 1
      have h := LineBundleClass.eulerDegree_pullback_of_isDominant
        ℂ g.left (LineBundleClass.mk projectiveLineO1)
      simp only [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk,
        projectiveLineO1_eulerDegree, mul_one] at h
      rw [h]
      have hfinrank : Module.finrank ↥(g.left.functionFieldMap.hom.fieldRange)
          ↥C.left.functionField = e := by
        letI : Algebra (P₁).left.functionField C.left.functionField :=
          (g.left.functionFieldAlgHom ℂ).toRingHom.toAlgebra
        have hhom_eq : (g.left.functionFieldAlgHom ℂ).toRingHom =
            g.left.functionFieldMap.hom :=
          RingHom.ext fun a =>
            Scheme.Hom.functionFieldAlgHom_apply ℂ g.left a
        have hfr0 := AlgHom.finrank_fieldRange (g.left.functionFieldAlgHom ℂ) (fun z => rfl)
        have hfr : Module.finrank ↥(g.left.functionFieldMap.hom.fieldRange)
            ↥C.left.functionField =
            @Module.finrank (P₁).left.functionField C.left.functionField _ _
              (@Algebra.toModule _ _ _ _
                (g.left.functionFieldAlgHom ℂ).toRingHom.toAlgebra) := by
          rw [← hhom_eq]
          exact hfr0
        unfold finiteFunctionFieldExtensionAlongMorphism at hfin
        split at hfin
        · have hfinrank' : @Module.finrank (P₁).left.functionField C.left.functionField _ _
              (@Algebra.toModule _ _ _ _
                (g.left.functionFieldAlgHom ℂ).toRingHom.toAlgebra) = e :=
            Option.some.inj hfin
          rw [hfr, hfinrank']
        · simp at hfin
      rw [hfinrank]
    refine ⟨e, ?_⟩
    rw [hcC, hfund]
    exact_mod_cast hhom
  · haveI : (P₁).left.IsCurveOver ℂ := projectiveLine_isCurveOver
    have hdimY : topologicalKrullDim (P₁).left = 1 :=
      Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ
    set η := genericPoint C.left with hηdef
    set p := g.left η with hpdef
    have hp : p ≠ genericPoint (P₁).left := by
      intro h
      exact hdom (isDominant_iff_genericPoint_eq.mpr h)
    have hclosure : closure ({p} : Set (P₁).left) ≠ Set.univ := by
      intro h
      have h1 : Specializes p (genericPoint (P₁).left) :=
        specializes_iff_mem_closure.mpr (by rw [h]; exact Set.mem_univ _)
      have h2 : Specializes (genericPoint (P₁).left) p := genericPoint_specializes p
      exact hp (Specializes.antisymm h1 h2).eq
    haveI : IrreducibleSpace ↥(closure ({p} : Set (P₁).left)) :=
      Subtype.irreducibleSpace (isIrreducible_singleton.closure)
    have hdimZ : topologicalKrullDim ↥(closure ({p} : Set (P₁).left)) = 0 := by
      have hle := isClosed_closure.topologicalKrullDim_add_one_le hclosure
      rw [hdimY] at hle
      have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim ↥(closure ({p} : Set (P₁).left)) :=
        (WithBot.coe_le_coe.mpr zero_le).trans
          (TauCeti.coheight_le_topologicalKrullDim ⟨p, subset_closure rfl⟩)
      have hnetop : topologicalKrullDim ↥(closure ({p} : Set (P₁).left)) ≠ ⊤ := by
        intro ht
        rw [ht] at hle
        exact (by decide : ¬ ((⊤ : WithBot ℕ∞) + 1 ≤ 1)) hle
      have hlt := isClosed_closure.topologicalKrullDim_lt hclosure hnetop
      rw [hdimY] at hlt
      exact le_antisymm (ENat.WithBot.lt_add_one_iff.mp (by simpa using hlt)) h0
    have hsub : Subsingleton ↥(closure ({p} : Set (P₁).left)) :=
      TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp hdimZ
    have hcl : closure ({p} : Set (P₁).left) = {p} := by
      apply Set.Subset.antisymm _ subset_closure
      intro y hy
      have h := Subsingleton.elim (⟨y, hy⟩ : ↥(closure ({p} : Set (P₁).left)))
        ⟨p, subset_closure rfl⟩
      exact Set.mem_singleton_iff.mpr (congrArg Subtype.val h)
    have hpclosed : IsClosed ({p} : Set (P₁).left) := by
      rw [← hcl]
      exact isClosed_closure
    have hconst : ∀ x : C.left, g.left x = p := by
      intro x
      have hspec : Specializes p (g.left x) :=
        (genericPoint_specializes x).map g.left.continuous
      have hmem : g.left x ∈ closure ({p} : Set (P₁).left) :=
        specializes_iff_mem_closure.mp hspec
      rw [hcl] at hmem
      exact Set.mem_singleton_iff.mp hmem
    obtain ⟨q, hqclosed, hqne⟩ :
        ∃ q : (P₁).left, IsClosed ({q} : Set (P₁).left) ∧ q ≠ p := by
      haveI : JacobsonSpace (P₁).left := LocallyOfFiniteType.jacobsonSpace (P₁).hom
      have hdense : Dense (closedPoints (P₁).left) :=
        dense_iff_closure_eq.mpr closure_closedPoints
      have hopen : IsOpen ({p}ᶜ : Set (P₁).left) := hpclosed.isOpen_compl
      have hne : ({p}ᶜ : Set (P₁).left).Nonempty :=
        ⟨genericPoint (P₁).left, by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact Ne.symm hp⟩
      obtain ⟨q, hq1, hq2⟩ := hdense.inter_open_nonempty _ hopen hne
      exact ⟨q, hq2, by simpa using hq1⟩
    let y : ComplexPoint P₁ := Over.homMk (pointOfClosedPoint (P₁).hom q hqclosed)
      (pointOfClosedPoint_comp (P₁).hom q hqclosed)
    have hyunder : y.underlying = q := pointOfClosedPoint_apply (P₁).hom q hqclosed _
    have hcard : Nat.card {x : ComplexPoint C // Point.map g x = y} = 0 := by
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
    have hreg : ∀ x : ComplexPoint C, Point.map g x = y →
        Function.Bijective (mfderiv 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ)
          (Point.map g : ComplexPoint C → ComplexPoint P₁) x) := by
      intro x hx
      exfalso
      have h1 : (Point.map g x).underlying = p := by
        rw [Point.underlying_map]
        exact hconst _
      have h2 : (Point.map g x).underlying = y.underlying := by rw [hx]
      rw [hyunder] at h2
      exact hqne (h1.symm.trans h2).symm
    have hh := holomorphic_regular_fiber_pushforward 1 C P₁ g y 0 hcard hreg
    refine ⟨0, ?_⟩
    rw [hcC, hfund]
    simp only [zero_smul] at hh
    simp only [Nat.cast_zero, zero_smul]
    exact hh

end HodgeAtoms
