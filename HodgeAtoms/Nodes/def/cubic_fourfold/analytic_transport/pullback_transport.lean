module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additiveChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.de_rham_hodge_pullback
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.complex_chern_pullback
import TauCeti.AlgebraicTopology.Cohomology.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

public section

open AlgebraicGeometry CategoryTheory

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Pullback in degree zero sends the unit class on the target space to the unit
class on the source space, for every coefficient field. Recovered from
grok-1215-8n1i (dfac96e6bcb), credit also opencode-1215-uh37. -/
theorem analyticTransport_unitPullback : ∀ {A B : TopCat.{0}} (fA : A ⟶ B) (K : Type) [Field K],
      (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) fA 0).hom
        (GradedMonoid.GOne.one
          (A := fun n => B.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)) =
      GradedMonoid.GOne.one
        (A := fun n => A.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) := by
    intro A B fA K _
    let φc := TopCat.singularCochainComplexMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) fA
    have hπ := congrArg (fun h => h.hom (B.constSingularCocycle K (𝟙 (ModuleCat.of K K))))
      (HomologicalComplex.homologyπ_naturality φc 0)
    refine hπ.trans ?_
    change (A.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
        ((HomologicalComplex.cyclesMap φc 0).hom
          (B.constSingularCocycle K (𝟙 (ModuleCat.of K K)))) =
      (A.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
        (A.constSingularCocycle K (𝟙 (ModuleCat.of K K)))
    congr 1
    apply (ModuleCat.mono_iff_injective
      ((A.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles 0)).1
      inferInstance
    have hi := congrArg (fun h => h.hom (B.constSingularCocycle K (𝟙 (ModuleCat.of K K))))
      (HomologicalComplex.cyclesMap_i φc 0)
    refine hi.trans ?_
    change (φc.f 0).hom ((B.singularCochainComplex (ModuleCat.of K K) K
        (ModuleCat.of K K)).iCycles 0 (B.constSingularCocycle K (𝟙 (ModuleCat.of K K)))) = _
    rw [TopCat.iCycles_constSingularCocycle, TopCat.iCycles_constSingularCocycle]
    change (SSet.chainComplexMap (TopCat.toSSet.map fA) (ModuleCat.of K K)).f 0 ≫
      (TopCat.toSSet.obj B).constCochain (𝟙 (ModuleCat.of K K)) = _
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [SSet.ι_chainComplexMap_f_assoc, SSet.ιChainComplex_constCochain,
      SSet.ιChainComplex_constCochain]

/-- For an isomorphism of smooth separated quasi-compact complex schemes of relative
dimension four, pullback on complex singular cohomology identifies the de Rham
Hodge pieces of source and target in every bidegree. Recovered from
grok-1215-8n1i (dfac96e6bcb), credit also opencode-1215-uh37. -/
theorem analyticTransport_hodgePiecesInv : ∀ {Y Z : Over (Spec (CommRingCat.of ℂ))} (f : Y ⟶ Z) [IsIso f]
      [SmoothOfRelativeDimension 4 Y.hom] [SmoothOfRelativeDimension 4 Z.hom]
      [T2Space (ComplexPoint Y)] [T2Space (ComplexPoint Z)]
      [SigmaCompactSpace (ComplexPoint Y)] [SigmaCompactSpace (ComplexPoint Z)]
      [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint Y)]
      [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint Z)]
      [IsSeparated Y.hom] [IsSeparated Z.hom] [QuasiCompact Y.hom] [QuasiCompact Z.hom]
      (p q : ℕ), Submodule.map
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap f)) (p + q)).hom)
      ((deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Z)).2 p q) =
      (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Y)).2 p q := by
    intro Y Z f _ _ _ _ _ _ _ _ _ _ _ _ _ p q
    apply le_antisymm
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
      exact holomorphic_pullback_mem_deRhamHodge Y Z 4 4 f p q z hz
    · intro w hw
      refine ⟨(TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap (asIso f).inv)) (p + q)).hom w,
        holomorphic_pullback_mem_deRhamHodge Z Y 4 4 (asIso f).inv p q w hw, ?_⟩
      have htopid : TopCat.ofHom (Point.continuousMap f) ≫
          TopCat.ofHom (Point.continuousMap (asIso f).inv) = 𝟙 _ := by
        apply TopCat.hom_ext
        apply ContinuousMap.ext
        intro x
        apply Over.OverMorphism.ext
        show (x.left ≫ f.left) ≫ (asIso f).inv.left = x.left
        exact (Category.assoc _ _ _).trans
          ((congrArg (x.left ≫ ·) (congrArg Over.Hom.left (Iso.hom_inv_id (asIso f)))).trans
            (Category.comp_id _))
      have hcomp := congrArg (fun φr => φr.hom w)
        (TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap f)) (TopCat.ofHom (Point.continuousMap (asIso f).inv)) (p + q))
      rw [htopid, TopCat.singularCohomologyMap_id] at hcomp
      exact hcomp.symm

/-- Pullback on rational singular cohomology along a morphism of smooth
finite-type quasi-compact complex schemes sends the rational first Chern class
of an invertible sheaf to the rational first Chern class of its pullback.
Recovered from grok-1215-8n1i (dfac96e6bcb), credit also opencode-1215-uh37;
the integral pullback step uses the landed pullback providers on main. -/
theorem analyticTransport_rationalChernPullback : ∀ {Y Z : Over (Spec (CommRingCat.of ℂ))} {e d : ℕ}
      (f : Y ⟶ Z) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.left)
      [Smooth Y.hom] [Smooth Z.hom] [SmoothOfRelativeDimension e Y.hom]
      [SmoothOfRelativeDimension d Z.hom] [LocallyOfFiniteType Y.hom]
      [LocallyOfFiniteType Z.hom] [QuasiCompact Y.hom] [QuasiCompact Z.hom]
      [T2Space (ComplexPoint Y)] [T2Space (ComplexPoint Z)]
      [SecondCountableTopology (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Z)]
      (hY : Scheme.IsSeparated Y.left) (hZ : Scheme.IsSeparated Z.left),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom (Point.continuousMap f)) 2).hom
        (rationalAlgebraicLineBundleFirstChernClass Z hZ L) =
      rationalAlgebraicLineBundleFirstChernClass Y hY
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L) := by
    intro Y Z e d f L _ _ _ _ _ _ _ _ _ _ _ _ hY hZ
    have hRZ := rationalFirstChern_eq_of_constantDimension Z d hZ L
    have hRY := rationalFirstChern_eq_of_constantDimension Y e hY
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)
    have step1 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom (Point.continuousMap f)) 2).hom
          (rationalAlgebraicLineBundleFirstChernClass Z hZ L) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom (Point.continuousMap f)) 2).hom
          ((integralCoefficientMap (TopCat.of (ComplexPoint Z)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Z)) 2).hom
              (algebraicLineBundleFirstChernClass Z d L))) :=
      congrArg _ hRZ
    have step2 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom (Point.continuousMap f)) 2).hom
          ((integralCoefficientMap (TopCat.of (ComplexPoint Z)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Z)) 2).hom
              (algebraicLineBundleFirstChernClass Z d L))) =
        (integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
            (AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap f))
              (algebraicLineBundleFirstChernClass Z d L))) :=
      (integralCoefficientMap_cochainModelComparison_natural 2
        (TopCat.ofHom (Point.continuousMap f))
        (algebraicLineBundleFirstChernClass Z d L)).symm
    have step3 : (integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
            (AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap f))
              (algebraicLineBundleFirstChernClass Z d L))) =
        (integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
            (algebraicLineBundleFirstChernClass Y e
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L))) := by
      rw [algebraicLineBundleFirstChernClass_pullback Y Z e d f L]
    exact step1.trans (step2.trans (step3.trans hRY.symm))

end HodgeAtoms
