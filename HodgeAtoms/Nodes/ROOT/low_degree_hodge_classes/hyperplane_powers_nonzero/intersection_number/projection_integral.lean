module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projection_integral.restricted_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.singular_cap_product.aw_evaluation.class_identity
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import Mathlib.Data.Finsupp.Interval

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff MonoidalCategory

-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules, as in
-- `integralCoefficientMap`.
attribute [local instance 2000] ModuleCat.Algebra.instLinear
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- Let `X = V(F)` be a smooth cubic fourfold in `P⁵`, with inclusion `i`. Let `h` be the rational
first Chern class of `O(1)` on `P⁵(ℂ)` and `P` the rational first Chern class of `O(1)|_X` on
`X(ℂ)`. Then `P = i^* h`; the pullback `i^*` preserves the unit and all cup products, so
`P ∪ P ∪ P ∪ P = i^*(h ∪ h ∪ h ∪ h)`. Let `cX`, `cP` be the integral fundamental classes of the
complex orientations (selected by their local classes in every holomorphic chart), read in
rational homology, and let `η ∈ H²(P⁵(ℂ); ℚ)` be a class with `η ∩ [P⁵] = i_*[X]`. Then
`⟨i^* α, [X]⟩ = ⟨η ∪ α, [P⁵]⟩` for every `α ∈ H⁸(P⁵(ℂ); ℚ)`, and in particular
`⟨P ∪ P ∪ P ∪ P, [X]⟩ = ⟨η ∪ (h ∪ h ∪ h ∪ h), [P⁵]⟩`. Cup, cap, pullback and Kronecker pairing
are Tau Ceti's singular ones with rational coefficients. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projection_integral"]
theorem projectionIntegral
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    let X : Over (Spec ↧ℂ) := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let projectiveComparison := cubicAmbientProjectiveSpaceComparison
    let e : Proj A ≅ P5.left := Classical.choose projectiveComparison
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A)
        (Proj.twistingSheaf A 1) := projectiveSpaceTwistInvertible 1
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5.left :=
      ⟨(Scheme.Modules.pullback e.inv).obj (Proj.twistingSheaf A 1), by infer_instance⟩
    let L5 := generalAnalyticLineBundle P5 O1
    let iScheme : X.left ⟶ P5.left := cubicHypersurfaceInclusion F hF hhom ≫ e.hom
    let iOver : X ⟶ P5 := Over.homMk iScheme
      (cubicHypersurfaceStructureMapFactorization F hF hhom e
        (Classical.choose_spec projectiveComparison))
    let i : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint P5) :=
      TopCat.ofHom (Point.continuousMap iOver)
    let O1X : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left :=
      ⟨restrictedSerreBundle F hF hhom hsmooth, by
        change TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.left
          ((Scheme.Modules.pullback (cubicHypersurfaceInclusion F hF hhom)).obj
            (Proj.twistingSheaf A 1))
        infer_instance⟩
    let LX := generalAnalyticLineBundle X O1X
    letI : SmoothOfRelativeDimension 5 P5.hom := projective_space_smooth_relative_dimension 5
    letI : SmoothOfRelativeDimension 4 X.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    letI : IsProjective X.hom := cubicHypersurface_isProjective F hF hhom hsmooth
    letI : T2Space (ComplexPoint P5) := inferInstance
    letI : T2Space (ComplexPoint X) := inferInstance
    letI : SecondCountableTopology (ComplexPoint P5) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P5)
    letI : SecondCountableTopology (ComplexPoint X) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint X)
    letI : L5.IsContMDiff 𝓘(ℂ, Fin 5 → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic P5 O1).1 5
    letI : LX.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic X O1X).1 4
    let T5 : TopCat := TopCat.of (ComplexPoint P5)
    let TX : TopCat := TopCat.of (ComplexPoint X)
    let h : T5.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      (integralCoefficientMap T5 2).hom
        ((cochainModelComparison ℤ T5 2).hom
          (integralFirstChernClass 5 (ComplexPoint P5) L5.Fiber))
    let P : TX.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      (integralCoefficientMap TX 2).hom
        ((cochainModelComparison ℤ TX 2).hom
          (integralFirstChernClass 4 (ComplexPoint X) LX.Fiber))
    let pull : ∀ n : ℕ, T5.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n →
        TX.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n := fun n a =>
      TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) i n a
    let cup5 : ∀ p q n : ℕ, p + q = n →
        T5.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p →
        T5.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q →
        T5.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n := fun p q n hn a b =>
      T5.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom p q n hn a b
    let cupX : ∀ p q n : ℕ, p + q = n →
        TX.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p →
        TX.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q →
        TX.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n := fun p q n hn a b =>
      TX.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom p q n hn a b
    let one5 := (T5.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).homologyπ 0
      (T5.constSingularCocycle ℚ (𝟙 _))
    let oneX := (TX.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).homologyπ 0
      (TX.constSingularCocycle ℚ (𝟙 _))
    let h4 := cup5 6 2 8 rfl (cup5 4 2 6 rfl (cup5 2 2 4 rfl h h) h) h
    let P4 := cupX 6 2 8 rfl (cupX 4 2 6 rfl (cupX 2 2 4 rfl P P) P) P
    let toQ : ∀ (T : TopCat.{0}) (n : ℕ), Homology ℤ T n →+ Homology ℚ T n := fun T n =>
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T n
    P = pull 2 h ∧
    pull 0 one5 = oneX ∧
    (∀ (p q : ℕ) (a : T5.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
        (b : T5.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      pull (p + q) (cup5 p q (p + q) rfl a b) = cupX p q (p + q) rfl (pull p a) (pull q b)) ∧
    P4 = pull 8 h4 ∧
    ∀ cP : Homology ℤ T5 (2 * 5),
      (∀ (x : ComplexPoint P5) (φ : OpenPartialHomeomorph (ComplexPoint P5) (Fin 5 → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω (ComplexPoint P5) → ∀ hx : x ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 5)).hom cP =
            chartLocalClass 5 φ x hx) →
    ∀ cX : Homology ℤ TX (2 * 4),
      (∀ (x : ComplexPoint X) (φ : OpenPartialHomeomorph (ComplexPoint X) (Fin 4 → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint X) → ∀ hx : x ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 4)).hom cX =
            chartLocalClass 4 φ x hx) →
    ∀ η : T5.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2,
      (T5.singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          2 8 10 rfl η).hom (toQ T5 (2 * 5) cP) =
        homologyMap ℚ 8 i (toQ TX (2 * 4) cX) →
      (∀ α : T5.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 8,
        (TX.singularKronecker ℚ 8 (pull 8 α)).hom (toQ TX (2 * 4) cX) =
          (T5.singularKronecker ℚ 10 (cup5 2 8 10 rfl η α)).hom (toQ T5 (2 * 5) cP)) ∧
      (TX.singularKronecker ℚ 8 P4).hom (toQ TX (2 * 4) cX) =
        (T5.singularKronecker ℚ 10 (cup5 2 8 10 rfl η h4)).hom (toQ T5 (2 * 5) cP) := by
  intro A P5 X projectiveComparison e O1 L5 iScheme iOver i O1X LX T5 TX h P pull cup5 cupX
    one5 oneX h4 P4 toQ
  have hP : P = pull 2 h := restrictedChernClass_pullback F hF hhom hsmooth
  have hone : pull 0 one5 = oneX :=
    TopCat.singularCohomologyMap_homologyπ_constSingularCocycle
      (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) i ℚ (𝟙 _)
  have hcup : ∀ (p q : ℕ)
      (a : T5.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (b : T5.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      pull (p + q) (cup5 p q (p + q) rfl a b) =
        cupX p q (p + q) rfl (pull p a) (pull q b) := fun p q a b =>
    (TopCat.singularCup_naturality
      (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ) (T := ModuleCat.of ℚ ℚ)
      (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ) (P := ModuleCat.of ℚ ℚ)
      i ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom p q (p + q) rfl a b).symm
  have hP4 : P4 = pull 8 h4 := by
    dsimp only [P4, h4]
    rw [hP, ← hcup 2 2 h h, ← hcup 4 2 _ h, ← hcup 6 2 _ h]
  refine ⟨hP, hone, hcup, hP4, ?_⟩
  intro cP _hcP cX _hcX η hη
  have hα : ∀ α : T5.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 8,
      (TX.singularKronecker ℚ 8 (pull 8 α)).hom (toQ TX (2 * 4) cX) =
        (T5.singularKronecker ℚ 10 (cup5 2 8 10 rfl η α)).hom (toQ T5 (2 * 5) cP) := by
    intro α
    have hnat : (TX.singularKronecker ℚ 8 (pull 8 α)).hom (toQ TX (2 * 4) cX) =
        (T5.singularKronecker ℚ 8 α).hom (homologyMap ℚ 8 i (toQ TX (2 * 4) cX)) := by
      have h := TopCat.singularKronecker_naturality
        (C := ModuleCat ℚ) (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) i ℚ 8 α
      exact congrArg (fun f => f.hom (toQ TX (2 * 4) cX)) h
    rw [hnat, ← hη]
    have hunit : (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom = (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom :=
      MonoidalCategory.unitors_equal
    have hcap := HodgeAtoms.Nodes.singularCapCupClassIdentity T5 ℚ (show 2 + 8 = 10 from rfl) η α
    change (T5.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
        2 8 10 rfl η ≫ T5.singularKronecker ℚ 8 α).hom (toQ T5 (2 * 5) cP) =
      (T5.singularKronecker ℚ 10 (T5.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom 2 8 10 rfl η α)).hom (toQ T5 (2 * 5) cP)
    rw [hunit]
    exact congrArg (fun f => f.hom (toQ T5 (2 * 5) cP)) hcap
  exact ⟨hα, by rw [hP4]; exact hα h4⟩

end HodgeAtoms
