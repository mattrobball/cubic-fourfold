module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child3
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_graded_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_exceptional_divisor_is_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.inactive_finite_product_scalar_extension_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.exceptional_term_pullback_powers
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison.hodge_cohomology_kappa.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.hc_projective_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj.masterExceptionalProj_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle.api
import Hironaka.Scheme.Smooth.ExceptionalDivisor
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.relative_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child5.directSumCopiesIndependent_map
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Hironaka.Scheme.FiniteType

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

/-- The shifted exceptional classes `p^(ℓ+1) ∪ π^* c_Z,m` on `D` are linearly
independent in the total complex cohomology of `D`: these are the projective
bundle classes of exponents `1, …, r - 1` over the independent family `c_Z`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child5.candidateExceptionalProjectiveBundle_independent"]
lemma candidateExceptionalProjectiveBundle_independent
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    [IsGrothendieckProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n) (hI : I ≠ ⊥)
    {ιZ : Type} (degZ : ιZ → ℕ)
    (cZ : (m : ιZ) → (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (degZ m))
    (hZind : LinearIndependent ℂ (fun m =>
      DirectSum.lof ℂ ℕ (fun k =>
        (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) (degZ m) (cZ m)))
    (hT2D : T2Space (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (hSCD : SecondCountableTopology (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))) :
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YD : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
    let πSch : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
      (I.comapIso I.blowUpπ).hom ≫ CategoryTheory.Limits.pullback.snd I.blowUpπ I.subschemeι
    let πOver : YD ⟶ YZ := Over.homMk πSch (by
      dsimp [YZ, YD]
      have hπ : πSch ≫ I.subschemeι =
          I.exceptionalDivisor.subschemeι ≫ I.blowUpπ := by
        simp [πSch, Scheme.IdealSheafData.exceptionalDivisor]
      calc
        πSch ≫ (I.subschemeι ≫ fX) = (πSch ≫ I.subschemeι) ≫ fX := (Category.assoc _ _ _).symm
        _ = (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ) ≫ fX := by rw [hπ]
        _ = I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX := rfl)
    let TZ := TopCat.of (ComplexPoint YZ)
    let TD := TopCat.of (ComplexPoint YD)
    let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
    let p : TD.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      ordinaryExceptionalHyperplaneClass fX n r I hrn hT2D hSCD
    let pPow : (k : ℕ) → TD.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * k) :=
      (singularCohomologyCupPower TD p).1
    let HD : ℕ → Type := fun k =>
      TD.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
    LinearIndependent ℂ (fun a : Fin (r - 1) × ιZ =>
      DirectSum.lof ℂ ℕ HD (2 * a.1.val + degZ a.2 + 2)
        (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
          (2 * (a.1.val + 1)) (degZ a.2) (2 * a.1.val + degZ a.2 + 2) (by omega)
          (pPow (a.1.val + 1))
          (TopCat.singularCohomologyMap πTop (degZ a.2) (cZ a.2)))) := by
  intro YZ YD πSch πOver TZ TD πTop p pPow HD
  classical
  -- HodgeConjecture projectivity of `fX`, from Grothendieck projectivity over `Spec ℂ`.
  let hSpecAlg : AlgebraicGeometry.AlgScheme ℂ :=
    AlgebraicGeometry.AlgScheme.ofHom (𝟙 (Spec (CommRingCat.of ℂ))) inferInstance inferInstance
  haveI : IsProjective hSpecAlg.hom :=
    complexSpecIdentity_isProjective
  haveI hProjX : IsProjective fX :=
    hironakaGrothendieckProjectiveToHC hSpecAlg fX
  -- Codimension from the two relative dimensions.
  have hcodim : topologicalKrullDim X = topologicalKrullDim I.subscheme + r := by
    have h1 := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (f := fX) (n := n)
    have h2 := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (f := I.subschemeι ≫ fX) (n := n - r)
    rw [h1, h2]
    exact_mod_cast (Nat.sub_add_cancel hrn).symm
  -- Identify the goal's `πOver` with `masterExceptionalProj`.
  let πTopM : TD ⟶ TZ :=
    TopCat.ofHom (Point.continuousMap (masterExceptionalProj (Over.mk fX) I))
  have hπOver : πOver = masterExceptionalProj (Over.mk fX) I := by
    ext
    show πSch = (masterExceptionalProj (Over.mk fX) I).left
    exact (masterExceptionalProj_left (Over.mk fX) I).symm
  have hπTop : πTopM = πTop :=
    congrArg (fun g => TopCat.ofHom (Point.continuousMap g)) hπOver.symm
  -- Projectivity of the center and of the divisor over `Spec ℂ`.
  haveI : IsProjective YZ.hom :=
    closedSubscheme_isProjective ℂ fX I.subschemeι
  haveI hGrothD : AlgebraicGeometry.IsGrothendieckProjective YD.hom := by
    haveI : IsProjective (Over.mk fX).hom := hProjX
    haveI hNoethX : AlgebraicGeometry.IsNoetherian X :=
      AlgebraicGeometry.isNoetherian_of_isProjective (Over.mk fX)
    haveI : AlgebraicGeometry.IsLocallyNoetherian X := hNoethX.toIsLocallyNoetherian
    haveI hB : AlgebraicGeometry.IsGrothendieckProjective I.blowUpπ :=
      relative_rees_blowup_isGrothendieckProjective I I.blowUpπ
        (Scheme.IdealSheafData.blowUp.isBlowUp I)
    haveI hI1 : AlgebraicGeometry.IsGrothendieckProjective
        I.exceptionalDivisor.subschemeι :=
      «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective» _ _ _
    haveI hsubB : AlgebraicGeometry.IsGrothendieckProjective
        (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ) :=
      composition_projective _ _ _ _ _
    haveI hBX : AlgebraicGeometry.IsGrothendieckProjective (I.blowUpπ ≫ fX) :=
      composition_projective _ _ _ _ _
    exact composition_projective _ _ _ _ _
  haveI : IsProjective YD.hom :=
    hironakaGrothendieckProjectiveToHC hSpecAlg YD.hom
  haveI hSmoothD : SmoothOfRelativeDimension (n - 1) YD.hom :=
    AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
  haveI hSmoothZ : SmoothOfRelativeDimension (n - r) YZ.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX))
  -- Finite dimensionality of rational homology of `Z(ℂ)` and `D(ℂ)`.
  have hfinZ : ∀ m : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj TZ).homology m) := by
    intro m
    haveI : T2Space (ComplexPoint YZ) :=
      IsProjective.complexPoint_t2Space (X := YZ)
    haveI : CompactSpace (ComplexPoint YZ) :=
      IsProjective.complexPoint_compactSpace (X := YZ)
    haveI hman : IsManifold (modelWithCornersSelf ℝ (Fin (n - r) → ℂ)) ⊤
        (ComplexPoint YZ) := by
      have hmanC : IsManifold (modelWithCornersSelf ℂ (Fin (n - r) → ℂ)) ⊤
          (ComplexPoint YZ) :=
        ComplexPoint.isManifold_omega YZ (n - r)
      exact IsManifold.restrictScalars_of_ne_zero ⊤ (by simp) hmanC
    exact finiteDimensional_singularHomology_of_compactManifold
      (modelWithCornersSelf ℝ (Fin (n - r) → ℂ)) m (ComplexPoint YZ)
  have hfinD : ∀ m : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj TD).homology m) := by
    intro m
    haveI : T2Space (ComplexPoint YD) := hT2D
    haveI : CompactSpace (ComplexPoint YD) :=
      IsProjective.complexPoint_compactSpace (X := YD)
    haveI hman : IsManifold (modelWithCornersSelf ℝ (Fin (n - 1) → ℂ)) ⊤
        (ComplexPoint YD) := by
      have hmanC : IsManifold (modelWithCornersSelf ℂ (Fin (n - 1) → ℂ)) ⊤
          (ComplexPoint YD) :=
        ComplexPoint.isManifold_omega YD (n - 1)
      exact IsManifold.restrictScalars_of_ne_zero ⊤ (by simp) hmanC
    exact finiteDimensional_singularHomology_of_compactManifold
      (modelWithCornersSelf ℝ (Fin (n - 1) → ℂ)) m (ComplexPoint YD)
  -- The rational hyperplane class, built as in `blowup_exceptional_power_basis`.
  let E := I.exceptionalDivisor
  have hInv : E.IsInvertible := Scheme.IdealSheafData.blowUp.isInvertible_comap_π I
  have hCart : E.IsEffectiveCartier := blowupExceptionalDivisor_isEffectiveCartier I
  let OmD := Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf hCart
  let OD := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual OmD
  let Om1 := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
    I.exceptionalDivisor.subschemeι).obj OD
  let O1 := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual Om1
  haveI : T2Space (ComplexPoint YD) := hT2D
  haveI : SecondCountableTopology (ComplexPoint YD) := hSCD
  let pQ0 : Cohomology ℚ TD 2 :=
    (integralToRationalCohomology TD 2)
      (algebraicLineBundleFirstChernClass YD (n - 1) O1)
  have hint : exceptionalHyperplaneIntegralClass fX n r I hrn hT2D hSCD =
      algebraicLineBundleFirstChernClass YD (n - 1) O1 := by
    show algebraicLineBundleFirstChernClass YD (n - 1)
        (cartierDivisorRestrictedBundle I.exceptionalDivisor hCart) =
      algebraicLineBundleFirstChernClass YD (n - 1) O1
    exact congrArg (algebraicLineBundleFirstChernClass YD (n - 1))
      (cartierDivisorRestrictedBundle_def I.exceptionalDivisor hCart)
  -- Coefficient compatibility for integral classes, as in
  -- `exceptionalRationalP_toComplex_eq_kirwanP`.
  have hcoeff : ∀ a : AlgebraicTopology.Singular.Cohomology ℤ TD 2,
      rationalToComplexCohomology TD 2 ((cochainModelComparison ℚ TD 2).hom
        (integralToRationalCohomology TD 2 a)) =
        complexIntegralClass TD 2 a := by
    intro a
    rw [integralToRationalCohomology_apply]
    change rationalToComplexCohomology TD 2
      (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ TD 2).hom
        (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ TD 2).inv
          ((integralCoefficientMap TD 2).hom ((cochainModelComparison ℤ TD 2).hom a)))) =
      complexIntegralClass TD 2 a
    have hcancel := CategoryTheory.Iso.inv_hom_id_apply (cochainModelComparison ℚ TD 2)
      ((integralCoefficientMap TD 2).hom ((cochainModelComparison ℤ TD 2).hom a))
    calc rationalToComplexCohomology TD 2
          (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ TD 2).hom
            (CategoryTheory.ConcreteCategory.hom (cochainModelComparison ℚ TD 2).inv
              ((integralCoefficientMap TD 2).hom ((cochainModelComparison ℤ TD 2).hom a)))) =
        rationalToComplexCohomology TD 2
          ((integralCoefficientMap TD 2).hom ((cochainModelComparison ℤ TD 2).hom a)) :=
        congrArg _ hcancel
      _ = complexIntegralClass TD 2 a := rfl
  have hclass : rationalToComplexCohomology TD 2
      ((cochainModelComparison ℚ TD 2).hom pQ0) = p := by
    show rationalToComplexCohomology TD 2 ((cochainModelComparison ℚ TD 2).hom
        ((integralToRationalCohomology TD 2)
          (algebraicLineBundleFirstChernClass YD (n - 1) O1))) =
      complexIntegralClass TD 2
        (exceptionalHyperplaneIntegralClass fX n r I hrn hT2D hSCD)
    rw [hcoeff, ← hint]
  let pPowQ : ∀ s : ℕ, Cohomology ℚ TD (2 * (s + 1)) :=
    fun s => Nat.rec (motive := fun s => Cohomology ℚ TD (2 * (s + 1))) pQ0
      (fun s prev => rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 prev pQ0) s
  let HZ : ℕ → Type := fun k =>
    TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
  let φ : ∀ k, HZ k →ₗ[ℂ] HD k := fun k =>
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) πTopM k).hom
  let centerDegMap : ∀ ℓ : Fin (r - 1), ∀ k : ℕ,
      HZ k →ₗ[ℂ] HD (k + 2 * (ℓ.val + 1)) :=
    fun ℓ k => ((TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
        ((λ_ (ModuleCat.of ℂ ℂ)).hom) (2 * (ℓ.val + 1)) k (k + 2 * (ℓ.val + 1))
        (by omega) (pPow (ℓ.val + 1))).comp
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) πTopM k).hom)
  have hj_pull_gen : ∀ {S Tt : TopCat.{0}} (f : S ⟶ Tt) (n : ℕ)
      (b : Tt.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      rationalToComplexCohomology S n
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) f n).hom b)
        = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) f n).hom
            (rationalToComplexCohomology Tt n b) := by
    intro S Tt f n b
    have h := ConcreteCategory.congr_hom ((rationalToComplex_pullback_cup_unit f).1 n) b
    simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply] at h
    simp only [rationalToComplexCohomology_apply]
    exact h
  -- Graded assembly.
  let φStar : (⨁ k : ℕ, HZ k) →ₗ[ℂ] (⨁ k : ℕ, HD k) := DirectSum.lmap φ
  let centerMap (ℓ : Fin (r - 1)) : (⨁ k : ℕ, HZ k) →ₗ[ℂ] (⨁ k : ℕ, HD k) :=
    DirectSum.toModule ℂ ℕ (⨁ k : ℕ, HD k) fun k =>
      (DirectSum.lof ℂ ℕ HD (k + 2 * (ℓ.val + 1))).comp (centerDegMap ℓ k)
  let splittingMap :
      ((⨁ k : ℕ, HZ k) × (⨁ _ : Fin (r - 1), ⨁ k : ℕ, HZ k)) →ₗ[ℂ]
        (⨁ k : ℕ, HD k) :=
    φStar.comp (LinearMap.fst ℂ _ _) +
      (DirectSum.toModule ℂ (Fin (r - 1)) (⨁ k : ℕ, HD k) centerMap).comp
        (LinearMap.snd ℂ _ _)
  have hbij : Function.Bijective splittingMap := by
    refine ordinaryBlowupGradedAssembly φ centerDegMap ?_
    intro t
    let uQ : ↥(Cohomology ℚ TZ t) → ↥(Cohomology ℚ TD t) :=
      fun x => cohomologyMap ℚ t πTopM x
    let termQ : ∀ ℓ : Fin (r - 1),
        (if 2 * ℓ.val + 2 ≤ t then ↥(Cohomology ℚ TZ (t - 2 * ℓ.val - 2))
          else PUnit) → ↥(Cohomology ℚ TD t) :=
      fun ℓ w => if h : 2 * ℓ.val + 2 ≤ t then
        Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
          (show 2 * (ℓ.val + 1) + (t - 2 * ℓ.val - 2) = t by omega))
          (rationalCohomologyCupOnHC TD (2 * (ℓ.val + 1)) (t - 2 * ℓ.val - 2)
            (pPowQ ℓ.val)
            (cohomologyMap ℚ (t - 2 * ℓ.val - 2) πTopM (Eq.mp (dite_eq_left h) w)))
      else 0
    let termCfun : ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        HZ (t - 2 * i.val.val - 2) →ₗ[ℂ] HD t :=
      fun i => (LinearEquiv.cast (R := ℂ) (M := HD)
        (show (t - 2 * i.val.val - 2) + 2 * (i.val.val + 1) = t by
          have hi := i.property; omega)).toLinearMap.comp
        (centerDegMap i.val (t - 2 * i.val.val - 2))
    have hinact : ∃ F : (HZ t × ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        HZ (t - 2 * i.val.val - 2)) →ₗ[ℂ] HD t,
        Function.Bijective F ∧ ∀ (a : HZ t)
          (z : ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
            HZ (t - 2 * i.val.val - 2)),
          F (a, z) = φ t a + ∑ i, termCfun i (z i) := by
      refine inactiveFiniteProductScalarExtension_bijective
        (P := fun ℓ : Fin (r - 1) => 2 * ℓ.val + 2 ≤ t)
        (ZQ := fun ℓ => ↥(Cohomology ℚ TZ (t - 2 * ℓ.val - 2)))
        (ZC := fun ℓ => HZ (t - 2 * ℓ.val - 2))
        (hodgeRationalTensorComplexEquiv TZ t hfinZ)
        (fun i => hodgeRationalTensorComplexEquiv TZ (t - 2 * i.val.val - 2) hfinZ)
        (hodgeRationalTensorComplexEquiv TD t hfinD)
        uQ termQ ?_ ?_ (φ t) termCfun ?_ ?_
      · intro ℓ h w
        show (if h' : 2 * ℓ.val + 2 ≤ t then
            Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
              (show 2 * (ℓ.val + 1) + (t - 2 * ℓ.val - 2) = t by omega))
              (rationalCohomologyCupOnHC TD (2 * (ℓ.val + 1)) (t - 2 * ℓ.val - 2)
                (pPowQ ℓ.val)
                (cohomologyMap ℚ (t - 2 * ℓ.val - 2) πTopM (Eq.mp (dite_eq_left h') w)))
          else 0) = 0
        rw [dite_eq_right h]
      · have hQ := blowup_exceptional_power_basis fX n r I hr hrn hcodim hT2D hSCD
        have hQt := hQ t
        dsimp only at hQt
        exact hQt
      · intro x
        simp only [hodgeRationalTensorComplexEquiv_tmul, one_smul]
        show rationalToComplexCohomology TD t
            ((cochainModelComparison ℚ TD t).hom (cohomologyMap ℚ t πTopM x)) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) πTopM t).hom
            (rationalToComplexCohomology TZ t ((cochainModelComparison ℚ TZ t).hom x))
        rw [rationalCochainModelComparison_naturality]
        exact hj_pull_gen πTopM t _
      · intro ℓ h w
        have hle : 2 * ℓ.val + 2 ≤ t := h
        set β := Eq.mp (dite_eq_left h) w with hβdef
        simp only [hodgeRationalTensorComplexEquiv_tmul, one_smul]
        have hterm_eq : termQ ℓ w =
            Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
              (show 2 * (ℓ.val + 1) + (t - 2 * ℓ.val - 2) = t by omega))
              (rationalCohomologyCupOnHC TD (2 * (ℓ.val + 1)) (t - 2 * ℓ.val - 2)
                (pPowQ ℓ.val) (cohomologyMap ℚ (t - 2 * ℓ.val - 2) πTopM β)) := by
          show (if h' : 2 * ℓ.val + 2 ≤ t then
              Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
                (show 2 * (ℓ.val + 1) + (t - 2 * ℓ.val - 2) = t by omega))
                (rationalCohomologyCupOnHC TD (2 * (ℓ.val + 1)) (t - 2 * ℓ.val - 2)
                  (pPowQ ℓ.val)
                  (cohomologyMap ℚ (t - 2 * ℓ.val - 2) πTopM
                    (Eq.mp (dite_eq_left h') w)))
            else 0) = _
          rw [dite_eq_left hle, hβdef]
        rw [hterm_eq]
        have hpull := exceptionalTermPullbackPowers (π := πTopM) pQ0 p hclass
          (ℓ.val + 1) (t - 2 * ℓ.val - 2) (t + 2) (by omega) (by omega) β
        have hcupcast2 : ∀ {i j k₁ k₂ t' : ℕ} (e1 : k₁ = t') (e2 : k₂ = t')
            (h₁ : i + j = k₁) (h₂ : i + j = k₂) (x : HD i) (y : HD j),
            Eq.mp (congrArg HD e1)
                (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
                  ((λ_ (ModuleCat.of ℂ ℂ)).hom) i j k₁ h₁ x y) =
              Eq.mp (congrArg HD e2)
                (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
                  ((λ_ (ModuleCat.of ℂ ℂ)).hom) i j k₂ h₂ x y) := by
          intro i j k₁ k₂ t' e1 e2 h₁ h₂ x y
          subst e1
          subst e2
          rfl
        calc rationalToComplexCohomology TD t
              ((cochainModelComparison ℚ TD t).hom
                (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
                  (show 2 * (ℓ.val + 1) + (t - 2 * ℓ.val - 2) = t by omega))
                  (rationalCohomologyCupOnHC TD (2 * (ℓ.val + 1))
                    (t - 2 * ℓ.val - 2) (pPowQ ℓ.val)
                    (cohomologyMap ℚ (t - 2 * ℓ.val - 2) πTopM β))))
            = Eq.mp (congrArg HD
                (show 2 * (ℓ.val + 1) + (t - 2 * ℓ.val - 2) = t by omega))
                (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
                  ((λ_ (ModuleCat.of ℂ ℂ)).hom)
                  (2 * (ℓ.val + 1)) (t - 2 * ℓ.val - 2)
                  (2 * (ℓ.val + 1) + (t - 2 * ℓ.val - 2)) rfl
                  (pPow (ℓ.val + 1))
                  ((TopCat.singularCohomologyMap πTopM (t - 2 * ℓ.val - 2)).hom
                    (rationalToComplexCohomology TZ (t - 2 * ℓ.val - 2)
                      ((cochainModelComparison ℚ TZ (t - 2 * ℓ.val - 2)).hom β)))) :=
              hpull
          _ = termCfun ⟨ℓ, h⟩
                (rationalToComplexCohomology TZ (t - 2 * ℓ.val - 2)
                  ((cochainModelComparison ℚ TZ (t - 2 * ℓ.val - 2)).hom β)) := by
              show Eq.mp (congrArg HD
                    (show 2 * (ℓ.val + 1) + (t - 2 * ℓ.val - 2) = t by omega))
                  (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
                    ((λ_ (ModuleCat.of ℂ ℂ)).hom)
                    (2 * (ℓ.val + 1)) (t - 2 * ℓ.val - 2)
                    (2 * (ℓ.val + 1) + (t - 2 * ℓ.val - 2)) rfl
                    (pPow (ℓ.val + 1))
                    ((TopCat.singularCohomologyMap πTopM (t - 2 * ℓ.val - 2)).hom
                      (rationalToComplexCohomology TZ (t - 2 * ℓ.val - 2)
                        ((cochainModelComparison ℚ TZ (t - 2 * ℓ.val - 2)).hom β)))) =
                Eq.mp (congrArg HD
                    (show (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t by omega))
                  (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
                    ((λ_ (ModuleCat.of ℂ ℂ)).hom)
                    (2 * (ℓ.val + 1)) (t - 2 * ℓ.val - 2)
                    ((t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) (by omega)
                    (pPow (ℓ.val + 1))
                    ((TopCat.singularCohomologyMap πTopM (t - 2 * ℓ.val - 2)).hom
                      (rationalToComplexCohomology TZ (t - 2 * ℓ.val - 2)
                        ((cochainModelComparison ℚ TZ (t - 2 * ℓ.val - 2)).hom β))))
              exact hcupcast2 (i := 2 * (ℓ.val + 1)) (j := t - 2 * ℓ.val - 2)
                (k₁ := 2 * (ℓ.val + 1) + (t - 2 * ℓ.val - 2))
                (k₂ := (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1)) (t' := t)
                (by omega) (by omega) rfl (by omega) (pPow (ℓ.val + 1))
                ((TopCat.singularCohomologyMap πTopM (t - 2 * ℓ.val - 2)).hom
                  (rationalToComplexCohomology TZ (t - 2 * ℓ.val - 2)
                    ((cochainModelComparison ℚ TZ (t - 2 * ℓ.val - 2)).hom β)))
        have hγ : (hodgeRationalTensorComplexEquiv TZ (t - 2 * ℓ.val - 2) hfinZ)
              (TensorProduct.tmul ℚ (1 : ℂ) β) =
            rationalToComplexCohomology TZ (t - 2 * ℓ.val - 2)
              ((cochainModelComparison ℚ TZ (t - 2 * ℓ.val - 2)).hom β) := by
          rw [hodgeRationalTensorComplexEquiv_tmul, one_smul]
        rw [hγ]
    obtain ⟨F, hFbij, hFform⟩ := hinact
    refine ⟨F, hFbij, fun a z => ?_⟩
    rw [hFform a z]
    simp only [termCfun, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  let Φ : (⨁ _ : Fin (r - 1), ⨁ k : ℕ, HZ k) →ₗ[ℂ] (⨁ k : ℕ, HD k) :=
    splittingMap.comp (LinearMap.inr ℂ (⨁ k : ℕ, HZ k)
      (⨁ _ : Fin (r - 1), ⨁ k : ℕ, HZ k))
  have hΦinj : Function.Injective Φ := by
    intro a b hab
    have h := hbij.injective hab
    have h2 := congrArg Prod.snd h
    simpa using h2
  have hv : LinearIndependent ℂ
      (fun m => DirectSum.lof ℂ ℕ HZ (degZ m) (cZ m)) := hZind
  apply directSumCopiesIndependent_map hv Φ hΦinj
  intro ℓ m
  symm
  have hΦval : Φ (DirectSum.lof ℂ (Fin (r - 1))
        (fun _ : Fin (r - 1) => ⨁ k : ℕ, HZ k) ℓ
        (DirectSum.lof ℂ ℕ HZ (degZ m) (cZ m))) =
      DirectSum.lof ℂ ℕ HD (degZ m + 2 * (ℓ.val + 1))
        (centerDegMap ℓ (degZ m) (cZ m)) := by
    show splittingMap (0, DirectSum.lof ℂ (Fin (r - 1))
        (fun _ : Fin (r - 1) => ⨁ k : ℕ, HZ k) ℓ
        (DirectSum.lof ℂ ℕ HZ (degZ m) (cZ m))) = _
    simp [splittingMap, φStar, centerMap]
  rw [hΦval]
  have hidx : degZ m + 2 * (ℓ.val + 1) = 2 * ℓ.val + degZ m + 2 := by omega
  have hcast : ∀ (i j : ℕ) (h : i = j) (x : HD i),
      DirectSum.lof ℂ ℕ HD i x =
        DirectSum.lof ℂ ℕ HD j (cast (congrArg HD h) x) := by
    intro i j h x
    subst h
    rfl
  have hcupcast : ∀ {i j k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : i + j = k₁)
      (h₂ : i + j = k₂)
      (x : HD i) (y : HD j),
      cast (congrArg HD hk)
          (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
            ((λ_ (ModuleCat.of ℂ ℂ)).hom) i j k₁ h₁ x y) =
        TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
          ((λ_ (ModuleCat.of ℂ ℂ)).hom) i j k₂ h₂ x y := by
    intro i j k₁ k₂ hk h₁ h₂ x y
    subst hk
    rfl
  calc DirectSum.lof ℂ ℕ HD (degZ m + 2 * (ℓ.val + 1))
        (centerDegMap ℓ (degZ m) (cZ m))
      = DirectSum.lof ℂ ℕ HD (degZ m + 2 * (ℓ.val + 1))
          (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
            ((λ_ (ModuleCat.of ℂ ℂ)).hom)
            (2 * (ℓ.val + 1)) (degZ m) (degZ m + 2 * (ℓ.val + 1)) (by omega)
            (pPow (ℓ.val + 1))
            ((TopCat.singularCohomologyMap πTopM (degZ m)).hom (cZ m))) := rfl
    _ = DirectSum.lof ℂ ℕ HD (2 * ℓ.val + degZ m + 2)
          (cast (congrArg HD hidx)
            (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
              ((λ_ (ModuleCat.of ℂ ℂ)).hom)
              (2 * (ℓ.val + 1)) (degZ m) (degZ m + 2 * (ℓ.val + 1)) (by omega)
              (pPow (ℓ.val + 1))
              ((TopCat.singularCohomologyMap πTopM (degZ m)).hom (cZ m)))) :=
        hcast _ _ hidx _
    _ = DirectSum.lof ℂ ℕ HD (2 * ℓ.val + degZ m + 2)
          (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
            ((λ_ (ModuleCat.of ℂ ℂ)).hom)
            (2 * (ℓ.val + 1)) (degZ m) (2 * ℓ.val + degZ m + 2) (by omega)
            (pPow (ℓ.val + 1))
            ((TopCat.singularCohomologyMap πTop (degZ m)).hom (cZ m))) := by
        rw [hπTop]
        exact congrArg (DirectSum.lof ℂ ℕ HD (2 * ℓ.val + degZ m + 2))
          (hcupcast hidx (by omega) (by omega) _ _)

end HodgeAtoms
