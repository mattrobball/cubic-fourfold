module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.cup_trace_coefficient_comparison.cup_coefficient_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_class_powers.complex_top_integral.coefficient_power_integration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_class_powers.complex_top_integral.rational_hyperplane_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.power_inputs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import TauCeti.Topology.Separation.Sigma

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped MonoidalCategory DirectSum TensorProduct Classical

namespace HodgeAtoms

private theorem cubicPowerSummandCompare
    (T : TopCat)
    (cPower : ∀ n : ℕ,
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * n))
    (ePair : ∀ j : ℕ,
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j ≃ₗ[ℂ]
        Singular.Cohomology ℂ T j)
    (hePair8 : ePair 8 = (cochainModelComparison ℂ T 8).symm.toLinearEquiv)
    (i k : Fin 5) (hsum : i.val + k.val = 4) :
    DirectSum.of (fun n => Singular.Cohomology ℂ T n) (2 * i.val + 2 * k.val)
      (ePair (2 * i.val + 2 * k.val)
        (cast (congrArg (fun n =>
          (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type))
          (by ring : 2 * (i.val + k.val) = 2 * i.val + 2 * k.val))
          (cPower (i.val + k.val)))) =
    DirectSum.of (fun n => Singular.Cohomology ℂ T n) 8
      ((cochainModelComparison ℂ T 8).symm.toLinearEquiv (cPower 4)) := by
  fin_cases i <;> fin_cases k
  all_goals norm_num at hsum
  all_goals
    change DirectSum.of (fun n => Singular.Cohomology ℂ T n) 8 (ePair 8 _) =
      DirectSum.of (fun n => Singular.Cohomology ℂ T n) 8 _
  all_goals
    apply congrArg (DirectSum.of (fun n => Singular.Cohomology ℂ T n) 8)
    rw [hePair8]
    apply congrArg ((cochainModelComparison ℂ T 8).symm.toLinearEquiv)
    rfl

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The Poincaré pairing of the hyperplane-power basis of a smooth cubic fourfold is `3` on complementary indices and `0` otherwise. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.poincare_powers"]
theorem cubicEuler_poincare_powers
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth :
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let Yoh := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Yoh.left
        isIntegral := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
        structureMap := Yoh.hom
        smooth := hsmooth
        projective := cubicHypersurface_isProjective F hF hhom hsmooth }
    letI : AlgebraicGeometry.Smooth Yoh.hom := hsmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Yoh.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    letI : IsProjective Yoh.hom :=
      cubicHypersurface_isProjective F hF hhom hsmooth
    letI : AlgebraicGeometry.IsIntegral Yoh.left :=
      (cubicHypersurface_isIntegral F hF hhom hsmooth).1
    letI : QuasiSeparated Yoh.hom := inferInstance
    letI : QuasiSeparatedSpace Yoh.left := quasiSeparatedSpace_of_quasiSeparated Yoh.hom
    letI : ConnectedSpace Yoh.left := inferInstance
    letI : IsProper (Yoh.left ↘ Spec (.of ℂ)) := IsProjective.isProper (f := Yoh.hom)
    letI hSmoothOver : Smooth (Yoh.left ↘ Spec (.of ℂ)) := hsmooth
    letI : IsProjective V.over.hom := V.projective
    letI : Smooth V.over.hom := V.smooth
    letI : IsProper V.over.hom := IsProjective.isProper (f := V.over.hom)
    let X := («def.cubic_fourfold» F hF hhom hsmooth).2.1
    let i : X ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : Smooth X.hom := hsmooth
    letI : IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let P := hyperplaneClass X i
    let power := (singularCohomologyCupPower (TopCat.of (ComplexPoint X)) P).1
    let powerU : ∀ a : ℕ,
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) (2 * a)).obj (Opposite.op (TopCat.of V.analyticPoint)) :=
      fun a => (actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * a)).inv.hom (power a)
    ∀ (φ : Module.Basis (Fin 5) ℂ (hodgeClassSpaces V).1.1)
      (_hφP : ∀ j : Fin 5, (φ j).val = DirectSum.of _ (2 * j.val)
        ((complexCoefficients V.analyticPoint (2 * j.val)).1.1 (powerU j.val))),
      ∀ i k : Fin 5,
        (canonicalPoincarePairing V).1 (complexPointULiftToBetti V.over (φ i).val)
            (complexPointULiftToBetti V.over (φ k).val) =
          if i.val + k.val = 4 then 3 else 0 := by
  intro Yoh V Xs inc P power powerU φ hφP i k
  letI : AlgebraicGeometry.Smooth Yoh.hom := hsmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Yoh.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  letI : IsProjective Yoh.hom :=
    cubicHypersurface_isProjective F hF hhom hsmooth
  letI : AlgebraicGeometry.IsIntegral Yoh.left :=
    (cubicHypersurface_isIntegral F hF hhom hsmooth).1
  letI : QuasiSeparated Yoh.hom := inferInstance
  letI : QuasiSeparatedSpace Yoh.left := quasiSeparatedSpace_of_quasiSeparated Yoh.hom
  letI : ConnectedSpace Yoh.left := inferInstance
  letI : IsProjective V.over.hom := V.projective
  letI : Smooth V.over.hom := V.smooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 V.over.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  letI : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
  have hkrull : topologicalKrullDim V.over.left = (4 : WithBot ℕ∞) := by
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension V.over.hom
  have hdim : TopologicalSpace.dim V.over.left = 4 := by
    show ((topologicalKrullDim V.over.left).unbotD 0).toNat = 4
    rw [hkrull]
    rfl
  haveI : AlgebraicGeometry.SmoothOfRelativeDimension (TopologicalSpace.dim V.over.left) V.over.hom := by
    rw [hdim]
    infer_instance
  have hB : (canonicalPoincarePairing V).1 =
      (poincare_pairing (TopologicalSpace.dim V.over.left) V.over).choose := rfl
  have hspec := (poincare_pairing (TopologicalSpace.dim V.over.left) V.over).choose_spec
  have hvan := hspec.2.2.1
  have hto : ∀ j : Fin 5, complexPointULiftToBetti V.over (φ j).val =
      DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint V.over)) n) (2 * j.val)
        (complexBettiCompare (TopCat.of (ComplexPoint V.over)) (2 * j.val)
          ((actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * j.val)).hom
            ((complexCoefficients V.analyticPoint (2 * j.val)).1.1 (powerU j.val)))) := by
    intro j
    rw [hφP j]
    exact HodgeAtoms.congrLinearEquiv_of _ _ _
  have hcupQ : ∀ a b : ℕ,
      (TopCat.of (ComplexPoint V.over)).singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * a) (2 * b)
        (2 * a + 2 * b) rfl (power a) (power b) =
        cast (congrArg (fun n =>
          ((TopCat.of (ComplexPoint V.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type))
          (by ring : 2 * (a + b) = 2 * a + 2 * b)) (power (a + b)) := by
    intro a b
    let H : ℕ → Type := fun n =>
      (TopCat.of (ComplexPoint V.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n
    have of_cast : ∀ (n m : ℕ) (h : n = m) (x : H n),
        DirectSum.of H m (cast (congrArg H h) x) = DirectSum.of H n x := by
      intro n m h x
      cases h
      rfl
    have hpow : ∀ c : ℕ, DirectSum.of H (2 * c) (power c) = DirectSum.of H 2 P ^ c :=
      fun c => (singularCohomologyCupPower (TopCat.of (ComplexPoint V.over)) P).2.2.2.1 c
    have hmul := (singularCohomologyCupAlgebra (TopCat.of (ComplexPoint V.over)) ℚ).1
    have hdeg : 2 * (a + b) = 2 * a + 2 * b := by ring
    have key : DirectSum.of H (2 * a + 2 * b)
        ((TopCat.of (ComplexPoint V.over)).singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * a) (2 * b)
          (2 * a + 2 * b) rfl (power a) (power b)) =
        DirectSum.of H (2 * a + 2 * b) (cast (congrArg H hdeg) (power (a + b))) := by
      rw [← hmul (2 * a) (2 * b) (power a) (power b), hpow a, hpow b, ← pow_add,
        of_cast _ _ hdeg (power (a + b)), hpow (a + b)]
    exact DirectSum.of_injective (β := H) (2 * a + 2 * b) key
  have hQa : ∀ c : ℕ,
      (actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * c)).toLinearEquiv
        (powerU c) = power c := by
    intro c
    change (actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * c)).hom (powerU c) = power c
    exact CategoryTheory.Iso.inv_hom_id_apply
      (actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * c)) (power c)
  have hj : ∀ kk : ℕ,
      (complexCoefficients V.analyticPoint kk).1.1 =
        ((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint V.over))).1.2.1 kk).hom :=
    fun kk => rfl
  have cast_ULiftC : ∀ (n m : ℕ) (h : n = m)
      (x : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of (ComplexPoint V.over)))),
      cast (congrArg (fun kk =>
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) kk).obj
          (Opposite.op (TopCat.of (ComplexPoint V.over))) : Type)) h)
          ((actualComplexPointSingularCohomologyULiftIso V.over ℂ n).toLinearEquiv x) =
        (actualComplexPointSingularCohomologyULiftIso V.over ℂ m).toLinearEquiv
          (cast (congrArg (fun kk =>
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
              (ModuleCat.of ℂ (ULift.{0} ℂ)) kk).obj
              (Opposite.op (TopCat.of (ComplexPoint V.over))) : Type)) h) x) := by
    intro n m h x
    cases h
    rfl
  have cast_J : ∀ (n m : ℕ) (h : n = m)
      (x : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op (TopCat.of (ComplexPoint V.over)))),
      cast (congrArg (fun kk =>
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) kk).obj
          (Opposite.op (TopCat.of (ComplexPoint V.over))) : Type)) h)
          ((complexCoefficients (ComplexPoint V.over) n).1.1 x) =
        ((complexCoefficients (ComplexPoint V.over) m).1.1
          (cast (congrArg (fun kk =>
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
              (ModuleCat.of ℚ (ULift.{0} ℚ)) kk).obj
              (Opposite.op (TopCat.of (ComplexPoint V.over))) : Type)) h) x)) := by
    intro n m h x
    cases h
    rfl
  have cast_InvULiftQ : ∀ (n m : ℕ) (h : n = m)
      (x : (TopCat.of (ComplexPoint V.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n),
      cast (congrArg (fun kk =>
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) kk).obj
          (Opposite.op (TopCat.of (ComplexPoint V.over))) : Type)) h)
          ((actualComplexPointSingularCohomologyULiftIso V.over ℚ n).symm.toLinearEquiv x) =
        (actualComplexPointSingularCohomologyULiftIso V.over ℚ m).symm.toLinearEquiv
          (cast (congrArg (fun kk =>
            ((TopCat.of (ComplexPoint V.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
              (ModuleCat.of ℚ ℚ) kk : Type)) h) x) := by
    intro n m h x
    cases h
    rfl
  have hcupC : ∀ a b : ℕ,
      (TopCat.of (ComplexPoint V.over)).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * a) (2 * b)
        (2 * a + 2 * b) rfl
        ((actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * a)).toLinearEquiv
          ((complexCoefficients (ComplexPoint V.over) (2 * a)).1.1 (powerU a)))
        ((actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * b)).toLinearEquiv
          ((complexCoefficients (ComplexPoint V.over) (2 * b)).1.1 (powerU b)))
        = cast (congrArg (fun n =>
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n).obj
              (Opposite.op (TopCat.of (ComplexPoint V.over))) : Type))
            (by ring : 2 * (a + b) = 2 * a + 2 * b))
          ((actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * (a + b))).toLinearEquiv
            ((complexCoefficients (ComplexPoint V.over) (2 * (a + b))).1.1
              ((actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * (a + b))).symm.toLinearEquiv
                (power (a + b))))) := by
    intro a b
    have hCoeff := HodgeAtoms.cup_coefficient_change 4 V.over (2 * a) (2 * b)
      (powerU a) (powerU b)
    rw [hQa a, hQa b] at hCoeff
    rw [← hCoeff, hcupQ a b]
    let n := 2 * (a + b)
    let m := 2 * a + 2 * b
    have hdeg : n = m := by dsimp [n, m]; ring
    have hInv :
        (actualComplexPointSingularCohomologyULiftIso V.over ℚ m).symm.toLinearEquiv
            (cast (congrArg (fun kk =>
              ((TopCat.of (ComplexPoint V.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                (ModuleCat.of ℚ ℚ) kk : Type)) hdeg) (power (a + b))) =
          cast (congrArg (fun kk =>
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
              (ModuleCat.of ℚ (ULift.{0} ℚ)) kk).obj
              (Opposite.op (TopCat.of (ComplexPoint V.over))) : Type)) hdeg)
            ((actualComplexPointSingularCohomologyULiftIso V.over ℚ n).symm.toLinearEquiv
              (power (a + b))) := by
      exact (cast_InvULiftQ n m hdeg (power (a + b))).symm
    have hJ :
        cast (congrArg (fun kk =>
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
            (ModuleCat.of ℂ (ULift.{0} ℂ)) kk).obj
            (Opposite.op (TopCat.of (ComplexPoint V.over))) : Type)) hdeg)
          ((complexCoefficients (ComplexPoint V.over) n).1.1
            ((actualComplexPointSingularCohomologyULiftIso V.over ℚ n).symm.toLinearEquiv
              (power (a + b)))) =
        (complexCoefficients (ComplexPoint V.over) m).1.1
          (cast (congrArg (fun kk =>
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
              (ModuleCat.of ℚ (ULift.{0} ℚ)) kk).obj
              (Opposite.op (TopCat.of (ComplexPoint V.over))) : Type)) hdeg)
            ((actualComplexPointSingularCohomologyULiftIso V.over ℚ n).symm.toLinearEquiv
              (power (a + b)))) := by
      exact cast_J n m hdeg _
    have hC :
        cast (congrArg (fun kk =>
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) kk).obj
            (Opposite.op (TopCat.of (ComplexPoint V.over))) : Type)) hdeg)
          ((actualComplexPointSingularCohomologyULiftIso V.over ℂ n).toLinearEquiv
            ((complexCoefficients (ComplexPoint V.over) n).1.1
              ((actualComplexPointSingularCohomologyULiftIso V.over ℚ n).symm.toLinearEquiv
                (power (a + b))))) =
        (actualComplexPointSingularCohomologyULiftIso V.over ℂ m).toLinearEquiv
          (cast (congrArg (fun kk =>
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
              (ModuleCat.of ℂ (ULift.{0} ℂ)) kk).obj
              (Opposite.op (TopCat.of (ComplexPoint V.over))) : Type)) hdeg)
            ((complexCoefficients (ComplexPoint V.over) n).1.1
              ((actualComplexPointSingularCohomologyULiftIso V.over ℚ n).symm.toLinearEquiv
                (power (a + b))))) := by
      exact cast_ULiftC n m hdeg _
    calc
      _ = (actualComplexPointSingularCohomologyULiftIso V.over ℂ m).toLinearEquiv
          ((complexCoefficients (ComplexPoint V.over) m).1.1
            (cast (congrArg (fun kk =>
              ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
                (ModuleCat.of ℚ (ULift.{0} ℚ)) kk).obj
                (Opposite.op (TopCat.of (ComplexPoint V.over))) : Type)) hdeg)
              ((actualComplexPointSingularCohomologyULiftIso V.over ℚ n).symm.toLinearEquiv
                (power (a + b))))) :=
            congrArg (fun x =>
              (actualComplexPointSingularCohomologyULiftIso V.over ℂ m).toLinearEquiv
                ((complexCoefficients (ComplexPoint V.over) m).1.1 x)) hInv
      _ = (actualComplexPointSingularCohomologyULiftIso V.over ℂ m).toLinearEquiv
          (cast (congrArg (fun kk =>
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
              (ModuleCat.of ℂ (ULift.{0} ℂ)) kk).obj
              (Opposite.op (TopCat.of (ComplexPoint V.over))) : Type)) hdeg)
            ((complexCoefficients (ComplexPoint V.over) n).1.1
              ((actualComplexPointSingularCohomologyULiftIso V.over ℚ n).symm.toLinearEquiv
                (power (a + b))))) :=
            congrArg (actualComplexPointSingularCohomologyULiftIso V.over ℂ m).toLinearEquiv
              hJ.symm
      _ = _ := hC.symm
  let T := TopCat.of (ComplexPoint V.over)
  let changeCoeff : ∀ (n : ℕ),
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n →
        T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n :=
    fun n a =>
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℚ T).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℂ T).1).hom).hom a
  let pC := changeCoeff 2 P
  let cPower : ∀ n : ℕ, T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (2 * n) :=
    (singularCohomologyCupPower T pC).1
  have hR : integration 4 V.over
      (DirectSum.of (fun n => Singular.Cohomology ℂ T n) 8
        ((cochainModelComparison ℂ T 8).symm.toLinearEquiv (cPower 4))) = 3 := by
    rw [HodgeAtoms.complexIntegration_coefficientChange_cupPower 4 V.over P]
    rw [HodgeAtoms.cubicHyperplanePowerFourRationalIntegral F hF hhom hsmooth]
    norm_num
  have hPower : ∀ c : ℕ,
      (actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * c)).toLinearEquiv
        ((complexCoefficients (ComplexPoint V.over) (2 * c)).1.1
          ((actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * c)).symm.toLinearEquiv
            (power c))) = cPower c := by
    intro c
    convert HodgeAtoms.complexCoefficients_cupPower V.over P c using 1 <;> rfl
  have hcoef : ∀ n : ℕ,
      (complexCoefficients V.analyticPoint n).1.1 =
        (complexCoefficients (ComplexPoint V.over) n).1.1 := by
    intro n
    rw [hj n]
  let ePair : ∀ j : ℕ,
      ((TopCat.of (ComplexPoint V.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) ≃ₗ[ℂ]
        Singular.Cohomology ℂ (TopCat.of (ComplexPoint V.over)) j := fun j =>
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) j).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ)
          (TopCat.of (ComplexPoint V.over))))).toLinearEquiv
  have htoE : ∀ j : Fin 5,
      complexPointULiftToBetti V.over (φ j).val =
        DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint V.over)) n)
          (2 * j.val)
          (ePair (2 * j.val)
            ((actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * j.val)).hom
              ((complexCoefficients (ComplexPoint V.over) (2 * j.val)).1.1
                (powerU j.val)))) := by
    intro j
    simpa only [complexBettiCompare_eq_choose, hcoef] using hto j
  have hePair8 : ePair 8 =
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint V.over)) 8).symm.toLinearEquiv := by
    dsimp only [ePair]
    simpa only [complexBettiCompare] using
      (complexBettiCompare_eq_choose (TopCat.of (ComplexPoint V.over)) 8).symm
  by_cases hsum : i.val + k.val = 4
  · let a := i.val
    let b := k.val
    have hab : a + b = 4 := by dsimp [a, b]; exact hsum
    have hdeg : 2 * a + 2 * b = 8 := by dsimp [a, b]; omega
    let xa := (actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * a)).hom
      ((complexCoefficients (ComplexPoint V.over) (2 * a)).1.1 (powerU a))
    let xb := (actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * b)).hom
      ((complexCoefficients (ComplexPoint V.over) (2 * b)).1.1 (powerU b))
    have hCupTop :
        (TopCat.of (ComplexPoint V.over)).singularCup ℂ (λ_ _).inv (λ_ _).hom
            (2 * a) (2 * b) (2 * a + 2 * b) rfl xa xb =
          cast (congrArg (fun n =>
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) n).obj
              (Opposite.op (TopCat.of (ComplexPoint V.over))) : Type))
            (by ring : 2 * (a + b) = 2 * a + 2 * b)) (cPower (a + b)) := by
      have hc := hcupC a b
      rw [hPower (a + b)] at hc
      simpa [xa, xb, hcoef] using hc
    have hcancelA :
        (((Iso.refl _).trans
          ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (2 * a)).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℂ)
              (TopCat.of (ComplexPoint V.over))))).toLinearEquiv).symm
          (ePair (2 * a) xa) = xa := by
      change (ePair (2 * a)).symm (ePair (2 * a) xa) = xa
      exact (ePair (2 * a)).symm_apply_apply xa
    have hcancelB :
        (((Iso.refl _).trans
          ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (2 * b)).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℂ)
              (TopCat.of (ComplexPoint V.over))))).toLinearEquiv).symm
          (ePair (2 * b) xb) = xb := by
      change (ePair (2 * b)).symm (ePair (2 * b) xb) = xb
      exact (ePair (2 * b)).symm_apply_apply xb
    have hform := hspec.1 (2 * a) (2 * b)
      (ePair (2 * a) xa) (ePair (2 * b) xb)
    change _ = integration (TopologicalSpace.dim V.over.left) V.over
      (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint V.over)) n)
        (2 * a + 2 * b)
        (ePair (2 * a + 2 * b)
          ((TopCat.of (ComplexPoint V.over)).singularCup ℂ
            (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
            (2 * a) (2 * b) (2 * a + 2 * b) rfl
            ((ePair (2 * a)).symm (ePair (2 * a) xa))
            ((ePair (2 * b)).symm (ePair (2 * b) xb))))) at hform
    rw [hcancelA, hcancelB] at hform
    rw [hB, htoE i, htoE k]
    rw [hform]
    rw [hCupTop]
    simp only [hsum, ite_true, hdim]
    calc
      _ = integration 4 V.over
          (DirectSum.of (fun n => Singular.Cohomology ℂ
            (TopCat.of (ComplexPoint V.over)) n) 8
            ((cochainModelComparison ℂ (TopCat.of (ComplexPoint V.over)) 8).symm.toLinearEquiv
              (cPower 4))) := by
        exact congrArg (integration 4 V.over)
          (cubicPowerSummandCompare (TopCat.of (ComplexPoint V.over)) cPower ePair
            hePair8 i k hsum)
      _ = 3 := hR
  · rw [hB, htoE i, htoE k]
    have hnot : 2 * i.val + 2 * k.val ≠ 2 * TopologicalSpace.dim V.over.left := by
      rw [hdim]
      omega
    have hz := hvan (2 * i.val) (2 * k.val)
      ((((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ)
          (2 * i.val)).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ)
            (TopCat.of (ComplexPoint V.over))))).toLinearEquiv)
        ((actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * i.val)).hom
          ((complexCoefficients (ComplexPoint V.over) (2 * i.val)).1.1 (powerU i.val))))
      ((((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ)
          (2 * k.val)).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ)
            (TopCat.of (ComplexPoint V.over))))).toLinearEquiv)
        ((actualComplexPointSingularCohomologyULiftIso V.over ℂ (2 * k.val)).hom
          ((complexCoefficients (ComplexPoint V.over) (2 * k.val)).1.1 (powerU k.val)))) hnot
    simpa only [hsum, ite_false] using hz

end HodgeAtoms
