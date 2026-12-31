module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import StacksFrontier.RingTheory.DeRham.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.IsTensorProduct

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped TensorProduct

namespace HodgeAtoms

/-- The rational numerical-degree descendant correlators extend to a unique complex multilinear
form on complex cohomology. -/
@[blueprint "complex_descendant_correlator_exists_unique"]
theorem existsUnique_complexDescendantCorrelator (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (k : Fin n → ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) :
    let X := ComplexPoint Y.over
    let change : OrdinaryCohomologyRing X ℚ →+ OrdinaryCohomologyRing X ℂ :=
      DirectSum.map (rationalToComplexCohomology (TopCat.of X))
    ∃! G : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => OrdinaryCohomologyRing X ℂ) ℂ,
      ∀ x : Fin n → OrdinaryCohomologyRing X ℚ,
        G (change ∘ x) = ((descendantCorrelators Y n k).2 d x : ℚ) := by
  intro X change
  let T : TopCat.{0} := TopCat.of X
  let pieceC : ℕ → Type := fun n =>
    (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)
  let : ∀ n, Module ℚ (pieceC n) := fun _ => Module.compHom _ (algebraMap ℚ ℂ)
  have : ∀ n, IsScalarTower ℚ ℂ (pieceC n) := fun _ => IsScalarTower.rat
  let : Module ℚ (OrdinaryCohomologyRing X ℂ) := inferInstance
  have : IsScalarTower ℚ ℂ (OrdinaryCohomologyRing X ℂ) := inferInstance
  let f : OrdinaryCohomologyRing X ℚ →ₗ[ℚ] OrdinaryCohomologyRing X ℂ :=
    change.toRatLinearMap
  have hf : IsBaseChange ℂ f := by
    let HqP : ℕ → Type := fun n =>
      (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)
    let HCP : ℕ → Type := pieceC
    have hfinite : ∀ n : ℕ,
        FiniteDimensional ℚ
          ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
            (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology n) :=
      finiteDimensional_singularHomology_smoothProjectiveComplexPoint Y.over
    have heDeg_exists : ∃ eDeg : ∀ n : ℕ, (ℂ ⊗[ℚ] HqP n) ≃ₗ[ℂ] HCP n,
        ∀ (n : ℕ) (z : ℂ) (x : HqP n),
          eDeg n (z ⊗ₜ[ℚ] x) = z • rationalToComplexCohomology T n x := by
      let HQ_U : ℕ → ModuleCat ℚ := fun n =>
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T)
      let HC_U : ℕ → ModuleCat ℂ := fun n =>
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)
      let uQ (n : ℕ) : HQ_U n ≃ₗ[ℚ] HqP n :=
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ T).1).toLinearEquiv
      let uC (n : ℕ) : HC_U n ≃ₗ[ℂ] HCP n :=
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ T).1).toLinearEquiv
      let _ : ∀ n, Module ℚ (HC_U n) := fun n => Module.compHom (HC_U n) (algebraMap ℚ ℂ)
      let compU (n : ℕ) : (ℂ ⊗[ℚ] HQ_U n) ≃ₗ[ℂ] HC_U n :=
        ((@complexCoefficients.{0} X inferInstance n).2.2.2.1 hfinite).1.choose
      refine ⟨fun n => (LinearEquiv.baseChange ℚ ℂ _ _ (uQ n).symm).trans
        ((compU n).trans (uC n)), ?_⟩
      intro n z x
      let coeff := @complexCoefficients.{0} X inferInstance n
      have hmap : (compU n).toLinearMap = coeff.1.2 :=
        (coeff.2.2.2.1 hfinite).1.choose_spec
      have hcc : coeff.1.1 = ((rationalToComplexBettiCoefficients T).1.2.1 n).hom :=
        congrArg Prod.fst coeff.2.1
      have h1 : compU n (z ⊗ₜ[ℚ] (uQ n).symm x) = z • coeff.1.1 ((uQ n).symm x) := by
        have h := coeff.2.2.1 ((uQ n).symm x) z
        change coeff.1.2 (TensorProduct.comm ℚ (HQ_U n) ℂ (((uQ n).symm x) ⊗ₜ[ℚ] z)) =
          z • coeff.1.1 ((uQ n).symm x) at h
        rw [TensorProduct.comm_tmul, ← hmap] at h
        exact h
      change uC n (compU n (z ⊗ₜ[ℚ] (uQ n).symm x)) = z • rationalToComplexCohomology T n x
      rw [h1, map_smul, hcc]
      rfl
    obtain ⟨eDeg, heDeg⟩ := heDeg_exists
    let ε : ∀ n, HqP n →ₗ[ℚ] HCP n :=
      fun n => (rationalToComplexCohomology T n).toRatLinearMap
    have hpiece : ∀ n, IsBaseChange ℂ (ε n) := by
      intro n
      refine IsBaseChange.of_equiv (eDeg n) ?_
      intro x
      rw [heDeg n (1 : ℂ) x, one_smul]
      exact (congrFun (AddMonoidHom.coe_toRatLinearMap (rationalToComplexCohomology T n)) x).symm
    have hsum : IsBaseChange ℂ (DirectSum.lmap ε) := IsBaseChange.directSum hpiece
    have hf_eq : DirectSum.lmap ε = f := by
      apply LinearMap.ext
      intro x
      ext i
      rw [DirectSum.lmap_apply]
      rw [show (f x) i = (change x) i from
        congrArg (fun y => y i) (congrFun (AddMonoidHom.coe_toRatLinearMap change) x)]
      rw [show (change x) i =
          (rationalToComplexCohomology (TopCat.of X) i) (x i) from
        DirectSum.map_apply (fun n => rationalToComplexCohomology (TopCat.of X) n) i x]
      rw [show (ε i) (x i) = (rationalToComplexCohomology T i) (x i) from
        congrFun (AddMonoidHom.coe_toRatLinearMap (rationalToComplexCohomology T i)) (x i)]
    exact hf_eq ▸ hsum
  refine (descendantCorrelatorsHodgeInvariant Y n k d).elim fun _ hD => ?_
  refine hD.2.elim fun F hF => ?_
  let α : _root_.MultilinearMap (RingHom.id ℚ)
      (fun _ : Fin n => OrdinaryCohomologyRing X ℚ) ℂ :=
    (Algebra.linearMap ℚ ℂ).compMultilinearMap F
  obtain ⟨β, hβ⟩ := Stacks.DeRhamBaseChange.exists_multilinearMap hf α
  refine ⟨β, ?_, ?_⟩
  · intro x
    have hfun : (fun i => f (x i)) = change ∘ x := by
      funext i
      exact congrFun (AddMonoidHom.coe_toRatLinearMap change) (x i)
    rw [← hfun, hβ x]
    rw [show α x = (Algebra.linearMap ℚ ℂ) (F x) from
      LinearMap.compMultilinearMap_apply (Algebra.linearMap ℚ ℂ) F x]
    rw [Algebra.linearMap_apply, hF.1 x]
    norm_cast
  · intro G hG
    apply Stacks.DeRhamBaseChange.multilinearMap_ext hf
    intro v
    have hfun : (fun i => f (v i)) = change ∘ v := by
      funext i
      exact congrFun (AddMonoidHom.coe_toRatLinearMap change) (v i)
    rw [hfun, hG v, ← hfun, hβ v]
    rw [show α v = (Algebra.linearMap ℚ ℂ) (F v) from
      LinearMap.compMultilinearMap_apply (Algebra.linearMap ℚ ℂ) F v]
    rw [Algebra.linearMap_apply, hF.1 v]
    norm_cast

/-- The complex multilinear extension of the numerical-degree descendant correlator with
descendant powers `k`. -/
@[blueprint "complex_descendant_correlator"]
def complexDescendantCorrelator (Y : SmoothProjectiveComplexVariety) (n : ℕ) (k : Fin n → ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) :
    _root_.MultilinearMap (RingHom.id ℂ)
      (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ℂ :=
  (existsUnique_complexDescendantCorrelator Y n k d).choose

end HodgeAtoms
