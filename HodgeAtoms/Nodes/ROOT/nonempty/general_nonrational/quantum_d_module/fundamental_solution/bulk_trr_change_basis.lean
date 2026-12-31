module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import Mathlib.Algebra.Order.Antidiag.Prod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_rational_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_plug_basis
import Mathlib.LinearAlgebra.Multilinear.Curry

public section
open CategoryTheory AlgebraicGeometry
open scoped DirectSum
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The gluing sum in complex numerical recursion can use any complex basis
and its left dual for the pairing of the ordinary solution inputs. -/
theorem genusZeroTRR_complex_basis
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    {ι : Type} [Fintype ι]
    (basis : Module.Basis ι ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    [Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap)]
    (ν : effectiveNumericalCurveClasses Y.structureMap)
    (s : ℕ) (k l m : ℕ) (p : Fin s → ℕ)
    (da db dc : ℕ) (d : Fin s → ℕ) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let HC : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    ∀ (a : HC da) (b : HC db) (c : HC dc) (γ : (i : Fin s) → HC (d i)),
      let γH : Fin s → ⨁ r : ℕ, HC r := fun i => DirectSum.of HC (d i) (γ i)
      complexDescendantCorrelator Y (s + 3) (Fin.cons (k + 1) (Fin.cons l (Fin.cons m p))) ν
            (Fin.cons (DirectSum.of HC da a) (Fin.cons (DirectSum.of HC db b)
              (Fin.cons (DirectSum.of HC dc c) γH))) =
        ∑ dg ∈ Finset.antidiagonal ν,
        ∑ I : Finset (Fin s),
          let J := Iᶜ
          let eI := I.orderEmbOfFin rfl
          let eJ := J.orderEmbOfFin rfl
          let sign : ℂ := (-1 : ℂ) ^ (∑ i ∈ I, d i * (db + dc + ∑ j ∈ J.filter (· < i), d j))
          ∑ e : ι, sign *
            complexDescendantCorrelator Y (I.card + 2)
              (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (eI t))) 0) dg.1
              (Fin.snoc (α := fun _ => ⨁ r : ℕ, HC r)
                (Fin.cons (DirectSum.of HC da a) (fun t => γH (eI t))) (basis e)) *
            complexDescendantCorrelator Y (J.card + 3)
              (Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (eJ t))))) dg.2
              (Fin.cons (B.symm (basis.coord e)) (Fin.cons (DirectSum.of HC db b)
                (Fin.cons (DirectSum.of HC dc c) (fun t => γH (eJ t))))) := by
  classical
  intro TY HC a b c γ γH
  obtain ⟨n,T,deg,v,u,hT,hv,hu,hd⟩ :=
    exists_rational_homogeneous_poincare_basis Y B cor hIn
  have ht := genusZeroTRR_complex Y ν s k l m p da db dc d a b c γ T v
    (fun e => ⟨deg e, hT e⟩) hv
  refine ht.trans ?_
  refine Finset.sum_congr rfl fun dg _ => Finset.sum_congr rfl fun I _ => ?_
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let a' := DirectSum.of HC da a
  let b' := DirectSum.of HC db b
  let c' := DirectSum.of HC dc c
  let F : H →ₗ[ℂ] ℂ := (complexDescendantCorrelator Y (I.card + 2)
    (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (p ∘ I.orderEmbOfFin rfl)) 0) dg.1).curryRight
    (Fin.cons a' (γH ∘ I.orderEmbOfFin rfl))
  let R := (complexDescendantCorrelator Y (Iᶜ.card + 3)
    (Fin.cons 0 (Fin.cons l (Fin.cons m (p ∘ Iᶜ.orderEmbOfFin rfl)))) dg.2).curryLeft
  let w : Fin (Iᶜ.card + 2) → H := Fin.cons b' (Fin.cons c' (γH ∘ Iᶜ.orderEmbOfFin rfl))
  let G : H →ₗ[ℂ] ℂ :=
    { toFun := fun x => R x w
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun t x => by rw [map_smul]; rfl }
  let sign := (-1 : ℂ) ^ (∑ i ∈ I, d i * (db + dc + ∑ j ∈ Iᶜ.filter (· < i), d j))
  refine Eq.trans ?_ ((congrArg (sign * ·) (dualBasis_contraction_eq B u basis F G)).trans ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hu, hd, ← mul_assoc] <;> rfl
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← mul_assoc] <;> rfl

end HodgeAtoms
