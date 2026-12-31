module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Order.Completion

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ordinary_givental_cone_ruling.complex_descendant_hessian_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ordinary_givental_cone_ruling.complex_descendant_formal_ruling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_ordinary_potential.api

@[expose] public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms

set_option cleanup.letToHave false

open scoped Classical in
/-- The differential graph of the geometric descendant potential is ruled by
the actual fundamental solution. Both descriptions use the same potential,
also in a complex homogeneous frame, and the ruling persists under admissible
coefficient extension. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ordinary_givental_cone_ruling"]
theorem ordinaryGiventalConeRuling (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    {I : Type} [Fintype I] [LinearOrder I]
    (basis : Module.Basis I ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (oneIndex : I) (_one : basis oneIndex = 1)
    (degree : I → ℕ) (_homogeneous : ∀ i, ∃ c, basis i = DirectSum.of _ (degree i) c) :
    let X := ComplexPoint Y.over
    let H := OrdinaryCohomologyRing X ℂ
    let Hq := OrdinaryCohomologyRing X ℚ
    let Δ := effectiveNumericalCurveClasses Y.structureMap
    let change : Hq →+ H := DirectSum.map (rationalToComplexCohomology (TopCat.of X))
    let R : Type := ↥(novikovRing ℂ Y.over N A hA)
    letI : IsUniformAddGroup R := (novikovRing ℂ Y.over N A hA).toSubring.toAddSubgroup.isUniformAddGroup
    letI : IsTopologicalRing R := (novikovRing ℂ Y.over N A hA).toSubring.instIsTopologicalRing
    let grade := novikov_ring.actualNovikovGrading Y.over N
    let odd (a : I) := decide (degree a % 2 = 1)
    let J := ℕ ×ₗ I
    ∃ (G : ∀ n : ℕ, (Fin n → ℕ) → Δ →
          _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => H) ℂ)
        (F : (J →₀ ℕ) → R) (g : SupercommutativeRing R)
        (dual : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (B : H ≃ₗ[ℂ] Module.Dual ℂ H)
        (cor : Δ → ℕ → List H → Module.Dual ℂ H),
      (∀ n p d (x : Fin n → Hq), G n p d (change ∘ x) =
        ((descendantCorrelators Y n p).2 d x : ℚ)) ∧
      (∀ m d, (F m).val.coeff d = descendantBulkCoefficient (fun j : J => odd j.2) m
        (fun xs => if d = 0 ∧ xs.length < 3 then 0 else
          (-1 : ℂ) ^ (xs.map Prod.fst).sum *
            G xs.length (fun i => (xs.get i).1) d (fun i => basis (xs.get i).2))) ∧
      (∀ (w : ℤ × ZMod 2) (x : R), x ∈ g.grading w ↔
        ∀ d, x.val.coeff d ≠ 0 → (grade d, (0 : ZMod 2)) = w) ∧
      OrdinaryFundamentalSolutionInputs Y B cor ∧
      (∀ a b, (∑ c, B (basis b) (basis c) * dual (Pi.single a 1) c) =
        if b = a then 1 else 0) ∧
      (∀ (d : Δ) (m : I →₀ ℕ) (a b : I) (k : ℕ),
        let L := Fin (k + 1) ×ₗ I
        let primary (i : I) : L := (0, i)
        let parity (j : L) : ZMod 2 := degree j.2
        let includeJet (j : L) : J := (j.1.val, j.2)
        let jet (v : {v : L →₀ ℕ // ∀ j, parity j = 1 → v j ≤ 1}) :=
          (F (Finsupp.mapDomain includeJet v.val)).val.coeff d
        let index := Finsupp.mapDomain primary m
        B (genusZeroFundamentalSolution B basis odd cor (basis a) (odd a) d m (k+1)) (basis b) =
          if h : ∀ j, parity j = 1 → index j ≤ 1 then
            (-1 : ℂ) ^ k * coordinateShift parity (primary a)
              (coordinateShift parity (Fin.last k, b) jet) ⟨index, h⟩ else 0) ∧
      (letI := g
       OrdinaryRulingOnFormalGerm oneIndex degree N dual F) := by
  let J := ℕ ×ₗ I
  let F := complexOrdinaryNovikovPotential Y (fun j : J => basis j.2)
    Prod.fst (fun j => decide (degree j.2 % 2 = 1)) N A hA
    (fun j => degree j.2) (fun j => _homogeneous j.2)
  obtain ⟨dual, B, cor, hin, hd, hh⟩ :=
    complexDescendantHessianPairing Y N A hA basis oneIndex _one degree _homogeneous
  obtain ⟨g, _, hg, hr⟩ :=
    complexDescendantFormalRuling Y N A hA basis oneIndex _one degree _homogeneous
      dual B cor hin hd
  refine ⟨complexDescendantCorrelator Y, F, g, dual, B, cor,
    complexDescendantCorrelator_rational Y, ?_, hg, hin, hd, hh, hr⟩
  exact complexOrdinaryNovikovPotential_coeff Y (fun j : J => basis j.2)
    Prod.fst (fun j => decide (degree j.2 % 2 = 1)) N A hA
    (fun j => degree j.2) (fun j => _homogeneous j.2)

end HodgeAtoms

