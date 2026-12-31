module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.MonoidAlgebra.Grading

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct DirectSum Classical

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.CurveEnergyAndConeFiltrations

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- API form of `blowup_base_bulk_completion_eq` at the canonical cone–bulk datum: the base
coefficient algebra of `blowupCoefficientRings` is the degreewise completion of the canonical
cone–bulk graded completion of `R[z]` along the base cone. Any two proofs that the weight is
nonnegative determine the same completion. This declaration is retained as the ordinary API
projection used by `blowupBaseBulkCompletionEq`; it has no separate blueprint node, since the
blueprint assertion is the parent node's. -/
theorem blowupCoefficientRings_base
    {K : Type} [Field K] [IsAlgClosed K]
    (R : Type) [CommRing R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
      [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass C[X,I].blowUp) :
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let lat := equivariantCurveLattice (K := K) R X I r hr hcodim model g
    let degL : (NX × (Fin 3 → ℤ)) →+ ℤ := lat.1.2.2.2
    let CX : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.1
    let CXtilde : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.2
    ∀ (φX : (NX × (Fin 3 → ℤ)) →+ ℝ)
      (hφX : ∀ x ∈ CX, x ≠ 0 → 0 < φX x)
      (φXtilde : (NX × (Fin 3 → ℤ)) →+ ℝ)
      (hφXtilde : ∀ x ∈ CXtilde, x ≠ 0 → 0 < φXtilde x)
      (d : {a : ℕ // 0 < a} → ℕ),
      let bcr := blowupCoefficientRings (K := K) R X I r hr hcodim model g ω
        φX hφX φXtilde hφXtilde d
      let GPoly : ℤ → Submodule R (Polynomial R) :=
        AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)
      let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
      let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
      let SuperPoly : Type := TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
      let SM : Type := TensorProduct R (Polynomial R) (AddMonoidAlgebra R CX)
      let P : Type := TensorProduct R SM SuperPoly
      letI _ringSuperPoly : Ring SuperPoly := Algebra.TensorProduct.instRing
      letI _algSuperPoly : Algebra R SuperPoly := Algebra.TensorProduct.instAlgebra
      letI _ringSM : Ring SM := Algebra.TensorProduct.instRing
      letI _algSM : Algebra R SM := Algebra.TensorProduct.instAlgebra
      letI _ringP : Ring P := Algebra.TensorProduct.instRing
      letI _algP : Algebra R P := Algebra.TensorProduct.instAlgebra
      ∀ (hwt : ∀ c : CX, 0 ≤ (φX.comp CX.subtype) c),
        bcr.2.1 =
          HodgeAtoms.degreewiseBulkCoordinateCompletion
            (coneBulkGradedCompletion R (Polynomial R) GPoly
              (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
              (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)))
              (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
              CX (degL.comp CX.subtype) (φX.comp CX.subtype) hwt d).quotData := by
  intro NX lat degL CX CXtilde φX hφX φXtilde hφXtilde d bcr GPoly E O SuperPoly SM P hwt
  change (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω
      φX hφX φXtilde hφXtilde d).2.1 = _
  have h4 := congrArg (fun packed => (packed φX hφX φXtilde hφXtilde d).2.1)
    (blowupCoefficientRings.eq_def (K := K) R X I r hr hcodim model g ω)
  rw [h4]
  extract_lets instDec nw mw coord degL' qw s' degA hdegA hsVal hsPos hsDegA hcoord hqW
      emw cequiv eqw hmw hePos heNonneg hfin pi nu hcompat hg1 hg2 hfib ePacked
      hsDegA2 hInj hqW2 eMW2 equiv2 eQW2 hPosFin hePos2 heNonneg2 hfin2 piRaw nuRaw
      hcompat2 hg1b hg2b qw2 hfib2
  conv_lhs => whnf
  let pkg := blowupLatticeCoefficientRings hdegA R nu hqW2 hfib2
    pi r hr hcompat ePacked hg1 hg2 hcompat2 hg1b hg2b eQW2 hePos2 heNonneg2 hfin2
    d φX hφX φXtilde hφXtilde
  obtain ⟨hw, hbase⟩ := pkg.property
  have hw_eq : hw = hwt := proof_irrel hw hwt
  rw [hw_eq] at hbase
  letI _ringSuperPoly : Ring SuperPoly := Algebra.TensorProduct.instRing
  letI _algSuperPoly : Algebra R SuperPoly := Algebra.TensorProduct.instAlgebra
  letI _ringSM : Ring SM := Algebra.TensorProduct.instRing
  letI _algSM : Algebra R SM := Algebra.TensorProduct.instAlgebra
  letI _ringP : Ring P := Algebra.TensorProduct.instRing
  letI _algP : Algebra R P := Algebra.TensorProduct.instAlgebra
  have algebra_eq (data : ConeBulkCompletionData R (Polynomial R) GPoly CX
      (degL.comp CX.subtype) (φX.comp CX.subtype) d) :
      data.algebra =
        degreewiseBulkCoordinateCompletion data.quotData :=
    data.algebra_eq
  exact hbase.trans (algebra_eq (coneBulkGradedCompletion R (Polynomial R) GPoly
    (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
    (SetLike.one_mem_graded GPoly)
    (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
    CX (degL.comp CX.subtype) (φX.comp CX.subtype) hwt d))

/-- The exceptional coefficient algebra of `blowupCoefficientRings` is the degreewise
completion of the canonical cone–bulk graded completion of `R[z]` along the exceptional
cone. Any two proofs that the weight is nonnegative determine the same completion. -/
theorem blowupCoefficientRings_exceptional
    {K : Type} [Field K] [IsAlgClosed K]
    (R : Type) [CommRing R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
      [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass C[X,I].blowUp) :
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let lat := equivariantCurveLattice (K := K) R X I r hr hcodim model g
    let degL : (NX × (Fin 3 → ℤ)) →+ ℤ := lat.1.2.2.2
    let CX : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.1
    let CXtilde : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.2
    ∀ (φX : (NX × (Fin 3 → ℤ)) →+ ℝ)
      (hφX : ∀ x ∈ CX, x ≠ 0 → 0 < φX x)
      (φXtilde : (NX × (Fin 3 → ℤ)) →+ ℝ)
      (hφXtilde : ∀ x ∈ CXtilde, x ≠ 0 → 0 < φXtilde x)
      (d : {a : ℕ // 0 < a} → ℕ),
      let bcr := blowupCoefficientRings (K := K) R X I r hr hcodim model g ω
        φX hφX φXtilde hφXtilde d
      let GPoly : ℤ → Submodule R (Polynomial R) :=
        AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)
      let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
      let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
      let SuperPoly : Type := TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
      let SM : Type := TensorProduct R (Polynomial R) (AddMonoidAlgebra R CXtilde)
      let P : Type := TensorProduct R SM SuperPoly
      letI _ringSuperPoly : Ring SuperPoly := Algebra.TensorProduct.instRing
      letI _algSuperPoly : Algebra R SuperPoly := Algebra.TensorProduct.instAlgebra
      letI _ringSM : Ring SM := Algebra.TensorProduct.instRing
      letI _algSM : Algebra R SM := Algebra.TensorProduct.instAlgebra
      letI _ringP : Ring P := Algebra.TensorProduct.instRing
      letI _algP : Algebra R P := Algebra.TensorProduct.instAlgebra
      ∀ (hwt : ∀ c : CXtilde, 0 ≤ (φXtilde.comp CXtilde.subtype) c),
        bcr.2.2.1 =
          HodgeAtoms.degreewiseBulkCoordinateCompletion
            (coneBulkGradedCompletion R (Polynomial R) GPoly
              (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
              (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)))
              (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
              CXtilde (degL.comp CXtilde.subtype) (φXtilde.comp CXtilde.subtype) hwt d).quotData := by
  intro NX lat degL CX CXtilde φX hφX φXtilde hφXtilde d bcr GPoly E O SuperPoly SM P hwt
  change (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω
      φX hφX φXtilde hφXtilde d).2.2.1 = _
  have h4 := congrArg (fun packed => (packed φX hφX φXtilde hφXtilde d).2.2.1)
    (blowupCoefficientRings.eq_def (K := K) R X I r hr hcodim model g ω)
  rw [h4]
  extract_lets instDec nw mw coord degL' qw s' degA hdegA hsVal hsPos hsDegA hcoord hqW
      emw cequiv eqw hmw hePos heNonneg hfin pi nu hcompat hg1 hg2 hfib ePacked
      hsDegA2 hInj hqW2 eMW2 equiv2 eQW2 hPosFin hePos2 heNonneg2 hfin2 piRaw nuRaw
      hcompat2 hg1b hg2b qw2 hfib2
  conv_lhs => whnf
  letI _ringSuperPoly : Ring SuperPoly := Algebra.TensorProduct.instRing
  letI _algSuperPoly : Algebra R SuperPoly := Algebra.TensorProduct.instAlgebra
  letI _ringSM : Ring SM := Algebra.TensorProduct.instRing
  letI _algSM : Algebra R SM := Algebra.TensorProduct.instAlgebra
  letI _ringP : Ring P := Algebra.TensorProduct.instRing
  letI _algP : Algebra R P := Algebra.TensorProduct.instAlgebra
  have algebra_eq (data : ConeBulkCompletionData R (Polynomial R) GPoly CXtilde
      (degL.comp CXtilde.subtype) (φXtilde.comp CXtilde.subtype) d) :
      data.algebra =
        degreewiseBulkCoordinateCompletion data.quotData :=
    data.algebra_eq
  exact algebra_eq (coneBulkGradedCompletion R (Polynomial R) GPoly
    (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
    (SetLike.one_mem_graded GPoly)
    (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
    CXtilde (degL.comp CXtilde.subtype) (φXtilde.comp CXtilde.subtype) hwt d)

end HodgeAtoms.BlowupCoefficientRings
