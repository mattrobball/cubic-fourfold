module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.rings.lattice_xtilde.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

open HodgeAtoms.CurveEnergyAndConeFiltrations

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

set_option cleanup.letToHave false in
attribute [local irreducible] blowupLatticeCoefficientRings oneCycleGroup in
/-- The Laurent coefficients of the exceptional coefficient embedding of `blowupCoefficientRings`. -/
theorem blowupCoefficientRings_embedXtilde_coefficient
    {K : Type} [Field K] [IsAlgClosed K]
    (R : Type) [CommRing R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]])
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (φX : ((oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)) →+ ℝ)
    (hφX : ∀ x ∈ (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.2.1,
      x ≠ 0 → 0 < φX x)
    (φXt : ((oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)) →+ ℝ)
    (hφXt : ∀ x ∈ (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.2.2,
      x ≠ 0 → 0 < φXt x)
    (d : {a : ℕ // 0 < a} → ℕ) :
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let lat := equivariantCurveLattice (K := K) R X I r hr hcodim model g
    let degL : (NX × (Fin 3 → ℤ)) →+ ℤ := lat.1.2.2.2
    let CXt : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.2
    let bcr := blowupCoefficientRings (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d
    let tc := blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d
    let s : ℕ := lat.2.2.2.1
    let GPoly : ℤ → Submodule R (Polynomial R) :=
      AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)
    letI : Ring (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R)) := Algebra.TensorProduct.instRing
    letI : Algebra R (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R)) := Algebra.TensorProduct.instAlgebra
    letI : Ring (Polynomial R ⊗[R] AddMonoidAlgebra R CXt) := Algebra.TensorProduct.instRing
    letI : Algebra R (Polynomial R ⊗[R] AddMonoidAlgebra R CXt) := Algebra.TensorProduct.instAlgebra
    letI : Ring ((Polynomial R ⊗[R] AddMonoidAlgebra R CXt) ⊗[R] (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))) := Algebra.TensorProduct.instRing
    letI : Algebra R ((Polynomial R ⊗[R] AddMonoidAlgebra R CXt) ⊗[R] (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))) := Algebra.TensorProduct.instAlgebra
    letI : Ring ((blowupLaurent R (r : ℤ)).1 ⊗[R] AddMonoidAlgebra R tc.1) := Algebra.TensorProduct.instRing
    letI : Algebra R ((blowupLaurent R (r : ℤ)).1 ⊗[R] AddMonoidAlgebra R tc.1) := Algebra.TensorProduct.instAlgebra
    letI : Ring (((blowupLaurent R (r : ℤ)).1 ⊗[R] AddMonoidAlgebra R tc.1) ⊗[R] (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))) := Algebra.TensorProduct.instRing
    letI : Algebra R (((blowupLaurent R (r : ℤ)).1 ⊗[R] AddMonoidAlgebra R tc.1) ⊗[R] (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))) := Algebra.TensorProduct.instAlgebra
    ∀ (hwt : ∀ c : CXt, 0 ≤ (φXt.comp CXt.subtype) c),
      let src := coneBulkGradedCompletion R (Polynomial R) GPoly
        (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
        (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)))
        (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
        CXt (degL.comp CXt.subtype) (φXt.comp CXt.subtype) hwt d
      ∀ (x : bcr.2.2.1) (y : degreewiseBulkCoordinateCompletion src.quotData), HEq x y →
      ∀ (y' : degreewiseBulkCoordinateCompletion tc.2.2.2.quotData),
        HEq ((bcr.2.2.2.2.2.2.2.1).1.hom x) y' →
      ∀ (q : tc.1) (mb : BulkIndex[d]) (j : ℕ) (k : ℤ),
        (∀ c : CXt, (blowupSubstitutionCoordinates NX s).1 c.1 = q.1 →
            (blowupSubstitutionCoordinates NX s).2 c.1 = k →
          (blowupLaurent R (r : ℤ)).2.2.2.2.coefficient j k (coneBulkCoefficient tc.2.2.2 q mb y') =
            (coneBulkCoefficient src c mb y).coeff j) ∧
        ((∀ c : CXt, (blowupSubstitutionCoordinates NX s).1 c.1 = q.1 →
            (blowupSubstitutionCoordinates NX s).2 c.1 ≠ k) →
          (blowupLaurent R (r : ℤ)).2.2.2.2.coefficient j k (coneBulkCoefficient tc.2.2.2 q mb y') = 0) := by
  intro NX lat degL CXt bcr tc s GPoly hwt src x y hy y' hy' q mb j k
  have h4 := congrArg (fun packed => packed φX hφX φXt hφXt d)
    (blowupCoefficientRings.eq_def (K := K) R X I r hr hcodim model g ω)
  extract_lets instDec nw mw coord degL' qw s' degA hdegA hsVal hsPos hsDegA hcoord hqW
      emw cequiv eqw hmw hePos heNonneg hfin pi nu hcompat hg1 hg2 hfib ePacked
      hsDegA2 hInj hqW2 eMW2 equiv2 eQW2 hPosFin hePos2 heNonneg2 hfin2 piRaw nuRaw
      hcompat2 hg1b hg2b qw2 hfib2 at h4
  have hGPoly (w : ℤ) (p : Polynomial R) :
      p ∈ GPoly w ↔ ∀ j, p.coeff j ≠ 0 → (j : ℤ) * 2 = w := by
    change (∀ j, j ∈ p.coeff.support → multiplesHom ℤ 2 j = w) ↔ _
    simp only [Finsupp.mem_support_iff, multiplesHom_apply, nsmul_eq_mul]
  have lat_eq := blowupLatticeCoefficientRings_embedXtilde R nu hqW2 hfib2 pi r hr hcompat ePacked hg1 hg2 hcompat2 hg1b hg2b eQW2 hePos2 heNonneg2
      hfin2 d
      φX hφX φXt hφXt GPoly rfl hGPoly CXt rfl src (fun _ => HEq.rfl)
      (blowupLaurent R (r : ℤ)) rfl hwt
  have key := (congrArg (fun t => (⟨t.2.2.1, t.2.2.2.1, t.2.2.2.2.2.2.2.1.1⟩ :
      Σ a b : AlgCat R, (a ⟶ b))) h4).trans lat_eq
  let : Ring (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R)) := Algebra.TensorProduct.instRing
  let : Algebra R (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R)) := Algebra.TensorProduct.instAlgebra
  let : Ring (Polynomial R ⊗[R] AddMonoidAlgebra R CXt) := Algebra.TensorProduct.instRing
  let : Algebra R (Polynomial R ⊗[R] AddMonoidAlgebra R CXt) := Algebra.TensorProduct.instAlgebra
  let : Ring ((Polynomial R ⊗[R] AddMonoidAlgebra R CXt) ⊗[R] (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))) := Algebra.TensorProduct.instRing
  let : Algebra R ((Polynomial R ⊗[R] AddMonoidAlgebra R CXt) ⊗[R] (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))) := Algebra.TensorProduct.instAlgebra
  have e := blowupLatticeEmbedXtilde_coefficient R nu hqW2 hfib2 pi r hr hcompat ePacked hg1 hg2
    hcompat2 hg1b hg2b eQW2 hePos2 heNonneg2 hfin2 d CXt rfl φXt (blowupLaurent R (r : ℤ)) GPoly hGPoly src tc rfl
    bcr.2.2.1 bcr.2.2.2.1 bcr.2.2.2.2.2.2.2.1.1 key
  with_reducible exact e x y hy y' hy' q mb j k


end HodgeAtoms.BlowupCoefficientRings
