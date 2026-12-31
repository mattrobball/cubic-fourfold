module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.coefficient_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word

/-!
The coefficients of an element of a Fourier target, in a homogeneous basis of the cohomology, are
those of a column of elements of the completed cone-bulk ring.
-/

public section

open scoped DirectSum BigOperators TensorProduct
open HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

namespace HodgeAtoms

local notation "Idx[" d "]" =>
  (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)})

/-- A coordinate of a class in a homogeneous basis is that of its component in the degree of the
basis vector. -/
private theorem repr_component_ne_zero {F K : Type} [TopologicalSpace F]
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing F ℂ)) (deg : K → ℕ)
    (hb : ∀ i, ∃ α, b i = DirectSum.of _ (deg i) α) (y : OrdinaryCohomologyRing F ℂ) (i : K)
    (h : b.repr y i ≠ 0) : y (deg i) ≠ 0 := by
  classical
  intro h0
  apply h
  have hP : ∀ (m n : ℕ) α, DirectSum.lof ℂ ℕ (fun q => (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) n
      ((DirectSum.of (fun q => (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) m α) n) =
        if m = n then DirectSum.of (fun q => (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) m α else 0 := by
    intro m n α
    by_cases hmn : m = n
    · subst hmn
      rw [if_pos rfl, DirectSum.of_eq_same]
      rfl
    · rw [if_neg hmn, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn), map_zero]
  let P : OrdinaryCohomologyRing F ℂ →ₗ[ℂ] OrdinaryCohomologyRing F ℂ :=
    (DirectSum.lof ℂ ℕ (fun q => (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) (deg i)).comp
      (DirectSum.component ℂ ℕ (fun q => (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) (deg i))
  have key : (b.coord i).comp P = b.coord i := by
    refine b.ext fun j => ?_
    obtain ⟨α, hα⟩ := hb j
    have h1 : P (b j) = if deg j = deg i then b j else 0 := by
      rw [hα]
      exact hP (deg j) (deg i) α
    rw [LinearMap.comp_apply, h1]
    by_cases hij : deg j = deg i
    · rw [if_pos hij]
    · rw [if_neg hij, map_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne]
      rintro rfl
      exact hij rfl
  have h2 : P y = 0 := by
    show DirectSum.lof ℂ ℕ (fun q => (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) (deg i) (y (deg i)) = 0
    rw [h0, map_zero]
  have h3 := LinearMap.congr_fun key y
  rw [LinearMap.comp_apply, h2, map_zero] at h3
  exact h3.symm

/-- Every element of a positive Fourier target is given by a column of elements of the completed
cone-bulk ring: the coordinates of its coefficients in a homogeneous basis, with the sign of the
order of the bulk variables, are the coefficients of the column. -/
theorem exists_coneBulk_column_of_target {du : ℤ} (hdu : du < 0)
    (laur : LaurentGradedCompletionData ℂ 2 du) {F L J M K : Type} [TopologicalSpace F]
    [Fintype K] [LinearOrder J] [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ} (hfin : ∀ B : ℝ, {β | wt β < B}.Finite)
    (allowed : L × ℤ → Prop) (wtL : L → ℤ) (θ : J → ℤ) (w : ℤ) (val : M → L)
    (hval : ∀ β, wtL (val β) = degM β) (enum : {n : ℕ // 0 < n} ≃ J)
    (hθ : ∀ n, θ (enum n) = 2 - (d n : ℤ))
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing F ℂ)) (deg : K → ℕ)
    (hb : ∀ i, ∃ α, b i = DirectSum.of _ (deg i) α)
    (v : fourierTargetPositivePiece F L J allowed (fun l => wtL l.1 + l.2 * du) θ w) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ data : ConeBulkCompletionData ℂ laur.carrier laur.grading M degM wt d,
      ∃ x : K → degreewiseBulkCoordinateCompletion data.quotData,
        (∀ i β (ν : Idx[d]) z k,
          laur.presentation.coefficient z k (coneBulkCoefficient data β ν (x i)) =
            bulkKoszulSign θ (ν.2.sort.map fun n => enum n.val).get •
              b.repr ((v.val (val β, k) (ν.1.sum (fun n m => Finsupp.single (enum n.val) m) +
                ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1)).coeff z) i) ∧
        ∀ β (ν : Idx[d]) z k,
          (v.val (val β, k) (ν.1.sum (fun n m => Finsupp.single (enum n.val) m) +
              ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1)).coeff z =
            bulkKoszulSign θ (ν.2.sort.map fun n => enum n.val).get •
              ∑ i, laur.presentation.coefficient z k (coneBulkCoefficient data β ν (x i)) • b i := by
  classical
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  intro data
  let E : Idx[d] → J →₀ ℕ := fun ν => ν.1.sum (fun n m => Finsupp.single (enum n.val) m) +
    ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1
  let sgn : Idx[d] → ℤ := fun ν => bulkKoszulSign θ (ν.2.sort.map fun n => enum n.val).get
  have hsgn : ∀ ν, sgn ν * sgn ν = 1 := fun ν => QRR.bulkKoszulSign_mul_self θ _
  obtain ⟨-, -, hwv⟩ := mem_fourierTargetPositivePiece_iff.mp v.2
  have hE : ∀ ν : Idx[d], (E ν).sum (fun j e => (e : ℤ) * θ j) =
      (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 := by
    intro ν
    have h1 := enumerationExponent_sum d enum θ ν
    have h2 : (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 =
      ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) + ∑ n ∈ ν.2, (2 - (d n.val : ℤ)) := rfl
    rw [h2]
    simp only [nsmul_eq_mul, hθ] at h1
    exact h1
  have hdegc : ∀ i β (ν : Idx[d]) (z : ℕ) (k : ℤ),
      sgn ν • b.repr ((v.val (val β, k) (E ν)).coeff z) i ≠ 0 →
        (z : ℤ) * 2 + k * du =
          (w - deg i) - degM β - (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 := by
    intro i β ν z k hne
    have h1 : b.repr ((v.val (val β, k) (E ν)).coeff z) i ≠ 0 := fun h0 => hne (by rw [h0, smul_zero])
    have h2 := hwv (val β, k) (E ν) z (deg i) (repr_component_ne_zero b deg hb _ i h1)
    rw [hE ν] at h2
    have h3 := hval β
    simp only at h2
    omega
  have hS : ∀ i β (ν : Idx[d]), ∃ s ∈ laur.grading
      ((w - deg i) - degM β - (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1),
      ∀ z k, laur.presentation.coefficient z k s =
        sgn ν • b.repr ((v.val (val β, k) (E ν)).coeff z) i := fun i β ν =>
    exists_laurentCoefficient du hdu laur _ _ (hdegc i β ν)
  choose s hs1 hs2 using hS
  choose x hx using fun i => exists_coneBulkCoefficient data hfin (w - deg i) (s i) (hs1 i)
  have h1 : ∀ i β (ν : Idx[d]) z k,
      laur.presentation.coefficient z k (coneBulkCoefficient data β ν (x i)) =
        sgn ν • b.repr ((v.val (val β, k) (E ν)).coeff z) i := by
    intro i β ν z k
    rw [hx i β ν]
    exact hs2 i β ν z k
  refine ⟨x, h1, fun β ν z k => ?_⟩
  have h2 : ∑ i, laur.presentation.coefficient z k (coneBulkCoefficient data β ν (x i)) • b i =
      sgn ν • (v.val (val β, k) (E ν)).coeff z := by
    conv_rhs => rw [← b.sum_repr ((v.val (val β, k) (E ν)).coeff z)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, smul_assoc]
  rw [h2]
  exact ((smul_smul (sgn ν) (sgn ν) _).trans (by rw [hsgn, one_smul])).symm

end HodgeAtoms
