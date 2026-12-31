module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading.raw_membership_transport
public import Mathlib.RingTheory.GradedAlgebra.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.mem_grading_of_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.parity_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.v1_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading.cone_bulk_parity_split

/-!
The grading of the completed cone-bulk ring by degree and parity, read on coefficients.
-/

public noncomputable section

open scoped BigOperators TensorProduct DirectSum
open TauCeti

set_option quotPrecheck false

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The completed cone-bulk ring over a graded Laurent ring is graded by degree and parity, and an
element is homogeneous when all its nonzero coefficients have the right degree and parity. -/
theorem exists_coneBulk_intGrading {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (hpos : ∀ β, β ≠ 0 → 0 < wt β) (hfin : ∀ c : ℝ, {β | wt β < c}.Finite) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let R₀ := laur.carrier
    let coeff₀ := laur.presentation.coefficient
    ∀ data : ConeBulkCompletionData ℂ R₀ laur.grading M degM wt d,
      let 𝓡 := degreewiseBulkCoordinateCompletion data.quotData
      let coeff := coneBulkCoefficient data
      ∃ (gr : ℤ × ZMod 2 → Submodule ℤ 𝓡) (_ : GradedRing gr),
        ∀ w x, x ∈ gr w ↔ ∀ β ν z k,
          coeff₀ z k (coeff β ν x) ≠ 0 →
            degM β + (ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
              ∑ n ∈ ν.2, (2 - (d n.val : ℤ))) + 2 * (z : ℤ) + k * du = w.1 ∧
            (ν.2.card : ZMod 2) = w.2 := by
  classical
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  intro R₀ coeff₀ data 𝓡 coeff
  let e : degreewiseBulkCoordinateCompletion data.quotData ≃ₐ[ℂ]
      degreewiseBulkCoordinateCompletion data.quotData := AlgEquiv.refl
  obtain ⟨⟨grading, hgR, _hsc, 𝒜, _h𝒜gr, F⟩, _hF, hstruct, _hRaw⟩ :=
    actualConeBulkStructure_existsOfParity data e (coneBulkCompletion_parity_split data).1
  letI : GradedRing grading := hgR
  let A := degreewiseBulkCoordinateCompletion data.quotData
  let gr : ℤ × ZMod 2 → Submodule ℤ A := fun w => (grading w).restrictScalars ℤ
  refine ⟨gr, ?_, ?_⟩
  · have hmon : SetLike.GradedMonoid gr := by
      refine { one_mem := ?_, mul_mem := ?_ }
      · show (1 : A) ∈ (grading 0).restrictScalars ℤ
        rw [Submodule.restrictScalars_mem]
        exact SetLike.one_mem_graded grading
      · intro v w x y hx hy
        rw [Submodule.restrictScalars_mem] at hx hy ⊢
        exact SetLike.mul_mem_graded hx hy
    have hint : DirectSum.IsInternal gr := by
      constructor
      · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
        have hGdec : DirectSum.Decomposition grading := inferInstance
        rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum] at ha
        let f : ∀ w, gr w → grading w := fun w x => ⟨x.1, x.2⟩
        let b : ⨁ w, grading w := DFinsupp.mapRange f (fun w => rfl) a
        have hb0 : DirectSum.coeAddMonoidHom grading b = 0 := by
          rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum,
            DFinsupp.sum_mapRange_index (fun w => rfl)]
          exact ha
        have hb : b = 0 := by
          have hinj : Function.Injective (DirectSum.coeAddMonoidHom grading) := fun x y hxy => by
            have hx := hGdec.right_inv x
            have hy := hGdec.right_inv y
            rw [← hx, ← hy, hxy]
          exact hinj hb0
        refine DFinsupp.ext fun w => Subtype.ext (congrArg Subtype.val ?_)
        have h1 : b w = f w (a w) := DFinsupp.mapRange_apply f (fun w => rfl) a w
        rw [hb] at h1
        exact h1.symm.trans (DFinsupp.zero_apply w)
      · intro x
        refine ⟨∑ w ∈ (DirectSum.decompose grading x).support,
            DirectSum.of (fun w => gr w) w
              ⟨((DirectSum.decompose grading x w : grading w) : A), ?_⟩, ?_⟩
        · exact SetLike.coe_mem _
        · rw [map_sum]
          refine (Finset.sum_congr rfl fun w _ => ?_).trans
            (DirectSum.sum_support_decompose grading x)
          rw [DirectSum.coeAddMonoidHom_of]
    haveI : SetLike.GradedMonoid gr := hmon
    haveI : DirectSum.Decomposition gr := hint.chooseDecomposition
    exact {}
  · intro w x
    rw [Submodule.restrictScalars_mem]
    constructor
    · intro hxmem β ν z k hne
      have hle : x ∈ ⨆ q : ZMod 2, grading (w.1, q) := Submodule.mem_iSup_of_mem w.2 hxmem
      have hcomp : ∀ u, u ≠ w.1 → degreewiseCompletionComponent data.quotData x u = 0 := fun u hu =>
        component_eq_zero_of_mem_grading hstruct hle u hu
      have hmem : coneBulkCoefficient data β ν x ∈
          laur.grading (w.1 - degM β - (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1) :=
        coneBulkCoefficient_mem_of_degree data w.1 x hcomp β ν
      have hdeg : 2 * (z : ℤ) + k * du =
          w.1 - degM β - (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 :=
        coeff_degree_gen laur.presentation laur.presentation.coefficient rfl hmem hne
      have hrow : (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 =
          ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) + ∑ n ∈ ν.2, (2 - (d n.val : ℤ)) := rfl
      have hT : degM β + (ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
            ∑ n ∈ ν.2, (2 - (d n.val : ℤ))) + 2 * (z : ℤ) + k * du = w.1 := by
        rw [← hrow]
        linarith
      have hpar : (ν.2.card : ZMod 2) = w.2 := by
        by_contra hne2
        have hx𝒜 : x ∈ 𝒜 w.2 :=
          (hstruct.2.1 w.2 x).mpr ((hstruct.1 w.1 w.2 x).mp hxmem).2
        have hcoef : laur.presentation.coefficient z k (coneBulkCoefficient data β ν x) = 0 := by
          have h0 : coneBulkCoefficient data β ν x = 0 :=
            coneBulkCoefficient_eq_zero_of_mem_parity data e grading 𝒜 F hstruct hx𝒜 β ν hne2
          rw [h0]
          exact map_zero (laur.presentation.coefficient z k)
        exact hne hcoef
      exact ⟨hT, hpar⟩
    · intro hx
      refine mem_grading_of_laurentCoefficients laur data e grading 𝒜 F hstruct w.1 w.2 x ?_
      intro b ν j k h
      have h1 := hx b ν j k h
      obtain ⟨hT, hpar⟩ := h1
      refine ⟨?_, ?_⟩
      · have hrow : (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 =
            ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) + ∑ n ∈ ν.2, (2 - (d n.val : ℤ)) := rfl
        rw [hrow]
        linarith
      · have hpar' : (CountableSuperPolynomialAlgebra.monomialBidegree d ν).2 =
            (ν.2.card : ZMod 2) := rfl
        rw [hpar']
        exact hpar

end HodgeAtoms
