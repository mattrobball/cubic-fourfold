module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.diagonal_pairing
public import HodgeAtoms.Nodes.«def».qrr_flow.koszul_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.correlator_perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.change_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.rational_span
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology
open scoped DirectSum
namespace HodgeAtoms
open QRR

theorem qrrFlowGRRBaseChangeTest (Y : SmoothProjectiveComplexVariety) {n : ℕ} (d : Fin n → ℕ)
    (F G : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => CohomologyRing Y) ℂ)
    (h : ∀ a : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      (∀ i, a i ∈ DirectSum.summand ℚ (fun r =>
        ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) r)) (d i)) →
      let ι := DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
      F (ι ∘ a) = G (ι ∘ a)) :
    ∀ a : Fin n → CohomologyRing Y,
      (∀ i, a i ∈ DirectSum.summand ℂ (cohomologyPart Y) (d i)) → F a = G a := by
  intro a ha
  -- Equality of the restrictions of `F` and `G` to the graded pieces.
  have hExt : F.compLinearMap (fun i => DirectSum.lof ℂ ℕ (cohomologyPart Y) (d i))
      = G.compLinearMap (fun i => DirectSum.lof ℂ ℕ (cohomologyPart Y) (d i)) := by
    refine MultilinearMap.ext_of_span_eq_top
      (g := fun i x => rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) (d i) x)
      (φ := F.compLinearMap (fun i => DirectSum.lof ℂ ℕ (cohomologyPart Y) (d i)))
      (φ' := G.compLinearMap (fun i => DirectSum.lof ℂ ℕ (cohomologyPart Y) (d i)))
      (fun i => smoothProjective_rationalToComplex_span_eq_top Y (d i)) ?_
    intro j
    have haℚ : ∀ i, DirectSum.of (fun r =>
          ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) r)) (d i) (j i) ∈
        DirectSum.summand ℚ (fun r =>
          ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) r)) (d i) :=
      fun i => DirectSum.mem_summand.mpr ⟨j i, rfl⟩
    have hh := h (fun i => DirectSum.of (fun r =>
          ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) r)) (d i) (j i)) haℚ
    have hpoint : ∀ i, DirectSum.lof ℂ ℕ (cohomologyPart Y) (d i)
          (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) (d i) (j i)) =
        (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘
          (fun i => DirectSum.of (fun r =>
            ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
              (ModuleCat.of ℚ ℚ) r)) (d i) (j i))) i := by
      intro i
      simp only [Function.comp_apply]
      rw [DirectSum.lof_eq_of, DirectSum.map_of]
    show (F.compLinearMap (fun i => DirectSum.lof ℂ ℕ (cohomologyPart Y) (d i)))
          (fun i => rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) (d i) (j i)) =
        (G.compLinearMap (fun i => DirectSum.lof ℂ ℕ (cohomologyPart Y) (d i)))
          (fun i => rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) (d i) (j i))
    rw [MultilinearMap.compLinearMap_apply, MultilinearMap.compLinearMap_apply,
      funext hpoint]
    exact hh
  -- Unpack the homogeneous components of `a`.
  have hex : ∀ i, ∃ m : cohomologyPart Y (d i),
      DirectSum.of (cohomologyPart Y) (d i) m = a i :=
    fun i => DirectSum.mem_summand.mp (ha i)
  choose m hm using hex
  have hEq : (F.compLinearMap (fun i => DirectSum.lof ℂ ℕ (cohomologyPart Y) (d i))) m =
      (G.compLinearMap (fun i => DirectSum.lof ℂ ℕ (cohomologyPart Y) (d i))) m := by
    rw [hExt]
  rw [MultilinearMap.compLinearMap_apply, MultilinearMap.compLinearMap_apply] at hEq
  have hfun : (fun i => DirectSum.lof ℂ ℕ (cohomologyPart Y) (d i) (m i)) = a := by
    funext i
    rw [DirectSum.lof_eq_of, hm i]
  rw [hfun] at hEq
  exact hEq

end HodgeAtoms
