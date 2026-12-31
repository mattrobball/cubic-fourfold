module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.base_pullback_degree_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.lof_mem_canonical_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_integral
import Mathlib.RingTheory.Flat.Basic

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicTopology.Singular
open TauCeti.Hodge HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- If the complexification of a total rational cohomology class lies in the `(p, p)` piece of
the smooth projective Betti Hodge structure, then the class is supported in degree `p + p`. -/
theorem hodgePurity
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [Smooth Y.hom] [IsProjective Y.hom]
    (p : ℤ)
    (v : ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
    (hv : (1 : ℂ) ⊗ₜ[ℚ] v ∈ (smoothProjectiveBettiHodgeStructure Y).piece (p, p)) :
    ∃ v' : (Cohomology ℚ (TopCat.of (ComplexPoint Y)) (p + p).toNat : Type),
      v = DirectSum.lof ℚ ℕ
        (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
        (p + p).toNat v' := by
  classical
  obtain ⟨w, hw⟩ := basePullbackDegreeSupport Y (p, p) hv
  refine ⟨DirectSum.component ℚ ℕ
    (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
    (p + p).toNat v, ?_⟩
  apply DirectSum.ext_component (R := ℚ)
    (M := fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
  intro i
  by_cases hi : i = (p + p).toNat
  · subst hi
    simp
  · have hv_i : DirectSum.component ℚ ℕ
        (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)) i v = 0 := by
      have hci := congrArg ((DirectSum.component ℚ ℕ
        (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)) i).baseChange ℂ) hw
      have hleft : ((DirectSum.component ℚ ℕ
          (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)) i).baseChange ℂ)
          (((DirectSum.lof ℚ ℕ
            (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
            (p + p).toNat).baseChange ℂ) w) = 0 := by
        have hzero : (DirectSum.component ℚ ℕ
            (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)) i) ∘ₗ
            (DirectSum.lof ℚ ℕ
              (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
              (p + p).toNat) = 0 := by
          rw [DirectSum.component_comp_lof]
          have hNi : (p + p).toNat ≠ i := fun h => hi h.symm
          simp [hNi]
        calc ((DirectSum.component ℚ ℕ
                (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)) i).baseChange ℂ)
              (((DirectSum.lof ℚ ℕ
                (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
                (p + p).toNat).baseChange ℂ) w)
            = (((DirectSum.component ℚ ℕ
                (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)) i) ∘ₗ
                (DirectSum.lof ℚ ℕ
                  (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
                  (p + p).toNat)).baseChange ℂ) w := by
                rw [LinearMap.baseChange_comp]
                rfl
          _ = 0 := by rw [hzero]; simp
      have hright : ((DirectSum.component ℚ ℕ
          (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)) i).baseChange ℂ)
          ((1 : ℂ) ⊗ₜ[ℚ] v) =
          (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.component ℚ ℕ
            (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)) i v) := by
        simp
      rw [hleft, hright] at hci
      have hzeroTensor : (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.component ℚ ℕ
          (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)) i v) = 0 :=
        hci.symm
      have hinj : Function.Injective
          (TensorProduct.mk ℚ ℂ
            (Cohomology ℚ (TopCat.of (ComplexPoint Y)) i : Type) 1) :=
        Module.Flat.tensorProduct_mk_injective ℚ
          (Cohomology ℚ (TopCat.of (ComplexPoint Y)) i : Type) ℂ
      apply hinj
      simpa [TensorProduct.mk_apply] using hzeroTensor
    have hNi : (p + p).toNat ≠ i := fun h => hi h.symm
    simp [hv_i, DirectSum.component.of, hNi]

/-- For a smooth projective integral complex scheme, a total rational class whose
complexification lies in a negative Hodge piece `(p, p)` with `p < 0` is zero. -/
theorem hodgePurity_zero_of_neg
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (p : ℤ) (hp : p < 0)
    (v : ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
    (hv : (1 : ℂ) ⊗ₜ[ℚ] v ∈ (smoothProjectiveBettiHodgeStructure Y).piece (p, p)) :
    v = 0 := by
  obtain ⟨v', rfl⟩ := hodgePurity Y p v hv
  have hpieceEq : (smoothProjectiveBettiHodgeStructure Y).piece (p, p) =
      (canonicalRationalHodgeStructure Y).piece (p, p) := by
    rw [TwistInvariance.smoothProjectiveBettiHodgeStructure_piece,
      TwistInvariance.componentwiseBettiIntegral]
  have hbc : (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
      (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
      (p + p).toNat v') =
      (DirectSum.lof ℚ ℕ
        (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
        (p + p).toNat).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] v') := by
    rw [LinearMap.baseChange_tmul]
  have hvcan : (DirectSum.lof ℚ ℕ
      (fun k : ℕ => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))
      (p + p).toNat).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] v') ∈
      (canonicalRationalHodgeStructure Y).piece (p, p) := by
    rw [← hbc, ← hpieceEq]
    exact hv
  rcases (lof_mem_canonicalRationalHodgeStructure_piece_iff Y (p + p).toNat p p
      ((1 : ℂ) ⊗ₜ[ℚ] v')).mp hvcan with hzero | hpos
  · have hv'0 : v' = 0 := by
      have hinj : Function.Injective (TensorProduct.mk ℚ ℂ
          (Cohomology ℚ (TopCat.of (ComplexPoint Y)) (p + p).toNat : Type) 1) :=
        Module.Flat.tensorProduct_mk_injective ℚ
          (Cohomology ℚ (TopCat.of (ComplexPoint Y)) (p + p).toNat : Type) ℂ
      apply hinj
      simpa [TensorProduct.mk_apply] using hzero
    rw [hv'0]
    simp
  · omega

end HodgeAtoms
