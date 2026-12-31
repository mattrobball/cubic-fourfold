module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ComplexPoint
open HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms.Offline

/-- The complexification of a single Betti degree is the sum of the canonical
Hodge pieces of that degree. -/
@[blueprint "canonical_degree_hodge_pieces"]
theorem canonicalDegreeHodgePieces (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (k : ℕ) :
    let S : ℕ → Type := fun j =>
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) j : Type)
    (LinearMap.range (DirectSum.lof ℚ ℕ S k)).baseChange ℂ =
      ⨆ i : ↥(Finset.antidiagonal k),
        (canonicalRationalHodgeStructure X).piece ((i.1.1 : ℤ), (i.1.2 : ℤ)) := by
  classical
  intro S
  let E : ℕ → Type 1 := fun j => DeRhamHypercohomology X (j : ℤ)
  let : ∀ U : Opens (ComplexPoint X), ParacompactSpace U := fun U => openParacompactSpace X U
  let f : (ℂ ⊗[ℚ] S k) →ₗ[ℂ] E k :=
    ((fieldToDeRhamCohomologyLinear ℚ X k).comp
      (rationalCohomologyLinearEquivSingularCohomology X k).symm.toLinearMap).liftBaseChange ℂ
  let e := LinearEquiv.ofBijective (totalBettiToDeRham X) (totalBettiToDeRham_bijective X)
  have hcomp :
      (totalBettiToDeRham X).comp ((DirectSum.lof ℚ ℕ S k).baseChange ℂ) =
        (DirectSum.lof ℂ ℕ E k).comp f := by
    exact totalBettiToDeRham_comp_lof X k
  have hf : Function.Surjective f := by
    have hEq : f = ((fieldToDeRhamCohomologyLinear ℚ X k).liftBaseChange ℂ).comp
        ((rationalCohomologyLinearEquivSingularCohomology X k).symm.baseChange ℚ ℂ _ _).toLinearMap := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro c s
      simp [f]
    rw [hEq, LinearMap.coe_comp]
    exact (betti_deRham_complexification_bijective X k).2.comp (LinearEquiv.surjective _)
  have hdegree :
      ((LinearMap.range (DirectSum.lof ℚ ℕ S k)).baseChange ℂ).map (totalBettiToDeRham X) =
        (⊤ : Submodule ℂ (E k)).map (DirectSum.lof ℂ ℕ E k) := by
    rw [show LinearMap.range (DirectSum.lof ℚ ℕ S k) =
        (⊤ : Submodule ℚ (S k)).map (DirectSum.lof ℚ ℕ S k) from (Submodule.map_top _).symm,
      Submodule.baseChange_map, Submodule.baseChange_top, Submodule.map_top,
      ← LinearMap.range_comp, hcomp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hf]
  have hpiece (i : ↥(Finset.antidiagonal k)) :
      ((canonicalRationalHodgeStructure X).piece ((i.1.1 : ℤ), (i.1.2 : ℤ))).map
          (totalBettiToDeRham X) =
        (hodgePiece X i.1.1 i.1.2 k).map (DirectSum.lof ℂ ℕ E k) := by
    rcases i with ⟨⟨p, q⟩, hi⟩
    have hpq : p + q = k := Finset.mem_antidiagonal.mp hi
    have hcast : ((p : ℤ) + (q : ℤ)).toNat = k := by omega
    let T := (hodgePiece X (p : ℤ) (q : ℤ) (k : ℤ)).map (DirectSum.lof ℂ ℕ E k)
    change ((if 0 ≤ (p : ℤ) ∧ 0 ≤ (q : ℤ) then
      ((hodgePiece X (p : ℤ) (q : ℤ) (((p : ℤ) + (q : ℤ)).toNat : ℤ)).map
        (DirectSum.lof ℂ ℕ E ((p : ℤ) + (q : ℤ)).toNat)).comap (totalBettiToDeRham X)
      else ⊥).map (totalBettiToDeRham X)) = T
    rw [if_pos ⟨Int.natCast_nonneg p, Int.natCast_nonneg q⟩, hcast]
    exact (Submodule.orderIsoMapComap e).apply_symm_apply T
  have hsum : (⨆ i : ↥(Finset.antidiagonal k), hodgePiece X i.1.1 i.1.2 k) = ⊤ :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      (hodgePiece_isInternal X k)).2
  apply Submodule.map_injective_of_injective (totalBettiToDeRham_bijective X).1
  rw [hdegree, ← hsum, Submodule.map_iSup, Submodule.map_iSup]
  exact iSup_congr fun i => (hpiece i).symm

end HodgeAtoms.Offline
