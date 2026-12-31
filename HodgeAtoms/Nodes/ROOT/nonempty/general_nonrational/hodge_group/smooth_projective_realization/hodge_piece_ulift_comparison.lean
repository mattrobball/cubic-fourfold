module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_piece_ulift_comparison.unlift
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.GradedAlgebra.FiniteType

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ContDiff Manifold TensorProduct

namespace HodgeAtoms

/-- Removing `ULift` from Betti coefficients carries each realized Hodge piece into
the corresponding de Rham Hodge piece on unlifted Betti cohomology. -/
@[blueprint "hodge_piece_ulift_comparison"]
theorem hodgePieceULiftComparison
    (n : ℕ) (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension n Y.hom] [IsProjective Y.hom] :
    letI : Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
    let X := ComplexPoint Y
    let T := TopCat.of X
    letI : IsManifold 𝓘(ℝ, Fin n → ℂ) ω X :=
      TauCeti.ComplexManifold.isManifold_real (n := ω)
    letI : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ X :=
      IsManifold.of_le (n := ω) le_top
    let H (k : Type) [Field k] := HodgeAtoms.OrdinaryCohomologyRing X k
    let Hlift (k : Type) [Field k] := DirectSum ℕ (fun j =>
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of k (ULift.{0} k)) k
        (ModuleCat.of k (ULift.{0} k)) j).obj (Opposite.op T) : Type))
    let e (k : Type) [Field k] : Hlift k ≃ₗ[k] H k := DirectSum.congrLinearEquiv fun j =>
      (actualComplexPointSingularCohomologyULiftIso Y k j).toLinearEquiv
    let E := LinearEquiv.baseChange ℚ ℂ (Hlift ℚ) (H ℚ) (e ℚ)
    let β := (smoothProjectiveTotalBettiCoefficientComparison Y).1.trans (e ℂ)
    let D := Classical.choose (smoothProjectiveRealization Y (by infer_instance)).2.2
    ∀ (pq : ℤ × ℤ),
      (D.piece pq).map E.toLinearMap ≤
        (if 0 ≤ pq.1 ∧ 0 ≤ pq.2 then
          ((deRhamClass (E := Fin n → ℂ) X).2 pq.1.toNat pq.2.toNat).map
            (DirectSum.lof ℂ ℕ _ (pq.1.toNat + pq.2.toNat))
        else ⊥).comap (E.symm.trans β).toLinearMap := by
  have : Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
  obtain rfl : TopologicalSpace.dim Y.left = n := SmoothOfRelativeDimension.dim_eq Y.hom n
  intro X T H Hlift e E β D pq
  rw [Submodule.map_le_iff_le_comap]
  intro z hz
  have hz' := (Submodule.ext_iff.1
    (Classical.choose_spec (smoothProjectiveRealization Y (by infer_instance)).2.2 pq) z).1 hz
  rw [Submodule.mem_comap] at hz'
  refine Submodule.mem_comap.2 (Submodule.mem_comap.2 ?_)
  have hE : (E.symm.trans β).toLinearMap (E.toLinearMap z) =
      e ℂ ((smoothProjectiveTotalBettiCoefficientComparison Y).1 z) :=
    congrArg β (E.symm_apply_apply z)
  rw [hE]
  by_cases hs : 0 ≤ pq.1 ∧ 0 ≤ pq.2
  · rw [ite_eq_left hs] at hz' ⊢
    obtain ⟨y, hy, hyz⟩ := Submodule.mem_map.1 hz'
    refine Submodule.mem_map.2 ⟨_, ?_, (congr_actualULiftIso_lof Y _ y).symm.trans
      (congrArg (e ℂ) hyz)⟩
    have h := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1
      ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1
        ((Submodule.mem_iInf _).1 hy Y) (𝟙 Y)) (inferInstanceAs (IsOpenImmersion (𝟙 Y.left))))
          (inferInstanceAs (IsClosedImmersion (𝟙 Y.left)))) inferInstance) inferInstance)
            inferInstance
    exact actualULiftIso_mem_of_map_id Y _ _ y h
  · rw [ite_eq_right hs] at hz' ⊢
    have h0 : (smoothProjectiveTotalBettiCoefficientComparison Y).1 z = 0 := (Submodule.mem_bot ℂ).1 hz'
    exact (Submodule.mem_bot ℂ).2 ((congrArg (e ℂ) h0).trans (map_zero _))

end HodgeAtoms
