module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.qrrAdmissibleCompletion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration
import TauCeti.RingTheory.GradedAlgebra.DirectSum

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety) (𝒜 : InvertibleSheaf F.over.left)
  (h𝒜 : IsAmple F.over.left 𝒜) {J : Type} [LinearOrder J] (pos : J → ℕ) (hpos : StrictMono pos)
  (degx : J → ℤ)

theorem mem_admissibleInputs_iff (t : variableLoop F 𝒜 pos degx) :
    t ∈ (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).admissibleInputs ↔
      t ∈ loopPositive (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (cohomologyPart F) ∧
      t.1 ∈ loopDegree (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (cohomologyPart F) 2 ∧ t.1 0 = 0 := Iff.rfl

theorem mem_ringDegree_iff (w : ℤ) (a : variableRing F 𝒜 pos degx) :
    a ∈ (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).ringDegree w ↔
      a ∈ LinearMap.range (degreewiseCompletionOf (polyQuotientData (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) w) := by
  have h : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).ringDegree w = LinearMap.range
      (degreewiseCompletionOf (polyQuotientData (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) w) :=
    DirectSum.summand_def _ _ _
  constructor
  · intro ha
    rwa [h] at ha
  · intro ha
    rwa [h]

/-- The graded pieces of the coefficient ring: degree `w` has parity `w`. -/
theorem mem_qrrRing_grading_iff (w : ℤ) (p : ZMod 2) (a : variableRing F 𝒜 pos degx) :
    a ∈ (qrrRingSupercommutative F 𝒜 pos degx).grading (w, p) ↔ (p = (w : ZMod 2) ∨ a = 0) ∧
      a ∈ (qrrAdmissibleCompletion F 𝒜 h𝒜 pos hpos degx).ringDegree w := by
  rw [mem_ringDegree_iff, qrrRingSupercommutative_grading, qrrRingGrading_def]
  by_cases hp : (w : ZMod 2) = p
  · rw [ite_eq_left hp]
    exact ⟨fun h => ⟨Or.inl hp.symm, h⟩, fun h => h.2⟩
  · rw [ite_eq_right hp, AddSubgroup.mem_bot]
    refine ⟨fun h => ⟨Or.inr h, ?_⟩, fun h => h.1.resolve_left fun h' => hp h'.symm⟩
    rw [h]
    exact Submodule.zero_mem _

/-- The projections to the graded pieces are given by the decomposition of the element. -/
theorem qrrStageDegreeProj_eq (n : ℕ)
    (y : Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) :
    ∃ z : ⨁ v : ℤ, TauCeti.GradedAlgebra.quotientPiece (polyGrading (novikovDegree F) degx).piece
        (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) v,
      DirectSum.coeLinearMap _ z = y ∧ ∀ u, qrrStageDegreeProj F 𝒜 pos degx n u y =
        qrrQuotientPieceToTower F 𝒜 pos degx n u (z u) := by
  have hInt : DirectSum.IsInternal (TauCeti.GradedAlgebra.quotientPiece
      (polyGrading (novikovDegree F) degx).piece
      (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)) :=
    letI := polyGradedAlgebra degx (novikovDegree F)
    TauCeti.GradedAlgebra.isInternal_quotientPiece _ _
      (filtration_isHomogeneous (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (novikovDegree F) n)
  exact ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hInt).symm y,
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hInt).apply_symm_apply y, fun u => rfl⟩

end HodgeAtoms.QRR
