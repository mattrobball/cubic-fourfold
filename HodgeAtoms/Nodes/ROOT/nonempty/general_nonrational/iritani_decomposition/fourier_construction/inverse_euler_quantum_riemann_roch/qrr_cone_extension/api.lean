module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped DirectSum

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety)
  (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
  {J : Type} [LinearOrder J] (pos : J → ℕ) (degx : J → ℤ)

/-- Unfolding equation for `qrrRingGrading`. -/
theorem qrrRingGrading_def (wp : ℤ × ZMod 2) :
    qrrRingGrading F 𝒜 pos degx wp =
      if (wp.1 : ZMod 2) = wp.2 then
        (LinearMap.range
          (degreewiseCompletionOf (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos)
            wp.1)).toAddSubgroup
      else ⊥ := by
  rfl

/-- Unfolding equation for `qrrRingSupercommutative.grading`. -/
theorem qrrRingSupercommutative_grading :
    (qrrRingSupercommutative F 𝒜 pos degx).grading = qrrRingGrading F 𝒜 pos degx := by
  rfl

/-- Unfolding equation for `qrrRingSupercommutative.graded`. -/
theorem qrrRingSupercommutative_graded :
    HEq (qrrRingSupercommutative F 𝒜 pos degx).graded (qrrRingGraded F 𝒜 pos degx) := by
  rfl

/-- Unfolding equation for `qrrRingGraded.decompose'`. -/
theorem qrrRingGraded_decompose' :
    (qrrRingGraded F 𝒜 pos degx).decompose' = qrrRingDecompose F 𝒜 pos degx := by
  rfl

/-- The underlying topology of `qrrRingUniformSpace` is `coefficientRingTopology`. -/
theorem qrrRingUniformSpace_toTopologicalSpace :
    (qrrRingUniformSpace F 𝒜 pos degx).toTopologicalSpace =
      coefficientRingTopology (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos := by
  rfl

/-- Unfolding equation for `qrrNovikovExtensionAlgHom`. -/
theorem qrrNovikovExtensionAlgHom_apply
    (r : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)) :
    qrrNovikovExtensionAlgHom F 𝒜 h𝒜 pos degx r =
      qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx r := by
  rfl

/-- Unfolding equation for `qrrNovikovExtension`. -/
theorem qrrNovikovExtension_apply
    (r : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)) :
    qrrNovikovExtension F 𝒜 h𝒜 pos degx r =
      qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx r := by
  rfl

/-- Unfolding equation for `qrrNovikovExtensionPiece` at stage `n`. -/
theorem qrrNovikovExtensionPiece_val
    (r : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)) (w : ℤ) (n : ℕ) :
    (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r w).1 n =
      TauCeti.ModuleTower.quotientsπ
        (fun m => ((filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos m).restrictScalars ℂ).comap
          ((polyGrading (novikovDegree F) degx).piece w).subtype)
        ((polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos).kernel_antitone w) n
        (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r w n) := by
  rfl

/-- Unfolding equation for `qrrNovikovTruncPoly`. -/
theorem qrrNovikovTruncPoly_val
    (r : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)) (w : ℤ) (n : ℕ) :
    (qrrNovikovTruncPoly F 𝒜 h𝒜 degx r w n).1 =
      open scoped Classical in
      ∑ d ∈ (r.val.finite_lt (n + 1 : ℝ)).toFinset.filter (fun d => novikovDegree F d = w),
        r.val.coeff d • polyMonomial _ degx 0 d := by
  rfl

/-- Unfolding equation for `qrrNovikovExtensionFun`. -/
theorem qrrNovikovExtensionFun_def
    (r : ↥(novikovRing ℂ F.over (TopologicalSpace.dim F.over.left) 𝒜 h𝒜)) :
    qrrNovikovExtensionFun F 𝒜 h𝒜 pos degx r =
      open scoped Classical in
      have hfin : (novikovDegree F '' r.val.support).Finite := by
        rw [novikovDegree_eq_ordinaryNovikovDegree F]
        exact r.2
      ∑ w ∈ hfin.toFinset,
        degreewiseCompletionOf (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) w
          (qrrNovikovExtensionPiece F 𝒜 h𝒜 pos degx r w) := by
  rfl

/-- Unfolding equation for `qrrLoopCoeffFamily`. -/
theorem qrrLoopCoeffFamily_def {L : ℕ}
    (φ : Module.Basis (Fin L) ℂ (CohomologyRing F)) (degree : Fin L → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (degree i))
    (h : variableLoop F 𝒜 pos degx) (k : ℤ) (i : Fin L) :
    qrrLoopCoeffFamily F 𝒜 pos degx φ degree hφ h k i =
      open scoped Classical in
      ∑ u ∈ (qrrLoopCoeff_finiteSupport F 𝒜 pos degx φ degree hφ h k i).toFinset,
        degreewiseCompletionOf (polyQuotientData (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos) u
          ⟨fun n => qrrStageDegreeProj F 𝒜 pos degx n u
              ((φ.baseChange (Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)).repr
                (loopCoeff (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n k (h.1 n)) i),
            qrrLoopCoeff_compatible F 𝒜 pos degx φ degree hφ h k i u⟩ := by
  rfl

/-- Unfolding equation for the stage filtration on `A_F` at stage `0`. -/
theorem qrrRingFiltration_zero :
    qrrRingFiltration F 𝒜 pos degx 0 = ⊤ := by
  rfl

/-- Unfolding equation for the stage filtration on `A_F` at stage `n + 1`. -/
theorem qrrRingFiltration_succ (n : ℕ) :
    qrrRingFiltration F 𝒜 pos degx (n + 1) =
      RingHom.ker (stageProjection (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n).toRingHom := by
  rfl

/-- Membership in a successor stage of the filtration is vanishing of the stage projection. -/
theorem mem_qrrRingFiltration_succ {n : ℕ} {a : variableRing F 𝒜 pos degx} :
    a ∈ qrrRingFiltration F 𝒜 pos degx (n + 1) ↔
      stageProjection (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n a = 0 := by
  rw [qrrRingFiltration_succ]
  exact Iff.rfl

end HodgeAtoms.QRR
