module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.injective.exceptional_projective_bundle_power_pushforward.unit_fiber_power_integrals.top_fiber_integral_normalization.projective_space_hyperplane_power_integral.coordinate_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.injective.exceptional_projective_bundle_power_pushforward.unit_fiber_power_integrals.top_fiber_integral_normalization.fiber_integral
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.projective_bundle_smooth_of_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators_public.chernOperator
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.FibreProjectiveSpace
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.GenericFibre
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- The projective bundle of a positive constant rank module over an integral
scheme is integral, by flatness and the projective space generic fiber. -/
theorem qrrFlowChartIntegral {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T]
    (D : T.Modules) [D.IsQuasicoherent] (r : ℕ) (hr : 1 ≤ r)
    (h : ∀ z : T, ∃ U : T.Opens, z ∈ U ∧ Nonempty
      ((Scheme.Modules.restrictFunctor U.ι).obj D ≅ SheafOfModules.free (ULift.{0} (Fin r)))) :
    AlgebraicGeometry.IsIntegral D.projectiveBundle := by
  have := projectiveBundle_smoothOfRelativeDimension D r hr h
  have hsm := SmoothOfRelativeDimension.smooth (r - 1) D.projectiveBundleπ
  let x := genericPoint T
  let K := T.residueField x
  let g := T.fromSpecResidueField x
  obtain ⟨U, hx, ⟨e⟩⟩ := h x
  have hU : Set.range g ⊆ U := by
    rintro _ ⟨y, rfl⟩
    simp only [g, Scheme.fromSpecResidueField_apply]; exact hx
  obtain ⟨i⟩ := Stacks.ProjectiveBundleFibre.nonempty_iso_pullback_of_restrict_free
    D (ULift.{0} (Fin r)) U e g hU
  let M : (Spec (.of K)).Modules := (Scheme.Modules.pullback g).obj D
  let j : M ≅ SheafOfModules.free (ULift.{0} (Fin (r - 1 + 1))) :=
    i.symm ≪≫ SheafOfModules.freeCongr (Equiv.ulift.trans
      ((finCongr (Nat.sub_add_cancel hr).symm).trans Equiv.ulift.symm))
  obtain ⟨φ, _⟩ := exists_projectiveBundle_coordinateIso K (r - 1 + 1) M j
  let θ := (Stack.projectiveBundleMap_ofIso_isPullback g D M (Iso.refl _)).isoPullback
  have hP := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj K (r - 1)
  have : AlgebraicGeometry.IsIntegral (D.projectiveBundleπ.fiber (genericPoint T)) :=
    @AlgebraicGeometry.IsIntegral.of_isIso _ _ hP (φ ≪≫ θ).hom (Iso.isIso_hom (φ ≪≫ θ))
  exact Stacks.AlgebraicGeometry.isIntegral_of_flat_of_isIntegral_genericFiber D.projectiveBundleπ

/-- The scheme used to lift the Segre powers is integral, projective and smooth
of the expected dimension. -/
theorem qrrFlowChartGeometry (T : Over (Spec (.of ℂ))) [AlgebraicGeometry.IsIntegral T.left]
    [IsProjective T.hom] (d : ℕ) [SmoothOfRelativeDimension d T.hom]
    (D : FiniteLocallyFreeSheaf T.left) [D.obj.IsQuasicoherent]
    (r : ℕ) (hr : 1 ≤ r) (hD : FiniteLocallyFreeSheaf.isConstantRank T.left r D) :
    AlgebraicGeometry.IsIntegral D.obj.projectiveBundle ∧
    IsProjective (D.obj.projectiveBundleπ ≫ T.hom) ∧
    SmoothOfRelativeDimension (r - 1 + d) (D.obj.projectiveBundleπ ≫ T.hom) := by
  have h := ChernOperators.fixed_rank_locally_free (⟨D, hD⟩ : FiniteLocallyFreeSheaf.FixedRank T.left r)
  have hp := projectiveBundle_smoothOfRelativeDimension D.obj r hr h
  let : D.obj.IsFinitePresentation := D.property.2
  exact ⟨qrrFlowChartIntegral D.obj r hr h, isProjective_projectiveBundle_comp T.hom D.obj,
    smoothOfRelativeDimension_comp (r - 1) d _ _⟩
end HodgeAtoms
