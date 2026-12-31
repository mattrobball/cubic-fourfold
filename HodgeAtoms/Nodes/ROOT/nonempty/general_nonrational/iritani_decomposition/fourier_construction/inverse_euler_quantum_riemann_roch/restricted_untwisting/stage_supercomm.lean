module

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension.koszul_degreewise
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring
import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms.QRR

/-- Every homogeneous element of a stage lifts to a homogeneous element of the coefficient ring. -/
theorem exists_stage_lift {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ)
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n : ℕ) (w : ℤ) (x : Stage ω degx pos n)
    (hx : x ∈ TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
      (filtration ω degx pos n) w) :
    ∃ y : ((polyQuotientData degΓ ω degx pos).quotientTower w).lim,
      stageProjection degΓ ω degx pos n
        (degreewiseCompletionOf (polyQuotientData degΓ ω degx pos) w y) = x := by
  obtain ⟨g, hg, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  refine ⟨⟨fun m => TauCeti.ModuleTower.quotientsπ _
    ((polyQuotientData degΓ ω degx pos).kernel_antitone w) m ⟨g, hg⟩,
    (TauCeti.ModuleTower.mem_lim _).mpr fun m =>
      TauCeti.ModuleTower.transition_quotientsπ _ _ m _⟩, ?_⟩
  exact stageProjection_of degΓ ω degx pos n w _ ⟨g, hg⟩ (by simp)

theorem even_novikovDegree (F : SmoothProjectiveComplexVariety)
    (d : effectiveNumericalCurveClasses F.over.hom) : Even (novikovDegree F d) := by
  rw [novikovDegree_eq_chosenDimension]
  let hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
  letI : SmoothOfRelativeDimension hd.choose F.over.hom := hd.choose_spec
  exact HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.actualNovikovGrading_even
    F.over hd.choose d

/-- Homogeneous elements of a stage commute up to the Koszul sign. -/
theorem qrrStage_supercomm (F : SmoothProjectiveComplexVariety) (𝒜 : InvertibleSheaf F.over.left)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (degx : J → ℤ) (n : ℕ) (a b : ℤ)
    (x y : Stage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n)
    (hx : x ∈ TauCeti.GradedAlgebra.quotientPiece (polyGrading (novikovDegree F) degx).piece
      (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) a)
    (hy : y ∈ TauCeti.GradedAlgebra.quotientPiece (polyGrading (novikovDegree F) degx).piece
      (filtration (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos n) b) :
    x * y = (if Odd a ∧ Odd b then (-1 : ℤ) else 1) • (y * x) := by
  obtain ⟨x, rfl⟩ := exists_stage_lift _ _ _ _ n a x hx
  obtain ⟨y, rfl⟩ := exists_stage_lift _ _ _ _ n b y hy
  have hodd : ∀ w : ℤ, (w : ZMod 2) = 1 ↔ Odd w := fun w => ZMod.intCast_eq_one_iff_odd
  rw [← map_mul, ← map_mul, qrrRing_degreewise_supercomm F 𝒜 pos degx a b x y]
  simp only [hodd]
  split_ifs
  · rw [map_neg, neg_one_smul]
  · rw [one_smul]

end HodgeAtoms.QRR
