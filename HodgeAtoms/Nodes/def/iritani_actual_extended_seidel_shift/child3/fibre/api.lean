module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms
attribute [local instance high] SubMulAction.mulAction
local notation "V" => (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)
local notation "C₂" => ModuleCat.of ℂ ℂ
local notation "pb" => TopCat.singularCohomologyMap (R := C₂) (k := ℂ) (M := C₂)

/-- The classifying map of any weight restricts on the zero fibre to the usual
Borel inclusion up to homotopy, so the two pullbacks agree in degree two. -/
theorem SeidelVariety.toBorel_fibre_pullback {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (φ : C(SeidelVector, V))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
    (j : TopCat.of (ComplexPoint Y.over) ⟶ TopCat.of (ComplexPoint E.variety.over))
    (hj : ∀ y, j y = E.points (seidelFibreZero k (ComplexPoint Y.over) y)) :
    pb (j ≫ E.toBorel φ hφ) 2 = pb (borelFibreInclusion (ComplexPoint Y.over) 2) 2 := by
  let v : V := ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin 3 → ℂ); simp⟩
  have hr : 1 < Module.rank ℝ (Fin 3 → ℂ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_pi_fintype]
    norm_num [Complex.finrank_real_complex]
  have hpc : PathConnectedSpace V :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_compl_singleton_of_one_lt_rank hr 0)
  obtain ⟨γ⟩ := PathConnectedSpace.joined (φ seidelZeroVector) v
  have hom : ContinuousMap.Homotopy (j ≫ E.toBorel φ hφ).hom
      (borelFibreInclusion (ComplexPoint Y.over) 2).hom := by
    refine { toFun := fun p => TauCeti.BalancedProduct.mk ℂˣ (γ p.1) p.2
             continuous_toFun := continuous_quotient_mk'.comp
               ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
             map_zero_left := ?_, map_one_left := ?_ }
    · intro y
      change TauCeti.BalancedProduct.mk ℂˣ (γ 0) y = E.toBorel φ hφ (j y)
      rw [γ.source,hj,seidelFibreZero_apply]
      have happ (u : C(SeidelSpace k (ComplexPoint Y.over), borelApproximation (ComplexPoint Y.over) 2))
          (x : SeidelSpace k (ComplexPoint Y.over)) :
          TopCat.ofHom (u.comp ⟨E.points.symm, E.points.symm.continuous⟩) (E.points x) = u x :=
        congrArg u (E.points.symm_apply_apply x)
      unfold SeidelVariety.toBorel
      erw [happ]
      rfl
    · intro y
      change TauCeti.BalancedProduct.mk ℂˣ (γ 1) y = borelFibreInclusion (ComplexPoint Y.over) 2 y
      rw [γ.target,borelFibreInclusion_apply]
  exact TopCat.Homotopy.congr_singularCohomologyMap hom C₂ ℂ C₂ 2

end HodgeAtoms
