module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.point_homotopy
import Mathlib.Analysis.Normed.Module.Connected

public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms
attribute [local instance high] SubMulAction.mulAction
local notation "V" => (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)

/-- The classifying map of any weight restricts on either distinguished fibre (over `0` or `∞`)
to the standard Borel fibre inclusion up to homotopy, so the two pushforwards agree on degree-two
integral singular homology. -/
@[blueprint "HodgeAtoms.seidelFibreHomology"]
theorem seidelFibreHomology {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (φ : C(SeidelVector, V))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
    (j : TopCat.of (ComplexPoint Y.over) ⟶ TopCat.of (ComplexPoint E.variety.over))
    (hj : (∀ y, j y = E.points (seidelFibreZero k (ComplexPoint Y.over) y)) ∨
      (∀ y, j y = E.points (seidelFibreInfinity k (ComplexPoint Y.over) y))) :
    IntegralKronecker.integralHomologyMap 2 (j ≫ E.toBorel φ hφ) =
      IntegralKronecker.integralHomologyMap 2 (borelFibreInclusion (ComplexPoint Y.over) 2) := by
  let v : V := ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin 3 → ℂ); simp⟩
  have hr : 1 < Module.rank ℝ (Fin 3 → ℂ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_pi_fintype]
    norm_num [Complex.finrank_real_complex]
  have hpc : PathConnectedSpace V :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_compl_singleton_of_one_lt_rank hr 0)
  have happ (u : C(SeidelSpace k (ComplexPoint Y.over), borelApproximation (ComplexPoint Y.over) 2))
      (x : SeidelSpace k (ComplexPoint Y.over)) :
      TopCat.ofHom (u.comp ⟨E.points.symm, E.points.symm.continuous⟩) (E.points x) = u x :=
    congrArg u (E.points.symm_apply_apply x)
  have hbase (w : SeidelVector) (hw : ∀ y, j y = E.points (seidelMk k w y)) :
      (j ≫ E.toBorel φ hφ).hom.Homotopic
        (borelFibreInclusion (ComplexPoint Y.over) 2).hom := by
    obtain ⟨γ⟩ := PathConnectedSpace.joined (φ w) v
    refine ⟨{ toFun := fun p => TauCeti.BalancedProduct.mk ℂˣ (γ p.1) p.2
              continuous_toFun := continuous_quotient_mk'.comp
                ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
              map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro y
      change TauCeti.BalancedProduct.mk ℂˣ (γ 0) y = E.toBorel φ hφ (j y)
      rw [γ.source, hw]
      unfold SeidelVariety.toBorel
      erw [happ]
      rfl
    · intro y
      change TauCeti.BalancedProduct.mk ℂˣ (γ 1) y = borelFibreInclusion (ComplexPoint Y.over) 2 y
      rw [γ.target, borelFibreInclusion_apply]
  rcases hj with hj0 | hjInf
  · exact integralHomologyMap_eq_of_homotopic 2 _ _
      (hbase seidelZeroVector (fun y => (hj0 y).trans (congrArg E.points (seidelFibreZero_apply k _ y))))
  · exact integralHomologyMap_eq_of_homotopic 2 _ _
      (hbase seidelInfinityVector (fun y => (hjInf y).trans (congrArg E.points (seidelFibreInfinity_apply k _ y))))

end HodgeAtoms
