module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability

public noncomputable section

open CategoryTheory
namespace HodgeAtoms

universe w

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

/-- The overlap connectivity gives stability up to twice the stage, including
degree two already at the first stage. -/
theorem finiteModelInclusion_succ_isIso_of_le_twice {R : Type w} [CommRing R]
    (M : ModuleCat.{w} R) (Y : Type w) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (m d : ℕ) (hd : d ≤ 2 * m) :
    IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (finiteModelInclusion Y m (m + 1) (Nat.le_succ m)) d) := by
  have cov : Set.range (borelChart Y m) ∪ borelHeadSet Y m = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    induction z using TauCeti.BalancedProduct.ind with
    | h v y =>
      by_cases hv : (Fin.init v.val : Fin (m + 1) → ℂ) = 0
      · have hlast : v.val (Fin.last _) ≠ 0 := by
          intro hz
          apply v.property
          funext i
          exact Fin.lastCases hz (fun j => congrFun hv j) i
        exact Or.inl ⟨_, (mk_eq_borelChart_borelChartInv Y (v, y) hlast).symm⟩
      · exact Or.inr ((mem_borelHeadSet_mk_iff Y v y).mpr hv)
  have hi := isIso_singularCohomologyMap_subtypeVal_of_openCover M
    (isOpenEmbedding_borelChart Y m).isOpen_range (isOpen_borelHeadSet Y m) cov d
    ((isNConnected_borelChart_inter Y m).mono (Nat.add_le_add_right hd 1))
  obtain ⟨e, he⟩ := exists_homotopyEquiv_borelHeadSet Y m
  have he' := e.isIso_singularCohomologyMap (ModuleCat.of R R) R M d
  have fac : TopCat.ofHom e.toFun ≫ TopCat.ofHom (ContinuousMap.subtypeVal (borelHeadSet Y m)) =
      finiteModelInclusion Y m (m + 1) (Nat.le_succ m) := by
    ext x
    exact he x
  rw [← fac, TopCat.singularCohomologyMap_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hi he'

end HodgeAtoms
