module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change.api

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

/-- The diagonal of a smooth projective complex variety is a regular closed
immersion of stacks, of codimension the dimension of the variety. -/
theorem bigJFixed_regular_diagonal (Y : SmoothProjectiveComplexVariety) :
    let B := Over.mk (pullback.fst Y.over.hom Y.over.hom ≫ Y.over.hom)
    IsSeparatedDMFiniteType (schemeOverStack Y.over) ∧
    IsSeparatedDMFiniteType (schemeOverStack B) ∧
    ∃ j : StackOver.Hom (schemeOverStack Y.over) (schemeOverStack B),
      j.left = schemeStackMap (pullback.diagonal Y.over.hom) ∧
      IsStackRegularClosedImmersionOfCodimension (TopologicalSpace.dim Y.over.left) j.left := by
  intro B
  have hY : IsSeparatedDMFiniteType (schemeOverStack Y.over) := schemeStackOver_dm_ft _
  have : IsSeparated B.hom := by
    change IsSeparated (pullback.fst Y.over.hom Y.over.hom ≫ Y.over.hom); infer_instance
  have : LocallyOfFiniteType B.hom := by
    change LocallyOfFiniteType (pullback.fst Y.over.hom Y.over.hom ≫ Y.over.hom); infer_instance
  have : QuasiCompact B.hom := by
    change QuasiCompact (pullback.fst Y.over.hom Y.over.hom ≫ Y.over.hom); infer_instance
  have hB : IsSeparatedDMFiniteType (schemeOverStack B) := schemeStackOver_dm_ft _
  let δ : Y.over ⟶ B := Over.homMk (pullback.diagonal Y.over.hom) (by
    change pullback.diagonal Y.over.hom ≫ pullback.fst _ _ ≫ _ = _
    rw [← Category.assoc, pullback.diagonal_fst, Category.id_comp])
  have hj : (schemeOverStackMap δ).left = schemeStackMap (pullback.diagonal Y.over.hom) :=
    schemeOverStackMap_left δ
  refine ⟨hY, hB, schemeOverStackMap δ, hj, ?_⟩
  rw [hj]
  obtain ⟨A, hU, hmap, -⟩ := schemeStackSmoothAtlas_spec (pullback Y.over.hom Y.over.hom)
  obtain ⟨U₀, map₀, hsm, hsurj⟩ := A
  simp only [] at hU
  subst hU
  have hmapeq : map₀ = Pseudofunctor.StrongTrans.id _ := eq_of_heq hmap
  refine @isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square _ _ _ _
    ⟨_, map₀, hsm, hsurj⟩ Y.over.left (pullback.diagonal Y.over.hom) _
    (𝟙 (schemeStack Y.over.left)) ?_ (diagKer_isLocallyRegular Y)
    (fun a => isLocallyNoetherian_smoothAtlas_of_isSeparatedDMFiniteType hB a)
  change IsTwoCartesian (𝟙 (schemeStack Y.over.left)) (schemeStackMap (pullback.diagonal Y.over.hom))
    (schemeStackMap (pullback.diagonal Y.over.hom)) map₀
  rw [hmapeq]
  exact isTwoCartesian_identity_schemeStack _

end HodgeAtoms
