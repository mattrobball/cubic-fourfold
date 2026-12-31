module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.stack_unit_character
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_unit_rank
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.additive.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_vanishing_trivial_unit_chern

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack
universe u

/-- Stabilization by the structure sheaf preserves positive components on every Chow group. -/
theorem dmStackChernCharacter_biprod_unit
    {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (j : ℕ) (hj : j ≠ 0) (m : ℤ) :
    (dmStackChernCharacter Y hY).1
      (stackFiniteLocallyFree_biprod F (stackFiniteLocallyFree_unit Y.X)) (r + 1)
      (stackFiniteLocallyFree_biprod_unit_rank F hF) j m =
    (dmStackChernCharacter Y hY).1 F r hF j m := by
  let U := stackFiniteLocallyFree_unit Y.X
  have hU := stackFiniteLocallyFree_unit_rank Y.X
  have hz : (dmStackChernCharacter Y hY).1 U 1 hU j m = 0 := by
    refine dmStackChernCharacter_zero_of_chern_zero Y hY U 1 hU ?_ j hj m
    intro i
    apply DirectSum.linearMap_ext
    intro d
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, chernOperationTotal_lof, LinearMap.zero_apply,
      LinearMap.zero_comp]
    dsimp only [U]
    rw [(chernVanishingTrivialUnitChern Y hY hU).2 (i.val + 1) d x (by omega), map_zero]
  obtain ⟨i, s, h1, h2, h3, h4⟩ := stackFiniteLocallyFree_biprod_splitting F U
  let q := stackFiniteLocallyFree_biprod_fst F U
  let p := stackFiniteLocallyFree_biprod_snd F U
  have w : stackFiniteLocallyFree_toEtaleMap i ≫ stackFiniteLocallyFree_toEtaleMap q = 0 := by
    dsimp only [q]
    rw [← stackFiniteLocallyFree_toEtaleMap_comp, h3, stackFiniteLocallyFree_toEtaleMap_zero]
  have split : (ShortComplex.mk _ _ w).Splitting :=
    { r := stackFiniteLocallyFree_toEtaleMap p
      s := stackFiniteLocallyFree_toEtaleMap s
      f_r := by
        change stackFiniteLocallyFree_toEtaleMap i ≫ stackFiniteLocallyFree_toEtaleMap p = 𝟙 _
        dsimp only [p]
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, h1, stackFiniteLocallyFree_toEtaleMap_id]
      s_g := by
        change stackFiniteLocallyFree_toEtaleMap s ≫ stackFiniteLocallyFree_toEtaleMap q = 𝟙 _
        dsimp only [q]
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, h2, stackFiniteLocallyFree_toEtaleMap_id]
      id := by
        change stackFiniteLocallyFree_toEtaleMap p ≫ stackFiniteLocallyFree_toEtaleMap i +
          stackFiniteLocallyFree_toEtaleMap q ≫ stackFiniteLocallyFree_toEtaleMap s = 𝟙 _
        dsimp only [p, q]
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, ← stackFiniteLocallyFree_toEtaleMap_comp,
          ← stackFiniteLocallyFree_toEtaleMap_add, h4, stackFiniteLocallyFree_toEtaleMap_id] }
  exact (((chernOperations_whitney Y hY).2 U (stackFiniteLocallyFree_biprod F U) F
    1 (r + 1) r hU (stackFiniteLocallyFree_biprod_unit_rank F hF) hF _ _ w
    split.shortExact).2 j m).trans (by rw [hz, zero_add])

end HodgeAtoms.Stack
