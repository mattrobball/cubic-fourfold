module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- To prove membership in a submodule of equivariant Chow homology it suffices
to treat classes represented by integral closed substacks at a single stable pair. -/
theorem equivariantChow_mem_of_mixed_fundamental
    {k : Type u} [Field k] {r : ℕ} (Z : AffineEquivariantDMStack k r)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X)) (i : ℤ)
    (a : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (S : Submodule ℚ (EquivariantChowGroup Z i))
    (h : ∀ W : IntegralSubstack.IntegralClosedSubstack
          (a.mixed (stackActionQuotientForget _ Z.stack Z.action)),
      W.dimension = WithBot.some ((i + a.pair.dimension - r : ℤ).toNat : ℕ∞) ∧
        0 ≤ i + (a.pair.dimension : ℤ) - r →
      (equivariantChowEval Z i hZ a).symm
        (closedSubstackFundamentalChowClass _ ((Z.comparisons i).mixedDM a) W.W
          (i + a.pair.dimension - r)) ∈ S)
    (x : EquivariantChowGroup Z i) : x ∈ S := by
  classical
  let X := a.mixed (stackActionQuotientForget _ Z.stack Z.action)
  let hX := (Z.comparisons i).mixedDM a
  let d : ℤ := i + a.pair.dimension - r
  let I := {W : IntegralSubstack.IntegralClosedSubstack X //
    W.dimension = WithBot.some (d.toNat : ℕ∞) ∧ 0 ≤ d}
  let e := (rationalChowQuotientComparison X hX d).exists.choose
  let ev := equivariantChowEval Z i hZ a
  let π : (I →₀ ℚ) →ₗ[ℚ] EquivariantChowGroup Z i :=
    ev.symm.toLinearMap.comp
      (e.toLinearMap.comp (rationalEquivalenceSubspace k X hX d).mkQ)
  have hπ (v : I →₀ ℚ) : π v ∈ S := by
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact S.zero_mem
    | add v w hv hw => rw [map_add]; exact S.add_mem hv hw
    | single W b =>
      rw [← Finsupp.smul_single_one, map_smul]
      apply S.smul_mem
      have hw := h W.val W.property
      rw [closedSubstackFundamentalChowClass_eq_quotient_single hX W.val d W.property] at hw
      exact hw
  obtain ⟨v, hv⟩ := (rationalEquivalenceSubspace k X hX d).mkQ_surjective (e.symm (ev x))
  have he : π v = x := by
    change ev.symm (e ((rationalEquivalenceSubspace k X hX d).mkQ v)) = x
    rw [hv, e.apply_symm_apply, ev.symm_apply_apply]
  exact he ▸ hπ v

end HodgeAtoms.Stack
