module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.weight_eigenspace

@[expose] public section

open TauCeti TauCeti.Hodge
open scoped DirectSum TensorProduct

universe u

namespace HodgeAtoms

/-- A vector on which every point `z` of the Hodge circle acts by `z ^ w` lies in the sum of the
pieces `W^{p, p - w}`; for `w = 0` these are the diagonal pieces. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_diagonal.circle_fixed_diagonal"]
theorem circleWeightActionFixed_mem_diagonal
    {W : Type u} [AddCommGroup W] [Module ℂ W]
    {ω : TauCeti.Hodge.Conjugation W}
    (D : CircleAction.Bigrading W ω) (w : ℤ) (x : W)
    (hx : ∀ z : Circle, D.complexWeightAction z x = ((z : ℂ) ^ w) • x) :
    x ∈ ⨆ p : ℤ, D.piece (p, p - w) := by
  classical
  let z₀ : Circle := Circle.exp 1
  let f : ⨁ pq, D.piece pq :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap D.piece) D.isInternal).symm x
  have hfx : DirectSum.coeLinearMap D.piece f = x :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap D.piece) D.isInternal).apply_symm_apply x
  let c : ℤ × ℤ → ℂ := fun pq => (z₀ : ℂ) ^ (pq.1 - pq.2) - (z₀ : ℂ) ^ w
  let m : ∀ pq, D.piece pq →ₗ[ℂ] D.piece pq := fun pq => c pq • LinearMap.id
  let g : ⨁ pq, D.piece pq := DFinsupp.mapRange.linearMap m f
  have hL : ∀ u : ⨁ pq, D.piece pq,
      DirectSum.coeLinearMap D.piece (DFinsupp.mapRange.linearMap m u) =
        D.complexWeightAction z₀ (DirectSum.coeLinearMap D.piece u) -
          (z₀ : ℂ) ^ w • DirectSum.coeLinearMap D.piece u := by
    intro u
    induction u using DirectSum.induction_on with
    | zero => simp
    | of pq y =>
        have hmr : DFinsupp.mapRange.linearMap m
            (DirectSum.of (fun pq => D.piece pq) pq y) =
            DirectSum.of (fun pq => D.piece pq) pq (c pq • y) := by
          change DFinsupp.mapRange (fun pq => m pq) (fun pq => map_zero (m pq))
            (DFinsupp.single pq y) = DFinsupp.single pq (c pq • y)
          rw [DFinsupp.mapRange_single]
          rfl
        rw [hmr, DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of,
          D.complexWeightAction_apply_of_mem z₀ y.2]
        simp only [c, sub_smul, Submodule.coe_sub, Submodule.coe_smul]
    | add a b ha hb =>
        simp only [map_add, ha, hb, smul_add]
        abel
  have hg0 : g = 0 := by
    apply D.isInternal.injective
    change DirectSum.coeLinearMap D.piece (DFinsupp.mapRange.linearMap m f) =
      DirectSum.coeLinearMap D.piece 0
    rw [map_zero, hL f, hfx, hx z₀, sub_self]
  have hfzero : ∀ pq : ℤ × ℤ, pq.1 - pq.2 ≠ w → f pq = 0 := by
    intro pq hpq
    have hcomp : c pq • (f pq) = 0 := by
      have := congrArg (fun u : ⨁ pq, D.piece pq => u pq) hg0
      simpa [g, m, DFinsupp.mapRange_apply] using this
    have hc : c pq ≠ 0 := fun h0 => hpq (circleExpOne_zpow_injective (sub_eq_zero.1 h0))
    exact (smul_eq_zero.1 hcomp).resolve_left hc
  have hxsum : x = ∑ pq ∈ DFinsupp.support f, (f pq : W) := by
    rw [← hfx]
    exact DirectSum.coeLinearMap_eq_dfinsuppSum _ _
  rw [hxsum]
  refine Submodule.sum_mem _ fun pq _ => ?_
  by_cases hw : pq.1 - pq.2 = w
  · obtain ⟨p, q⟩ := pq
    have hpq : (p, q) = (p, p - w) := Prod.ext rfl (by omega)
    rw [hpq]
    exact Submodule.mem_iSup_of_mem p (f (p, p - w)).2
  · rw [hfzero pq hw]
    simp

end HodgeAtoms
