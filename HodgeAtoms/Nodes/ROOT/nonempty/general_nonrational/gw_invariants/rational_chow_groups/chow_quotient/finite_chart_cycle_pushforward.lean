module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_off_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_degree_stabilizer_formula
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Analysis.RCLike.Basic

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TensorProduct Order

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

open Classical in
/-- For a finite representable map, compute a pushforward coefficient using the
degrees of the full field fibres of the reduced cycle supports. -/
@[blueprint "stack_finite_chart_cycle_pushforward"]
theorem cyclePushforward_coefficient_finite {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S)
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (p : StackOver.Hom S X) (hp : IsProperMorphismDMStacks hS hX p)
    (k : ℤ)
    (e : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ≃ₗ[ℚ] (ℚ ⊗[ℤ] cyclesOfDimension X.X k))
    (he : ∀ (W : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.1.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t →
      IsRepresentableWith (HoldsViaSome @Surjective) t →
      ∃ (ξ : StackPoints X.X) (α : cyclesOfDimension X.X k),
        closure {ξ} = Set.range (StackPoints.ofScheme
          (t.vcomp (ClosedSubstack.inclusionOver X W.1.W).left)) ∧
        (∀ η : StackPoints X.X, closure {η} = closure {ξ} → η = ξ) ∧
        (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints X.X)) ℤ) =
          Function.locallyFinsuppWithin.single ξ 1 ∧
        e (Finsupp.single W 1) = (1 : ℚ) ⊗ₜ[ℤ] α)
    (hfin : IsRepresentableWith
          (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
            ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
          p.left)
    (z : rationalCycleGroupDMStack S hS.1 hS.2.1 hS.2.2 k)
        (F : Type u) [Field F]
        (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X) :
      let η := StackPoints.ofScheme r (IsLocalRing.closedPoint F)
      (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) η = m ∧ (m : ℤ) = k) →
      rationalCyclePointCoefficient η (e (cyclePushforward hS hX p hp k z)) =
        ∑ D ∈ z.support, (finitePointFiberDegree
          ((ClosedSubstack.inclusionOver S D.1.W).left.vcomp p.left) r : ℚ) * z D := by
  intro η hη
  have key : ∀ D : {W : IntegralClosedSubstack S //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      rationalCyclePointCoefficient η (e (cyclePushforward hS hX p hp k (Finsupp.single D 1))) =
        (finitePointFiberDegree
          ((ClosedSubstack.inclusionOver S D.1.W).left.vcomp p.left) r : ℚ) := by
    intro D
    obtain ⟨V, q, d, hq, hfac, hdense, hd, hpush, hzero⟩ :=
      cyclePushforward_single_spec hS hX p hp k D
    obtain ⟨U, t, ht, hts⟩ := V.etaleAtlas_exists
    by_cases hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
    · obtain ⟨ξ, α, hξ, huniq, hα, heV⟩ := he ⟨V, hV⟩ U t ht hts
      have hαη : (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints X.X)) ℤ) η =
          if η = ξ then 1 else 0 := by
        rw [hα]
        simp [Function.locallyFinsuppWithin.single_apply]
      have hcoef : rationalCyclePointCoefficient η (e (Finsupp.single ⟨V, hV⟩ 1)) =
          if η = ξ then 1 else 0 := by
        rw [heV, rationalCyclePointCoefficient_tmul, mul_one, hαη]
        split_ifs <;> simp
      have hsingle : (Finsupp.single (⟨V, hV⟩ : {W : IntegralClosedSubstack X //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
          ((d : ℚ) * (genericStabilizerOrder X V : ℚ) / (genericStabilizerOrder S D.1 : ℚ))) =
          ((d : ℚ) * (genericStabilizerOrder X V : ℚ) / (genericStabilizerOrder S D.1 : ℚ)) •
            Finsupp.single ⟨V, hV⟩ (1 : ℚ) := by
        simp
      rw [hpush hV, hsingle, map_smul, map_smul, hcoef]
      by_cases hc : closure {η} =
          Set.range (StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver X V.W).left))
      · have hηξ : η = ξ := huniq η (hc.trans hξ.symm)
        obtain ⟨hfinq, rV, _, hrV, hdeg⟩ := finitePointFiberDegree_reduced_image p D.1 V q hfac hfin
          U t ht hts F r hc
        have hform := genericFiberDegree_mul_stabilizer D.1 V q hq hdense
          (D.2.1.trans hV.1.symm) hfinq d hd F rV hrV
        have hpos : (genericStabilizerOrder S D.1 : ℚ) ≠ 0 := by
          exact_mod_cast (genericStabilizerOrder_pos S D.1).ne'
        rw [ite_eq_left hηξ, hdeg, smul_eq_mul, mul_one, div_eq_iff hpos]
        exact_mod_cast hform.symm
      · have hηξ : η ≠ ξ := fun h => hc (by rw [h]; exact hξ)
        have h0 := finitePointFiberDegree_eq_zero_off_generic p D.1 V q hq hfac hdense k D.2
          U t ht hts F r hη (fun h => hc h.2)
        rw [ite_eq_right hηξ, h0]
        simp
    · have h0 := finitePointFiberDegree_eq_zero_off_generic p D.1 V q hq hfac hdense k D.2
        U t ht hts F r hη (fun h => hV ⟨h.1, D.2.2⟩)
      rw [hzero hV, h0]
      simp
  let L : rationalCycleGroupDMStack S hS.1 hS.2.1 hS.2.2 k →ₗ[ℚ] ℚ :=
    (rationalCyclePointCoefficient η).comp
      (e.toLinearMap.comp (cyclePushforward hS hX p hp k))
  have hL : ∀ D, L (Finsupp.single D 1) =
      (finitePointFiberDegree ((ClosedSubstack.inclusionOver S D.1.W).left.vcomp p.left) r : ℚ) :=
    key
  change L z = _
  conv_lhs => rw [← Finsupp.sum_single z]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  have hs : Finsupp.single D (z D) = z D • Finsupp.single D (1 : ℚ) := by simp
  rw [hs, map_smul, hL, smul_eq_mul, mul_comm]

end HodgeAtoms.Stack
