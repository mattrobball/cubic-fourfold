module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Open restriction is bijective on rational Chow groups over any field `K` in any degree
where the closed complement has no integral closed substacks. -/
@[blueprint "eg_pair_open_restriction_over_field"]
theorem stackChowOpenRestriction_bijective_overField
    {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsSeparatedDMFiniteType X)
    (Z : ClosedSubstack X.X) (k : ℤ)
    (noCycles : ∀ W : IntegralClosedSubstack (Z.toStackOver X),
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) → ¬ 0 ≤ k) :
    let U := (Z.openComplement X).1
    let j := (Z.openComplement X).2
    ∃ (hU : IsSeparatedDMFiniteType U) (hj : IsFlatMorphismDMStacks j.left)
      (hjdim : IsPureRelativeDimensionDMStacks j.left 0),
      Function.Bijective ((rationalChowReindex (X := U.X) (Int.add_zero k)).comp
        (rationalChowFlatPullback hU hX j hj 0 hjdim k)) := by
  dsimp only
  obtain ⟨hZ, hU, hi, hj, hjdim, _, allDegrees⟩ := chowLocalizationSequence X Z hX
  obtain ⟨hdesc, _, _, hexact, hsurj⟩ := allDegrees k
  have zeroCycle (a : rationalCycleGroupDMStack (Z.toStackOver X)
      hZ.1 hZ.2.1 hZ.2.2 k) : a = 0 :=
    Finsupp.ext fun W => (noCycles W.val W.property.1 W.property.2).elim
  let eZ := (rationalChowQuotientComparison (Z.toStackOver X) hZ k).exists.choose
  have vanishing : Subsingleton (rationalChowGroup (Z.toStackOver X).X k) := by
    refine ⟨fun a b => eZ.symm.injective ?_⟩
    let mk := (rationalEquivalenceSubspace K (Z.toStackOver X) hZ k).mkQ
    obtain ⟨x, hx⟩ := (rationalEquivalenceSubspace K (Z.toStackOver X) hZ k).mkQ_surjective
      (eZ.symm a)
    obtain ⟨y, hy⟩ := (rationalEquivalenceSubspace K (Z.toStackOver X) hZ k).mkQ_surjective
      (eZ.symm b)
    exact hx.symm.trans ((congrArg mk ((zeroCycle x).trans (zeroCycle y).symm)).trans hy)
  let U := (Z.openComplement X).1
  let j := (Z.openComplement X).2
  let target := (rationalChowReindex (X := U.X) (Int.add_zero k)).comp
    (rationalChowFlatPullback hU hX j hj 0 hjdim k)
  have castChowMap_apply (m n : ℤ) (h : m = n)
      (f : rationalChowGroup X.X k →ₗ[ℚ] rationalChowGroup U.X m)
      (x : rationalChowGroup X.X k) :
      (cast (congrArg (fun d =>
        rationalChowGroup X.X k →ₗ[ℚ] rationalChowGroup U.X d) h) f) x =
        (LinearEquiv.cast (R := ℚ) (M := rationalChowGroup U.X) h) (f x) := by
    cases h
    rfl
  have target_eq : target = cast (congrArg (fun d =>
      rationalChowGroup X.X k →ₗ[ℚ] rationalChowGroup U.X d) (Int.add_zero k))
      (rationalChowFlatPullback hU hX j hj 0 hjdim k) := by
    apply LinearMap.ext
    intro x
    simpa [target, rationalChowReindex] using
      (castChowMap_apply (k + 0) k (Int.add_zero k)
        (rationalChowFlatPullback hU hX j hj 0 hjdim k) x).symm
  refine ⟨hU, hj, hjdim, ?_, ?_⟩
  · intro x y eq
    have hzero : target (x - y) = 0 := by rw [map_sub, eq, sub_self]
    have hres : (cast (congrArg (fun d =>
        rationalChowGroup X.X k →ₗ[ℚ] rationalChowGroup U.X d) (Int.add_zero k))
        (rationalChowFlatPullback hU hX j hj 0 hjdim k)) (x - y) = 0 := by
      rw [← target_eq]
      exact hzero
    obtain ⟨z, hz⟩ := (hexact (x - y)).mp hres
    have hz0 : z = 0 := vanishing.elim z 0
    rw [hz0, map_zero] at hz
    exact sub_eq_zero.mp hz.symm
  · change Function.Surjective (fun x => target x)
    rw [target_eq]
    exact hsurj

end HodgeAtoms.Stack
