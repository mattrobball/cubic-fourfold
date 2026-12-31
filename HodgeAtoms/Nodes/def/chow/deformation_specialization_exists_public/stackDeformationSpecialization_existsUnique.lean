module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api.chow_proper_pushforward_def
public import Mathlib.LinearAlgebra.Isomorphisms
public import HodgeAtoms.Nodes.def.chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.principalCartierChowIntersection_existsUnique

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u



/-- Localization and Cartier intersection determine a unique specialization map. -/
@[blueprint "deformation_specialization_exists"]
theorem stackDeformationSpecialization_existsUnique {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w)
    (hZ : IsSeparatedDMFiniteType Z) (hD : IsSeparatedDMFiniteType D.total)
    (ht : IsFlatMorphismDMStacks D.parameter)
    (hp : IsFlatMorphismDMStacks D.openProjection.left)
    (hpdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1) (a : ℤ) :
    let C := D.zero.toStackOver D.total
    let U := (D.zero.openComplement D.total).1
    let i := D.zero.inclusionOver D.total
    let j := (D.zero.openComplement D.total).2
    ∃! σ : rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup C.X a,
      ∃ (hC : IsSeparatedDMFiniteType C) (hU : IsSeparatedDMFiniteType U)
        (hi : IsProperMorphismDMStacks hC hD i) (hj : IsFlatMorphismDMStacks j.left)
        (hjdim : IsPureRelativeDimensionDMStacks j.left 0),
        let δ := (principalCartierChowIntersection_existsUnique hD D.zero hC hi
          D.parameter ht ⟨C.toBase, D.zero_isFibre⟩ a).exists.choose
        ∀ (x : rationalChowGroup Z.X a) (y : rationalChowGroup D.total.X (a + 1)),
          rationalChowReindex (Int.add_zero (a + 1))
              (rationalChowFlatPullback hU hD j hj 0 hjdim (a + 1) y) =
            rationalChowFlatPullback hU hZ D.openProjection hp 1 hpdim a x →
          σ x = δ y := by
  have localization := chowLocalizationSequence D.total D.zero hD
  intro C U i j
  obtain ⟨hC, hU, hi, hj, hjdim, -, hloc⟩ := localization
  obtain ⟨hdesc, hloc⟩ := hloc (a + 1)
  dsimp only at hloc
  obtain ⟨-, -, hexact, hsurj⟩ := hloc
  -- the restriction `j^*` in the reindexed form of the statement
  set restr : rationalChowGroup D.total.X (a + 1) →ₗ[ℚ] rationalChowGroup U.X (a + 1) :=
    cast (congrArg (fun d => rationalChowGroup D.total.X (a + 1) →ₗ[ℚ] rationalChowGroup U.X d)
      (Int.add_zero (a + 1))) (rationalChowFlatPullback hU hD j hj 0 hjdim (a + 1)) with hrestr_def
  have hcast : ∀ {m n : ℤ} (h : m = n)
      (f : rationalChowGroup D.total.X (a + 1) →ₗ[ℚ] rationalChowGroup U.X m)
      (y : rationalChowGroup D.total.X (a + 1)),
      rationalChowReindex h (f y) =
        cast (congrArg (fun d => rationalChowGroup D.total.X (a + 1) →ₗ[ℚ]
          rationalChowGroup U.X d) h) f y := by
    intro m n h f y
    subst h
    rfl
  have hrestr : ∀ y, rationalChowReindex (Int.add_zero (a + 1))
      (rationalChowFlatPullback hU hD j hj 0 hjdim (a + 1) y) = restr y := fun y => hcast _ _ y
  -- the supported intersection and its vanishing on `i_*`
  set δ := (principalCartierChowIntersection_existsUnique hD D.zero hC hi
    D.parameter ht ⟨C.toBase, D.zero_isFibre⟩ a).exists.choose with hδ_def
  have hδpush : δ.comp (chowProperPushforward K (a + 1) hC hD i hi) = 0 :=
    (principalCartierChowIntersection_existsUnique hD D.zero hC hi
      D.parameter ht ⟨C.toBase, D.zero_isFibre⟩ a).exists.choose_spec.1
  have hpush_eq : ∀ z, chowProperPushforward K (a + 1) hC hD i hi z =
      ((rationalChowQuotientComparison D.total hD (a + 1)).exists.choose.toLinearMap.comp
        (((rationalEquivalenceSubspace K C hC (a + 1)).mapQ
          (rationalEquivalenceSubspace K D.total hD (a + 1))
          (cyclePushforward hC hD i hi (a + 1))
          (Submodule.map_le_iff_le_comap.mp hdesc)).comp
          (rationalChowQuotientComparison C hC (a + 1)).exists.choose.symm.toLinearMap)) z := by
    intro z
    rw [chowProperPushforward_def]
  have hker : LinearMap.ker restr ≤ LinearMap.ker δ := by
    intro y hy
    rw [LinearMap.mem_ker] at hy ⊢
    obtain ⟨z, rfl⟩ := (hexact y).1 hy
    rw [← hpush_eq z]
    exact LinearMap.congr_fun hδpush z
  -- descend `δ` through the surjective restriction
  let δU : rationalChowGroup U.X (a + 1) →ₗ[ℚ] rationalChowGroup C.X a :=
    ((LinearMap.ker restr).liftQ δ hker).comp
      (restr.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hδU : ∀ y, δU (restr y) = δ y := by
    intro y
    have h1 : (restr.quotKerEquivOfSurjective hsurj).symm (restr y) =
        Submodule.Quotient.mk y := by
      rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
    show (LinearMap.ker restr).liftQ δ hker
      ((restr.quotKerEquivOfSurjective hsurj).symm (restr y)) = δ y
    rw [h1, Submodule.liftQ_apply]
  let pull := rationalChowFlatPullback hU hZ D.openProjection hp 1 hpdim a
  refine ⟨δU.comp pull, ⟨hC, hU, hi, hj, hjdim, ?_⟩, ?_⟩
  · intro δ' x y hxy
    change δU (pull x) = δ y
    rw [← hδU y, ← hrestr y, hxy]
  · rintro σ ⟨hC', hU', hi', hj', hjdim', hσ⟩
    refine LinearMap.ext fun (x : rationalChowGroup Z.X a) => ?_
    obtain ⟨y, hy⟩ := hsurj (pull x)
    have hxy : rationalChowReindex (Int.add_zero (a + 1))
        (rationalChowFlatPullback hU hD j hj 0 hjdim (a + 1) y) = pull x := by
      rw [hrestr y, hy]
    rw [hσ x y hxy, LinearMap.comp_apply, ← hy, hδU y]

end HodgeAtoms.Stack
