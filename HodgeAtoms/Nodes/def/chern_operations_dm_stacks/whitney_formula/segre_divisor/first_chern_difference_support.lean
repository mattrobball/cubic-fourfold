module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_good
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A linear map transported along an equality of the target index still kills a vector that it
killed before. -/
theorem linearMap_cast_apply_eq_zero {ι : Type*} {V : Type*} {A : ι → Type*} [AddCommGroup V]
    [Module ℚ V] [∀ i, AddCommGroup (A i)] [∀ i, Module ℚ (A i)] {a b : ι} (h : a = b)
    (hT : (V →ₗ[ℚ] A a) = (V →ₗ[ℚ] A b)) (f : V →ₗ[ℚ] A a) (x : V) (hf : f x = 0) :
    (cast hT f) x = 0 := by
  subst h
  exact hf

/-- If two invertible sheaves become isomorphic on the open complement of a closed substack `T`,
then the difference of their first Chern operations on a class is represented by a cycle pushed
forward from `T`. -/
theorem firstChernChowOperation_sub_eq_pushforward {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (T : ClosedSubstack X.X)
    (M N : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [hM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) M]
    [hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) N]
    (e : Nonempty (rationalSectionPullbackTarget (T.openComplement X).2.left
        (chowLocalizationOpenGood X T hX).1 hX.1 M ≅
      rationalSectionPullbackTarget (T.openComplement X).2.left
        (chowLocalizationOpenGood X T hX).1 hX.1 N))
    (m : ℤ) (γ : rationalChowGroup X.X m) :
    ∃ (hZ : IsDeligneMumford (T.toStackOver X).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (T.toStackOver X) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (T.toStackOver X))
      (hi : IsProperMorphismDMStacks hZ hX (T.inclusionOver X))
      (z : rationalCycleGroupDMStack (T.toStackOver X) hZ.1 hZ.2.1 hZ.2.2 (m - 1)),
      firstChernChowOperation X hX M m γ - firstChernChowOperation X hX N m γ =
        (rationalChowQuotientComparison X hX (m - 1)).exists.choose
          (Submodule.Quotient.mk
            (cyclePushforward hZ hX (T.inclusionOver X) hi (m - 1) z)) := by
  obtain ⟨hZ, hU, hi, hj, hjdim, -, h⟩ := chowLocalizationSequence X T hX
  obtain ⟨hdesc, -, -, hex, -⟩ := h (m - 1)
  obtain ⟨e⟩ := e
  have h0 : rationalChowFlatPullback hU hX (T.openComplement X).2 hj 0 hjdim (m - 1)
      (firstChernChowOperation X hX M m γ - firstChernChowOperation X hX N m γ) = 0 := by
    have h1 := firstChow_flatPullback hU hX (T.openComplement X).2 hj 0 hjdim M m γ
    have h2 := firstChow_flatPullback hU hX (T.openComplement X).2 hj 0 hjdim N m γ
    have h3 := LinearMap.congr_fun
      (@firstChernChowOperation_iso K _ _ hU _ _
        (isInvertible_rationalSectionPullbackTarget (T.openComplement X).2.left hU.1 hX.1 M hM)
        (isInvertible_rationalSectionPullbackTarget (T.openComplement X).2.left hU.1 hX.1 N hN)
        e (m + ((0 : ℕ) : ℤ)))
      (rationalChowFlatPullback hU hX (T.openComplement X).2 hj 0 hjdim m γ)
    rw [map_sub]
    exact sub_eq_zero.mpr ((cast_inj _).mp (h1.symm.trans (h3.trans h2)))
  obtain ⟨y, hy⟩ := (hex _).mp
    (linearMap_cast_apply_eq_zero (A := rationalChowGroup (T.openComplement X).1.X)
      (Int.add_zero (m - 1)) _ _ _ h0)
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
    ((rationalChowQuotientComparison (T.toStackOver X) hZ (m - 1)).exists.choose.symm y)
  refine ⟨hZ, hi, z, hy.symm.trans ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← hz]
  rfl

end HodgeAtoms.Stack
