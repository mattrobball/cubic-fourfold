module

public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_theory

/-!
# Finite sums and homogeneous classes in localized equivariant Chow
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- Tensoring with a fixed coefficient commutes with finite sums. -/
theorem localizedTmul_sum {k : Type} [Field k] {r : ℕ} {J₀ : Type*} (s : Finset J₀)
    (X : AffineEquivariantDMStack k r) (b : Localization (equivariantChowDenominators r))
    (y : J₀ → equivariantChowTotalModule X) :
    LocalizedEquivariantChow.tmul X b (∑ c ∈ s, y c) =
      ∑ c ∈ s, LocalizedEquivariantChow.tmul X b (y c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LocalizedEquivariantChow.tmul_zero X b
  | insert c s hc ih =>
    rw [Finset.sum_insert hc, Finset.sum_insert hc, LocalizedEquivariantChow.tmul_add, ih]

/-- Proper pushforward of a homogeneous class in localized equivariant Chow. -/
theorem localizedPushforward_homogeneous {k : Type} [Field k] {r : ℕ}
    (X Y : AffineEquivariantDMStack k r) (f : X.action.action ⟶ Y.action.action)
    (hf : IsProperMorphismDMStacks X.isDM Y.isDM
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
        X.stack X.action Y.stack Y.action f))
    (v : ℤ) (y : EquivariantChowGroup X v) :
    localizedEquivariantChowPushforward X Y f hf (localizedHomogeneousChowClass X v y) =
      LocalizedEquivariantChow.tmul Y 1 (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Y j) v
        (equivariantChowPushforward X Y f hf v y)) := by
  rw [localizedHomogeneousChowClass_eq, localizedEquivariantChowPushforward_tmul]
  exact congrArg (LocalizedEquivariantChow.tmul Y 1) (equivariantChowTotalMap_lof X Y id
    (equivariantChowPushforward X Y f hf) v y)

/-- If the values of one endomorphism on a family are those of an invertible one on another family,
then the inverse takes the value on the first sum to the second sum. -/
theorem symm_apply_sum_eq {R L J₀ : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (s : Finset J₀) (e : L ≃ₗ[R] L) (n₀ n₁ : L →ₗ[R] L) (he : e.toLinearMap = n₀) (y x : J₀ → L)
    (h : ∀ c, n₁ (y c) = n₀ (x c)) : e.symm (n₁ (∑ c ∈ s, y c)) = ∑ c ∈ s, x c := by
  subst he
  rw [LinearEquiv.symm_apply_eq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun c _ => h c

/-- The truncated restricted obstruction arrow on a summand is the full one followed by the
truncation map. -/
theorem truncated_summand_arrow {X Y : StackInGroupoids} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {K L : DerivedCategory (DifferentialStackModules X)}
    {M N : DerivedCategory (DifferentialStackModules Y)} (φ : K ⟶ L)
    (φ' : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L)
    (h : φ' = φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app L)
    (s : M ⟶ (dmStackDerivedPullback g hX hY).obj K)
    (cot : (dmStackDerivedPullback g hX hY).obj L ⟶ N) :
    s ≫ dmTruncatedPullback g hX hY φ' ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map cot =
      (s ≫ (dmStackDerivedPullback g hX hY).map φ ≫ cot) ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app N := by
  subst h
  rw [dmTruncatedPullback_comp_truncGEπ, Category.assoc, Category.assoc, Category.assoc]
  exact congrArg (fun w => s ≫ (dmStackDerivedPullback g hX hY).map φ ≫ w)
    ((DerivedCategory.TStructure.t.truncGEπ (-1)).naturality cot).symm

end HodgeAtoms
