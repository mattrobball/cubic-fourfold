module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Transport of a class along an equality of degrees after a cast is transport along the
composite equality. -/
private theorem rationalChowReindex_cast {X : StackInGroupoids.{u}} {m n p : ℤ} (h₀ : m = n)
    (h₁ : n = p) (h₂ : m = p) (z : rationalChowGroup X m) :
    rationalChowReindex h₁ (cast (congrArg (rationalChowGroup X) h₀) z) =
      rationalChowReindex h₂ z := by
  subst h₀; subst h₁
  rfl

/-- Flat pullback commutes with transport along an equality of degrees. -/
theorem rationalChowFlatPullback_degree_transport {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n) {m k : ℤ} (h : m = k)
    (h' : m + (n : ℤ) = k + (n : ℤ)) (x : rationalChowGroup Y.X m) :
    rationalChowFlatPullback hX hY g hg n hn k (rationalChowReindex h x) =
      rationalChowReindex h' (rationalChowFlatPullback hX hY g hg n hn m x) := by
  subst h
  rfl

/-- The first Chern operation commutes with transport along an equality of degrees. -/
theorem firstChernChowOperation_reindex {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    {m k : ℤ} (h : m = k) (h' : m - 1 = k - 1) (x : rationalChowGroup Y.X m) :
    firstChernChowOperation Y hY L k (rationalChowReindex h x) =
      rationalChowReindex h' (firstChernChowOperation Y hY L m x) := by
  subst h
  rfl

/-- The first Chern operation of a rank-one module that is the pullback of `B` commutes with flat
pullback, in any common degree. -/
theorem firstChernChowOperation_flatPullback_reindex {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n)
    (B : StackFiniteLocallyFreeModule Y.X) (BX : StackFiniteLocallyFreeModule X.X)
    [hB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    [hBX : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale BX)]
    (e : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left B) ≅
      stackFiniteLocallyFree_toEtale BX))
    {m l : ℤ} (h₁ : m + (n : ℤ) - 1 = l) (h₂ : m - 1 + (n : ℤ) = l) (γ : rationalChowGroup Y.X m) :
    rationalChowReindex h₁ (firstChernChowOperation X hX (stackFiniteLocallyFree_toEtale BX)
        (m + (n : ℤ)) (rationalChowFlatPullback hX hY g hg n hn m γ)) =
      rationalChowReindex h₂ (rationalChowFlatPullback hX hY g hg n hn (m - 1)
        (firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale B) m γ)) := by
  obtain ⟨e⟩ := e
  obtain ⟨e'⟩ := stackFiniteLocallyFree_toEtale_pullback_iso g.left hY.1 hX.1 B
  have hinv := isInvertible_rationalSectionPullbackTarget g.left hX.1 hY.1
    (stackFiniteLocallyFree_toEtale B) hB
  have h := firstChow_flatPullback hX hY g hg n hn (stackFiniteLocallyFree_toEtale B) m γ
  have h' := (LinearMap.congr_fun (@firstChernChowOperation_iso K _ X hX _ _ hinv hBX (e' ≪≫ e)
    (m + (n : ℤ))) (rationalChowFlatPullback hX hY g hg n hn m γ)).symm.trans h
  have h₀ : m - 1 + (n : ℤ) = m + (n : ℤ) - 1 := by omega
  exact (congrArg (rationalChowReindex h₁) h').trans (rationalChowReindex_cast h₀ h₁ h₂ _)

end HodgeAtoms.Stack
