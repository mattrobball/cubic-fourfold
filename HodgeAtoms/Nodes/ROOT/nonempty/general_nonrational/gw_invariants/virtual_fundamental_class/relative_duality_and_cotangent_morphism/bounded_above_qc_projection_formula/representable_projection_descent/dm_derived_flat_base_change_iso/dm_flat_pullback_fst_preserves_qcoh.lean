module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- Pullback along the first projection `p : X ×_S T → X` of the 2-fibre square
preserves quasi-coherent cohomology on the small étale derived categories when
`g : T → S` is representable with flat projections. -/
@[blueprint "dm_flat_pullback_fst_preserves_qcoh"]
theorem dmFlatPullbackFstPreservesQcoh
    {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g))
    (hgFlat : IsRepresentableWith (HoldsViaSome @Flat) g)
    (K : DerivedCategory (SheafOfModules.{u + 1} (O(X))))
    (hK : ∀ i : ℤ, SheafOfModules.isQuasicoherent (O(X))
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(X))) i).obj K)) :
    ∀ i : ℤ, SheafOfModules.isQuasicoherent (O(twoFibreProductStack f g))
      ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (O(twoFibreProductStack f g))) i).obj
        ((dmStackDerivedPullback (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g)
          hX hP).obj K)) := by
  intro i
  unfold DerivedCategory.homologyFunctor at hK ⊢
  rw [dmStackDerivedPullback_eq]
  exact stacksTag08F4DerivedPullbackQcoh (Y := twoFibreProductStack f g)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) hX hP K hK i

end HodgeAtoms.Stack
