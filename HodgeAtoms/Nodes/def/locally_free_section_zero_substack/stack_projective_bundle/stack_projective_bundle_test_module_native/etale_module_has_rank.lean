module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
A sheaf of modules on the small étale site has étale module rank `r` when it admits rank-`r`
local frames on a cover of the terminal sheaf.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A rank-r bundle on the small étale site admits rank-r frames on a cover of the terminal sheaf. -/
def EtaleModuleHasRank {Y : SchPseudofunctor.{u}}
    (F : SheafOfModules.{u + 1} (structureSheaf Y)) (r : ℕ) : Prop :=
  ∃ q : F.LocalGeneratorsData.{u + 1}, q.IsLocallyFreeData ∧
    ∀ i, Nonempty ((q.generators i).I ≃ Fin r)

end HodgeAtoms.Stack
