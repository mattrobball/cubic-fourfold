module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits Bicategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

universe u v w w' x x'

namespace HodgeAtoms.Stack



/-! ### Total-category and slice-extension base change along `r : W ⟶ T` -/

















/-- Lift an isomorphism between `R`-related objects along a faithful functor `F` when every
morphism between images of `R`-related objects lifts along `F`. -/
def liftIsoOfFaithful {D E : Type*} [Category* D] [Category* E]
    (F : D ⥤ E) [F.Faithful]
    (R : D → D → Prop) (hSymm : ∀ {a b : D}, R a b → R b a)
    (hLiftHom : ∀ {a b : D}, R a b → ∀ ψ : F.obj a ⟶ F.obj b, ∃ φ : a ⟶ b, F.map φ = ψ)
    {a b : D} (hab : R a b) (ψ : F.obj a ≅ F.obj b) : a ≅ b where
  hom := (hLiftHom hab ψ.hom).choose
  inv := (hLiftHom (hSymm hab) ψ.inv).choose
  hom_inv_id := F.map_injective (by
    rw [F.map_comp, F.map_id, (hLiftHom hab ψ.hom).choose_spec,
      (hLiftHom (hSymm hab) ψ.inv).choose_spec, ψ.hom_inv_id])
  inv_hom_id := F.map_injective (by
    rw [F.map_comp, F.map_id, (hLiftHom hab ψ.hom).choose_spec,
      (hLiftHom (hSymm hab) ψ.inv).choose_spec, ψ.inv_hom_id])




section GenericSliceMap












end GenericSliceMap





end HodgeAtoms.Stack
