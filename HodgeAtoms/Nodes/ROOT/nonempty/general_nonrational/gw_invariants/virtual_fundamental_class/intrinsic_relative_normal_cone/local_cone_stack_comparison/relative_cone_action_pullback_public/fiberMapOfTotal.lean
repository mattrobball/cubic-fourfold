module

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.CategoryTheory.Groupoid.Discrete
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







/-- Fibrewise functor on strict fibres induced by a total-category functor preserving
`totalProj` on objects and vertical morphisms. -/
def fiberMapOfTotal {C : Type u} [Category.{v} C] {W T : C}
    {G : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {H : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{x, x'}}
    (M : G.CoGrothendieck ⥤ H.CoGrothendieck)
    (hObj : ∀ x : G.CoGrothendieck, (totalProj H).obj (M.obj x) = (totalProj G).obj x)
    (hLift : ∀ {V : C} {a b : G.CoGrothendieck} (φ : a ⟶ b),
      (totalProj G).IsHomLift (𝟙 V) φ → (totalProj H).IsHomLift (𝟙 V) (M.map φ))
    (V : C) :
    (totalProj G).Fiber V ⥤ (totalProj H).Fiber V :=
  Functor.Fiber.inducedFunctor
    (F := Functor.Fiber.fiberInclusion (p := totalProj G) (S := V) ⋙ M) <|
    Functor.ext_of_iso
      (NatIso.ofComponents
        (fun a => eqToIso ((hObj a.1).trans a.2))
        (fun {a b} φ => by
          have := hLift φ.1 φ.2
          change (totalProj H).map (M.map φ.1) ≫ eqToHom ((hObj b.1).trans b.2) =
            eqToHom ((hObj a.1).trans a.2) ≫ 𝟙 V
          rw [IsHomLift.fac' (totalProj H) (𝟙 V) (M.map φ.1)]
          simp))
      (fun a => (hObj a.1).trans a.2)














section GenericSliceMap












end GenericSliceMap





end HodgeAtoms.Stack
