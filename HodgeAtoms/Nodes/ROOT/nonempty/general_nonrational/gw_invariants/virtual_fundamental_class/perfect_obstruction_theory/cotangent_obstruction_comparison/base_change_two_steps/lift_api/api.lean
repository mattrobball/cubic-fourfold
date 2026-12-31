module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The second component of `squareZeroLiftingDiagramTwoIso` is the component of `αh'` at the
identity point. -/
theorem squareZeroLiftingDiagramTwoIso_hom_snd
    {M B : StackInGroupoids.{u}} {T T' : Scheme.{u}}
    (i : T ⟶ T') (p : StackInGroupoids.Hom M B)
    (g₁ g₂ : StackInGroupoids.Hom (schemeStack T) M)
    (h₁' h₂' : StackInGroupoids.Hom (schemeStack T') B)
    (γ₁ : Cell(schemeStack T, B; g₁.vcomp p, (schemeStackMap i).vcomp h₁'))
    (γ₂ : Cell(schemeStack T, B; g₂.vcomp p, (schemeStackMap i).vcomp h₂'))
    (αg : Cell(schemeStack T, M; g₁, g₂))
    (αh' : Cell(schemeStack T', B; h₁', h₂'))
    (hγ : Bicategory.whiskerRight (B := SchPseudofunctor.{u}) αg.hom p ≫ γ₂.hom =
      γ₁.hom ≫ Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) (schemeStackMap i) αh'.hom) :
    (squareZeroLiftingDiagramTwoIso i p g₁ g₂ h₁' h₂' γ₁ γ₂ αg αh' hγ).hom.snd =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αh' ⟨op T'⟩)).app
        (ULift.up (Discrete.mk (𝟙 T')))).hom := by
  rfl

end HodgeAtoms.Stack
