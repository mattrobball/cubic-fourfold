module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "Modules" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

/-- Unfolding characterization of `bfLiftConditions`. -/
theorem bfLiftConditions_iff
    {D : Type*} [Category D] [Preadditive D] {E K J J' : D} {P : Type*}
    (f : E ⟶ K) (ω : K ⟶ J') (original : Nonempty P → AddTorsor (K ⟶ J) P) :
    bfLiftConditions f ω original ↔
      (f ≫ ω = 0 ↔ Nonempty P) ∧
        ∀ h : Nonempty P,
          let oldAction : (K ⟶ J) → P → P := by
            letI := original h
            exact fun m x => m +ᵥ x
          ∃ action : AddTorsor (E ⟶ J) P,
            letI := action
            ∀ m x, oldAction m x = (f ≫ m) +ᵥ x := by
  rfl

local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening

local notation "BaseChanged" p:max h:max => twoFibreProductStack p h

set_option hygiene false in
set_option quotPrecheck false in
local notation "Projection" p:max h:max T:max =>
  (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h :
    StackInGroupoids.Hom (BaseChanged p h) (schemeStack T))

set_option hygiene false in
set_option quotPrecheck false in
local notation "DiagonalBase" p:max h:max T:max =>
  twoFibreProductStack (X := BaseChanged p h) (Y := schemeStack T) (Z := BaseChanged p h)
    (Projection p h T) (Projection p h T)

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding characterization of `bfSquareZeroLiftConditions`. -/
theorem bfSquareZeroLiftConditions_iff
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T') (hi : Thickening i)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation p)
    (C : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := schemeStack T')
      (Projection p h' T'))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    (AΔ : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := DiagonalBase p h' T')
      (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) (Projection p h' T')))
    [HasDerivedCategory.{u + 1} (Modules (BaseChanged p h'))]
    [HasDerivedCategory.{u + 1} (Modules (schemeStack T))]
    {E₀ : DerivedCategory (Modules (schemeStack T))}
    (f : E₀ ⟶ (squareZeroBaseChangedCotangent (X := X) (S := S) hX hS i p hp g h' γ A C).1) :
    bfSquareZeroLiftConditions hX hS i hi p hp g h' γ A C B AΔ f ↔
      let P := squareZeroObstructionAndExtensions (X := X) (S := S) hX hS i hi p hp g h' γ A C B AΔ
      bfLiftConditions (D := DerivedCategory (Modules (schemeStack T)))
        (P := P.2.1) f P.2.2.1 P.2.2.2.2.1 := by
  rfl

end HodgeAtoms
