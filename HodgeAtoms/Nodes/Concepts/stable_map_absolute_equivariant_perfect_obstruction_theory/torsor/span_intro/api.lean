module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.span
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.span
public section
open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory
namespace HodgeAtoms
/-- Prove the transport law pointwise using the three face equalities. -/
theorem spanTransportCocycle_intro
    {S : Type*} [Bicategory S] {P Z R D : S} {E : Type*} [Category* E]
    (c : P ⟶ Z) (a b : R ⟶ P) (χ : a ≫ c ≅ b ≫ c)
    (V : (D ⟶ P) → E) (path path' : ∀ l : D ⟶ R, V (l ≫ b) ⟶ V (l ≫ a))
    (hp : ∀ l, path l = path' l) :
    (∀ (i j k : D ⟶ R)
      (h₀ : (i ≫ a) = (k ≫ a)) (h₁ : (i ≫ b) = (j ≫ a)) (h₂ : (j ≫ b) = (k ≫ b)),
      let cell (l : D ⟶ R) :=
        (associator l a c) ≪≫ whiskerLeftIso l χ ≪≫ (associator l b c).symm
      cell i ≪≫ whiskerRightIso (eqToIso h₁) c ≪≫ cell j ≪≫ whiskerRightIso (eqToIso h₂) c =
        whiskerRightIso (eqToIso h₀) c ≪≫ cell k →
      path' j ≫ eqToHom (congrArg V h₁.symm) ≫ path' i ≫ eqToHom (congrArg V h₀) =
        eqToHom (congrArg V h₂) ≫ path' k) →
    SpanTransportCocycle c a b χ V path := by
  rw [funext hp]
  exact fun h => h
end HodgeAtoms
