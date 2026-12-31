module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.algebra
public section
open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory
namespace HodgeAtoms
/-- Composition law for contravariant transport on a span with a comparison cell. -/
def SpanTransportCocycle
    {S : Type*} [Bicategory S] {P Z R D : S} {E : Type*} [Category* E]
    (c : P ⟶ Z) (a b : R ⟶ P) (χ : a ≫ c ≅ b ≫ c)
    (V : (D ⟶ P) → E) (path : ∀ l : D ⟶ R, V (l ≫ b) ⟶ V (l ≫ a)) : Prop :=
    let cell (l : D ⟶ R) :=
      (associator l a c) ≪≫ whiskerLeftIso l χ ≪≫ (associator l b c).symm
    let w := fun {x y : D ⟶ P} (h : x = y) => whiskerRightIso (eqToIso h) c
    ∀ (i j k : (D ⟶ R))
      (h₀ : (i ≫ a) = (k ≫ a)) (h₁ : (i ≫ b) = (j ≫ a)) (h₂ : (j ≫ b) = (k ≫ b)),
      cell i ≪≫ w h₁ ≪≫ cell j ≪≫ w h₂ = w h₀ ≪≫ cell k →
      path j ≫ eqToHom (congrArg V h₁.symm) ≫ path i ≫ eqToHom (congrArg V h₀) =
        eqToHom (congrArg V h₂) ≫ path k

/-- Transport along an edge of a span with specified projections and cell. -/
def IsSpanTransportEdge
    {S : Type*} [Bicategory S] {P Z R D : S} {E : Type*} [Category* E]
    (c : P ⟶ Z) (a b : R ⟶ P) (χ : a ≫ c ≅ b ≫ c)
    (V : (D ⟶ P) → E) (path : ∀ l : D ⟶ R, V (l ≫ b) ⟶ V (l ≫ a))
    (x y : D ⟶ P) (z : x ≫ c ≅ y ≫ c) {N : E} (r : N ⟶ V y) (v : N ⟶ V x) : Prop :=
    let cell (l : D ⟶ R) :=
      (associator l a c) ≪≫ whiskerLeftIso l χ ≪≫ (associator l b c).symm
    let w := fun {x y : D ⟶ P} (h : x = y) => whiskerRightIso (eqToIso h) c
    ∃ k : D ⟶ R, ∃ (p : x = k ≫ a) (q : y = k ≫ b),
      w p ≪≫ cell k = z ≪≫ w q ∧ v ≫ eqToHom (congrArg V p) = r ≫ eqToHom (congrArg V q) ≫ path k

/-- Compare transports along maps to an arbitrary span with a cell and cocycle. -/
theorem kernelTriangleOverMaps
    {S : Type*} [Bicategory S] {P Z R D : S} {E : Type*} [Category* E]
    (c : P ⟶ Z) (a b : R ⟶ P) (χ : a ≫ c ≅ b ≫ c)
    (V : (D ⟶ P) → E) (path : ∀ l : D ⟶ R, V (l ≫ b) ⟶ V (l ≫ a)) :
    let cell (l : D ⟶ R) :=
      (associator l a c) ≪≫ whiskerLeftIso l χ ≪≫ (associator l b c).symm
    SpanTransportCocycle c a b χ V path →
    ∀ (i : (D ⟶ R)) (y : (D ⟶ P))
      (za : Iso (((i ≫ a)) ≫ c) ((y ≫ c)))
      (zb : Iso (((i ≫ b)) ≫ c) ((y ≫ c)))
      {N : E}
      (r : N ⟶ V y)
      (va : N ⟶ V (i ≫ a))
      (vb : N ⟶ V (i ≫ b)),
    cell i ≪≫ zb = za →
    IsSpanTransportEdge c a b χ V path (i ≫ a) y za r va →
    IsSpanTransportEdge c a b χ V path (i ≫ b) y zb r vb →
    va = vb ≫ path i := by
  intro cell he i y za zb N r va vb hcell ha hb
  let w := fun {x y : D ⟶ P} (h : x = y) => whiskerRightIso (eqToIso h) c
  let A (m : (D ⟶ R)) : (D ⟶ P) := (m ≫ a)
  let B (m : (D ⟶ R)) : (D ⟶ P) := (m ≫ b)
  let F (f : D ⟶ P) : D ⟶ Z := f ≫ c
  refine kernelTriangle_transport A B F V (@w)
    (by
      intro x y z p q
      subst y z
      apply Iso.ext
      change (𝟙 x ▷ c) ≫ (𝟙 x ▷ c) = (𝟙 x ▷ c)
      rw [Bicategory.id_whiskerRight, Category.id_comp])
    cell path he i y za zb r va vb
    hcell ha hb


end HodgeAtoms
