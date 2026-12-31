module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import TauCeti.CategoryTheory.FiberedCategory.Grothendieck

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Two tests of a groupoid-valued pseudofunctor over a common object
admit a comparison above any compatible arrow of their bases. -/
theorem markedLift_triangle {F : SchPseudofunctor.{u}} (hF : IsGroupoidValued F)
    {x y z : F.CoGrothendieck} (t : x ⟶ z) (s : y ⟶ z)
    (g : x.base ⟶ y.base) (h : g ≫ s.base = t.base) :
    ∃ r : x ⟶ y, r.base = g ∧ r ≫ s = t := by
  have : ∀ S : Scheme.{u}, IsGroupoid (F.obj ⟨op S⟩) := hF
  let p := Pseudofunctor.CoGrothendieck.forget F
  have : p.IsStronglyCartesian (p.map s) s :=
    Functor.IsFiberedInGroupoids.isStronglyCartesian _ _
  let g₀ : p.obj x ⟶ p.obj y := g
  have : p.IsHomLift (p.map t) t := .map t
  obtain ⟨r, ⟨hr, e⟩, _⟩ := Functor.IsStronglyCartesian.universal_property p
    (p.map s) s g₀ (p.map t) h.symm t
  exact ⟨r, (IsHomLift.eq_of_isHomLift p g₀ r).symm, e⟩

end HodgeAtoms.Stack
