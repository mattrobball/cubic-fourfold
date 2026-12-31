module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.EtaleLocalSection

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u

/-- A smooth morphism admits an etale-local section over any point of its image.
This is Stacks 055U. No requirement that the section pass through the originally
chosen source point is made. -/
@[blueprint "marked_curve_family_fppf_recognition.etale_locally.smooth_etale_section"]
theorem exists_etale_section_of_smooth {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] (x : X) :
    ∃ (W : Scheme.{u}) (hW : W ⟶ S) (_ : Etale hW) (w : W), hW w = f x ∧
      ∃ σ : W ⟶ X, σ ≫ f = hW := by
  obtain ⟨W, σ, hσ⟩ := Stacks.AlgebraicGeometry.exists_etaleNeighborhood_lift_of_smooth f (f x) ⟨x, rfl⟩
  exact ⟨W.scheme, W.toBase, inferInstance, W.point, W.map_point, σ, hσ⟩

end HodgeAtoms.Stack
