module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_equiv
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- The codimension of a nonempty closed subscheme of a smooth variety is at most the dimension
of the variety. -/
theorem codimension_le_dimension
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r n : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) : r ≤ n := by
  have hclosed (z : I.subscheme) (hz : IsClosed ({z} : Set I.subscheme)) :
      ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧ m + r = n := by
    obtain ⟨m, hm, hmr⟩ := hcodim z
    have hzX : IsClosed ({I.subschemeι z} : Set X.scheme) := by
      simpa using I.subschemeι.isClosedEmbedding.isClosedMap {z} hz
    have hcoX : Order.coheight (I.subschemeι z) = (n : ℕ∞) :=
      coheight_eq_of_isClosed_of_smoothOfRelativeDimension (f := X.over.hom) hzX
    exact ⟨m, hm, Nat.cast_injective (hmr.trans hcoX)⟩
  have : JacobsonSpace I.subscheme :=
    LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.over.hom)
  obtain ⟨z, _, hz⟩ :=
    (jacobsonSpace_iff_locallyClosed.mp ‹JacobsonSpace I.subscheme›)
      Set.univ Set.univ_nonempty isClosed_univ.isLocallyClosed
  obtain ⟨m, _, hmr⟩ := hclosed z hz
  omega

end HodgeAtoms
