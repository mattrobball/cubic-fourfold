module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public section

open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

/-- A closed point of the center detects the difference of relative dimensions. -/
theorem relativeDimensions_of_center_coheight
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    ∃ n : ℕ, r ≤ n ∧ SmoothOfRelativeDimension n X.over.hom ∧
      SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom) := by
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective X.over.hom := X.projective
  letI : CompactSpace I.subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (I.subschemeι ≫ X.over.hom)
  obtain ⟨z, -, hz⟩ := (isClosed_univ : IsClosed (Set.univ : Set I.subscheme)).exists_closed_singleton
    Set.univ_nonempty
  have hz' : IsClosed ({I.subschemeι z} : Set X.scheme) := by
    simpa only [Set.image_singleton] using
      (IsClosedImmersion.isClosedEmbedding I.subschemeι).isClosedMap _ hz
  obtain ⟨n, hn⟩ := Smooth.exists_smoothOfRelativeDimension X.over.hom
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension (I.subschemeι ≫ X.over.hom)
  obtain ⟨m, hm, hmr⟩ := codimension z
  rw [SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
    (f := I.subschemeι ≫ X.over.hom) (d := d) z hz] at hm
  rw [SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
    (f := X.over.hom) (d := n) _ hz'] at hmr
  have h1 : m = d := WithTop.coe_injective hm
  have h2 : m + r = n := WithTop.coe_injective hmr
  refine ⟨n, by omega, hn, ?_⟩
  rw [show n - r = d by omega]
  exact hd

end HodgeAtoms
