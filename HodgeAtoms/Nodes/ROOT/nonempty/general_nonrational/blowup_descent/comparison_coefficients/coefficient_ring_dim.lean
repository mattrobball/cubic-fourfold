module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings

public section

open AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- PIECE 1 -/
theorem coefficientRings_polynomial_congr {F : Type} [Field F] (Y : Scheme)
    [Y.Over (Spec (.of F))] [IsProper (Y ↘ Spec (.of F))] {d d' : ℕ} (h : d = d')
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of F))]
    [SmoothOfRelativeDimension d' (Y ↘ Spec (.of F))]
    (L : InvertibleSheaf Y) (hL : IsAmple Y L) (K : Type) [CommRing K]
    (m s : ℕ) (hms : m ≤ s) (k : {i : Fin (s + 1) // m < i.val} → ℕ) (hk : ∀ i, 2 ≤ k i) :
    (coefficientRings (F := F) Y d L hL K m s hms k hk).polynomial =
      (coefficientRings (F := F) Y d' L hL K m s hms k hk).polynomial := by
  subst h
  rfl

end HodgeAtoms
