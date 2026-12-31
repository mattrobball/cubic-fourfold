module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Equal relative dimensions give the same polynomial and finite homogeneous coefficient
subrings. -/
theorem coefficientRings_subrings_congr
    {F : Type} [Field F] (Y : Scheme)
    [Y.Over (Spec (.of F))] [IsProper (Y ↘ Spec (.of F))]
    (d d' : ℕ) [SmoothOfRelativeDimension d (Y ↘ Spec (.of F))]
    [SmoothOfRelativeDimension d' (Y ↘ Spec (.of F))] (hd : d = d')
    (L : InvertibleSheaf Y) (hL : IsAmple Y L)
    (K : Type) [CommRing K]
    (m s : ℕ) (hms : m ≤ s)
    (k : {i : Fin (s + 1) // m < i.val} → ℕ) (hk : ∀ i, 2 ≤ k i) :
    (coefficientRings (F := F) Y d L hL K m s hms k hk).polynomial =
        (coefficientRings (F := F) Y d' L hL K m s hms k hk).polynomial ∧
      (coefficientRings (F := F) Y d L hL K m s hms k hk).finiteHomogeneous =
        (coefficientRings (F := F) Y d' L hL K m s hms k hk).finiteHomogeneous := by
  subst hd
  exact ⟨rfl, rfl⟩

end HodgeAtoms
