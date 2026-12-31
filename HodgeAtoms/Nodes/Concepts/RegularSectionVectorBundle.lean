module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

/-!
# Regular sections of algebraic vector bundles

For a section of a rank-`r` locally free sheaf, regularity means that at every point where the
section vanishes, its coordinates in a local frame form a regular sequence in the local ring.
The stalk formulation below asks for a rank-`r` basis in which the coordinates form a regular
sequence, matching the existence of a suitable local frame.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

/-- A global section of a rank-`r` locally free sheaf is regular when, at every point where its
value in the residue-field fiber vanishes, there is a basis of the stalk in which the coordinates
of its germ form a regular sequence in the local ring. -/
@[blueprint "change.c6ba133c35effcc0324b7386"]
noncomputable def regularSectionVectorBundle
    {X : Scheme.{u}} (r : ℕ) (E : X.Modules)
    (hE : Scheme.Modules.isFiniteLocallyFree X E)
    (hRank : ∀ x : X,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨E, hE⟩ x = r)
    (s : Γ(E, ⊤)) : Prop := by
  let _ := hRank
  exact ∀ x : X,
    (∀ (b : Module.Basis (Fin r) (X.presheaf.stalk x) (E.presheaf.stalk x)),
      ∀ i : Fin r, IsLocalRing.residue (X.presheaf.stalk x)
        (b.repr (E.presheaf.germ ⊤ x (by simp) s) i) = 0) →
    ∃ (b : Module.Basis (Fin r) (X.presheaf.stalk x) (E.presheaf.stalk x)),
      RingTheory.Sequence.IsRegular (X.presheaf.stalk x)
        (List.ofFn fun i : Fin r =>
          b.repr (E.presheaf.germ ⊤ x (by simp) s) i)

