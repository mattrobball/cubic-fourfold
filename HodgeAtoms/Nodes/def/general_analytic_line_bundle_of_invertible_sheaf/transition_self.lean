module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens

namespace HodgeAtoms

/-- An algebraic transition from a frame to itself evaluates to one. -/
@[blueprint "def.general_analytic_line_bundle_of_invertible_sheaf.transition_self"]
theorem generalAnalyticLineBundle_transition_self
    {K : Type} [Field K] (Y : Over (Spec ↧K)) (M : Y.left.Modules)
    (t : TauCeti.SheafOfModules.LocalTrivializations M)
    (g : ∀ i j : t.I, Γ(Y.left, t.X i ⊓ t.X j)ˣ)
    (hg : ∀ i j,
      M.presheaf.map (infLELeft (t.X i) (t.X j)).op
          (Scheme.Modules.trivializationGenerator M (t.iso i)) =
        (g i j : Γ(Y.left, t.X i ⊓ t.X j)) •
          M.presheaf.map (infLERight (t.X i) (t.X j)).op
            (Scheme.Modules.trivializationGenerator M (t.iso j)))
    (i : t.I) (z : Point K Y) (hz : z ∈ Point.overOpen (t.X i)) :
    Point.evaluate (t.X i ⊓ t.X i) (g i i) z = 1 := by
  obtain ⟨u, hu, hu_unique⟩ := Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul
    M (t.iso i) (t.iso i) (infLELeft (t.X i) (t.X i)) (infLERight (t.X i) (t.X i))
  have hsame :
      M.presheaf.map (infLELeft (t.X i) (t.X i)).op
          (Scheme.Modules.trivializationGenerator M (t.iso i)) =
        M.presheaf.map (infLERight (t.X i) (t.X i)).op
          (Scheme.Modules.trivializationGenerator M (t.iso i)) := by
    congr 1
  have hgval : g i i = 1 := by
    exact (hu_unique (g i i) (hg i i)).trans (hu_unique 1 (by simpa using hsame)).symm
  rw [hgval]
  change z.underlying ∈ t.X i at hz
  have hz' : z.underlying ∈ t.X i ⊓ t.X i := ⟨hz, hz⟩
  rw [Point.evaluate, dite_eq_left hz']
  simp

end HodgeAtoms
