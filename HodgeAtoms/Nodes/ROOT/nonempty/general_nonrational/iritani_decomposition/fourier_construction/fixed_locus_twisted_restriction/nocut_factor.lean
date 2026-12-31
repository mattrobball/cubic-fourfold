module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.vertical_comparison

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- A comparison with a family mapping to the smaller target factors the
map on each total space, without requiring any point on its base. -/
theorem bigJFixed_nocut_factor {X Y : SchPseudofunctor.{0}}
    {k m : ℕ} (σ : Fin k ≃ Fin m) {A B : Scheme.{0}} (i : A ⟶ B)
    (τ : X ⟶ Y)
    (K : CoGrothendieck Y ⥤ Scheme.{0}) (H : CoGrothendieck X ⥤ Scheme.{0})
    (j : ∀ z : CoGrothendieck Y, K.obj z ⟶ z.base) (b : ∀ z : CoGrothendieck X, H.obj z ⟶ z.base)
    (d : ∀ z : CoGrothendieck Y, Fin k → (z.base ⟶ K.obj z))
    (p : ∀ z : CoGrothendieck X, Fin m → (z.base ⟶ H.obj z))
    (t : ∀ z, K.obj z ⟶ B)
    (D : CoGrothendieck X → Scheme.{0}) (v : ∀ z, H.obj z ⟶ D z) (w : ∀ z, D z ⟶ A)
    (cmp : BigJFixedCurveComparison σ i τ K H j b d p t D v w) :
    ∀ z, ∃ x : K.obj ((CoGrothendieck.map τ).obj z) ⟶ A, x ≫ i = t ((CoGrothendieck.map τ).obj z) := by
  obtain ⟨u, _, _, _, ht⟩ := (bigJFixedCurveComparison_iff ..).mp cmp
  intro z
  exact ⟨(u z).hom ≫ v z ≫ w z,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (ht z))⟩
end HodgeAtoms.Stack
