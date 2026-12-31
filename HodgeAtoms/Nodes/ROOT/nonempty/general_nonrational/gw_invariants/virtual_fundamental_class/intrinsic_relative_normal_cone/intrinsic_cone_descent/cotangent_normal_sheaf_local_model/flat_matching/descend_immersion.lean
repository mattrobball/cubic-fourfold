module
public import Mathlib.CategoryTheory.Adjunction.Basic
public section
open CategoryTheory
namespace HodgeAtoms.Stack
variable {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B} {R : B ⥤ A}

/-- Descend the immersion square via the unit at the conormal term. -/
theorem conormalImmersion_descend (adj : L ⊣ R) {U K M : A} {Y K' M' : B}
    (r : U ⟶ R.obj Y) (c : R.obj Y ⟶ K) (c' : Y ⟶ K')
    (t : L.obj K ⟶ K') (s : L.obj M ⟶ M')
    (b : U ⟶ M) (b₀ : R.obj Y ⟶ M) (b' : Y ⟶ M')
    (p : K ⟶ M) (p' : K' ⟶ M')
    (hu : IsIso (adj.unit.app M)) (hs : IsIso s)
    (hc : adj.counit.app Y ≫ c' = L.map c ≫ t)
    (hb : b = r ≫ b₀)
    (hb₀ : L.map b₀ ≫ s = adj.counit.app Y ≫ b')
    (hp : L.map p ≫ s = t ≫ p')
    (he : c' ≫ p' = b') :
    b = r ≫ c ≫ p := by
  have h : L.map b₀ = L.map (c ≫ p) := by
    apply (cancel_mono s).mp
    rw [hb₀, L.map_comp, Category.assoc, hp, ← Category.assoc, ← hc, Category.assoc, he]
  have h' : b₀ = c ≫ p := by
    apply (cancel_mono (adj.unit.app M)).mp
    exact (adj.unit.naturality b₀).trans
      ((congrArg (fun f => adj.unit.app _ ≫ R.map f) h).trans (adj.unit.naturality (c ≫ p)).symm)
  rw [hb, h']

end HodgeAtoms.Stack
