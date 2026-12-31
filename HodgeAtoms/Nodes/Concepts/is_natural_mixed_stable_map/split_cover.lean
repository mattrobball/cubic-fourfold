module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.natural_descent
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

/-- On a split connected flat cover, a vertical automorphism in a separated
DM stack is determined by its restriction along the section. This applies to
the diagonal section of the double overlap of a principal cover. -/
theorem total_vertical_eq_id_of_section {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))} (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {x y : Z.X.toSchPseudofunctor.CoGrothendieck} (p : y ⟶ x)
    [GeometricallyConnected p.base] [Flat p.base] [LocallyOfFinitePresentation p.base]
    (s : x ⟶ y) (hs : s ≫ p = 𝟙 x) (a : y ⟶ y)
    (ha : a.base = 𝟙 y.base) (h : s ≫ a = s) : a = 𝟙 y := by
  have str : Z.str x.fiber = Z.str
      ((Z.X.toSchPseudofunctor.map (𝟙 x.base).op.toLoc).toFunctor.obj x.fiber) :=
    hom_eq (yoneda.obj _) (T := x.base)
      ((Z.toBase.app ⟨op x.base⟩).toFunctor.map (Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 x)))
  have hb : (a ≫ p).base = p.base ≫ 𝟙 x.base := by
    change a.base ≫ p.base = _
    rw [ha, Category.id_comp, Category.comp_id]
  obtain ⟨b, _, eq⟩ := (existsUnique_total_arrow_of_geometricallyConnected hDM hSep
    p (𝟙 x.base) str (a ≫ p) hb).exists
  have eb : b = 𝟙 x := by
    calc
      b = (s ≫ p) ≫ b := by rw [hs, Category.id_comp]
      _ = 𝟙 x := by rw [Category.assoc, eq, ← Category.assoc, h, hs]
  rw [eb, Category.comp_id] at eq
  exact (total_arrow_factor_right p (𝟙 y.base) p (Category.id_comp _).symm).unique
    ⟨ha, eq.symm⟩ ⟨rfl, Category.id_comp _⟩

end HodgeAtoms.Stack
