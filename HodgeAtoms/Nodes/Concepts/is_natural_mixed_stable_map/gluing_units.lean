module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.twist_hom
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.orbit_equivalence
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

/-- A scalar modification of gluing on a categorical pullback is an equivalence
when the inverse unit equation has a unique solution on each orbit. -/
theorem isEquivalence_of_gluing_units
    {A B C : Type*} [Category A] [Category B] [Category C] [IsGroupoid A] [IsGroupoid C]
    {F : A ⥤ B} {G : C ⥤ B} {R : Type*} [CommRing R]
    (ρ : Rˣ → (G ≅ G)) (one : ρ 1 = Iso.refl G)
    (mul : ∀ u v, ρ (u * v) = ρ v ≪≫ ρ u)
    (g : CategoricalPullback F G → Rˣ) (nat : ∀ {x y}, (x ⟶ y) → g x = g y)
    (fixed : ∀ x : CategoricalPullback F G, ∃! u,
      g ⟨x.fst, x.snd, x.iso ≪≫ (ρ u).app x.snd⟩ = u)
    (L : CategoricalPullback F G ⥤ CategoricalPullback F G)
    (obj : ∀ x, L.obj x = ⟨x.fst, x.snd, x.iso ≪≫ (ρ (g x)⁻¹).app x.snd⟩)
    (proj : ∀ {x y} (f : x ⟶ y), HEq (L.map f).fst f.fst ∧ HEq (L.map f).snd f.snd) :
    L.IsEquivalence := by
  let T (u : Rˣ) : CategoricalPullback F G ⥤ CategoricalPullback F G :=
    { obj := fun x => ⟨x.fst, x.snd, x.iso ≪≫ (ρ u).app x.snd⟩
      map := fun {x y} f => ⟨f.fst, f.snd, by
        change F.map f.fst ≫ y.iso.hom ≫ (ρ u).hom.app y.snd =
          (x.iso.hom ≫ (ρ u).hom.app x.snd) ≫ G.map f.snd
        rw [← Category.assoc, f.w, Category.assoc, (ρ u).hom.naturality, Category.assoc]⟩
      map_id := fun _ => CategoricalPullback.hom_ext rfl rfl
      map_comp := fun _ _ => CategoricalPullback.hom_ext rfl rfl }
  let : Groupoid (CategoricalPullback F G) := Groupoid.ofIsGroupoid
  refine isEquivalence_of_fixedUnit T ?_ ?_ g nat fixed L (fun x => ⟨eqToIso (obj x)⟩) ?_
  · intro x
    refine ⟨eqToIso ?_⟩
    change (⟨x.fst, x.snd, x.iso ≪≫ (ρ 1).app x.snd⟩ : CategoricalPullback F G) = x
    rw [one, show (Iso.refl G).app x.snd = Iso.refl _ from rfl, Iso.trans_refl]
  · intro u v x
    refine ⟨eqToIso ?_⟩
    simp [T, mul, Iso.trans_assoc]
  · intro x y h
    exact twoFiberProduct_lift_map_bijective L x y (ρ (g x)⁻¹) (obj x)
      (by rw [h]; exact obj y) (fun f => proj f)

end HodgeAtoms.Stack
