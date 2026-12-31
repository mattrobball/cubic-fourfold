module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Realize a mapped finite flat cover by a scheme morphism with the specified target. -/
@[blueprint "morphism_property_map_with_fixed_target"]
theorem exists_scheme_cover_of_yoneda_map
    {Y : Scheme.{u}} {A : Scheme.{u}ᵒᵖ ⥤ Type u} {q : A ⟶ yoneda.obj Y}
    (hq : MorphismProperty.map
      (@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) yoneda q) :
    ∃ (X : Scheme.{u}) (e : yoneda.obj X ≅ A) (p : X ⟶ Y),
      e.hom ≫ q = yoneda.map p ∧ IsFinite p ∧ Flat p ∧
        LocallyOfFinitePresentation p ∧ Surjective p := by
  obtain ⟨X, Y', f, ⟨⟨⟨hFin, hFlat⟩, hLfp⟩, hSurj⟩, ⟨e⟩⟩ := hq
  let eY : Y' ≅ Y := Yoneda.fullyFaithful.preimageIso (Arrow.rightFunc.mapIso e)
  refine ⟨X, Arrow.leftFunc.mapIso e, f ≫ eY.hom, ?_, ?_, ?_, ?_, ?_⟩
  · have hmap : yoneda.map eY.hom = e.hom.right := by
      simp [eY, Functor.FullyFaithful.preimageIso_hom]
    rw [Functor.map_comp, hmap]
    exact e.hom.w
  · have : IsFinite f := hFin
    exact inferInstanceAs (IsFinite (f ≫ eY.hom))
  · have : Flat f := hFlat
    exact inferInstanceAs (Flat (f ≫ eY.hom))
  · have : LocallyOfFinitePresentation f := hLfp
    exact inferInstanceAs (LocallyOfFinitePresentation (f ≫ eY.hom))
  · have : Surjective f := hSurj
    exact inferInstanceAs (Surjective (f ≫ eY.hom))

end HodgeAtoms
