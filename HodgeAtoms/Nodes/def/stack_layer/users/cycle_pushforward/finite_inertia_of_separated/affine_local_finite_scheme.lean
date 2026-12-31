module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.affine_local_finite_scheme_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.affine_local_finite_scheme_finite

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- Zariski-local finite scheme representatives of an algebraic space over a scheme glue to a
finite scheme representative over the whole base. -/
@[blueprint "finite_inertia_of_separated.finite_scheme_of_affine_local_finite_scheme"]
theorem finite_scheme_of_affine_local_finite_scheme
    {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) (q : F ⟶ yoneda.obj E)
    (hLoc : ∀ (U : E.Opens) (hU : IsAffineOpen U),
      ∃ (Z : Scheme.{u}) (f : Z ⟶ U)
        (iso : yoneda.obj Z ≅ pullback q (yoneda.map (Scheme.Opens.ι U))),
        IsFinite f ∧
          iso.hom ≫ pullback.snd q (yoneda.map (Scheme.Opens.ι U)) = yoneda.map f) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ E) (iso : yoneda.obj Z ≅ F),
      IsFinite f ∧ iso.hom ≫ q = yoneda.map f := by
  classical
  have hLocalRep : ∀ (U : E.Opens) (hU : IsAffineOpen U),
      ∃ (Z : Scheme.{u}) (f : Z ⟶ U)
        (iso : yoneda.obj Z ≅ pullback q (yoneda.map (Scheme.Opens.ι U))),
        iso.hom ≫ pullback.snd q (yoneda.map (Scheme.Opens.ι U)) = yoneda.map f := by
    intro U hU
    obtain ⟨Z, f, iso, _hFinite, hCompat⟩ := hLoc U hU
    exact ⟨Z, f, iso, hCompat⟩
  obtain ⟨Z, f, iso, hCompat⟩ :=
    finite_scheme_of_affine_local_finite_scheme_representable hF q hLocalRep
  have hFinite := finite_scheme_of_affine_local_finite_scheme_finite q
    (Z := Z) (f := f) iso hCompat hLoc
  exact ⟨Z, f, iso, hFinite, hCompat⟩

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
