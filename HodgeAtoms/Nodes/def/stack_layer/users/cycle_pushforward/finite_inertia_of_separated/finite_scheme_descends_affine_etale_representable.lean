module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_descends_affine_etale_representable_affine_square_compatible
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_descends_affine_etale_representable_identify_descended_scheme

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- Affine étale descent of a representable pullback produces a cartesian square of schemes. -/
@[blueprint "finite_inertia_of_separated.finite_scheme_descends_affine_etale.representable"]
theorem finite_scheme_descends_affine_etale_representable
    {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) (q : F ⟶ yoneda.obj E)
    (U : E.Opens) (hU : IsAffineOpen U)
    (V : Scheme.{u}) (v : V ⟶ U)
    (hV : IsAffine V) (hv : Etale v) (hvsurj : Surjective v)
    (Z : Scheme.{u}) (f : Z ⟶ V)
    (iso : yoneda.obj Z ≅ pullback q
      (yoneda.map (v ≫ Scheme.Opens.ι U)))
    (hZ : IsAffine Z)
    (hcompat : iso.hom ≫ pullback.snd q
      (yoneda.map (v ≫ Scheme.Opens.ι U)) = yoneda.map f) :
    ∃ (Z' : Scheme.{u}) (f' : Z' ⟶ U)
      (iso' : yoneda.obj Z' ≅ pullback q (yoneda.map (Scheme.Opens.ι U)))
      (g : Z ⟶ Z'),
      IsPullback f g v f' ∧
        iso'.hom ≫ pullback.snd q (yoneda.map (Scheme.Opens.ι U)) = yoneda.map f' := by
  obtain ⟨Z', f', g, hZ', hpb, phi, hphi, hcompatF, hcompatU⟩ :=
    finite_scheme_descends_affine_etale_representable_affine_square_compatible
      hF q U hU V v hV hv hvsurj Z f iso hZ hcompat
  letI : IsIso phi :=
    finite_scheme_descends_affine_etale_representable_identify_descended_scheme
      hF q U hU V v hV hv hvsurj Z f iso hZ hcompat Z' f' g hZ' hpb
      phi hphi hcompatF hcompatU
  exact ⟨Z', f', asIso phi, g, hpb, hphi⟩

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
