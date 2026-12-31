module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_descends_affine_etale_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_descends_affine_etale_finite

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- A finite scheme representative of an algebraic space after an affine étale surjection descends
to a finite scheme representative over the affine base. -/
@[blueprint "finite_inertia_of_separated.finite_scheme_descends_affine_etale"]
theorem finite_scheme_descends_affine_etale
    {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) (q : F ⟶ yoneda.obj E)
    (U : E.Opens) (hU : IsAffineOpen U)
    (V : Scheme.{u}) (v : V ⟶ U)
    (hV : IsAffine V) (hv : Etale v) (hvsurj : Surjective v)
    (Z : Scheme.{u}) (f : Z ⟶ V)
    (iso : yoneda.obj Z ≅ pullback q
      (yoneda.map (v ≫ Scheme.Opens.ι U)))
    (hfinite : IsFinite f)
    (hcompat : iso.hom ≫ pullback.snd q
      (yoneda.map (v ≫ Scheme.Opens.ι U)) = yoneda.map f) :
    ∃ (Z' : Scheme.{u}) (f' : Z' ⟶ U)
      (iso' : yoneda.obj Z' ≅ pullback q (yoneda.map (Scheme.Opens.ι U))),
      IsFinite f' ∧
        iso'.hom ≫ pullback.snd q (yoneda.map (Scheme.Opens.ι U)) = yoneda.map f' := by
  obtain ⟨Z', f', iso', g, hpb, hcompat'⟩ :=
    have hZaff : IsAffine Z :=
      @isAffine_of_isAffineHom Z V f hfinite.toIsAffineHom hV
    finite_scheme_descends_affine_etale_representable hF q U hU V v hV hv hvsurj
      Z f iso hZaff hcompat
  letI : Etale v := hv
  have hfinite' : IsFinite f' :=
    finite_of_isPullback_of_isFinite hvsurj (inferInstance : Flat v)
      (inferInstance : LocallyOfFinitePresentation v) hpb hfinite
  exact ⟨Z', f', iso', hfinite', hcompat'⟩

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
