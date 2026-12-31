module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.etale_local_finite_scheme_on_affine_open.affine_etale_cover_from_local_finite_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.etale_local_finite_scheme_on_affine_open.finite_scheme_descends_affine_etale

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- Over an affine open in the base, pointwise finite representability after affine étale base
change descends to a finite scheme (Stacks Project, Lemma 65.11.5 / Tag 03I2). -/
@[blueprint "finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme_on_affine_open"]
theorem finite_scheme_of_etale_local_finite_scheme_on_affine_open
    {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) (q : F ⟶ yoneda.obj E)
    (U : E.Opens) (hU : IsAffineOpen U)
    (hLoc : ∀ e : E, e ∈ U → ∃ (V : Scheme.{u}) (v : V ⟶ E),
      IsAffine V ∧ Etale v ∧ e ∈ Set.range v ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V) (iso : yoneda.obj Z ≅ pullback q (yoneda.map v)),
          IsFinite f ∧ iso.hom ≫ pullback.snd q (yoneda.map v) = yoneda.map f) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ U)
      (iso : yoneda.obj Z ≅ pullback q (yoneda.map (Scheme.Opens.ι U))),
      IsFinite f ∧
        iso.hom ≫ pullback.snd q (yoneda.map (Scheme.Opens.ι U)) = yoneda.map f := by
  obtain ⟨V, v, hV, hv, hvsurj, Z, f, iso, hfinite, hcompat⟩ :=
    affine_etale_cover_from_local_finite_scheme hF q U hU hLoc
  exact finite_scheme_descends_affine_etale hF q U hU V v hV hv hvsurj
    Z f iso hfinite hcompat

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
