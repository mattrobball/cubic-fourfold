module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Descent.Representable
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.etale_local_finite_scheme_on_affine_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.affine_local_finite_scheme

/-!
# Étale descent of finite scheme representability for algebraic spaces

An algebraic space `q : F ⟶ h_E` over a scheme `E` that is étale-locally representable by a
finite scheme is globally representable by a scheme finite over `E` (Stacks Project, Lemma 67.45.3
/ Tag 03ZQ via Lemma 65.11.5 / Tag 03I2, combining effective fpqc descent of affine morphisms,
Lemma 35.37.1 / Tag 0245, and fpqc descent of finiteness, Lemma 35.23.25 / Tag 02LA).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- An algebraic space `q : F ⟶ h_E` over a scheme `E` that becomes representable by a finite
scheme after base change along an affine étale neighborhood of every point of `E` is
representable by a scheme `Z` finite over `E` (Stacks Project, Lemma 67.45.3 / Tag 03ZQ,
via Lemma 65.11.5 / Tag 03I2, Lemma 35.37.1 / Tag 0245, and Lemma 35.23.25 / Tag 02LA). -/
@[blueprint "finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme"]
theorem finite_scheme_of_etale_local_finite_scheme {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) (q : F ⟶ yoneda.obj E)
    (hLoc : ∀ e : E, ∃ (V : Scheme.{u}) (v : V ⟶ E),
      IsAffine V ∧ Etale v ∧ e ∈ Set.range v ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V) (iso : yoneda.obj Z ≅ pullback q (yoneda.map v)),
          IsFinite f ∧ iso.hom ≫ pullback.snd q (yoneda.map v) = yoneda.map f) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ E) (e : yoneda.obj Z ≅ F),
      IsFinite f ∧ e.hom ≫ q = yoneda.map f := by
  classical
  have hAffine : ∀ (U : E.Opens) (hU : IsAffineOpen U),
      ∃ (Z : Scheme.{u}) (f : Z ⟶ U) (e : yoneda.obj Z ≅ pullback q
          (yoneda.map (Scheme.Opens.ι U))), IsFinite f ∧
        e.hom ≫ pullback.snd q (yoneda.map (Scheme.Opens.ι U)) = yoneda.map f := by
    intro U hU
    exact finite_scheme_of_etale_local_finite_scheme_on_affine_open hF q U hU
      (fun e _heU => hLoc e)
  exact finite_scheme_of_affine_local_finite_scheme hF q hAffine

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
