module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Every object of `W'` coming from `V0` through `o` and `pW'` satisfies
`invariantAffineOpenQ`, when `o` is saturated for `pW'`: a second lift of the same `W'`-point
to `P` factors through `o` exactly when the lift coming from `V0` does. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_substack_data_q_v0"]
theorem invariantAffineOpenQ_of_v0 (W' : StackInGroupoids.{u}) (P : Scheme.{u})
    (pW' : StackInGroupoids.Hom (schemeStack P) W') (V0 : Scheme.{u}) (o : V0 ⟶ P)
    (hsat : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
      Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp pW').app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp pW').app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ V0, w ≫ o = u₁) ↔ ∃ w : T ⟶ V0, w ≫ o = u₂))
    (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (y : (schemeStack V0).toSchPseudofunctor.obj a) :
    (invariantAffineOpenQ W' P pW' V0 o).prop a
      ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW').app a).toFunctor.obj y) := by
  rw [invariantAffineOpenQ_prop]
  intro S g u hIso
  obtain ⟨hIso⟩ := hIso
  -- The scheme map underlying `y`, and its composite with `o` restricted along `g`.
  let v : a.as.unop ⟶ V0 := y.down.as
  let w0 : S ⟶ P := (g ≫ v) ≫ o
  -- Naturality of `(h_o ≫ pW')` along `g`, at `y`.
  have hnat := ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).vcomp pW').naturalityObjIso
    g.op.toLoc y
  -- The pullback of `y` along `g` has underlying map `g ≫ v`.
  have hdown_pull :
      (((schemeStack V0).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y).down.as =
        g ≫ v := rfl
  -- The two objects of the fibre of `h_P` over `S` have the same underlying map `w0`.
  have hPobj :
      (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map w0)).app ⟨op S⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 S)))) =
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).app ⟨op S⟩).toFunctor.obj
          (((schemeStack V0).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)) := by
    apply ULift.ext
    apply Discrete.ext
    have e1 : (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map w0)).app ⟨op S⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 S)))).down.as =
        (yoneda.map w0).app (op S) (𝟙 S) :=
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj (yoneda.map w0) _
    have e2 : (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).app ⟨op S⟩).toFunctor.obj
          (((schemeStack V0).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)).down.as =
        (yoneda.map o).app (op S) (g ≫ v) :=
      (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (yoneda.map o) _).trans (congrArg _ hdown_pull)
    rw [e1, e2]
    simp [w0]
  have hPiso :
      (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map w0)).app ⟨op S⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 S)))) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).app ⟨op S⟩).toFunctor.obj
          (((schemeStack V0).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)) :=
    eqToIso hPobj
  -- Hence the `W'`-point of `w0` is isomorphic to the restriction of the given object.
  have hisoP :
      ((pW'.app ⟨op S⟩).toFunctor.obj
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map w0)).app ⟨op S⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 S))))) ≅
        ((pW'.app ⟨op S⟩).toFunctor.obj
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)).app ⟨op S⟩).toFunctor.obj
            (((schemeStack V0).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y))) :=
    (pW'.app ⟨op S⟩).toFunctor.mapIso hPiso
  exact (hsat S w0 u ⟨hisoP.trans (hnat.trans hIso)⟩).mp ⟨g ≫ v, rfl⟩

end HodgeAtoms.Stack
