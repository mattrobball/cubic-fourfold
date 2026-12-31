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
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_open_immersion_pullback_locus
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_open_immersion_pullback_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_open_immersion_from_equiv

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The inclusion of the open substack `W0` cut out by a saturated affine open `V0` of the
presentation `P → W'` is representable by schemes and an open immersion. Here `W0` is given
with its 2-cartesian square over `P → W'` and its defining factorisation properties. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_substack_open_immersion"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openSubstack_openImmersion
    (W' : StackInGroupoids.{u})
    (P : Scheme.{u}) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hpW' : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := W'.toSchPseudofunctor) pW')
    (V0 : Scheme.{u}) (o : V0 ⟶ P) (ho : AlgebraicGeometry.IsOpenImmersion o)
    (hsat : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
      Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp pW').app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp pW').app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ V0, w ≫ o = u₁) ↔ ∃ w : T ⟶ V0, w ≫ o = u₂))
    (W0 : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W0 W')
    (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (hcart : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) π0
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) ι pW')
    (hfac : ∀ (T : Scheme.{u}) (y : W0.toSchPseudofunctor.obj ⟨op T⟩)
      (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ P),
      Nonempty (((ι.app ⟨op S⟩).toFunctor.obj
          ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
          ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
      ∃ w : S ⟶ V0, w ≫ o = u)
    (hlift : ∀ (T : Scheme.{u}) (x : W'.toSchPseudofunctor.obj ⟨op T⟩),
      (∀ (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ P),
        Nonempty (((W'.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
            ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
        ∃ w : S ⟶ V0, w ≫ o = u) →
      ∃ y : W0.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty (((ι.app ⟨op T⟩).toFunctor.obj y) ≅ x)) :
    IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p)
      (F := W0.toSchPseudofunctor) (G := W'.toSchPseudofunctor) ι := by
  -- Forget finiteness: the locus step needs only flat, locally of finite presentation
  -- and surjective, while this node's hypothesis keeps the stronger finite predicate.
  have hpW'weak : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := W'.toSchPseudofunctor) pW' := by
    obtain ⟨hgF, hgG, hrep⟩ := (isRepresentableWith_iff pW').mp hpW'
    refine (isRepresentableWith_iff pW').mpr ⟨hgF, hgG, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, heq, -, hflat, hlfp, hsurj⟩ := hrep T t
    exact ⟨R, Z, e, p, heq, hflat, hlfp, hsurj⟩
  refine isRepresentableWith_openImmersion_of_pullbackEquiv ι (fun T t => ?_)
  obtain ⟨U, ιU, hιU, hchar⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openSubstack_openImmersion_pullbackLocus
      W' P pW' hpW'weak V0 o ho hsat T t
  obtain ⟨φ, hφ, hiso⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openSubstack_openImmersion_pullbackEquiv
      W' P pW' hpW' V0 o ho hsat W0 ι π0 hcart hfac hlift T t U ιU hιU hchar
  exact ⟨U, ιU, φ, hιU, hφ, hiso⟩

end HodgeAtoms.Stack
