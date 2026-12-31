module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_open_immersion_from_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_open_locus
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_open_pullback_equiv

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The open substack cut out by the open `U`, for an atlas `a0` surjective on point spaces,
is an algebraic stack, its inclusion is a representable open immersion (hence etale on some
etale presentation), and its atlas `a` is flat and locally of finite presentation on some
etale presentation. -/
@[blueprint "finite_inertia_slice_open_substack_representable"]
theorem finiteInertia_sliceOpenSubstackRepresentable (W0 : StackInGroupoids.{u})
    (hW0 : IsAlgebraicStack W0)
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (ha0flat : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : ∀ y : dmFiniteTypeProperStacks.points W0,
      y ∈ Set.range (Classical.choose (stackPoints_map_continuous a0)))
    (U : Scheme.{u}) (o : U ⟶ U0) (ho : AlgebraicGeometry.IsOpenImmersion o)
    (W : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W W0)
    (a : StackInGroupoids.Hom (schemeStack U) W)
    (hcart : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack U0) a
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) ι a0)
    (hfac : ∀ (T : Scheme.{u}) (y : W.toSchPseudofunctor.obj ⟨op T⟩)
      (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ U0),
      Nonempty (((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((ι.app ⟨op T⟩).toFunctor.obj y)) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
          ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
      ∃ w : S ⟶ U, w ≫ o = u)
    (hlift : ∀ (T : Scheme.{u}) (x : W0.toSchPseudofunctor.obj ⟨op T⟩),
      (∀ (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ U0),
        Nonempty (((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
            ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
        ∃ w : S ⟶ U, w ≫ o = u) →
      ∃ y : W.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty (((ι.app ⟨op T⟩).toFunctor.obj y) ≅ x))
    (hff : ∀ T : Scheme.{u}, Nonempty (((ι.app ⟨op T⟩).toFunctor).FullyFaithful))
    (hsat : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ U0),
      Nonempty ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ U, w ≫ o = u₁) ↔ ∃ w : T ⟶ U, w ≫ o = u₂)) :
    IsAlgebraicStack W ∧
    IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a ∧
    IsRepresentableWith (HoldsViaSome @Etale) ι ∧
    representableOpenImmersion W0.toSchPseudofunctor W.toSchPseudofunctor ι := by
  -- The factorisation property in the form used over a test scheme: an isomorphism
  -- after applying `iota` to a restriction is transported through naturality.
  have hfac' : ∀ (T : Scheme.{u}) (y : W.toSchPseudofunctor.obj ⟨op T⟩)
      (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ U0),
      Nonempty (((ι.app ⟨op S⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
          ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
      ∃ w : S ⟶ U, w ≫ o = u := by
    intro T y S g u ⟨θ⟩
    exact hfac T y S g u ⟨(ι.naturalityObjIso g.op.toLoc y).symm ≪≫ θ⟩
  -- `iota` is representable by schemes and an open immersion: over the open locus of
  -- a test scheme cut out by `U`, the 2-fibre product is the stack of that locus.
  have hιscheme : IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p)
      (F := W.toSchPseudofunctor) (G := W0.toSchPseudofunctor) ι := by
    refine isRepresentableWith_openImmersion_of_pullbackEquiv ι (fun T t => ?_)
    obtain ⟨U', ιU, hιU, hchar⟩ :=
      finiteInertia_sliceOpenLocus W0 U0 a0 ha0flat ha0surj U o ho hsat T t
    obtain ⟨φ, hφ, hiso⟩ :=
      finiteInertia_sliceOpenPullbackEquiv W0 U0 a0 U o W ι hfac' hlift hff T t
        U' ιU hιU hchar
    exact ⟨U', ιU, φ, hιU, hφ, hiso⟩
  have hWalg : IsAlgebraicStack W :=
    isAlgebraicStack_of_open_substack ι hW0 hιscheme
  -- `a` is the first projection of the 2-cartesian square: it inherits flatness and
  -- local finite presentation from `a0` by base change.
  have haflat : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a := by
    obtain ⟨cell, hcell⟩ := hcart.exists_lift_isEquivalence
    let e : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack ι a0) :=
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ι a0 a
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) cell
    have he : e.IsFiberwiseEquiv :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).2 (fun b => hcell (op b))
    have hf : IsRepresentableWith
        (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation))
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ι a0) :=
      twoFiberProductFst_isRepresentableWith_gen ι a0 W.isGroupoid
        (schemeStack U0).isGroupoid ha0flat
    have hcomp := IsRepresentableWith.precomp_fiberwiseEquiv e he
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ι a0) hf
    exact isRepresentableWith_of_iso
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} ι a0 a
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) cell) hcomp
  have hιet : IsRepresentableWith (HoldsViaSome @Etale) ι :=
    isRepresentableWith_holdsViaSome_of_isRepresentableOpenImmersion hιscheme
      (fun p _ => inferInstance)
  have hιopen : representableOpenImmersion W0.toSchPseudofunctor
      W.toSchPseudofunctor ι := by
    show IsRepresentableWith
      (fun Z _ q => ∃ (U : Scheme.{u}) (e : Z ≅ yoneda.obj U),
        AlgebraicGeometry.IsOpenImmersion (yoneda.preimage (e.inv ≫ q))) ι
    refine ⟨hιscheme.1, hιscheme.2.1, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, he, hp⟩ := hιscheme.2.2 T t
    refine ⟨R, Z, e.symm, ?_⟩
    have hpre : yoneda.preimage (e.symm.inv ≫ R.toBase) = p := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage]
      exact he
    rw [hpre]
    exact hp
  exact ⟨hWalg, haflat, hιet, hιopen⟩

end HodgeAtoms.Stack
