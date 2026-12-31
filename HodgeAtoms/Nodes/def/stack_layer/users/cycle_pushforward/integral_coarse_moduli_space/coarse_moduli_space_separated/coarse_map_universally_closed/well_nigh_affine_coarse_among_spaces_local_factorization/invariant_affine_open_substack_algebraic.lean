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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.represented_mono_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.representable_cancel
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- A stack in groupoids admitting a morphism to an algebraic stack that is representable by
schemes and an open immersion is itself an algebraic stack. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_substack_algebraic"]
theorem isAlgebraicStack_of_open_substack {X Y : StackInGroupoids.{u}}
    (ι : StackInGroupoids.Hom X Y) (hY : IsAlgebraicStack Y)
    (hι : IsRepresentableWith
      (fun Y' T (r : Y' ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y') (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p)
      (F := X.toSchPseudofunctor) (G := Y.toSchPseudofunctor) ι) :
    IsAlgebraicStack X := by
  -- Step 1: every representation of `ι` has monomorphic projection, since it is
  -- represented by a scheme and the projection is an open immersion.
  have hrepMono : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y),
      ∃ R : SpaceRep ι t, Mono R.toBase := by
    intro T t
    obtain ⟨R, Z, e, p, he, hp⟩ := hι.2.2 T t
    refine ⟨R, ?_⟩
    have hbase : R.toBase = e.inv ≫ yoneda.map p := by
      rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [hbase]
    haveI : Mono p := by
      haveI := hp
      infer_instance
    haveI : Mono (yoneda.map p) := by
      infer_instance
    infer_instance
  -- Step 2: hence `ι` is fibrewise fully faithful.
  have hff : ∀ T : Scheme.{u},
      (ι.app (.mk (op T))).toFunctor.Full ∧
        (ι.app (.mk (op T))).toFunctor.Faithful := by
    intro T
    exact ⟨(representedMono_fibrewise_fullyFaithful ι hrepMono T).2,
      (representedMono_fibrewise_fullyFaithful ι hrepMono T).1⟩
  -- Step 3: every map from a scheme to `X` is representable, by cancellation
  -- across the fully faithful `ι`, since its composite to `Y` is.
  have hdiag : ∀ (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) X),
      IsRepresentableWith (fun _ _ _ => True) a := by
    intro U a
    exact isRepresentableWith_of_comp_fullyFaithful a ι X.isGroupoid hff
      (hY.diagonal U (a.vcomp ι))
  -- Step 4: pull back a smooth atlas of `Y` along `ι`.
  obtain ⟨A⟩ := hY.nonempty_smoothAtlas
  obtain ⟨R, Z, e, π, _heπ, _hπ⟩ := hι.2.2 A.U A.map
  -- The map from the scheme `Z` to `X`.
  let aR : (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor ⟶
      X.toSchPseudofunctor :=
    R.bicategoricalEquivalence.hom.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ι A.map)
  -- The equivalence of discrete pseudofunctors induced by `e`.
  let eEquiv : Bicategory.Equivalence
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z))
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
    Bicategory.Equivalence.mkOfAdjointifyCounit
      ((CategoryTheory.Pseudofunctor.ofPresheafMapId _).symm ≪≫
        eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap
          e.hom_inv_id.symm) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp e.hom e.inv)
      ((CategoryTheory.Pseudofunctor.ofPresheafMapComp e.inv e.hom).symm ≪≫
        eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap
          e.inv_hom_id) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapId _)
  let aZ : (schemeStack Z).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor :=
    eEquiv.hom.vcomp aR
  have haR_smooth : IsRepresentableWith (HoldsViaSome @Smooth)
      (F := (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor)
      (G := X.toSchPseudofunctor) aR := by
    exact IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence
      (twoFiberProductFst_isRepresentableWith_gen ι A.map X.isGroupoid
        (schemeStack A.U).isGroupoid A.isSmooth)
  have haR_surj : IsRepresentableWith (HoldsViaSome @Surjective)
      (F := (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor)
      (G := X.toSchPseudofunctor) aR := by
    exact IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence
      (twoFiberProductFst_isRepresentableWith_gen ι A.map X.isGroupoid
        (schemeStack A.U).isGroupoid A.isSurjective)
  refine ⟨hdiag, ⟨?_⟩⟩
  refine { U := Z, map := aZ, isSmooth := ?_, isSurjective := ?_ }
  · exact IsRepresentableWith.comp_equivalence eEquiv haR_smooth
  · exact IsRepresentableWith.comp_equivalence eEquiv haR_surj

end HodgeAtoms.Stack
