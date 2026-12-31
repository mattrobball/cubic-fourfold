module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.dm_and_flat_representable_h
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

namespace HodgeAtoms

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Under a representable 2-cartesian base change from a Deligne–Mumford stack
over an algebraic stack, the new source is Deligne–Mumford. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.stack_cotangent_flat_base_change_dm_and_flat_dm"]
theorem stackCotangentFlatBaseChange_dm_and_flat_dm
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hrep : IsRepresentableWith (fun _ _ _ => True) h)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (comm : h' ≫ f ≅ f' ≫ h)
    (hcart : ∀ T : AlgebraicGeometry.Scheme.{u},
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app ⟨op T⟩).toFunctor (h.app ⟨op T⟩).toFunctor
        (X'.toSchPseudofunctor.obj ⟨op T⟩)).obj
        ({ fst := (h'.app ⟨op T⟩).toFunctor
           snd := (f'.app ⟨op T⟩).toFunctor
           iso := Cat.Hom.toNatIso
             { hom := comm.hom.as.app ⟨op T⟩
               inv := comm.inv.as.app ⟨op T⟩
               hom_inv_id := congrArg (fun m => m.as.app ⟨op T⟩) comm.hom_inv_id
               inv_hom_id := congrArg (fun m => m.as.app ⟨op T⟩) comm.inv_hom_id } } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (f.app ⟨op T⟩).toFunctor (h.app ⟨op T⟩).toFunctor
            (X'.toSchPseudofunctor.obj ⟨op T⟩))).IsEquivalence) :
    IsDeligneMumford X' := by
  have h'rep : IsRepresentableWith (fun _ _ _ => True) h' :=
    stackCotangentFlatBaseChange_dm_and_flat_representable_h f f' h hrep h' comm hcart
  let Z : StackInGroupoids.{u} := twoFibreProductStack f h
  have hZ : IsAlgebraicStack Z :=
    twoFibreProduct_isAlgebraicStack f h hX.isAlgebraicStack hS hS'
  let e : X'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h h' f' comm
  have he : StackInGroupoids.Hom.IsFiberwiseEquiv e := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    have hc := hcart T
    show ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h h' f' comm).app
      ⟨op T⟩).toFunctor.IsEquivalence
    rw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
    exact hc
  have eqv : Bicategory.Equivalence X'.toSchPseudofunctor Z.toSchPseudofunctor := by
    haveI : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (e.app a).toFunctor.IsEquivalence := by
      intro a
      have hT := (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mp he a.as.unop
      simpa using hT
    exact e.equivalenceOfIsEquivalence
  have hX'alg : IsAlgebraicStack X' :=
    (isArtinStack_equivalence_invariant eqv).mpr hZ
  refine ⟨hX'alg, ?_⟩
  obtain ⟨V, v, hvE, hvS⟩ := hX.exists_etale_atlas
  obtain ⟨R, -⟩ := h'rep.2.2 V v
  obtain ⟨W, w, hwE, hwS⟩ := algebraicSpace_hasEtaleAtlas ⟨R.space, R.isAlgebraicSpace⟩
  let fstV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h' v
  have hfstE : IsRepresentableWith (HoldsViaSome @Etale) fstV :=
    twoFiberProductFst_isRepresentableWith_gen h' v X'.isGroupoid (schemeStack V).isGroupoid hvE
  have hfstS : IsRepresentableWith (HoldsViaSome @Surjective) fstV :=
    twoFiberProductFst_isRepresentableWith_gen h' v X'.isGroupoid (schemeStack V).isGroupoid hvS
  have hcE : IsRepresentableWith (HoldsViaSome @Etale)
      (R.bicategoricalEquivalence.hom.vcomp fstV) :=
    IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hfstE
  have hcS : IsRepresentableWith (HoldsViaSome @Surjective)
      (R.bicategoricalEquivalence.hom.vcomp fstV) :=
    IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hfstS
  exact ⟨W, w.vcomp (R.bicategoricalEquivalence.hom.vcomp fstV),
    compositionRepresentableEtale w (R.bicategoricalEquivalence.hom.vcomp fstV) hwE hcE,
    compositionRepresentableSurjective w (R.bicategoricalEquivalence.hom.vcomp fstV) hwE hwS hcS⟩

end HodgeAtoms
